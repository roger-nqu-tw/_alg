# SystemF.lean — explicit System F 與型別安全

> 對應程式：[`Ct/SystemF.lean`](SystemF.lean)
> （在 `Ct.Stlc.lean` 的 `unit` / `arr` 之上，加入型別抽象與型別套用）

## 1. 為什麼要 System F

`Ct.Stlc` / `Ct.StlcData` 只有單型（monomorphic）λ 演算：`λx:A. x`
只能作用在單一型別上。**System F**（Girard / Reynolds 的顯式多型 λ 演算）
加入型別量化，讓同一個項能作用在多個型別上：

$$
\Lambda\alpha.\ \lambda x{:}\alpha.\ x \;:\; \forall\alpha.\ \alpha \to \alpha
$$

| 語法 | 意義 |
|---|---|
| `tlam t`（`Λα. t`） | 型別抽象；**是值** |
| `tapp t B`（`t [B]`） | 把型別 `B` 套用到多型項 `t` |
| `all A`（`∀α. A`） | 型別量化 |

## 2. de Bruijn 表示

型別變數 `Ty.var n` 用 de Bruijn 索引。型別判斷帶一個型別深度 `Δ`
（作用中的型別變數個數）：

```lean
inductive HasTy : Nat → Ctx → Tm → Ty → Prop
  | var  : Γ[i]? = some A → HasTy Δ Γ (.var i) A
  | lam  : HasTy Δ (A :: Γ) t B → HasTy Δ Γ (.lam A t) (.arr A B)
  | app  : HasTy Δ Γ t (.arr A B) → HasTy Δ Γ u A → HasTy Δ Γ (.app t u) B
  | tlam : HasTy (Δ+1) (Γ.map (shiftTy 0)) t A → HasTy Δ Γ (.tlam t) (.all A)
  | tapp : HasTy Δ Γ t (.all A) → HasTy Δ Γ (.tapp t B) (substTy 0 B A)
```

關鍵在 `tlam`：進入型別抽象時

* 型別深度 `Δ` 加一（新增一個作用中的型別變數）
* 環境中的型別全部 `shiftTy 0`（自由型別變數讓位給新的索引 0）

`tapp` 的結果型別是把 `all A` 的 `A` 用 `substTy 0 B` 代入 `∀` 所綁的變數。

## 3. 語意：call-by-value 小步歸約

```lean
inductive Value : Tm → Prop
  | unit
  | lam (A : Ty) (t : Tm)
  | tlam (t : Tm)            -- 型別抽象是值

inductive Step : Tm → Tm → Prop
  | beta (A t v) : Value v → Step (.app (.lam A t) v) (subst 0 v t)
  | appL ; appR
  | tappBeta (t B) : Step (.tapp (.tlam t) B) (substTyTm 0 B t)
  | tappCong (B) : Step t t' → Step (.tapp t B) (.tapp t' B)
```

型別套用只有在遇到 `tlam`（值）時才化簡，否則用 `tappCong` 化簡被套用的項。
`substTyTm 0 B t` 把 `t` 中所有型別註解裡的變數 0 換成 `B`。

## 4. 典型形式與進展性

進展性 **不需要** 型別替換引理：

$$
\Delta = 0 \;\wedge\; \Gamma = [] \;\wedge\; \Gamma \vdash t : A
\;\Longrightarrow\; \mathrm{Value}(t) \;\vee\; \exists t'.\ t \to t'
$$

原因是 `tapp` 的化簡只在被套用項是值時觸發，而值得由典型形式直接判別：

| 型別 | 值必為何 | 引理 |
|---|---|---|
| `arr A B` | `lam A body` | `canonical_arr` |
| `all A` | `tlam body` | `canonical_all` |

`progress_gen` 對型別判斷歸納：

```mermaid
flowchart TD
    T["tapp t B"] --> IH["對 t 用歸納假設"]
    IH -->|"t 會走一步"| C["tappCong"]
    IH -->|"t 是值"| CF["canonical_all：t = tlam body"]
    CF --> BETA["tappBeta：→ substTyTm 0 B body"]
```

因為 `tlam` **是值**，`canonical_all` 幾乎是定義展開，`tappBeta` 立即適用。

## 5. 保持性（第 2 版）

### 5.1 第 1 版的定義有兩個錯誤

保持性原本標為「待補」，但在第 1 版的定義下它**不成立**：

| 函數 | 第 1 版 | 問題 | 修正 |
|---|---|---|---|
| `substTyTm` 的 `lam` | `substTyTm (k + 1) (shiftTy 0 B) t` | `lam` 只綁定項變數，不該移動型別索引 | `substTyTm k B t` |
| `subst` 的 `tlam` | `subst k s t` | 進入 `Λ` 後，`s` 的自由型別變數會被捕獲 | `subst k (shiftTyTm 0 s) t` |

反例一：`(Λα. λx:α. λy:α. x)[unit] : unit → unit → unit`，舊定義走一步得到
`λx:unit. λy:α₀. x`，內層註解沒有換掉，型別改變了。

反例二：把 `λx:α₀. x` 代入 `Λβ. □`，舊定義下 `α₀` 會變成指向 `β`。

兩者都在 `namespace V1` 由 Lean 檢驗：`substTyTm_breaks_preservation`、
`subst_breaks_preservation`。

### 5.2 證明結構

```mermaid
flowchart TD
    C["shiftTy／substTy 的五條交換律"] --> SH["shiftTy_typed<br/>型別弱化"]
    C --> ST["substTy_typed<br/>型別替換引理"]
    W["shift_typed<br/>項弱化"] --> S["subst_typed<br/>項替換引理"]
    SH --> S
    S --> P["preservation：beta"]
    ST --> P2["preservation：tappBeta"]
```

型別替換引理：

$$
\Delta+1;\ {\uparrow}\Gamma \vdash t : A \;\Longrightarrow\;
\Delta;\ \Gamma \vdash t[B] : A[B]
$$

`type_safety` 把 `progress` 與 `preservation` 合起來：良型封閉項歸約任意多步後，
要不是值，要不還能再走一步。

## 6. 示範：多型恆等函式

```lean
def idPoly : Tm := .tlam (.lam (.var 0) (.var 0))
-- idPoly : ∀α. α → α
-- tapp idPoly unit : unit → unit
-- Step：→ λx:unit. x
```

`idPoly_typed`、`idAtUnit_typed`、`idAtUnit_step` 在檔中皆以 `#check`／定理驗證。

## 7. 限制與延伸

- 沒有 `fix`、遞迴型別、`nat`
- 沒有型別推演；`lam` 仍需型別標註
- 未做：parametricity（參數性定理）、強正規化

## 練習

1. 為 `HasTy` 加上「註解型別的變數都小於 `Δ`」的良構條件，證明它也被歸約保持
2. 加入 `pack` / `unpack`（existential type，`∃α. A`）
3. 探討 `tapp` 的值形式：若採用 call-by-name，`Value` 與 `Step` 如何改變？
