# 理解 Lean 4 形式化證明：它證明了什麼？為何這樣就算「證明完畢」？

![Lean 4](https://img.shields.io/badge/Lean-4-blue?logo=lean)
![Formal Verification](https://img.shields.io/badge/Formal%20Verification-Curry--Howard-brightgreen)
![Source](https://img.shields.io/badge/Reference-lean--minilib-orange)

> 本文件結合 [`ccc-lean/lean-minilib`](https://github.com/ccc-lean/lean-minilib/) 專案與 [`lean-minilib-books` 邏輯章節](https://ccc-lean.github.io/lean-minilib-books/book/html/Logic.html) 的教學脈絡，並對照 [Lean 官方手動安裝與工具鏈規範](https://lean-lang.org/install/manual/)，從底層原理剖析：**Lean 究竟在證明什麼？以及為什麼程式碼通過編譯就等同於數學上的「證明完畢」？**

## 📑 目錄

- [一、 我們在 Lean 裡面究竟「證明」了什麼？](#一-我們在-lean-裡面究竟證明了什麼)
- [二、 核心魔法：為什麼在 Lean 裡「寫完程式碼」就算「證明完畢」？](#二-核心魔法為什麼在-lean-裡寫完程式碼就算證明完畢)
- [三、 誰來保證 Lean 沒有「放水」？（信任基石與工具鏈）](#三-誰來保證-lean-沒有放水信任基石與工具鏈)
- [四、 總結對照表](#四-總結對照表)

---

## 一、 我們在 Lean 裡面究竟「證明」了什麼？

在傳統數學課本中，我們用自然語言（如「顯然可得」、「由反證法知」）推導定理；但在 Lean 4 這類**定理證明器（Proof Assistant）**中，我們證明的不是模糊的文字敘述，而是**「在嚴格公理與邏輯規則下，某個命題的構造性存在」**。

以 `lean-minilib` 的邏輯模組（`Logic`）為例，我們在 Lean 中證明的核心內容包含以下兩個層次：

### 1. 命題邏輯與一階邏輯的恆真式（Tautologies & Inference Rules）

在 `Logic` 模組中，最基礎的證明是驗證邏輯連接詞（$\land$ 且、$\lor$ 或、$\to$ 蘊含、$\neg$ 非、$\leftrightarrow$ 若且唯若）與量詞（$\forall$ 任給、$\exists$ 存在）的推論規則。

- **範例**：證明德摩根定律（De Morgan's Laws）、雙重否定消除（$\neg \neg P \to P$），或是合取交換律：

  $$(P \land Q) \to (Q \land P)$$

- **證明了什麼**：我們向系統證明了「只要前提 $P \land Q$ 成立，就必然能透過合法的邏輯拆解與重組，構造出結論 $Q \land P$」。

### 2. 數學結構與不變量（Invariants & Algebraic Properties）

在 `lean-minilib` 這種輕量級數學基礎庫中（相較於龐大的 `Mathlib`，`minilib` 專注於從零建構核心數學概念，如自然數、集合、群論或演算法正確性），我們進一步證明**物件之間的關係**。

- **範例**：加法交換律（$\forall a\, b : \mathbb{N},\; a + b = b + a$）或歸納法性質。
- **證明了什麼**：證明了對於**無窮多個**可能的輸入（所有的自然數），該等式永遠成立，沒有任何反例。這與傳統軟體測試（Unit Testing，只能驗證有限個測資）有本質上的不同。

---

## 二、 核心魔法：為什麼在 Lean 裡「寫完程式碼」就算「證明完畢」？

初次接觸 Lean 的人常會感到困惑：「我只是寫了一段程式（或用了一連串 `tactic` 策略），沒有人幫我批改，為什麼 Lean 沒有報錯（`No goals`）就算證明完成了？」

> [!IMPORTANT]
> 這背後的基石是計算機科學與數理邏輯中最著名的**柯里－霍華德同構（Curry-Howard Correspondence）**，又稱為「**命題即型別，證明即程式（Propositions as Types, Proofs as Programs）**」。

### 1. 命題就是型別（Propositions as Types）

在一般的程式語言（如 Python、C++）中，型別是 `Int`、`String`、`Bool`；而在 Lean 4（基於依值型別論 Dependent Type Theory）中，**每一個數學命題（`Prop`）本身就是一種「型別」**：

| 邏輯命題 | Lean 4 型別對應 | 程式語意說明 |
| :--- | :--- | :--- |
| $P \to Q$（若 $P$ 則 $Q$） | `P → Q`（函數型別） | 吃進一個型別為 `P` 的參數，吐出一個型別為 `Q` 的回傳值 |
| $P \land Q$（$P$ 且 $Q$） | `P × Q`（積型別 / Pair） | 同時包含 `P` 的實例與 `Q` 的實例 |
| $P \lor Q$（$P$ 或 $Q$） | `P ⊕ Q`（和型別 / Either） | 要嘛有 `P` 的實例，要嘛有 `Q` 的實例 |
| $\text{False}$（矛盾命題） | `False`（空型別 / Empty Type） | 裡面沒有任何元素，無法被實例化 |

### 2. 證明就是構造出該型別的「實例（Term）」

既然命題是型別，那麼**「證明這個命題為真」就完全等價於「在程式裡成功構造出一個屬於該型別的值（Term）」**。

以下是一段極簡的 Lean 4 證明對照：

```lean
-- 命題：如果 P 成立，且 (P 蘊含 Q) 成立，那麼 Q 成立（即邏輯上的肯定前件 Modus Ponens）
theorem modus_ponens (P Q : Prop) (hp : P) (hpq : P → Q) : Q := by
  exact hpq hp
```

在這段程式碼中：
1. `hp : P` 代表我們手上已經有一個型別為 `P` 的證據（實例）。
2. `hpq : P → Q` 代表我們有一個把 `P` 轉換成 `Q` 的函數。
3. 當我們執行 `hpq hp` 時，函數吐出了一個型別為 `Q` 的物件。
4. **為什麼算證明完畢？** 因為如果你能寫出一個不會崩潰、不作弊的程式，憑空（或僅靠前提）製造出型別 `Q` 的物件，那就代表 `Q` 這個型別不是空的——在邏輯上，這就鐵證如山地證明了 `Q` 為真！

### 3. 策略模式（Tactic Mode）與 `No goals` 的意義

在 `lean-minilib-books` 的教學中，我們大量使用 `by` 進入 **Tactic 模式**（例如 `intro`、`apply`、`rw`、`cases`、`simp`）：

- **互動式拼圖**：Tactic 其實是「幫你自動寫出底層函數（Proof Term）的巨集指令」。每當你輸入一個 Tactic，Lean 的 InfoView 就會更新當前的「目標狀態（Goals）」。
- **目標清空（`Goals accomplished` / `No goals`）**：當所有的子目標都被拆解並對應到已知的前提或公理時，代表完整的「證明樹（Proof Term）」已經在背景組裝完成。

---

## 三、 誰來保證 Lean 沒有「放水」？（信任基石與工具鏈）

根據 [Lean 官方安裝與工具鏈手冊](https://lean-lang.org/install/manual/)，當我們透過 `elan`（版本管理器）與 `lake`（建置系統）編譯專案時，系統內部經歷了極度嚴苛的把關：

```bash
lake build
```

### 1. 極小化核心（Trusted Kernel）

Lean 的架構分為兩層：

- **Elaborator 與 Tactic 引擎（外層）**：非常龐大且聰明，負責推斷型別、執行自動化策略（如 `simp` 或 `linarith`），幫人類減輕負擔。**但這一層即使寫出 Bug，也絕對不會導致錯誤的定理被通過！**
- **Kernel（核心型別檢查器）**：外層生成的任何證明，最後都必須還原成最純粹的依值型別演算式（$\lambda$-calculus 語法樹），交給只有幾千行程式碼的 **Lean Kernel** 進行最終的型別檢查（Type Checking）。

> [!NOTE]
> 只有當 **Kernel** 驗證「這個證明物件的型別，百分之百精確等於定理所宣告的命題型別」時，編譯才會通過。

### 2. 檢查是否「作弊」：`#print axioms`

> [!WARNING]
> 在 Lean 中，唯一能繞過嚴格證明的方式是使用 `sorry`（佔位符，等同於「這題我先跳過，假設它對」）或是引入未經證明的自
