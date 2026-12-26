# Lambda Calculus in Lean 4

重做 [week14-lean](https://github.com/ccc115a/alg/tree/main/_more/homework/week14-lean)。
Lean 4.36.0，不依賴 Mathlib，沒有 `sorry` 或自訂 `axiom`。

```bash
lake build
```

## 內容

| 檔案 | 內容 | 主要定理 |
|---|---|---|
| `Host.lean` | 原作的寫法：直接用 Lean 的 `fun` | 加、乘、次方、前驅對**所有**自然數正確；`no_fixpoint_operator` |
| `Untyped.lean` | 無型 λ 演算（de Bruijn 索引）、β-歸約、正規化器 | `normalize_sound` |
| `ChurchRosser.lean` | 匯合性（平行歸約 + Takahashi 完全展開） | `church_rosser`、`normal_unique` |
| `Church.lean` | Church 編碼、Ω、Y、Θ、用不動點寫的階乘 | `Y_fixpoint`、`Omega_diverges`、`fact_correct` |
| `Typed.lean` | 簡單型別 | `strong_normalization`、`Y_untypable` |

## 與原作的差別

原作的三個限制，這裡都補上了：

1. **只用 `#eval` 看例子** → 對任意 `m`、`n` 證明。
2. **`pow`、`pred` 要另外傳多型參數** → 用 `CNat := ∀ α, (α → α) → α → α`，介面一致。
3. **Y 組合子改用 `partial` 代替** → 在 `Untyped.lean` 把 λ 項當資料，寫出真正的 Y，
   並證明用它寫的階乘對每個 `n` 都歸約到 `n!`。

「有型寫不出 Y」這句話在這裡也變成定理：良型的項一定停機（`strong_normalization`），
而 Y 沒有簡單型別（`Y_untypable`）。

## 閱讀順序

`Host` → `Untyped` → `Church` → `ChurchRosser` → `Typed`。後兩檔的證明較長，可以先只看定理敘述。
