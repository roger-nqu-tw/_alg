# hw14：三個 Lean 4 專案

| 資料夾 | 內容 | 建置 |
|---|---|---|
| `lambda/` | 重做 Lambda Calculus | `cd lambda && lake build` |
| `hilbert/` | Hilbert 幾何學基礎：公理與定理 | `cd hilbert && lake build` |
| `leanai-ct/` | leanai 子專案 `sci/ct`：補完 System F 的 preservation | 見下 |

`leanai-ct` 是給 [leanai](https://github.com/ccc-lean/leanai) 的修補檔，在該儲存庫根目錄執行：

```bash
git apply systemf-preservation.patch
lake build Ct
```

都使用 Lean 4.36.0，不依賴 Mathlib。
