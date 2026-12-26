/-
# SystemF — explicit System F（顯式多型 λ 演算）：型別安全

在 `Ct.Stlc` 的基礎上加入 **型別抽象** 與 **型別套用**：

* `tlam t`（`Λα. t`）：型別抽象，是值
* `tapp t B`（`t [B]`）：把型別 `B` 套用到多型項

型別 `Ty` 多了 `all A`（`∀α. A`）；型別變數以 de Bruijn 索引表示。
型別判斷 `HasTy Δ Γ t A` 的 `Δ` 是「目前作用中的型別變數個數」，
`Γ` 是項變數的型別環境。

本檔（第 2 版）證明完整的 **型別安全**：

* `progress`：封閉良型項要不是值，要不能再走一步
* `preservation`：歸約保持型別（關鍵是型別替換引理 `substTy_typed`）
* `type_safety`：兩者合起來，良型封閉項歸約任意多步都不會卡住

第 1 版的 `substTyTm` 與 `subst` 各有一個 de Bruijn 索引錯誤，使 preservation
在該定義下**不成立**；`namespace V1` 保留舊定義與兩個機器檢驗的反例。
-/

namespace Ct

namespace SystemF

/-! ## 型別與項 -/

inductive Ty where
  | var (n : Nat)
  | unit
  | arr (A B : Ty)
  | all (A : Ty)
  deriving DecidableEq, Repr

inductive Tm where
  | var (i : Nat)
  | unit
  | lam (A : Ty) (t : Tm)
  | app (t u : Tm)
  | tlam (t : Tm)
  | tapp (t : Tm) (A : Ty)
  deriving DecidableEq, Repr

abbrev Ctx := List Ty

/-! ## 型別層的移位與替換 -/

/-- 把型別中索引 ≥ c 的自由型別變數加一。 -/
def shiftTy (c : Nat) : Ty → Ty
  | .var n => if n < c then .var n else .var (n + 1)
  | .unit => .unit
  | .arr A B => .arr (shiftTy c A) (shiftTy c B)
  | .all A => .all (shiftTy (c + 1) A)

/-- 把型別變數 k 換成型別 B；高於 k 的變數減一。 -/
def substTy (k : Nat) (B : Ty) : Ty → Ty
  | .var n => if n == k then B else if n < k then .var n else .var (n - 1)
  | .unit => .unit
  | .arr A C => .arr (substTy k B A) (substTy k B C)
  | .all A => .all (substTy (k + 1) (shiftTy 0 B) A)

/-! ## 項層：型別替換、項變數移位與替換 -/

/-- 把項中所有註解型別裡索引 ≥ c 的自由型別變數加一。 -/
def shiftTyTm (c : Nat) : Tm → Tm
  | .var i => .var i
  | .unit => .unit
  | .lam A t => .lam (shiftTy c A) (shiftTyTm c t)
  | .app t u => .app (shiftTyTm c t) (shiftTyTm c u)
  | .tlam t => .tlam (shiftTyTm (c + 1) t)
  | .tapp t A => .tapp (shiftTyTm c t) (shiftTy c A)

/-- 把項中所有註解型別的變數 k 換成 B。
`lam` 只綁定項變數，因此進入 `lam` 時型別索引 k 不變；只有 `tlam` 才加一。 -/
def substTyTm (k : Nat) (B : Ty) : Tm → Tm
  | .var i => .var i
  | .unit => .unit
  | .lam A t => .lam (substTy k B A) (substTyTm k B t)
  | .app t u => .app (substTyTm k B t) (substTyTm k B u)
  | .tlam t => .tlam (substTyTm (k + 1) (shiftTy 0 B) t)
  | .tapp t A => .tapp (substTyTm k B t) (substTy k B A)

/-- 索引 ≥ c 的項變數加一（型別抽象不綁定項變數）。 -/
def shift (c : Nat) : Tm → Tm
  | .var i => if i < c then .var i else .var (i + 1)
  | .unit => .unit
  | .lam A t => .lam A (shift (c + 1) t)
  | .app t u => .app (shift c t) (shift c u)
  | .tlam t => .tlam (shift c t)
  | .tapp t A => .tapp (shift c t) A

/-- 把項變數 k 換成 s；高於 k 的變數減一。
進入 `tlam` 時多了一個型別變數，所以 s 的型別註解要跟著移位。 -/
def subst (k : Nat) (s : Tm) : Tm → Tm
  | .var i => if i == k then s else if i < k then .var i else .var (i - 1)
  | .unit => .unit
  | .lam A t => .lam A (subst (k + 1) (shift 0 s) t)
  | .app t u => .app (subst k s t) (subst k s u)
  | .tlam t => .tlam (subst k (shiftTyTm 0 s) t)
  | .tapp t A => .tapp (subst k s t) A

/-! ## 語意 -/

inductive Value : Tm → Prop
  | unit : Value .unit
  | lam (A : Ty) (t : Tm) : Value (.lam A t)
  | tlam (t : Tm) : Value (.tlam t)

/-- call-by-value 小步歸約。型別抽象是值；型別套用作用在 `tlam` 上才化簡。 -/
inductive Step : Tm → Tm → Prop
  | beta (A : Ty) (t v : Tm) : Value v → Step (.app (.lam A t) v) (subst 0 v t)
  | appL {t t' u : Tm} : Step t t' → Step (.app t u) (.app t' u)
  | appR {t u u' : Tm} : Value t → Step u u' → Step (.app t u) (.app t u')
  | tappBeta (t : Tm) (B : Ty) : Step (.tapp (.tlam t) B) (substTyTm 0 B t)
  | tappCong {t t' : Tm} (B : Ty) : Step t t' → Step (.tapp t B) (.tapp t' B)

/-! ## 型別判斷 -/

/-- `Δ`：作用中型別變數個數；`Γ`：項變數型別環境。 -/
inductive HasTy : Nat → Ctx → Tm → Ty → Prop
  | var {Δ : Nat} {Γ : Ctx} {i : Nat} {A : Ty} : Γ[i]? = some A → HasTy Δ Γ (.var i) A
  | unit {Δ : Nat} {Γ : Ctx} : HasTy Δ Γ .unit .unit
  | lam {Δ : Nat} {Γ : Ctx} {A B : Ty} {t : Tm} :
      HasTy Δ (A :: Γ) t B → HasTy Δ Γ (.lam A t) (.arr A B)
  | app {Δ : Nat} {Γ : Ctx} {t u : Tm} {A B : Ty} :
      HasTy Δ Γ t (.arr A B) → HasTy Δ Γ u A → HasTy Δ Γ (.app t u) B
  | tlam {Δ : Nat} {Γ : Ctx} {t : Tm} {A : Ty} :
      HasTy (Δ + 1) (Γ.map (shiftTy 0)) t A → HasTy Δ Γ (.tlam t) (.all A)
  | tapp {Δ : Nat} {Γ : Ctx} {t : Tm} {A B : Ty} :
      HasTy Δ Γ t (.all A) → HasTy Δ Γ (.tapp t B) (substTy 0 B A)

/-! ## 典型形式 -/

/-- 型別 `arr` 的值必為 `lam`。 -/
theorem canonical_arr {Δ : Nat} {t : Tm} {A B : Ty}
    (hv : Value t) (d : HasTy Δ [] t (.arr A B)) :
    ∃ A0 body, t = .lam A0 body := by
  cases hv with
  | unit => cases d
  | lam A0 body => exact ⟨A0, body, rfl⟩
  | tlam _ => cases d

/-- 型別 `all` 的值必為 `tlam`。 -/
theorem canonical_all {Δ : Nat} {t : Tm} {A : Ty}
    (hv : Value t) (d : HasTy Δ [] t (.all A)) :
    ∃ body, t = .tlam body := by
  cases hv with
  | unit => cases d
  | lam _ _ => cases d
  | tlam body => exact ⟨body, rfl⟩

/-! ## 進展性 -/

theorem progress_gen {Δ : Nat} {Γ : Ctx} {t : Tm} {A : Ty} (d : HasTy Δ Γ t A) :
    Γ = [] → Value t ∨ ∃ t', Step t t' := by
  induction d with
  | var h =>
    intro hΓ
    subst hΓ
    simp at h
  | unit => intro _; exact Or.inl Value.unit
  | lam _ _ => intro _; exact Or.inl (Value.lam _ _)
  | app d e ih1 ih2 =>
    intro hΓ
    rcases ih1 hΓ with hv1 | ⟨t', h1⟩
    · rcases ih2 hΓ with hv2 | ⟨u', h2⟩
      · obtain ⟨A', b, rfl⟩ := canonical_arr hv1 (by subst hΓ; exact d)
        exact Or.inr ⟨_, Step.beta A' b _ hv2⟩
      · exact Or.inr ⟨_, Step.appR hv1 h2⟩
    · exact Or.inr ⟨_, Step.appL h1⟩
  | tlam _ => intro _; exact Or.inl (Value.tlam _)
  | tapp d ih =>
    intro hΓ
    rcases ih hΓ with hv | ⟨t', h1⟩
    · obtain ⟨body, rfl⟩ := canonical_all hv (by subst hΓ; exact d)
      exact Or.inr ⟨_, Step.tappBeta body _⟩
    · exact Or.inr ⟨_, Step.tappCong _ h1⟩

theorem progress {t : Tm} {A : Ty} (d : HasTy 0 [] t A) : Value t ∨ ∃ t', Step t t' :=
  progress_gen d rfl

/-! ## 型別層的交換引理

de Bruijn 表示法的核心：移位與替換彼此如何交換。五條都對型別 `A` 歸納，
變數情形只剩索引的線性算術。 -/

theorem shiftTy_shiftTy (A : Ty) : ∀ c d, c ≤ d →
    shiftTy (d + 1) (shiftTy c A) = shiftTy c (shiftTy d A) := by
  induction A with
  | var n => intro c d h; grind [shiftTy]
  | unit => intros; rfl
  | arr A B iA iB => intro c d h; simp [shiftTy, iA c d h, iB c d h]
  | all A iA => intro c d h; simp [shiftTy, iA (c + 1) (d + 1) (by omega)]

/-- 先在 k 處插入變數、再把它換掉，等於什麼都沒做。 -/
theorem substTy_shiftTy (A : Ty) : ∀ k B, substTy k B (shiftTy k A) = A := by
  induction A with
  | var n => intro k B; grind [shiftTy, substTy]
  | unit => intros; rfl
  | arr A C iA iC => intro k B; simp [shiftTy, substTy, iA, iC]
  | all A iA => intro k B; simp [shiftTy, substTy, iA]

/-- 替換在移位的外側（`k ≤ c`）。 -/
theorem shiftTy_substTy_le (A : Ty) : ∀ k c B, k ≤ c →
    shiftTy c (substTy k B A) = substTy k (shiftTy c B) (shiftTy (c + 1) A) := by
  induction A with
  | var n => intro k c B h; grind [shiftTy, substTy]
  | unit => intros; rfl
  | arr A C iA iC => intro k c B h; simp [shiftTy, substTy, iA k c B h, iC k c B h]
  | all A iA =>
    intro k c B h
    simp [shiftTy, substTy, iA (k + 1) (c + 1) _ (by omega), shiftTy_shiftTy B 0 c (by omega)]

/-- 替換在移位的內側（`c ≤ k`）。 -/
theorem shiftTy_substTy_ge (A : Ty) : ∀ k c B, c ≤ k →
    shiftTy c (substTy k B A) = substTy (k + 1) (shiftTy c B) (shiftTy c A) := by
  induction A with
  | var n => intro k c B h; grind [shiftTy, substTy]
  | unit => intros; rfl
  | arr A C iA iC => intro k c B h; simp [shiftTy, substTy, iA k c B h, iC k c B h]
  | all A iA =>
    intro k c B h
    simp [shiftTy, substTy, iA (k + 1) (c + 1) _ (by omega), shiftTy_shiftTy B 0 c (by omega)]

/-- 替換與替換的交換律（`j ≤ k`）。 -/
theorem substTy_substTy (A : Ty) : ∀ j k B C, j ≤ k →
    substTy k C (substTy j B A)
      = substTy j (substTy k C B) (substTy (k + 1) (shiftTy j C) A) := by
  induction A with
  | var n =>
    intro j k B C h
    have hc := substTy_shiftTy C j (substTy k C B)
    grind [substTy]
  | unit => intros; rfl
  | arr A D iA iD => intro j k B C h; simp [substTy, iA j k B C h, iD j k B C h]
  | all A iA =>
    intro j k B C h
    simp [substTy, iA (j + 1) (k + 1) _ _ (by omega), shiftTy_shiftTy C 0 j (by omega),
      shiftTy_substTy_ge B k 0 C (by omega)]

/-! ## 項變數的弱化 -/

theorem shift_typed {Δ : Nat} {Γ : Ctx} {t : Tm} {B : Ty} (d : HasTy Δ Γ t B) :
    ∀ (Γ1 Γ2 : Ctx) (A : Ty), Γ = Γ1 ++ Γ2 →
      HasTy Δ (Γ1 ++ A :: Γ2) (shift Γ1.length t) B := by
  induction d with
  | @var _ _ i _ h =>
    intro Γ1 Γ2 A e
    subst e
    simp only [shift]
    split <;> refine HasTy.var ?_ <;> grind
  | unit => intros; exact HasTy.unit
  | lam _ ih =>
    intro Γ1 Γ2 A e
    exact HasTy.lam (ih (_ :: Γ1) Γ2 A (by simp [e]))
  | app _ _ i1 i2 =>
    intro Γ1 Γ2 A e
    exact HasTy.app (i1 Γ1 Γ2 A e) (i2 Γ1 Γ2 A e)
  | tlam _ ih =>
    intro Γ1 Γ2 A e
    have := ih (Γ1.map (shiftTy 0)) (Γ2.map (shiftTy 0)) (shiftTy 0 A) (by simp [e])
    exact HasTy.tlam (by simpa using this)
  | tapp _ ih =>
    intro Γ1 Γ2 A e
    exact HasTy.tapp (ih Γ1 Γ2 A e)

/-! ## 型別變數的弱化 -/

theorem shiftTy_typed {Δ : Nat} {Γ : Ctx} {t : Tm} {A : Ty} (d : HasTy Δ Γ t A) :
    ∀ c, HasTy (Δ + 1) (Γ.map (shiftTy c)) (shiftTyTm c t) (shiftTy c A) := by
  induction d with
  | var h => intro c; exact HasTy.var (by simp [h])
  | unit => intro c; exact HasTy.unit
  | lam _ ih => intro c; exact HasTy.lam (ih c)
  | app _ _ i1 i2 => intro c; exact HasTy.app (i1 c) (i2 c)
  | @tlam Δ Γ t A _ ih =>
    intro c
    refine HasTy.tlam ?_
    have e : (Γ.map (shiftTy c)).map (shiftTy 0)
        = (Γ.map (shiftTy 0)).map (shiftTy (c + 1)) := by
      simp [Function.comp_def, shiftTy_shiftTy _ 0 c (Nat.zero_le c)]
    rw [e]
    exact ih (c + 1)
  | @tapp Δ Γ t A B _ ih =>
    intro c
    rw [shiftTy_substTy_le A 0 c B (Nat.zero_le c)]
    exact HasTy.tapp (ih c)

/-! ## 項替換引理 -/

theorem subst_typed {Δ : Nat} {Γ : Ctx} {t : Tm} {B : Ty} (d : HasTy Δ Γ t B) :
    ∀ (Γ1 Γ2 : Ctx) (A : Ty) (s : Tm), Γ = Γ1 ++ A :: Γ2 → HasTy Δ (Γ1 ++ Γ2) s A →
      HasTy Δ (Γ1 ++ Γ2) (subst Γ1.length s t) B := by
  induction d with
  | @var _ _ i _ h =>
    intro Γ1 Γ2 A s e hs
    subst e
    simp only [subst]
    split
    · next hi =>
      have hi : i = Γ1.length := by simpa using hi
      subst hi
      simp at h
      subst h
      exact hs
    · split <;> refine HasTy.var ?_ <;> grind
  | unit => intros; exact HasTy.unit
  | lam _ ih =>
    intro Γ1 Γ2 A s e hs
    exact HasTy.lam (ih (_ :: Γ1) Γ2 A _ (by simp [e]) (shift_typed hs [] (Γ1 ++ Γ2) _ rfl))
  | app _ _ i1 i2 =>
    intro Γ1 Γ2 A s e hs
    exact HasTy.app (i1 Γ1 Γ2 A s e hs) (i2 Γ1 Γ2 A s e hs)
  | tlam _ ih =>
    intro Γ1 Γ2 A s e hs
    have := ih (Γ1.map (shiftTy 0)) (Γ2.map (shiftTy 0)) (shiftTy 0 A) (shiftTyTm 0 s)
      (by simp [e]) (by simpa using shiftTy_typed hs 0)
    exact HasTy.tlam (by simpa using this)
  | tapp _ ih =>
    intro Γ1 Γ2 A s e hs
    exact HasTy.tapp (ih Γ1 Γ2 A s e hs)

/-- 單一項替換：`A :: Γ ⊢ t : B` 且 `Γ ⊢ s : A`，則 `Γ ⊢ t[s] : B`。 -/
theorem subst0 {Δ : Nat} {Γ : Ctx} {A B : Ty} {t s : Tm}
    (d : HasTy Δ (A :: Γ) t B) (e : HasTy Δ Γ s A) : HasTy Δ Γ (subst 0 s t) B :=
  subst_typed d [] Γ A s rfl e

/-! ## 型別替換引理（第 1 版缺少的關鍵一步） -/

theorem substTy_typed_gen {Δ' : Nat} {Γ : Ctx} {t : Tm} {A : Ty} (d : HasTy Δ' Γ t A) :
    ∀ (Δ k : Nat) (C : Ty), Δ' = Δ + 1 →
      HasTy Δ (Γ.map (substTy k C)) (substTyTm k C t) (substTy k C A) := by
  induction d with
  | var h => intro Δ k C _; exact HasTy.var (by simp [h])
  | unit => intros; exact HasTy.unit
  | lam _ ih => intro Δ k C e; exact HasTy.lam (ih Δ k C e)
  | app _ _ i1 i2 => intro Δ k C e; exact HasTy.app (i1 Δ k C e) (i2 Δ k C e)
  | @tlam Δ0 Γ t A _ ih =>
    intro Δ k C e
    refine HasTy.tlam ?_
    have e' : (Γ.map (substTy k C)).map (shiftTy 0)
        = (Γ.map (shiftTy 0)).map (substTy (k + 1) (shiftTy 0 C)) := by
      simp [Function.comp_def, shiftTy_substTy_ge _ k 0 C (Nat.zero_le k)]
    rw [e']
    exact ih (Δ + 1) (k + 1) (shiftTy 0 C) (by omega)
  | @tapp Δ0 Γ t A B _ ih =>
    intro Δ k C e
    rw [substTy_substTy A 0 k B C (Nat.zero_le k)]
    exact HasTy.tapp (ih Δ k C e)

/-- 型別替換引理：`Δ+1; ↑Γ ⊢ t : A` 則 `Δ; Γ ⊢ t[B] : A[B]`。 -/
theorem substTy_typed {Δ : Nat} {Γ : Ctx} {t : Tm} {A : Ty}
    (d : HasTy (Δ + 1) (Γ.map (shiftTy 0)) t A) (B : Ty) :
    HasTy Δ Γ (substTyTm 0 B t) (substTy 0 B A) := by
  have := substTy_typed_gen d Δ 0 B rfl
  simpa [Function.comp_def, substTy_shiftTy] using this

/-! ## 保持性與型別安全 -/

/-- 保持性（subject reduction）：歸約保持型別，對任意 `Δ`、`Γ` 成立。 -/
theorem preservation {t t' : Tm} (s : Step t t') :
    ∀ {Δ : Nat} {Γ : Ctx} {A : Ty}, HasTy Δ Γ t A → HasTy Δ Γ t' A := by
  induction s with
  | beta A' b v _ =>
    intro Δ Γ A d
    cases d with
    | app dl dv => cases dl with
      | lam db => exact subst0 db dv
  | appL _ ih => intro Δ Γ A d; cases d with
    | app dt du => exact HasTy.app (ih dt) du
  | appR _ _ ih => intro Δ Γ A d; cases d with
    | app dt du => exact HasTy.app dt (ih du)
  | tappBeta b B => intro Δ Γ A d; cases d with
    | tapp dt => cases dt with
      | tlam db => exact substTy_typed db B
  | tappCong B _ ih => intro Δ Γ A d; cases d with
    | tapp dt => exact HasTy.tapp (ih dt)

/-- 多步歸約。 -/
inductive Steps : Tm → Tm → Prop
  | refl (t : Tm) : Steps t t
  | head {t u v : Tm} : Step t u → Steps u v → Steps t v

/-- 型別安全：良型封閉項不論走幾步，得到的項要不是值，要不還能再走。 -/
theorem type_safety {t t' : Tm} {A : Ty} (d : HasTy 0 [] t A) (s : Steps t t') :
    Value t' ∨ ∃ u, Step t' u := by
  induction s with
  | refl => exact progress d
  | head h _ ih => exact ih (preservation h d)

/-! ## 第 1 版定義的反例

舊定義下 preservation 為假，所以問題不在「證明太長」，而在定義。 -/

namespace V1

/-- 舊的型別替換：進入 `lam` 時誤把 k 加一。 -/
def substTyTm (k : Nat) (B : Ty) : Tm → Tm
  | .var i => .var i
  | .unit => .unit
  | .lam A t => .lam (substTy k B A) (substTyTm (k + 1) (shiftTy 0 B) t)
  | .app t u => .app (substTyTm k B t) (substTyTm k B u)
  | .tlam t => .tlam (substTyTm (k + 1) (shiftTy 0 B) t)
  | .tapp t A => .tapp (substTyTm k B t) (substTy k B A)

/-- 舊的項替換：進入 `tlam` 時沒有移位 s 的型別註解。 -/
def subst (k : Nat) (s : Tm) : Tm → Tm
  | .var i => if i == k then s else if i < k then .var i else .var (i - 1)
  | .unit => .unit
  | .lam A t => .lam A (subst (k + 1) (shift 0 s) t)
  | .app t u => .app (subst k s t) (subst k s u)
  | .tlam t => .tlam (subst k s t)
  | .tapp t A => .tapp (subst k s t) A

/-- 反例一：`(Λα. λx:α. λy:α. x)[unit]` 型別是 `unit → unit → unit`，
舊的型別替換卻留下 `λx:unit. λy:α₀. x`，不再是這個型別。 -/
theorem substTyTm_breaks_preservation :
    HasTy 0 [] (.tapp (.tlam (.lam (.var 0) (.lam (.var 0) (.var 1)))) .unit)
      (.arr .unit (.arr .unit .unit)) ∧
    ¬ HasTy 0 [] (V1.substTyTm 0 .unit (.lam (.var 0) (.lam (.var 0) (.var 1))))
      (.arr .unit (.arr .unit .unit)) := by
  constructor
  · exact HasTy.tapp (A := .arr (.var 0) (.arr (.var 0) (.var 0)))
      (HasTy.tlam (HasTy.lam (HasTy.lam (HasTy.var rfl))))
  · intro d
    simp only [V1.substTyTm] at d
    cases d with
    | lam d => cases d

/-- 反例二：在 `Λβ` 之下代入含自由型別變數 α 的值，α 會被 β 捕獲。 -/
theorem subst_breaks_preservation :
    let v : Tm := .lam (.var 0) (.var 0)
    let T : Ty := .arr (.var 0) (.var 0)
    HasTy 1 [] (.app (.lam T (.tlam (.var 0))) v) (.all (shiftTy 0 T)) ∧
    ¬ HasTy 1 [] (V1.subst 0 v (.tlam (.var 0))) (.all (shiftTy 0 T)) := by
  constructor
  · exact HasTy.app (HasTy.lam (HasTy.tlam (HasTy.var rfl))) (HasTy.lam (HasTy.var rfl))
  · intro d
    simp only [V1.subst] at d
    cases d with
    | tlam d => cases d

end V1

/-! ## 示範：多型恆等函式 -/

/-- `Λα. λx:α. x : ∀α. α → α`。 -/
def idPoly : Tm := .tlam (.lam (.var 0) (.var 0))

theorem idPoly_typed : HasTy 0 [] idPoly (.all (.arr (.var 0) (.var 0))) :=
  HasTy.tlam (HasTy.lam (HasTy.var (by simp)))

/-- 型別抽象本身是值，故進展性由值分支成立。 -/
theorem idPoly_value : Value idPoly := Value.tlam _

/-- `(Λα.λx:α.x)[unit] : unit → unit`。 -/
def idAtUnit : Tm := .tapp idPoly .unit

theorem idAtUnit_typed : HasTy 0 [] idAtUnit (.arr .unit .unit) :=
  HasTy.tapp idPoly_typed

/-- 型別套用走一步，得到 `λx:unit. x`。 -/
theorem idAtUnit_step : Step idAtUnit (.lam .unit (.var 0)) :=
  Step.tappBeta _ _

/-- 走一步後的項仍是 `unit → unit`（此例驗證化簡結果的型別形狀）。 -/
theorem idAtUnit_step_typed : HasTy 0 [] (.lam .unit (.var 0)) (.arr .unit .unit) :=
  HasTy.lam (HasTy.var (by simp))

/-! ## 公理依賴 -/

/-- 同一個例子在新定義下正確化簡。 -/
example : substTyTm 0 .unit (.lam (.var 0) (.lam (.var 0) (.var 1)))
    = .lam .unit (.lam .unit (.var 1)) := rfl

#print axioms progress
#print axioms preservation
#print axioms type_safety

end SystemF

end Ct
