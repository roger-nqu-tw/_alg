import LambdaCalculus.Church

/-!
# 第五部分：加上簡單型別之後，一切都會停機

給同一批無型項加上 Curry 式的簡單型別，證明：

* `subject_reduction`：歸約保持型別
* `strong_normalization`：良型的項**無論怎麼歸約都會停**（Tait 的可約性方法）
* 推論：`Ω`、`Y`、`λx. x x` 都沒有簡單型別

這正是 week14 筆記裡「有型 λ 演算寫不出 Y」的精確說法。
-/

namespace LambdaCalculus

open Tm

inductive Ty where
  | base
  | arr (A B : Ty)
  deriving DecidableEq, Repr

/-- 型別環境直接用函數表示：第 n 個變數的型別。 -/
abbrev Ctx := Nat → Option Ty

def Ctx.cons (A : Ty) (Γ : Ctx) : Ctx
  | 0 => some A
  | n + 1 => Γ n

inductive HasTy : Ctx → Tm → Ty → Prop
  | var {Γ : Ctx} {n : Nat} {A : Ty} : Γ n = some A → HasTy Γ (var n) A
  | lam {Γ : Ctx} {t : Tm} {A B : Ty} : HasTy (Γ.cons A) t B → HasTy Γ (lam t) (.arr A B)
  | app {Γ : Ctx} {t u : Tm} {A B : Ty} :
      HasTy Γ t (.arr A B) → HasTy Γ u A → HasTy Γ (app t u) B

/-! ## 歸約保持型別 -/

theorem HasTy.ren {Γ : Ctx} {t : Tm} {A : Ty} (h : HasTy Γ t A) :
    ∀ {Δ : Ctx} {ρ : Nat → Nat}, (∀ n B, Γ n = some B → Δ (ρ n) = some B) →
      HasTy Δ (t.ren ρ) A := by
  induction h with
  | var h => intro Δ ρ hr; exact .var (hr _ _ h)
  | lam _ ih =>
    intro Δ ρ hr
    refine .lam (ih fun n B hn => ?_)
    cases n with
    | zero => exact hn
    | succ n => exact hr n B hn
  | app _ _ i1 i2 => intro Δ ρ hr; exact .app (i1 hr) (i2 hr)

theorem HasTy.subst {Γ : Ctx} {t : Tm} {A : Ty} (h : HasTy Γ t A) :
    ∀ {Δ : Ctx} {σ : Nat → Tm}, (∀ n B, Γ n = some B → HasTy Δ (σ n) B) →
      HasTy Δ (t.subst σ) A := by
  induction h with
  | var h => intro Δ σ hs; exact hs _ _ h
  | lam _ ih =>
    intro Δ σ hs
    refine .lam (ih fun n B hn => ?_)
    cases n with
    | zero => exact .var hn
    | succ n => exact (hs n B hn).ren fun _ _ h => h
  | app _ _ i1 i2 => intro Δ σ hs; exact .app (i1 hs) (i2 hs)

theorem subject_reduction {t t' : Tm} (s : t ⟶ t') :
    ∀ {Γ : Ctx} {A : Ty}, HasTy Γ t A → HasTy Γ t' A := by
  induction s with
  | beta t u =>
    intro Γ A h
    cases h with
    | app h1 h2 => cases h1 with
      | lam h1 =>
        refine h1.subst fun n B hn => ?_
        cases n with
        | zero => cases hn; exact h2
        | succ n => exact .var hn
  | lam _ ih => intro Γ A h; cases h with
    | lam h => exact .lam (ih h)
  | appL _ _ ih => intro Γ A h; cases h with
    | app h1 h2 => exact .app (ih h1) h2
  | appR _ _ ih => intro Γ A h; cases h with
    | app h1 h2 => exact .app h1 (ih h2)

/-! ## 強正規化 -/

/-- 強正規化：從 t 出發沒有無窮歸約序列。 -/
inductive SN : Tm → Prop
  | intro {t : Tm} : (∀ u, t ⟶ u → SN u) → SN t

theorem SN.step {t u : Tm} : SN t → t ⟶ u → SN u
  | .intro h, s => h u s

/-- 若 `f t` 強正規化且 f 保持歸約，則 t 也強正規化。 -/
theorem SN.of_map {f : Tm → Tm} (hf : ∀ {t u}, t ⟶ u → f t ⟶ f u) {s : Tm} (h : SN s) :
    ∀ {t}, f t = s → SN t := by
  induction h with
  | intro _ ih => intro t e; subst e; exact .intro fun u s => ih _ (hf s) rfl

/-- 可約性（Tait）：對型別遞迴定義。 -/
def Red : Ty → Tm → Prop
  | .base, t => SN t
  | .arr A B, t => ∀ u, Red A u → Red B (app t u)

/-- 中性項：不是 λ 抽象。 -/
def Neutral : Tm → Prop
  | lam _ => False
  | _ => True

/-- 可約候選的三個性質（CR1、CR2、CR3）。 -/
theorem red_props (A : Ty) :
    (∀ t, Red A t → SN t) ∧
    (∀ t u, Red A t → t ⟶ u → Red A u) ∧
    (∀ t, Neutral t → (∀ u, t ⟶ u → Red A u) → Red A t) := by
  induction A with
  | base => exact ⟨fun _ h => h, fun _ _ h s => h.step s, fun _ _ h => .intro h⟩
  | arr A B iA iB =>
    obtain ⟨a1, a2, a3⟩ := iA
    obtain ⟨b1, b2, b3⟩ := iB
    refine ⟨fun t h => ?_, fun t u h s v hv => b2 _ _ (h v hv) (.appL v s), fun t hn h u hu => ?_⟩
    · have hv : Red A (var 0) := a3 _ trivial fun u s => by cases s
      exact SN.of_map (f := (app · (var 0))) (Step.appL _) (b1 _ (h _ hv)) rfl
    · have hsn := a1 u hu
      induction hsn with
      | intro _ ih =>
        rename_i u _
        refine b3 _ trivial fun v s => ?_
        cases s with
        | beta => exact hn.elim
        | appL _ s => exact h _ s u hu
        | appR _ s => exact ih _ s (a2 _ _ hu s)

theorem step_subst {t u : Tm} (h : t ⟶ u) : ∀ σ, t.subst σ ⟶ u.subst σ := by
  induction h with
  | beta t u => intro σ; rw [inst_subst]; exact .beta _ _
  | lam _ ih => intro σ; exact .lam (ih _)
  | appL _ _ ih => intro σ; exact .appL _ (ih σ)
  | appR _ _ ih => intro σ; exact .appR _ (ih σ)

/-- λ 抽象可約，只要每個代入結果都可約。 -/
theorem red_lam {A B : Ty} {t : Tm} (h : ∀ u, Red A u → Red B (t.inst u)) :
    Red (.arr A B) (lam t) := by
  intro u hu
  have a1 := (red_props A).1
  have a2 := (red_props A).2.1
  have hv : Red A (var 0) := (red_props A).2.2 _ trivial fun u s => by cases s
  have ht : SN t := SN.of_map (f := (Tm.inst · (var 0))) (fun s => step_subst s _)
    ((red_props B).1 _ (h _ hv)) rfl
  -- 對 (SN t, SN u) 做雙重歸納
  induction ht generalizing u with
  | @intro t _ iht =>
    have hsu := a1 u hu
    induction hsu with
    | @intro u _ ihu =>
      refine (red_props B).2.2 _ trivial fun v s => ?_
      cases s with
      | beta => exact h u hu
      | appL _ s => cases s with
        | lam s =>
          exact iht _ s (fun w hw => (red_props B).2.1 _ _ (h w hw) (step_subst s _)) u hu
      | appR _ s => exact ihu _ s (a2 _ _ hu s)

/-- 基本引理：良型項在可約替換下仍可約。 -/
theorem fundamental {Γ : Ctx} {t : Tm} {A : Ty} (h : HasTy Γ t A) :
    ∀ σ : Nat → Tm, (∀ n B, Γ n = some B → Red B (σ n)) → Red A (t.subst σ) := by
  induction h with
  | var h => intro σ hs; exact hs _ _ h
  | lam _ ih =>
    intro σ hs
    refine red_lam fun u hu => ?_
    rw [subst_up_inst]
    refine ih _ fun n B hn => ?_
    cases n with
    | zero => cases hn; exact hu
    | succ n => exact hs n B hn
  | app _ _ i1 i2 => intro σ hs; exact i1 σ hs _ (i2 σ hs)

/-- **強正規化定理**：簡單型別 λ 演算的良型項必定停機，與歸約順序無關。 -/
theorem strong_normalization {Γ : Ctx} {t : Tm} {A : Ty} (h : HasTy Γ t A) : SN t := by
  have := fundamental h var fun n B _ =>
    (red_props B).2.2 _ trivial fun u s => by cases s
  rw [subst_var] at this
  exact (red_props A).1 _ this

/-- 良型項有唯一的範式。 -/
theorem typed_has_unique_normal_form {Γ : Ctx} {t : Tm} {A : Ty} (h : HasTy Γ t A) :
    ∃ u, (t ⟶* u ∧ Normal u) ∧ ∀ v, t ⟶* v ∧ Normal v → v = u := by
  have ex : ∀ {t}, SN t → ∃ u, t ⟶* u ∧ Normal u := by
    intro t h
    induction h with
    | @intro t _ ih =>
      cases e : next t with
      | none => exact ⟨t, .refl _, next_none t e⟩
      | some v =>
        have s := next_sound t v e
        have ⟨u, a, b⟩ := ih v s
        exact ⟨u, .head s a, b⟩
  have ⟨u, a, b⟩ := ex (strong_normalization h)
  exact ⟨u, ⟨a, b⟩, fun v hv => normal_unique hv.1 a hv.2 b⟩

/-! ## 推論：不停機的項都沒有型別 -/

/-- Ω 沒有簡單型別：它不停機，但良型項一定停機。 -/
theorem Omega_untypable (Γ : Ctx) (A : Ty) : ¬ HasTy Γ Omega A := by
  intro h
  have ⟨u, ⟨a, b⟩, _⟩ := typed_has_unique_normal_form h
  exact Omega_diverges ⟨u, a, b⟩

theorem Ty.ne_arr_self (A B : Ty) : A ≠ .arr A B := by
  intro h
  have := congrArg sizeOf h
  simp at this
  omega

/-- 自我套用 `x x` 在任何環境下都沒有型別。 -/
theorem self_app_untypable (Γ : Ctx) (n : Nat) (A : Ty) : ¬ HasTy Γ (app (var n) (var n)) A := by
  intro h
  cases h with
  | app h1 h2 =>
    cases h1 with
    | var h1 => cases h2 with
      | var h2 =>
        rw [h1] at h2
        exact Ty.ne_arr_self _ _ (Option.some.inj h2).symm

/-- Y 組合子沒有簡單型別。 -/
theorem Y_untypable (Γ : Ctx) (A : Ty) : ¬ HasTy Γ cY A := by
  intro h
  cases h with
  | lam h => cases h with
    | app h _ => cases h with
      | lam h => cases h with
        | app _ h => exact self_app_untypable _ _ _ h

/-- 對照：Church 數字全都有型別 `(o → o) → o → o`。 -/
theorem church_typable (Γ : Ctx) (n : Nat) (A : Ty) :
    HasTy Γ (church n) (.arr (.arr A A) (.arr A A)) := by
  refine .lam (.lam ?_)
  induction n with
  | zero => exact .var rfl
  | succ n ih => exact .app (.var rfl) ih

#print axioms strong_normalization
#print axioms Y_untypable

end LambdaCalculus
