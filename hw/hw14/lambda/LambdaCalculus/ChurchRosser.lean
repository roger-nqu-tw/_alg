import LambdaCalculus.Untyped

/-!
# 第三部分：Church–Rosser 定理

**定理**：若 `t ⟶* u` 且 `t ⟶* v`，則存在 `w` 使 `u ⟶* w` 且 `v ⟶* w`。

證明用 Tait–Martin-Löf 的平行歸約 `⇉` 加上 Takahashi 的完全展開 `t.cd`：
只要 `t ⇉ u` 就有 `u ⇉ t.cd`，因此一步平行歸約的任兩個結果都匯合到 `t.cd`。
-/

namespace LambdaCalculus

open Tm

/-- 平行歸約：同時化簡任意多個現有的 redex。 -/
inductive Par : Tm → Tm → Prop
  | var (n : Nat) : Par (var n) (var n)
  | lam {t t' : Tm} : Par t t' → Par (lam t) (lam t')
  | app {t t' u u' : Tm} : Par t t' → Par u u' → Par (app t u) (app t' u')
  | beta {t t' u u' : Tm} : Par t t' → Par u u' → Par (app (Tm.lam t) u) (t'.inst u')

@[inherit_doc] infix:50 " ⇉ " => Par

theorem Par.refl : ∀ t, t ⇉ t
  | .var n => .var n
  | .lam t => .lam (refl t)
  | .app t u => .app (refl t) (refl u)

theorem Par.of_step {t u : Tm} (h : t ⟶ u) : t ⇉ u := by
  induction h with
  | beta t u => exact .beta (.refl t) (.refl u)
  | lam _ ih => exact .lam ih
  | appL u _ ih => exact .app ih (.refl u)
  | appR t _ ih => exact .app (.refl t) ih

theorem Par.to_star {t u : Tm} (h : t ⇉ u) : t ⟶* u := by
  induction h with
  | var n => exact .refl _
  | lam _ ih => exact ih.lam
  | app _ _ i1 i2 => exact i1.app i2
  | beta _ _ i1 i2 => exact (i1.lam.app i2).trans (.one (.beta _ _))

theorem Par.subst {t t' : Tm} (h : t ⇉ t') :
    ∀ {σ τ : Nat → Tm}, (∀ n, σ n ⇉ τ n) → t.subst σ ⇉ t'.subst τ := by
  -- 先證改名版本，才能處理 `up`
  have hren : ∀ {t t' : Tm}, t ⇉ t' → ∀ ρ, t.ren ρ ⇉ t'.ren ρ := by
    intro t t' h
    induction h with
    | var n => intro ρ; exact .var _
    | lam _ ih => intro ρ; exact .lam (ih _)
    | app _ _ i1 i2 => intro ρ; exact .app (i1 ρ) (i2 ρ)
    | @beta t t' u u' _ _ i1 i2 =>
      intro ρ
      have e : (t'.inst u').ren ρ = (t'.ren (upr ρ)).inst (u'.ren ρ) := by
        simp only [inst, ren_subst, subst_ren]
        congr 1
        funext n; cases n <;> rfl
      rw [e]
      exact .beta (i1 _) (i2 ρ)
  have hup : ∀ {σ τ : Nat → Tm}, (∀ n, σ n ⇉ τ n) → ∀ n, up σ n ⇉ up τ n := by
    intro σ τ h n
    cases n with
    | zero => exact .var 0
    | succ n => exact hren (h n) _
  induction h with
  | var n => intro σ τ hs; exact hs n
  | lam _ ih => intro σ τ hs; exact .lam (ih (hup hs))
  | app _ _ i1 i2 => intro σ τ hs; exact .app (i1 hs) (i2 hs)
  | beta _ _ i1 i2 =>
    intro σ τ hs
    rw [inst_subst]
    exact .beta (i1 (hup hs)) (i2 hs)

theorem Par.inst {t t' u u' : Tm} (h : t ⇉ t') (k : u ⇉ u') : t.inst u ⇉ t'.inst u' :=
  h.subst fun n => by
    cases n with
    | zero => exact k
    | succ n => exact .var n

/-- 完全展開：一次化簡所有現有的 redex。 -/
def Tm.cd : Tm → Tm
  | var n => var n
  | lam t => lam t.cd
  | app (lam t) u => t.cd.inst u.cd
  | app (var n) u => app (var n) u.cd
  | app (app t s) u => app (app t s).cd u.cd

/-- Takahashi 三角性質。 -/
theorem Par.triangle {t u : Tm} (h : t ⇉ u) : u ⇉ t.cd := by
  induction h with
  | var n => exact .var n
  | lam _ ih => exact .lam ih
  | @app t t' u u' h _ i1 i2 =>
    cases t with
    | var n => exact .app i1 i2
    | app a b => exact .app i1 i2
    | lam t =>
      cases h with
      | lam h =>
        cases i1 with
        | lam i1 => exact .beta i1 i2
  | beta _ _ i1 i2 => exact i1.inst i2

/-! ## 匯合性 -/

theorem Par.strip {t u v : Tm} (h : t ⇉ u) (k : Star Par t v) :
    ∃ w, Star Par u w ∧ v ⇉ w := by
  induction k generalizing u with
  | refl => exact ⟨u, .refl _, h⟩
  | head r _ ih =>
    have ⟨w, h1, h2⟩ := ih r.triangle
    exact ⟨w, .head h.triangle h1, h2⟩

theorem Par.confluent {t u v : Tm} (h : Star Par t u) (k : Star Par t v) :
    ∃ w, Star Par u w ∧ Star Par v w := by
  induction h generalizing v with
  | refl => exact ⟨v, k, .refl _⟩
  | head r _ ih =>
    have ⟨w, h1, h2⟩ := r.strip k
    have ⟨x, h3, h4⟩ := ih h1
    exact ⟨x, h3, .head h2 h4⟩

theorem star_iff_par {t u : Tm} : t ⟶* u ↔ Star Par t u := by
  constructor
  · intro h; exact h.map (f := id) Par.of_step
  · intro h
    induction h with
    | refl => exact .refl _
    | head r _ ih => exact r.to_star.trans ih

/-- **Church–Rosser 定理**（匯合性）。 -/
theorem church_rosser {t u v : Tm} (h : t ⟶* u) (k : t ⟶* v) :
    ∃ w, u ⟶* w ∧ v ⟶* w := by
  have ⟨w, a, b⟩ := Par.confluent (star_iff_par.mp h) (star_iff_par.mp k)
  exact ⟨w, star_iff_par.mpr a, star_iff_par.mpr b⟩

/-- β-等價的兩個項有共同的歸約結果。 -/
theorem BetaEq.common {t u : Tm} (h : t =β u) : ∃ w, t ⟶* w ∧ u ⟶* w := by
  induction h with
  | step r => exact ⟨_, .one r, .refl _⟩
  | refl t => exact ⟨t, .refl _, .refl _⟩
  | symm _ ih => have ⟨w, a, b⟩ := ih; exact ⟨w, b, a⟩
  | trans _ _ i1 i2 =>
    have ⟨w, a, b⟩ := i1
    have ⟨x, c, d⟩ := i2
    have ⟨y, e, f⟩ := church_rosser b c
    exact ⟨y, a.trans e, d.trans f⟩

/-- 範式若存在則唯一。 -/
theorem normal_unique {t u v : Tm} (h : t ⟶* u) (k : t ⟶* v) (hu : Normal u) (hv : Normal v) :
    u = v := by
  have ⟨w, a, b⟩ := church_rosser h k
  rw [hu.star_eq a, hv.star_eq b]

/-- 相等的範式必為同一項；所以可用正規化判定 β-等價。 -/
theorem BetaEq.normal_eq {t u : Tm} (h : t =β u) (ht : Normal t) (hu : Normal u) : t = u := by
  have ⟨w, a, b⟩ := h.common
  rw [ht.star_eq a, hu.star_eq b]

#print axioms church_rosser

end LambdaCalculus
