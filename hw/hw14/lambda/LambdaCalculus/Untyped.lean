/-!
# 第二部分：無型 λ 演算

把 λ 項當成資料，變數用 de Bruijn 索引：`var n` 指向往外數第 n 個 λ，
如此 α-等價的項就是同一個項，不必處理改名。

替換採用「平行替換」`σ : Nat → Tm`，一次把所有變數換掉。
-/

namespace LambdaCalculus

inductive Tm where
  | var (n : Nat)
  | lam (t : Tm)
  | app (t u : Tm)
  deriving DecidableEq, Repr

namespace Tm

/-! ## 改名與替換 -/

/-- 穿過一個 λ 時，改名函數要保護 0 號變數。 -/
def upr (ρ : Nat → Nat) : Nat → Nat
  | 0 => 0
  | n + 1 => ρ n + 1

def ren (ρ : Nat → Nat) : Tm → Tm
  | var n => var (ρ n)
  | lam t => lam (t.ren (upr ρ))
  | app t u => app (t.ren ρ) (u.ren ρ)

/-- 所有自由變數加一。 -/
def shift : Tm → Tm := ren (· + 1)

def up (σ : Nat → Tm) : Nat → Tm
  | 0 => var 0
  | n + 1 => (σ n).shift

def subst (σ : Nat → Tm) : Tm → Tm
  | var n => σ n
  | lam t => lam (t.subst (up σ))
  | app t u => app (t.subst σ) (u.subst σ)

/-- `u .: σ`：0 換成 u，其餘照 σ。 -/
def scons (u : Tm) (σ : Nat → Tm) : Nat → Tm
  | 0 => u
  | n + 1 => σ n

/-- `t[u]`：β-歸約用的替換。 -/
def inst (t u : Tm) : Tm := t.subst (scons u var)

/-! ## 替換的代數 -/

theorem up_var : up var = var := by
  funext n; cases n <;> rfl

theorem subst_var (t : Tm) : t.subst var = t := by
  induction t with
  | var => rfl
  | lam t ih => simp [subst, up_var, ih]
  | app t u i1 i2 => simp [subst, i1, i2]

theorem ren_eq_subst (t : Tm) : ∀ ρ, t.ren ρ = t.subst (fun n => var (ρ n)) := by
  induction t with
  | var => intro; rfl
  | lam t ih =>
    intro ρ
    have : up (fun n => var (ρ n)) = fun n => var (upr ρ n) := by
      funext n; cases n <;> rfl
    simp [subst, ren, this, ih]
  | app t u i1 i2 => intro ρ; simp [subst, ren, i1, i2]

theorem subst_ren (t : Tm) : ∀ ρ σ, (t.ren ρ).subst σ = t.subst (fun n => σ (ρ n)) := by
  induction t with
  | var => intros; rfl
  | lam t ih =>
    intro ρ σ
    have : (fun n => up σ (upr ρ n)) = up (fun n => σ (ρ n)) := by
      funext n; cases n <;> rfl
    simp [subst, ren, ih, this]
  | app t u i1 i2 => intro ρ σ; simp [subst, ren, i1, i2]

theorem ren_ren (t : Tm) (ρ ρ' : Nat → Nat) : (t.ren ρ).ren ρ' = t.ren (fun n => ρ' (ρ n)) := by
  rw [ren_eq_subst (t.ren ρ), subst_ren, ← ren_eq_subst]

theorem ren_subst (t : Tm) : ∀ σ ρ, (t.subst σ).ren ρ = t.subst (fun n => (σ n).ren ρ) := by
  induction t with
  | var => intros; rfl
  | lam t ih =>
    intro σ ρ
    have : (fun n => (up σ n).ren (upr ρ)) = up (fun n => (σ n).ren ρ) := by
      funext n
      cases n with
      | zero => rfl
      | succ n => simp [up, shift, ren_ren, upr]
    simp [subst, ren, ih, this]
  | app t u i1 i2 => intro σ ρ; simp [subst, ren, i1, i2]

/-- 替換的合成律。 -/
theorem subst_subst (t : Tm) : ∀ σ τ, (t.subst σ).subst τ = t.subst (fun n => (σ n).subst τ) := by
  induction t with
  | var => intros; rfl
  | lam t ih =>
    intro σ τ
    have : (fun n => (up σ n).subst (up τ)) = up (fun n => (σ n).subst τ) := by
      funext n
      cases n with
      | zero => rfl
      | succ n => simp [up, shift, subst_ren, ren_subst]
    simp [subst, ih, this]
  | app t u i1 i2 => intro σ τ; simp [subst, i1, i2]

theorem shift_subst (t : Tm) (σ : Nat → Tm) : t.shift.subst (up σ) = (t.subst σ).shift := by
  simp [shift, subst_ren, ren_subst, up]

theorem shift_inst (t u : Tm) : t.shift.inst u = t := by
  simp [shift, inst, subst_ren, scons, subst_var]

/-- 替換引理：`t[u]σ = tσ[uσ]`。 -/
theorem inst_subst (t u : Tm) (σ : Nat → Tm) :
    (t.inst u).subst σ = (t.subst (up σ)).inst (u.subst σ) := by
  simp only [inst, subst_subst]
  congr 1
  funext n
  cases n with
  | zero => rfl
  | succ n => exact (shift_inst (σ n) (u.subst σ)).symm

theorem subst_up_inst (t u : Tm) (σ : Nat → Tm) :
    (t.subst (up σ)).inst u = t.subst (scons u σ) := by
  simp only [inst, subst_subst]
  congr 1
  funext n
  cases n with
  | zero => rfl
  | succ n => exact shift_inst (σ n) u

end Tm

open Tm

/-! ## β-歸約 -/

/-- 一步 β-歸約，可在項的任何位置發生。 -/
inductive Step : Tm → Tm → Prop
  | beta (t u : Tm) : Step (app (lam t) u) (t.inst u)
  | lam {t t' : Tm} : Step t t' → Step (lam t) (lam t')
  | appL {t t' : Tm} (u : Tm) : Step t t' → Step (app t u) (app t' u)
  | appR (t : Tm) {u u' : Tm} : Step u u' → Step (app t u) (app t u')

/-- 關係的自反遞移閉包。 -/
inductive Star (R : α → α → Prop) : α → α → Prop
  | refl (a : α) : Star R a a
  | head {a b c : α} : R a b → Star R b c → Star R a c

namespace Star
theorem one {R : α → α → Prop} {a b : α} (h : R a b) : Star R a b := .head h (.refl b)
theorem trans {R : α → α → Prop} {a b c : α} (h : Star R a b) (k : Star R b c) : Star R a c := by
  induction h with
  | refl => exact k
  | head r _ ih => exact .head r (ih k)
theorem map {R : α → α → Prop} {S : β → β → Prop} {f : α → β}
    (hf : ∀ {a b}, R a b → S (f a) (f b)) {a b : α} (h : Star R a b) : Star S (f a) (f b) := by
  induction h with
  | refl => exact .refl _
  | head r _ ih => exact .head (hf r) ih
end Star

@[inherit_doc] infix:50 " ⟶ " => Step
/-- 多步歸約。 -/
infix:50 " ⟶* " => Star Step

instance : Trans (Star Step) (Star Step) (Star Step) := ⟨Star.trans⟩

namespace Star
theorem lam {t t' : Tm} (h : t ⟶* t') : Tm.lam t ⟶* Tm.lam t' :=
  Star.map (f := Tm.lam) (fun s => Step.lam s) h
theorem app {t t' u u' : Tm} (h : t ⟶* t') (k : u ⟶* u') : Tm.app t u ⟶* Tm.app t' u' :=
  (Star.map (f := (Tm.app · u)) (fun s => Step.appL u s) h).trans
    (Star.map (f := Tm.app t') (fun s => Step.appR t' s) k)
end Star

/-- β-等價：由歸約產生的等價關係。 -/
inductive BetaEq : Tm → Tm → Prop
  | step {t u : Tm} : t ⟶ u → BetaEq t u
  | refl (t : Tm) : BetaEq t t
  | symm {t u : Tm} : BetaEq t u → BetaEq u t
  | trans {t u v : Tm} : BetaEq t u → BetaEq u v → BetaEq t v

@[inherit_doc] infix:50 " =β " => BetaEq

theorem BetaEq.of_star {t u : Tm} (h : t ⟶* u) : t =β u := by
  induction h with
  | refl => exact .refl _
  | head r _ ih => exact .trans (.step r) ih

/-- 範式：不能再歸約。 -/
def Normal (t : Tm) : Prop := ∀ u, ¬ t ⟶ u

theorem Normal.star_eq {t u : Tm} (hn : Normal t) (h : t ⟶* u) : t = u := by
  cases h with
  | refl => rfl
  | head r _ => exact absurd r (hn _)

/-! ## 可執行的正規化器（最左最外優先） -/

/-- 最左最外的一步；已是範式則回傳 `none`。 -/
def next : Tm → Option Tm
  | var _ => none
  | lam t => (next t).map lam
  | app (lam t) u => some (t.inst u)
  | app (var n) u => (next u).map (app (var n))
  | app (app t s) u =>
    match next (app t s) with
    | some t' => some (app t' u)
    | none => (next u).map (app (app t s))

/-- 正規化；`fuel` 限制步數，因為無型 λ 項不一定停機。 -/
def normalize : Nat → Tm → Option Tm
  | 0, _ => none
  | fuel + 1, t =>
    match next t with
    | none => some t
    | some u => normalize fuel u

theorem next_sound (t : Tm) : ∀ u, next t = some u → t ⟶ u := by
  fun_induction next t with
  | case1 => intro u h; cases h
  | case2 t ih =>
    intro u h
    obtain ⟨v, hv, rfl⟩ := Option.map_eq_some_iff.mp h
    exact .lam (ih v hv)
  | case3 t u => intro v h; cases h; exact .beta t u
  | case4 n u ih =>
    intro v h
    obtain ⟨w, hw, rfl⟩ := Option.map_eq_some_iff.mp h
    exact .appR _ (ih w hw)
  | case5 t s u t' ht ih => intro v h; cases h; exact .appL _ (ih _ ht)
  | case6 t s u ht _ ih =>
    intro v h
    obtain ⟨w, hw, rfl⟩ := Option.map_eq_some_iff.mp h
    exact .appR _ (ih w hw)

theorem next_none (t : Tm) : next t = none → Normal t := by
  fun_induction next t with
  | case1 => intro _ u h; cases h
  | case2 t ih =>
    intro h u s
    cases s with
    | lam s => exact ih (Option.map_eq_none_iff.mp h) _ s
  | case3 => intro h; cases h
  | case4 n u ih =>
    intro h v s
    cases s with
    | appL _ s => cases s
    | appR _ s => exact ih (Option.map_eq_none_iff.mp h) _ s
  | case5 => intro h; cases h
  | case6 t s u ht iht ihu =>
    intro h v r
    cases r with
    | appL _ r => exact iht ht _ r
    | appR _ r => exact ihu (Option.map_eq_none_iff.mp h) _ r

/-- 正規化器正確：輸出確實是輸入歸約到的範式。 -/
theorem normalize_sound : ∀ (fuel : Nat) (t u : Tm), normalize fuel t = some u → t ⟶* u ∧ Normal u
  | 0, _, _, h => by cases h
  | fuel + 1, t, u, h => by
    unfold normalize at h
    split at h
    · next hn => cases h; exact ⟨.refl _, next_none t hn⟩
    · next v hv =>
      have ⟨a, b⟩ := normalize_sound fuel v u h
      exact ⟨.head (next_sound t v hv) a, b⟩

end LambdaCalculus
