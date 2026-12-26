import LambdaCalculus.ChurchRosser

/-!
# 第四部分：Church 編碼、Y 組合子與遞迴

所有正確性定理都是對**任意**自然數證明的多步歸約，不是只跑幾個例子。
壓軸是 `fact_correct`：用不動點組合子寫出的階乘，對每個 n 都歸約到 `n!`。
-/

namespace LambdaCalculus

open Tm

/-- 封閉項：任何替換都不影響它。 -/
def Closed (t : Tm) : Prop := ∀ σ, t.subst σ = t

theorem Closed.shift {t : Tm} (h : Closed t) : t.shift = t := by
  rw [Tm.shift, ren_eq_subst]; exact h _

/-! ## 1. 組合子 -/

def cI : Tm := lam (var 0)
def cK : Tm := lam (lam (var 1))
def cS : Tm := lam (lam (lam (app (app (var 2) (var 0)) (app (var 1) (var 0)))))

theorem I_red (t : Tm) : app cI t ⟶* t := .one (.beta _ _)

theorem K_red (t u : Tm) : app (app cK t) u ⟶* t := by
  refine .head (.appL _ (.beta _ _)) (.head (.beta _ _) ?_)
  show t.shift.inst u ⟶* t
  rw [shift_inst]
  exact .refl _

/-- `S K K` 歸約到 I。 -/
theorem SKK_red : app (app cS cK) cK ⟶* cI :=
  (normalize_sound 20 _ _ (by decide)).1

/-! ## 2. 布林 -/

def cTrue : Tm := lam (lam (var 1))
def cFalse : Tm := lam (lam (var 0))

theorem true_red (t u : Tm) : app (app cTrue t) u ⟶* t := K_red t u
theorem false_red (t u : Tm) : app (app cFalse t) u ⟶* u :=
  .head (.appL _ (.beta _ _)) (.one (.beta _ _))

/-- λ 演算是一致的：真與假不 β-等價（Church–Rosser 的推論）。 -/
theorem consistency : ¬ cTrue =β cFalse := by
  intro h
  have := h.normal_eq (next_none _ rfl) (next_none _ rfl)
  cases this

/-! ## 3. Church 數字 -/

/-- `iter n f x = f (f (... (f x)))`，共 n 次。 -/
def iter : Nat → Tm → Tm → Tm
  | 0, _, x => x
  | n + 1, f, x => app f (iter n f x)

/-- `⌜n⌝ = λf x. fⁿ x`。 -/
def church (n : Nat) : Tm := lam (lam (iter n (var 1) (var 0)))

theorem iter_subst (n : Nat) (f x : Tm) (σ : Nat → Tm) :
    (iter n f x).subst σ = iter n (f.subst σ) (x.subst σ) := by
  induction n with
  | zero => rfl
  | succ n ih => simp [iter, subst, ih]

theorem church_closed (n : Nat) : Closed (church n) := by
  intro σ
  simp [church, subst, iter_subst, up, shift, ren]

@[simp] theorem church_subst (n : Nat) (σ : Nat → Tm) : (church n).subst σ = church n :=
  church_closed n σ
@[simp] theorem church_shift (n : Nat) : (church n).shift = church n :=
  (church_closed n).shift

theorem iter_add (m n : Nat) (f x : Tm) : iter (m + n) f x = iter m f (iter n f x) := by
  induction m with
  | zero => simp [iter]
  | succ m ih => simp [Nat.succ_add, iter, ih]

theorem iter_star (n : Nat) {f f' x x' : Tm} (hf : f ⟶* f') (hx : x ⟶* x') :
    iter n f x ⟶* iter n f' x' := by
  induction n with
  | zero => exact hx
  | succ n ih => exact hf.app ih

/-- Church 數字的意義：`⌜n⌝ f x` 就是把 f 套用 n 次。 -/
theorem church_red (n : Nat) (f x : Tm) : app (app (church n) f) x ⟶* iter n f x := by
  refine .head (.appL _ (.beta _ _)) (.head (.beta _ _) ?_)
  have : ((lam (iter n (var 1) (var 0))).inst f) = lam (iter n f.shift (var 0)) := by
    simp [inst, subst, iter_subst, up, scons]
  show Tm.inst _ x ⟶* _
  have h2 : Tm.inst ((iter n (var 1) (var 0)).subst (up (scons f var))) x = iter n f x := by
    rw [subst_up_inst, iter_subst]; rfl
  rw [h2]
  exact .refl _

/-- 編碼是單射，而且在 β-等價之下仍然是。 -/
theorem church_injective {m n : Nat} (h : church m =β church n) : m = n := by
  have hv : ∀ n, Normal (iter n (var 1) (var 0)) := by
    intro n
    induction n with
    | zero => intro u s; cases s
    | succ n ih =>
      intro u s
      cases s with
      | appL _ s => cases s
      | appR _ s => exact ih _ s
  have hn : ∀ n, Normal (church n) := by
    intro n u s
    cases s with
    | lam s => cases s with
      | lam s => exact hv n _ s
  have e := h.normal_eq (hn m) (hn n)
  simp only [church, Tm.lam.injEq] at e
  clear h
  induction m generalizing n with
  | zero => cases n with
    | zero => rfl
    | succ n => cases e
  | succ m ih => cases n with
    | zero => cases e
    | succ n =>
      simp only [iter, Tm.app.injEq, true_and] at e
      rw [ih e]

/-! ### 算術 -/

/-- `succ = λn f x. f (n f x)` -/
def cSucc : Tm := lam (lam (lam (app (var 1) (app (app (var 2) (var 1)) (var 0)))))
/-- `add = λm n f x. m f (n f x)` -/
def cAdd : Tm := lam (lam (lam (lam
  (app (app (var 3) (var 1)) (app (app (var 2) (var 1)) (var 0))))))
/-- `mul = λm n f x. m (n f) x` -/
def cMul : Tm := lam (lam (lam (lam (app (app (var 3) (app (var 2) (var 1))) (var 0)))))
/-- `pow = λm n f x. n m f x` -/
def cPow : Tm := lam (lam (lam (lam (app (app (app (var 2) (var 3)) (var 1)) (var 0)))))

theorem succ_correct (n : Nat) : app cSucc (church n) ⟶* church (n + 1) := by
  refine .head (.beta _ _) ?_
  have : Tm.inst (lam (lam (app (var 1) (app (app (var 2) (var 1)) (var 0))))) (church n)
      = lam (lam (app (var 1) (app (app (church n) (var 1)) (var 0)))) := by
    simp only [inst, subst, up, scons, church_shift]
    rfl
  rw [this]
  exact (Star.app (.refl _) (church_red n _ _)).lam.lam

/-- 兩個封閉引數的 β 歸約。 -/
theorem beta2 {b a c : Tm} :
    app (app (lam (lam b)) a) c ⟶* b.subst (scons c (scons a var)) := by
  refine .head (.appL _ (.beta _ _)) (.head (.beta _ _) ?_)
  rw [subst_up_inst]
  exact .refl _

theorem add_correct (m n : Nat) : app (app cAdd (church m)) (church n) ⟶* church (m + n) := by
  refine beta2.trans ?_
  simp only [subst, up, scons, church_shift]
  refine Star.lam (Star.lam ?_)
  rw [iter_add]
  exact (church_red m _ _).trans (iter_star m (.refl _) (church_red n _ _))

theorem mul_correct (m n : Nat) : app (app cMul (church m)) (church n) ⟶* church (m * n) := by
  refine beta2.trans ?_
  simp only [subst, up, scons, church_shift]
  refine Star.lam (Star.lam ((church_red m _ _).trans ?_))
  show iter m (app (church n) (var 1)) (var 0) ⟶* iter (m * n) (var 1) (var 0)
  induction m with
  | zero => rw [Nat.zero_mul]; exact .refl _
  | succ m ih =>
    rw [Nat.succ_mul, Nat.add_comm (m * n) n, iter_add n (m * n)]
    exact (Star.app (.refl _) ih).trans (church_red n _ _)

theorem pow_correct (m n : Nat) : app (app cPow (church m)) (church n) ⟶* church (m ^ n) := by
  refine beta2.trans ?_
  simp only [subst, up, scons, church_shift]
  refine Star.lam (Star.lam ((Star.app (church_red n _ _) (.refl _)).trans ?_))
  have key : ∀ (n : Nat) (f x : Tm), app (iter n (church m) f) x ⟶* iter (m ^ n) f x := by
    intro n f
    induction n with
    | zero => intro x; exact .refl _
    | succ n ih =>
      intro x
      refine (church_red m _ _).trans ?_
      rw [Nat.pow_succ, Nat.mul_comm]
      generalize m ^ n = k at ih ⊢
      generalize iter n (church m) f = g at ih ⊢
      clear n
      induction m with
      | zero => rw [Nat.zero_mul]; exact .refl _
      | succ m ihm =>
        rw [Nat.succ_mul, Nat.add_comm (m * k) k, iter_add k (m * k)]
        exact (Star.app (.refl _) ihm).trans (ih _)
  exact key n (var 1) (var 0)

/-- `isZero = λn. n (λ_. false) true` -/
def cIsZero : Tm := lam (app (app (var 0) (lam cFalse)) cTrue)

theorem isZero_zero : app cIsZero (church 0) ⟶* cTrue :=
  (normalize_sound 20 _ _ (by decide)).1

theorem isZero_succ (n : Nat) : app cIsZero (church (n + 1)) ⟶* cFalse :=
  .head (.beta _ _) ((church_red (n + 1) (lam cFalse) cTrue).trans (.one (.beta _ _)))

/-- `pred = λn f x. n (λg h. h (g f)) (λ_. x) (λu. u)` -/
def cPred : Tm := lam (lam (lam (app (app (app (var 2)
  (lam (lam (app (var 0) (app (var 1) (var 3)))))) (lam (var 1))) (lam (var 0)))))

theorem pred_correct (n : Nat) : app cPred (church n) ⟶* church (n - 1) := by
  refine .head (.beta _ _) ?_
  have e : Tm.inst (lam (lam (app (app (app (var 2)
      (lam (lam (app (var 0) (app (var 1) (var 3)))))) (lam (var 1))) (lam (var 0))))) (church n)
      = lam (lam (app (app (app (church n)
      (lam (lam (app (var 0) (app (var 1) (var 3)))))) (lam (var 1))) (lam (var 0)))) := by
    simp only [inst, subst, up, scons, church_shift]
    rfl
  rw [e]
  refine Star.lam (Star.lam ((Star.app (church_red n _ _) (.refl _)).trans ?_))
  cases n with
  | zero => exact .one (.beta _ _)
  | succ n =>
    -- 迭代 k+1 次後餵入 h，得到 `h (fᵏ x)`
    have key : ∀ (k : Nat) (h : Tm),
        app (iter (k + 1) (lam (lam (app (var 0) (app (var 1) (var 3))))) (lam (var 1))) h
          ⟶* app h (iter k (var 1) (var 0)) := by
      intro k
      induction k with
      | zero =>
        intro h
        refine beta2.trans ?_
        exact Star.app (.refl _) (.one (.beta _ _))
      | succ k ih =>
        intro h
        refine beta2.trans ?_
        exact Star.app (.refl _) (ih (var 1))
    exact (key n _).trans (.one (.beta _ _))

/-! ## 4. 不停機與不動點 -/

/-- `ω = λx. x x`，`Ω = ω ω`。 -/
def omega : Tm := lam (app (var 0) (var 0))
def Omega : Tm := app omega omega

/-- Ω 走一步還是 Ω，而且只有這一種走法。 -/
theorem Omega_step {t : Tm} (h : Omega ⟶ t) : t = Omega := by
  cases h with
  | beta => rfl
  | appL _ h => cases h with
    | lam h => cases h with
      | appL _ h => cases h
      | appR _ h => cases h
  | appR _ h => cases h with
    | lam h => cases h with
      | appL _ h => cases h
      | appR _ h => cases h

/-- Ω 沒有範式：永遠不停機。 -/
theorem Omega_diverges : ¬ ∃ t, Omega ⟶* t ∧ Normal t := by
  intro ⟨t, h, hn⟩
  have key : ∀ {s t : Tm}, s ⟶* t → s = Omega → t = Omega := by
    intro s t h
    induction h with
    | refl => exact id
    | head r _ ih => intro e; subst e; exact ih (Omega_step r)
  have e := key h rfl
  subst e
  exact hn Omega (.beta _ _)

/-- 但 `K I Ω` 有範式：會不會停與歸約順序有關（最左最外策略找得到）。 -/
theorem K_I_Omega : app (app cK cI) Omega ⟶* cI := K_red _ _

/-- Curry 的 `Y = λf. (λx. f (x x)) (λx. f (x x))`。 -/
def cY : Tm :=
  lam (app (lam (app (var 1) (app (var 0) (var 0)))) (lam (app (var 1) (app (var 0) (var 0)))))

/-- `Y f =β f (Y f)`：每個 λ 項都有不動點。 -/
theorem Y_fixpoint (f : Tm) : app cY f =β app f (app cY f) := by
  let w := lam (app f.shift (app (var 0) (var 0)))
  have h1 : app cY f ⟶* app w w := .one (.beta _ _)
  have h2 : app w w ⟶* app f (app w w) := by
    have : app w w ⟶ app (f.shift.inst w) (app w w) := .beta _ _
    rw [shift_inst] at this
    exact .one this
  exact .trans (.of_star (h1.trans h2)) (.symm (.of_star (Star.app (.refl f) h1)))

/-- 不動點定理：對任何 f 存在 t 使 `t =β f t`。 -/
theorem fixpoint_theorem (f : Tm) : ∃ t, t =β app f t := ⟨_, Y_fixpoint f⟩

/-- Turing 的 `Θ = (λx f. f (x x f)) (λx f. f (x x f))`。 -/
def cTheta : Tm :=
  let a := lam (lam (app (var 0) (app (app (var 1) (var 1)) (var 0))))
  app a a

/-- Θ 比 Y 強：`Θ f` 可以直接**歸約**到 `f (Θ f)`，不只是等價。 -/
theorem Theta_red (f : Tm) : app cTheta f ⟶* app f (app cTheta f) := beta2

/-! ## 5. 用不動點寫遞迴：階乘 -/

/-- `F = λr n. isZero n 1 (mul n (r (pred n)))` -/
def factStep : Tm := lam (lam (app (app (app cIsZero (var 0)) (church 1))
  (app (app cMul (var 0)) (app (var 1) (app cPred (var 0))))))
def cFact : Tm := app cTheta factStep

def factorial : Nat → Nat
  | 0 => 1
  | n + 1 => (n + 1) * factorial n

theorem factStep_red (r : Tm) (n : Nat) :
    app (app factStep r) (church n) ⟶*
      app (app (app cIsZero (church n)) (church 1))
        (app (app cMul (church n)) (app r (app cPred (church n)))) := by
  refine beta2.trans ?_
  simp only [subst, scons, church_subst]
  exact .refl _

/-- **遞迴正確性**：對每個自然數 n，`fact ⌜n⌝` 歸約到 `⌜n!⌝`。 -/
theorem fact_correct (n : Nat) : app cFact (church n) ⟶* church (factorial n) := by
  induction n with
  | zero =>
    exact ((Star.app (Theta_red factStep) (.refl _)).trans (factStep_red _ 0)).trans
      ((Star.app (Star.app isZero_zero (.refl _)) (.refl _)).trans (true_red _ _))
  | succ n ih =>
    refine ((Star.app (Theta_red factStep) (.refl _)).trans (factStep_red _ (n + 1))).trans ?_
    refine ((Star.app (Star.app (isZero_succ n) (.refl _)) (.refl _)).trans (false_red _ _)).trans ?_
    exact (Star.app (.refl _) ((Star.app (.refl _) (pred_correct (n + 1))).trans ih)).trans
      (mul_correct (n + 1) (factorial n))

/-! ## 6. 實際執行 -/

/-- 把範式讀回自然數。 -/
def readNat : Tm → Option Nat
  | lam (lam t) => go t
  | _ => none
where
  go : Tm → Option Nat
    | var 0 => some 0
    | app (var 1) t => (go t).map (· + 1)
    | _ => none

def run (t : Tm) (fuel : Nat := 100000) : Option Nat := (normalize fuel t).bind readNat

#eval run (app (app cAdd (church 2)) (church 3))   -- some 5
#eval run (app (app cPow (church 2)) (church 5))   -- some 32
#eval run (app cPred (church 8))                   -- some 7
#eval run (app cFact (church 4))                   -- some 24
#eval normalize 1000 Omega                         -- none（不停機）

#print axioms fact_correct

end LambdaCalculus
