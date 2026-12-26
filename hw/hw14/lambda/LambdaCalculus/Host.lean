/-!
# 第一部分：把 Lean 當成 λ 演算的宿主語言

這裡不寫直譯器，直接用 `fun x => ...` 寫 λ 項，由 Lean 的定義性相等負責 β-歸約。

與 week14 版本的差別：

* Church 數字用真正多型的型別 `CNat := ∀ α, (α → α) → α → α`，
  所以 `pow`、`pred` 不必再另外接收「多型版」的參數
* 不只用 `#eval` 看幾個例子，而是**對所有自然數**證明加、乘、次方、前驅正確
* 用定理說明「為什麼 Lean 裡寫不出 Y 組合子」
-/

namespace LambdaCalculus.Host

/-! ## 1. 組合子 -/

def I {α : Type u} : α → α := fun x => x
def K {α : Type u} {β : Type v} : α → β → α := fun x _ => x
def S {α : Type u} {β : Type v} {γ : Type w} : (α → β → γ) → (α → β) → α → γ :=
  fun x y z => x z (y z)
def B {α : Type u} {β : Type v} {γ : Type w} : (β → γ) → (α → β) → α → γ :=
  fun x y z => x (y z)
def C {α : Type u} {β : Type v} {γ : Type w} : (α → β → γ) → β → α → γ :=
  fun x y z => x z y

/-- `S K K = I`：I 可由 S、K 組出。 -/
theorem SKK {α : Type u} : (S K (K : α → α → α) : α → α) = I := rfl
/-- `B = S (K S) K`。 -/
theorem B_eq {α β γ : Type u} : (S (K S) K : (β → γ) → (α → β) → α → γ) = B := rfl
/-- `C = S (S (K (S (K S) K)) S) (K K)`。 -/
theorem C_eq {α β γ : Type u} :
    (S (S (K (S (K S) K)) S) (K K) : (α → β → γ) → β → α → γ) = C := rfl

/-! ## 2. Church 布林 -/

/-- 布林就是「二選一」。 -/
def CBool := ∀ α : Type, α → α → α

namespace CBool
def tt : CBool := fun _ t _ => t
def ff : CBool := fun _ _ f => f
def not (p : CBool) : CBool := fun α t f => p α f t
def and (p q : CBool) : CBool := fun α t f => p α (q α t f) f
def or (p q : CBool) : CBool := fun α t f => p α t (q α t f)

def ofBool : Bool → CBool
  | true => tt
  | false => ff
def toBool (p : CBool) : Bool := p Bool true false

theorem toBool_ofBool (b : Bool) : (ofBool b).toBool = b := by cases b <;> rfl
theorem not_ofBool (b : Bool) : not (ofBool b) = ofBool (!b) := by cases b <;> rfl
theorem and_ofBool (a b : Bool) : and (ofBool a) (ofBool b) = ofBool (a && b) := by
  cases a <;> cases b <;> rfl
theorem or_ofBool (a b : Bool) : or (ofBool a) (ofBool b) = ofBool (a || b) := by
  cases a <;> cases b <;> rfl
end CBool

/-! ## 3. Church 有序對 -/

def pair {α : Type u} {β : Type v} {γ : Type w} (a : α) (b : β) : (α → β → γ) → γ :=
  fun f => f a b
def fst {α : Type u} {β : Type v} (p : (α → β → α) → α) : α := p fun a _ => a
def snd {α : Type u} {β : Type v} (p : (α → β → β) → β) : β := p fun _ b => b

theorem fst_pair {α : Type u} {β : Type v} (a : α) (b : β) : fst (pair a b) = a := rfl
theorem snd_pair {α : Type u} {β : Type v} (a : α) (b : β) : snd (pair a b) = b := rfl

/-! ## 4. Church 數字 -/

/-- 數字就是「把 f 套用 n 次」。 -/
def CNat := ∀ α : Type, (α → α) → α → α

namespace CNat
def zero : CNat := fun _ _ x => x
def succ (n : CNat) : CNat := fun α f x => f (n α f x)
def add (m n : CNat) : CNat := fun α f x => m α f (n α f x)
def mul (m n : CNat) : CNat := fun α f => m α (n α f)
/-- `m ^ n`：直接把 n 套用到「m 這個高階函數」上。 -/
def pow (m n : CNat) : CNat := fun α => n (α → α) (m α)
/-- 前驅：延遲一步的迭代 `λn f x. n (λg h. h (g f)) (λ_. x) (λu. u)`。 -/
def pred (n : CNat) : CNat := fun α f x =>
  n ((α → α) → α) (fun g h => h (g f)) (fun _ => x) (fun u => u)
def isZero (n : CNat) : CBool := fun α t f => n α (fun _ => f) t

/-- 編碼與解碼。 -/
def ofNat : Nat → CNat
  | 0 => zero
  | n + 1 => succ (ofNat n)
def toNat (n : CNat) : Nat := n Nat (· + 1) 0

theorem toNat_ofNat (n : Nat) : (ofNat n).toNat = n := by
  induction n with
  | zero => rfl
  | succ n ih => exact congrArg (· + 1) ih

/-- 編碼是單射：不同的數有不同的 Church 數字。 -/
theorem ofNat_injective {m n : Nat} (h : ofNat m = ofNat n) : m = n := by
  rw [← toNat_ofNat m, h, toNat_ofNat]

theorem ofNat_iterate (n : Nat) (α : Type) (f : α → α) (x : α) :
    ofNat (n + 1) α f x = ofNat n α f (f x) := by
  induction n with
  | zero => rfl
  | succ n ih => exact congrArg f ih

/-- 加法正確：對所有 m、n。 -/
theorem add_ofNat (m n : Nat) : add (ofNat m) (ofNat n) = ofNat (m + n) := by
  induction m with
  | zero => rw [Nat.zero_add]; rfl
  | succ m ih => rw [Nat.succ_add]; exact congrArg succ ih

theorem mul_ofNat (m n : Nat) : mul (ofNat m) (ofNat n) = ofNat (m * n) := by
  induction m with
  | zero => rw [Nat.zero_mul]; rfl
  | succ m ih =>
    have h : mul (ofNat (m + 1)) (ofNat n) = add (ofNat n) (mul (ofNat m) (ofNat n)) := rfl
    rw [h, ih, add_ofNat, Nat.succ_mul, Nat.add_comm]

theorem pow_ofNat (m n : Nat) : pow (ofNat m) (ofNat n) = ofNat (m ^ n) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    have h : pow (ofNat m) (ofNat (n + 1)) = mul (ofNat m) (pow (ofNat m) (ofNat n)) := rfl
    rw [h, ih, mul_ofNat, Nat.pow_succ, Nat.mul_comm]

/-- 前驅正確（`0` 的前驅是 `0`）。 -/
theorem pred_ofNat (n : Nat) : pred (ofNat n) = ofNat (n - 1) := by
  cases n with
  | zero => rfl
  | succ n =>
    funext α f x
    have key : ∀ (k : Nat) (h : α → α),
        ofNat (k + 1) ((α → α) → α) (fun g h => h (g f)) (fun _ => x) h = h (ofNat k α f x) := by
      intro k
      induction k with
      | zero => intro h; rfl
      | succ k ih => intro h; exact congrArg h (ih f)
    exact key n fun u => u

theorem isZero_ofNat (n : Nat) : isZero (ofNat n) = CBool.ofBool (n == 0) := by
  cases n <;> rfl

#eval (add (ofNat 2) (ofNat 3)).toNat    -- 5
#eval (mul (ofNat 6) (ofNat 7)).toNat    -- 42
#eval (pow (ofNat 2) (ofNat 10)).toNat   -- 1024
#eval (pred (ofNat 8)).toNat             -- 7
end CNat

/-! ## 5. 為什麼 Lean 裡寫不出 Y 組合子

`fun x => x x` 要求 `x` 的型別 `A` 滿足 `A = A → B`，型別檢查不會通過。
更根本的理由是：若真的有不動點運算子，邏輯就會崩潰。 -/

/-- 若每個型別都有不動點運算子，則推出矛盾。 -/
theorem no_fixpoint_operator (Y : ∀ α : Type, (α → α) → α) : False :=
  (Y Empty fun x => x).elim

/-- 就算只看非空的型別 `Bool`，也沒有滿足 `Y f = f (Y f)` 的 Y。 -/
theorem no_Y_on_Bool : ¬ ∃ Y : (Bool → Bool) → Bool, ∀ f, Y f = f (Y f) := by
  intro ⟨Y, h⟩
  have := h Bool.not
  cases hY : Y Bool.not <;> simp [hY] at this

/-! 要談 Y 與不停機，得離開宿主語言，把 λ 項當成資料：見 `Untyped.lean` 以下各檔。 -/

end LambdaCalculus.Host
