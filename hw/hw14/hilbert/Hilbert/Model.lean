import Hilbert.Parallel

/-!
# 模型：公理組的相容性（Hilbert 第二章）

在有序體 K 的座標平面 K² 上逐條驗證公理：

* 任何有序體 K：K² 滿足公理組 I、II 與平行公理。取 K = ℚ 就是一個具體模型
* 若 K 的非負元素都能開平方：K² 滿足公理組 I–IV

因此這些公理的寫法沒有矛盾（相對於這樣的體存在，例如實數）。
Lean 核心沒有實數，所以後半以「對任何這樣的 K」的形式陳述。
-/

namespace Hilbert.Model

open Lean.Grind Hilbert

universe u

variable {K : Type u} [Field K] [LE K] [LT K] [Std.LawfulOrderLT K] [Std.IsLinearOrder K]
  [OrderedRing K]

/-- 座標平面的點 -/
@[ext, grind ext] structure Pt (K : Type u) where
  x : K
  y : K

/-! ## 有序體的小引理 -/

omit [Std.LawfulOrderLT K] in
theorem mul_pos {a b : K} (h : 0 < a) (k : 0 < b) : 0 < a * b := OrderedRing.mul_pos h k

omit [LE K] [LT K] [Std.LawfulOrderLT K] [Std.IsLinearOrder K] [OrderedRing K] in
theorem eq_zero_of_mul {a b : K} (h : a * b = 0) (ha : a ≠ 0) : b = 0 := by
  have : a * a⁻¹ = 1 := by grind
  have : a⁻¹ * (a * b) = b := by grind
  grind

theorem sq_pos {a : K} (h : a ≠ 0) : 0 < a * a := by
  rcases Std.le_total (a := a) (b := 0) with k | k
  · have := mul_pos (a := -a) (b := -a) (by grind) (by grind)
    grind
  · exact mul_pos (by grind) (by grind)

theorem inv_pos {a : K} (h : 0 < a) : 0 < a⁻¹ := by
  have h1 : a * a⁻¹ = 1 := by grind
  have h2 := sq_pos (a := a⁻¹) (by grind)
  have := mul_pos h h2
  grind

theorem sum_sq_pos {a b : K} (h : a ≠ 0 ∨ b ≠ 0) : 0 < a * a + b * b := by
  by_cases ha : a = 0
  · have := sq_pos (a := b) (by grind)
    grind
  · have := sq_pos ha
    by_cases hb : b = 0
    · grind
    · have := sq_pos hb
      grind

/-- 異號的兩數之間，線性內插會經過 0。 -/
theorem crossing {a c : K} (h : (a < 0 ∧ 0 < c) ∨ (0 < a ∧ c < 0)) :
    ∃ t, 0 < t ∧ t < 1 ∧ (1 - t) * a + t * c = 0 := by
  rcases h with ⟨h, k⟩ | ⟨h, k⟩
  · have p := inv_pos (a := c - a) (by grind)
    have q := mul_pos (a := -a) (by grind) p
    have r := mul_pos k p
    exact ⟨-a * (c - a)⁻¹, by grind, by grind, by grind⟩
  · have p := inv_pos (a := a - c) (by grind)
    have q := mul_pos h p
    have r := mul_pos (a := -c) (by grind) p
    exact ⟨a * (a - c)⁻¹, by grind, by grind, by grind⟩

/-- 內插值為 0 則兩端異號。 -/
theorem opp_signs {a c t : K} (h0 : 0 < t) (h1 : t < 1) (h : (1 - t) * a + t * c = 0)
    (ha : a ≠ 0) : (a < 0 ∧ 0 < c) ∨ (0 < a ∧ c < 0) := by
  have hc : c ≠ 0 := by
    intro e; subst e
    exact ha (eq_zero_of_mul (a := 1 - t) (by grind) (by grind))
  by_cases p : 0 < a
  · have q := mul_pos (a := 1 - t) (by grind) p
    refine .inr ⟨p, ?_⟩
    apply Classical.byContradiction
    intro hn
    have := mul_pos h0 (b := c) (by grind)
    grind
  · have q := mul_pos (a := 1 - t) (b := -a) (by grind) (by grind)
    refine .inl ⟨by grind, ?_⟩
    apply Classical.byContradiction
    intro hn
    have := mul_pos h0 (b := -c) (by grind)
    grind

/-! ## 公理組 I、II -/

/-- 有向面積：為 0 若且唯若三點共線 -/
def det (A B X : Pt K) : K := (B.x - A.x) * (X.y - A.y) - (B.y - A.y) * (X.x - A.x)

/-- 直線：由相異兩點決定的點集 -/
def Lin (K : Type u) [Field K] : Type u :=
  { S : Pt K → Prop // ∃ A B, A ≠ B ∧ ∀ X, S X ↔ det A B X = 0 }

/-- B 在 A、C 之間：B = A + t(C - A)，0 < t < 1 -/
def Bt (A B C : Pt K) : Prop :=
  A ≠ C ∧ ∃ t : K, 0 < t ∧ t < 1 ∧ B.x = A.x + t * (C.x - A.x) ∧ B.y = A.y + t * (C.y - A.y)

theorem param {A B X : Pt K} (h : A ≠ B) (k : det A B X = 0) :
    ∃ s : K, X.x = A.x + s * (B.x - A.x) ∧ X.y = A.y + s * (B.y - A.y) := by
  unfold det at k
  by_cases e : B.x - A.x = 0
  · have : B.y - A.y ≠ 0 := by grind
    exact ⟨(X.y - A.y) * (B.y - A.y)⁻¹, by grind, by grind⟩
  · exact ⟨(X.x - A.x) * (B.x - A.x)⁻¹, by grind, by grind⟩

theorem det_change {A B C D : Pt K} (h : A ≠ B) (k : C ≠ D) (hC : det A B C = 0)
    (hD : det A B D = 0) (X : Pt K) : det A B X = 0 ↔ det C D X = 0 := by
  have ⟨s, s1, s2⟩ := param h hC
  have ⟨r, r1, r2⟩ := param h hD
  have hne : r - s ≠ 0 := by
    intro e
    apply k
    have : r = s := by grind
    subst this
    ext <;> grind
  have : det C D X = (r - s) * det A B X := by unfold det; grind
  constructor
  · intro e; rw [this, e]; grind
  · intro e; rw [this] at e; grind

theorem det_interp {A B C D E : Pt K} {t : K} (h1 : E.x = C.x + t * (D.x - C.x))
    (h2 : E.y = C.y + t * (D.y - C.y)) :
    det A B E = (1 - t) * det A B C + t * det A B D := by
  unfold det; grind

def line (A B : Pt K) (h : A ≠ B) : Lin K := ⟨fun X => det A B X = 0, A, B, h, fun _ => Iff.rfl⟩

instance incidence : IncidencePlane (Pt K) where
  Line := Lin K
  On X l := l.1 X
  line_exists {A B} h := ⟨line A B h, by show det A B A = 0; unfold det; grind,
    by show det A B B = 0; unfold det; grind⟩
  line_unique {A B l m} h h1 h2 h3 h4 := by
    obtain ⟨S, C, D, hne, hS⟩ := l
    obtain ⟨T, E, F, hne', hT⟩ := m
    apply Subtype.ext
    funext X
    apply propext
    show S X ↔ T X
    rw [hS, hT, det_change hne h ((hS _).mp h1) ((hS _).mp h2),
      det_change hne' h ((hT _).mp h3) ((hT _).mp h4)]
  two_points l := by
    obtain ⟨S, C, D, hne, hS⟩ := l
    exact ⟨C, D, hne, (hS _).mpr (by unfold det; grind), (hS _).mpr (by unfold det; grind)⟩
  three_points := by
    refine ⟨⟨0, 0⟩, ⟨1, 0⟩, ⟨0, 1⟩, ⟨by grind, by grind, by grind⟩, ?_⟩
    intro ⟨⟨S, C, D, hne, hS⟩, h1, h2, h3⟩
    have h1 := (hS _).mp h1
    have h2 := (hS _).mp h2
    have h3 := (hS _).mp h3
    have := (det_change hne (C := ⟨0, 0⟩) (D := ⟨1, 0⟩) (by grind) h1 h2 ⟨0, 1⟩).mp h3
    unfold det at this
    grind

theorem col_iff {A B C : Pt K} (h : A ≠ B) : Col A B C ↔ det A B C = 0 := by
  constructor
  · intro ⟨⟨S, P, Q, hne, hS⟩, h1, h2, h3⟩
    exact (det_change hne h ((hS _).mp h1) ((hS _).mp h2) C).mp ((hS _).mp h3)
  · intro k
    exact ⟨line A B h, by show det A B A = 0; unfold det; grind,
      by show det A B B = 0; unfold det; grind, k⟩

instance ordered : OrderedPlane (Pt K) where
  Btw := Bt
  btw_ne {A B C} := by
    intro ⟨h, t, h0, h1, hx, hy⟩
    refine ⟨?_, ?_, h⟩ <;> intro e <;> subst e <;> apply h
    · have a := eq_zero_of_mul (a := t) (b := C.x - A.x) (by grind) (by grind)
      have b := eq_zero_of_mul (a := t) (b := C.y - A.y) (by grind) (by grind)
      ext <;> grind
    · have a := eq_zero_of_mul (a := 1 - t) (b := B.x - A.x) (by grind) (by grind)
      have b := eq_zero_of_mul (a := 1 - t) (b := B.y - A.y) (by grind) (by grind)
      ext <;> grind
  btw_col {A B C} := by
    intro ⟨h, t, h0, h1, hx, hy⟩
    exact ⟨line A C h, by show det A C A = 0; unfold det; grind,
      by show det A C B = 0; unfold det; grind, by show det A C C = 0; unfold det; grind⟩
  btw_symm {A B C} := by
    intro ⟨h, t, h0, h1, hx, hy⟩
    exact ⟨h.symm, 1 - t, by grind, by grind, by grind, by grind⟩
  btw_extend {A B} h := by
    have two : (0 : K) < 2 := by grind
    have p := inv_pos two
    refine ⟨⟨B.x + (B.x - A.x), B.y + (B.y - A.y)⟩, ?_, (2 : K)⁻¹, p, by grind, by grind, by grind⟩
    intro e
    apply h
    have e1 := congrArg Pt.x e
    have e2 := congrArg Pt.y e
    ext <;> grind
  btw_not {A B C} := by
    intro ⟨h, t, h0, h1, hx, hy⟩ ⟨k, s, s0, s1, kx, ky⟩
    have st := mul_pos h0 s0
    have st1 := mul_pos (a := 1 - t) (b := s) (by grind) s0
    by_cases e : C.x - A.x = 0
    · have : C.y - A.y ≠ 0 := by grind
      have : 1 = s * t := by grind
      grind
    · have : 1 = s * t := by grind
      grind
  pasch {A B C D l} ht hA hB hC hD lD := by
    obtain ⟨S, P, Q, hne, hS⟩ := l
    obtain ⟨hAB, t, h0, h1, hx, hy⟩ := hD
    have ⟨n1, n2, n3⟩ := Tri.ne ht
    have hA : det P Q A ≠ 0 := fun e => hA ((hS _).mpr e)
    have hB : det P Q B ≠ 0 := fun e => hB ((hS _).mpr e)
    have hC : det P Q C ≠ 0 := fun e => hC ((hS _).mpr e)
    have e := (hS _).mp lD
    rw [det_interp hx hy] at e
    have s := opp_signs h0 h1 e hA
    have mk : ∀ {U V : Pt K}, U ≠ V →
        ((det P Q U < 0 ∧ 0 < det P Q V) ∨ (0 < det P Q U ∧ det P Q V < 0)) →
        ∃ E, S E ∧ Bt U E V := by
      intro U V hUV h
      have ⟨r, r0, r1, hr⟩ := crossing h
      refine ⟨⟨U.x + r * (V.x - U.x), U.y + r * (V.y - U.y)⟩, (hS _).mpr ?_, hUV, r, r0, r1,
        rfl, rfl⟩
      rw [det_interp (C := U) (D := V) (t := r) rfl rfl]
      exact hr
    by_cases c : (det P Q A < 0 ∧ 0 < det P Q C) ∨ (0 < det P Q A ∧ det P Q C < 0)
    · have ⟨E, h, k⟩ := mk n3 c
      exact ⟨E, h, .inl k⟩
    · have ⟨E, h, k⟩ := mk n2 (by grind)
      exact ⟨E, h, .inr k⟩

/-- 具體模型：有理座標平面滿足公理組 I、II。 -/
example : OrderedPlane (Pt Rat) := inferInstance

/-- K² 滿足平行公理（只需有序體）。 -/
theorem playfair_model {A : Pt K} {l m n : Line (Pt K)} (hA : ¬ On A l) (mA : On A m)
    (nA : On A n) (hm : ¬ ∃ X, On X l ∧ On X m) (hn : ¬ ∃ X, On X l ∧ On X n) : m = n := by
  have ⟨M, mM, hM⟩ := exists_on_ne m A
  have ⟨N, nN, hN⟩ := exists_on_ne n A
  obtain ⟨S, P, Q, hne, hS⟩ := l
  have hA' : det P Q A ≠ 0 := fun e => hA ((hS _).mpr e)
  -- 若方向不平行，則可解出交點
  have key : ∀ {k : Line (Pt K)} {M : Pt K}, On A k → On M k → M ≠ A →
      (¬ ∃ X, On X (⟨S, P, Q, hne, hS⟩ : Lin K) ∧ On X k) → det P Q M = det P Q A := by
    intro k M kA kM hM hk
    apply Classical.byContradiction
    intro hc
    have hd : det P Q A - det P Q M ≠ 0 := by grind
    apply hk
    let t := det P Q A * (det P Q A - det P Q M)⁻¹
    let X : Pt K := ⟨A.x + t * (M.x - A.x), A.y + t * (M.y - A.y)⟩
    refine ⟨X, (hS _).mpr ?_, ?_⟩
    · rw [det_interp (C := A) (D := M) (t := t) rfl rfl]
      grind
    · obtain ⟨T, U, V, hUV, hT⟩ := k
      refine (hT _).mpr ((det_change hUV hM.symm ((hT _).mp kA) ((hT _).mp kM) X).mpr ?_)
      simp only [X, det]
      grind
  have e1 := key mA mM hM hm
  have e2 := key nA nN hN hn
  -- M、N 相對於 A 的方向都平行於 PQ，故 A、M、N 共線
  have hc : det A M N = 0 := by
    unfold det at e1 e2 ⊢
    by_cases e : Q.x - P.x = 0
    · have : Q.y - P.y ≠ 0 := by
        intro e'; apply hne; ext <;> grind
      refine eq_zero_of_mul (a := Q.y - P.y) ?_ this
      grind
    · refine eq_zero_of_mul (a := Q.x - P.x) ?_ e
      grind
  have ⟨k, kA, kM, kN⟩ := (col_iff hM.symm).mpr hc
  exact (line_unique hM.symm mA mM kA kM).trans (line_unique hN.symm kA kN nA nN)

/-! ## 射線、線段與角的座標描述 -/

/-- 同一射線：正倍數。 -/
theorem ray_iff {O A B : Pt K} (h : A ≠ O) : SameRay O A B ↔
    ∃ k : K, 0 < k ∧ B.x = O.x + k * (A.x - O.x) ∧ B.y = O.y + k * (A.y - O.y) := by
  constructor
  · intro ⟨_, hB, hc, hb⟩
    have ⟨s, sx, sy⟩ := param h.symm ((col_iff h.symm).mp hc)
    refine ⟨s, ?_, sx, sy⟩
    apply Classical.byContradiction
    intro hs
    have hs0 : s ≠ 0 := by
      intro e; subst e; apply hB; ext <;> grind
    have p := inv_pos (a := 1 - s) (by grind)
    have q := mul_pos (a := -s) (by grind) p
    apply hb
    refine ⟨?_, (1 - s)⁻¹, p, by grind, by grind, by grind⟩
    intro e; subst e
    have a := eq_zero_of_mul (a := 1 - s) (b := A.x - O.x) (by grind) (by grind)
    have b := eq_zero_of_mul (a := 1 - s) (b := A.y - O.y) (by grind) (by grind)
    apply h; ext <;> grind
  · intro ⟨k, k0, kx, ky⟩
    refine ⟨h, ?_, ?_, ?_⟩
    · intro e; subst e
      have a := eq_zero_of_mul (a := k) (b := A.x - B.x) (by grind) (by grind)
      have b := eq_zero_of_mul (a := k) (b := A.y - B.y) (by grind) (by grind)
      apply h; ext <;> grind
    · refine (col_iff h.symm).mpr ?_
      unfold det; grind
    · intro ⟨_, t, t0, t1, tx, ty⟩
      have p := mul_pos t0 k0
      have a := eq_zero_of_mul (a := 1 - t + t * k) (b := A.x - O.x) (by grind) (by grind)
      have b := eq_zero_of_mul (a := 1 - t + t * k) (b := A.y - O.y) (by grind) (by grind)
      apply h; ext <;> grind

/-- 距離的平方 -/
def d2 (A B : Pt K) : K := (B.x - A.x) * (B.x - A.x) + (B.y - A.y) * (B.y - A.y)
/-- 內積 (A - B)·(C - B) -/
def dot (A B C : Pt K) : K := (A.x - B.x) * (C.x - B.x) + (A.y - B.y) * (C.y - B.y)
/-- 外積 (A - B)×(C - B) -/
def crs (A B C : Pt K) : K := (A.x - B.x) * (C.y - B.y) - (A.y - B.y) * (C.x - B.x)

omit [LE K] [LT K] [Std.LawfulOrderLT K] [Std.IsLinearOrder K] [OrderedRing K] in
theorem lagrange (A B C : Pt K) :
    dot A B C * dot A B C + crs A B C * crs A B C = d2 B A * d2 B C := by
  unfold dot crs d2; grind

theorem d2_pos {A B : Pt K} (h : A ≠ B) : 0 < d2 A B := by
  apply sum_sq_pos
  apply Classical.byContradiction
  intro e
  apply h; ext <;> grind

omit [LE K] [LT K] [Std.LawfulOrderLT K] [Std.IsLinearOrder K] [OrderedRing K] in
theorem d2_comm (A B : Pt K) : d2 A B = d2 B A := by unfold d2; grind

theorem tri_iff {A B C : Pt K} (h : A ≠ B) : Tri A B C ↔ crs A B C ≠ 0 := by
  unfold Tri
  rw [col_iff h]
  have : det A B C = - crs A B C := by unfold det crs; grind
  grind

/-- 正數的平方相等則相等。 -/
theorem sq_inj {a b : K} (ha : 0 < a) (hb : 0 < b) (h : a * a = b * b) : a = b := by
  have := eq_zero_of_mul (a := a + b) (b := a - b) (by grind) (by grind)
  grind

/-- 線段全等：長度相等 -/
def SC (S T : Pt K → Prop) : Prop :=
  ∃ A B C D, S = seg A B ∧ T = seg C D ∧ d2 A B = d2 C D

omit [Field K] [LE K] [LT K] [Std.LawfulOrderLT K] [Std.IsLinearOrder K] [OrderedRing K] in
theorem seg_eq {A B C D : Pt K} (h : seg A B = seg C D) :
    (A = C ∧ B = D) ∨ (A = D ∧ B = C) := by
  have a : seg C D A := h ▸ Or.inl rfl
  have b : seg C D B := h ▸ Or.inr rfl
  have c : seg A B C := h.symm ▸ Or.inl rfl
  have d : seg A B D := h.symm ▸ Or.inr rfl
  unfold seg at a b c d
  grind

omit [LE K] [LT K] [Std.LawfulOrderLT K] [Std.IsLinearOrder K] [OrderedRing K] in
theorem sc_iff {A B C D : Pt K} : SC (seg A B) (seg C D) ↔ d2 A B = d2 C D := by
  constructor
  · intro ⟨A', B', C', D', h1, h2, e⟩
    have a := d2_comm A' B'
    have b := d2_comm C' D'
    rcases seg_eq h1 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
      rcases seg_eq h2 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> grind
  · intro h; exact ⟨A, B, C, D, rfl, rfl, h⟩

/-- 角全等：兩角可以各取邊上的點，構成三邊對應相等的三角形 -/
def AC (S T : Pt K → Prop) : Prop :=
  ∃ A B C D E F, Tri A B C ∧ Tri D E F ∧ S = ang A B C ∧ T = ang D E F ∧
    d2 A B = d2 D E ∧ d2 B C = d2 E F ∧ d2 A C = d2 D F

end Hilbert.Model

/-! ## 角（作為點集）決定它的頂點與兩邊

這是純順序幾何的事實，對任何 `OrderedPlane` 成立。 -/

namespace Hilbert

theorem ang_line {P : Type u} [OrderedPlane P] {A B A' B' C' : P} (hA : A ≠ B)
    (h : ∀ X, SameRay B A X → ang A' B' C' X) {p q r : Line P} (pB : On B p) (pA : On A p)
    (qB : On B' q) (qA : On A' q) (rB : On B' r) (rC : On C' r) : p = q ∨ p = r := by
  -- 射線上取三點，必有兩點落在同一條邊
  have ⟨U, hU⟩ := btw_dense hA.symm
  have ⟨V, hV⟩ := btw_dense (btw_ne hU).1
  have rU := (sameRay_of_btw hU).symm
  have rV := rU.trans (sameRay_of_btw hV).symm
  have pU := rU.on pB pA
  have pV := rV.on pB pA
  have hUA := (btw_ne hU).2.1
  have hVU := (btw_ne hV).2.1
  have hVA : V ≠ A := by
    intro e; subst e; exact btw_not hU hV
  have on : ∀ {X}, ang A' B' C' X → On X q ∨ On X r := fun k =>
    k.imp (fun k => k.on qB qA) (fun k => k.on rB rC)
  have a := on (h A (SameRay.refl hA))
  have b := on (h U rU)
  have c := on (h V rV)
  rcases a with a | a <;> rcases b with b | b <;> rcases c with c | c
  all_goals first
    | exact .inl (line_unique hUA pU pA b a)
    | exact .inr (line_unique hUA pU pA b a)
    | exact .inl (line_unique hVU pV pU c b)
    | exact .inr (line_unique hVU pV pU c b)
    | exact .inl (line_unique hVA pV pA c a)
    | exact .inr (line_unique hVA pV pA c a)

theorem ang_eq {P : Type u} [OrderedPlane P] {A B C A' B' C' : P} (t : Tri A B C)
    (t' : Tri A' B' C') (h : ang A B C = ang A' B' C') :
    B = B' ∧ ((SameRay B A A' ∧ SameRay B C C') ∨ (SameRay B A C' ∧ SameRay B C A')) := by
  have ⟨p, pB, pA⟩ := line_through B A
  have ⟨q, qB, qC⟩ := line_through B C
  have ⟨p', pB', pA'⟩ := line_through B' A'
  have ⟨q', qB', qC'⟩ := line_through B' C'
  have hpq : p ≠ q := fun e => t ⟨q, e ▸ pA, qB, qC⟩
  have h1 := ang_line t.ne.1 (fun X k => h ▸ Or.inl k) pB pA pB' pA' qB' qC'
  have h2 := ang_line t.ne.2.1.symm (fun X k => h ▸ Or.inr k) qB qC pB' pA' qB' qC'
  have hB : B = B' := by
    have : On B' p ∧ On B' q := by grind
    exact meet_unique hpq pB qB this.1 this.2
  subst hB
  refine ⟨rfl, ?_⟩
  have a : ang A' B C' A := h ▸ Or.inl (SameRay.refl t.ne.1)
  have c : ang A' B C' C := h ▸ Or.inr (SameRay.refl t.ne.2.1.symm)
  have bad : ∀ {X}, SameRay B X A → SameRay B X C → False := fun k1 k2 =>
    t ((k1.symm.trans k2).2.2.1 |> fun ⟨l, a, b, c⟩ => ⟨l, b, a, c⟩)
  rcases a with a | a <;> rcases c with c | c
  · exact (bad a c).elim
  · exact .inl ⟨a.symm, c.symm⟩
  · exact .inr ⟨a.symm, c.symm⟩
  · exact (bad a c).elim

end Hilbert

namespace Hilbert.Model

open Lean.Grind Hilbert

variable {K : Type u} [Field K] [LE K] [LT K] [Std.LawfulOrderLT K] [Std.IsLinearOrder K]
  [OrderedRing K]

/-! ## 角全等的不變量：餘弦的平方與正負號 -/

/-- 兩角的餘弦相等，寫成不必開根號的形式。 -/
def CosEq (A B C D E F : Pt K) : Prop :=
  dot A B C * dot A B C * (d2 E D * d2 E F) = dot D E F * dot D E F * (d2 B A * d2 B C) ∧
  (0 < dot A B C ↔ 0 < dot D E F) ∧ (dot A B C < 0 ↔ dot D E F < 0)

theorem pos_mul_iff {k a : K} (h : 0 < k) : (0 < k * a ↔ 0 < a) ∧ (k * a < 0 ↔ a < 0) := by
  have p1 : 0 < a → 0 < k * a := mul_pos h
  have p2 : a < 0 → k * a < 0 := fun ha => by
    have := mul_pos h (b := -a) (by grind); grind
  have p3 : a = 0 → k * a = 0 := by grind
  grind

/-- 邊上換點不影響餘弦。 -/
theorem cosEq_scale {A B C A' C' : Pt K} (r : SameRay B A A') (s : SameRay B C C') :
    ∃ k : K, 0 < k ∧ dot A' B C' = k * dot A B C ∧
      d2 B A' * d2 B C' = k * k * (d2 B A * d2 B C) := by
  have ⟨k, k0, kx, ky⟩ := (ray_iff r.1).mp r
  have ⟨m, m0, mx, my⟩ := (ray_iff s.1).mp s
  refine ⟨k * m, mul_pos k0 m0, ?_, ?_⟩
  · unfold dot; grind
  · unfold d2; grind

theorem ac_cosEq {A B C D E F : Pt K} (t : Tri A B C) (t' : Tri D E F)
    (h : AC (ang A B C) (ang D E F)) : CosEq A B C D E F := by
  obtain ⟨A1, B1, C1, D1, E1, F1, t1, t1', h1, h2, e1, e2, e3⟩ := h
  have ⟨hB, hr⟩ := ang_eq t t1 h1
  have ⟨hE, hs⟩ := ang_eq t' t1' h2
  subst hB hE
  have k1 : ∃ k : K, 0 < k ∧ dot A1 B C1 = k * dot A B C ∧
      d2 B A1 * d2 B C1 = k * k * (d2 B A * d2 B C) := by
    rcases hr with ⟨r, s⟩ | ⟨r, s⟩
    · exact cosEq_scale r s
    · have ⟨k, a, b, c⟩ := cosEq_scale r s
      exact ⟨k, a, by unfold dot at b ⊢; grind, by grind⟩
  have k2 : ∃ k : K, 0 < k ∧ dot D1 E F1 = k * dot D E F ∧
      d2 E D1 * d2 E F1 = k * k * (d2 E D * d2 E F) := by
    rcases hs with ⟨r, s⟩ | ⟨r, s⟩
    · exact cosEq_scale r s
    · have ⟨k, a, b, c⟩ := cosEq_scale r s
      exact ⟨k, a, by unfold dot at b ⊢; grind, by grind⟩
  obtain ⟨k, k0, kd, kn⟩ := k1
  obtain ⟨m, m0, md, mn⟩ := k2
  have two : (2 : K) ≠ 0 := by grind
  have hd : dot A1 B C1 = dot D1 E F1 := by
    have : (2 : K) * (dot A1 B C1 - dot D1 E F1) = 0 := by
      unfold dot; unfold d2 at e1 e2 e3; grind
    have := eq_zero_of_mul this two
    grind
  have hn : d2 B A1 * d2 B C1 = d2 E D1 * d2 E F1 := by
    rw [d2_comm B A1, d2_comm E D1, e1, e2]
  have p1 := pos_mul_iff (a := dot A B C) k0
  have p2 := pos_mul_iff (a := dot D E F) m0
  refine ⟨?_, by grind, by grind⟩
  have hkm : k * k * (m * m) ≠ 0 := by
    have := mul_pos (mul_pos k0 k0) (mul_pos m0 m0); grind
  have hd' : k * dot A B C = m * dot D E F := by grind
  have hn' : k * k * (d2 B A * d2 B C) = m * m * (d2 E D * d2 E F) := by grind
  have : k * k * (m * m) * (dot A B C * dot A B C * (d2 E D * d2 E F)
      - dot D E F * dot D E F * (d2 B A * d2 B C)) = 0 := by
    generalize dot A B C = a at *
    generalize dot D E F = b at *
    generalize d2 B A * d2 B C = u at *
    generalize d2 E D * d2 E F = v at *
    have : k * k * (m * m) * (a * a * v - b * b * u)
        = (k * a) * (k * a) * (m * m * v) - (m * b) * (m * b) * (k * k * u) := by grind
    rw [this, hd', hn']; grind
  have := eq_zero_of_mul this hkm
  grind

/-- 平方相等且同號則相等。 -/
theorem eq_of_sq_sign {a b : K} (h : a * a = b * b) (_ : 0 < a ↔ 0 < b) (_ : a < 0 ↔ b < 0) :
    a = b := by
  have : (a + b) * (a - b) = 0 := by grind
  by_cases e : a + b = 0
  · grind
  · have := eq_zero_of_mul this e
    grind

/-- 內積相等（邊長相等時）。 -/
theorem dot_eq {A B C D E F : Pt K} (t : Tri A B C) (h : CosEq A B C D E F)
    (h1 : d2 B A = d2 E D) (h2 : d2 B C = d2 E F) : dot A B C = dot D E F := by
  have p := mul_pos (d2_pos t.ne.1.symm) (d2_pos t.ne.2.1)
  refine eq_of_sq_sign ?_ h.2.1 h.2.2
  have h0 := h.1
  rw [← h1, ← h2] at h0
  have := eq_zero_of_mul (a := d2 B A * d2 B C)
    (b := dot A B C * dot A B C - dot D E F * dot D E F) (by grind) (by grind)
  grind

/-- 同號則在同側。 -/
theorem sameSide_iff {O X S Y : Pt K} {l : Line (Pt K)} (h : O ≠ X) (lO : On O l) (lX : On X l) :
    SameSide l S Y ↔ (0 < det O X S ∧ 0 < det O X Y) ∨ (det O X S < 0 ∧ det O X Y < 0) := by
  have on : ∀ Z, On Z l ↔ det O X Z = 0 := fun Z =>
    ⟨fun k => (col_iff h).mp ⟨l, lO, lX, k⟩, fun k => by
      have ⟨m, a, b, c⟩ := (col_iff h).mpr k
      exact line_unique h a b lO lX ▸ c⟩
  constructor
  · intro ⟨a, b, c⟩
    rw [on] at a b
    apply Classical.byContradiction
    intro hn
    have ⟨t, t0, t1, ht⟩ := crossing (a := det O X S) (c := det O X Y) (by grind)
    apply c
    refine ⟨⟨S.x + t * (Y.x - S.x), S.y + t * (Y.y - S.y)⟩, (on _).mpr ?_, ?_, t, t0, t1, rfl, rfl⟩
    · rw [det_interp (C := S) (D := Y) (t := t) rfl rfl]; exact ht
    · intro e; subst e; grind
  · intro k
    refine ⟨fun e => ?_, fun e => ?_, fun ⟨Z, lZ, _, t, t0, t1, tx, ty⟩ => ?_⟩
    · have := (on _).mp e; grind
    · have := (on _).mp e; grind
    · have e := (on _).mp lZ
      rw [det_interp tx ty] at e
      have := opp_signs t0 t1 e (by grind)
      grind

/-- 非負元素都能開平方的有序體（例如實數、可作圖數）。 -/
class HasSqrt (K : Type u) [Field K] [LE K] : Prop where
  sqrt : ∀ a : K, 0 ≤ a → ∃ b, 0 ≤ b ∧ b * b = a

/-- 把射線上的點縮放到指定長度。 -/
theorem scale_to [HasSqrt K] {c d : K} (hc : 0 < c) (hd : 0 < d) :
    ∃ t : K, 0 < t ∧ t * t * d = c := by
  have p := mul_pos hc (inv_pos hd)
  have ⟨t, t0, ht⟩ := HasSqrt.sqrt (c * d⁻¹) (by grind)
  refine ⟨t, ?_, by grind⟩
  have : t ≠ 0 := by intro e; subst e; grind
  grind

/-- **相容性定理**：K 是可開平方的有序體，則 K² 滿足公理組 I、II、III。 -/
instance hilbert [HasSqrt K] : HilbertPlane (Pt K) where
  SegCong := SC
  AngCong := AC
  seg_transport {A B O X} h k := by
    have ⟨t, t0, ht⟩ := scale_to (d2_pos h) (d2_pos k)
    refine ⟨⟨O.x + t * (X.x - O.x), O.y + t * (X.y - O.y)⟩,
      (ray_iff k.symm).mpr ⟨t, t0, rfl, rfl⟩, sc_iff.mpr ?_⟩
    rw [← ht]; unfold d2; grind
  seg_common _ _ _ h k := sc_iff.mpr ((sc_iff.mp h).trans (sc_iff.mp k).symm)
  seg_add {A B C A' B' C'} h h' k1 k2 := by
    obtain ⟨hne, t, t0, t1, tx, ty⟩ := h
    obtain ⟨hne', s, s0, s1, sx, sy⟩ := h'
    have k1 := sc_iff.mp k1
    have k2 := sc_iff.mp k2
    apply sc_iff.mpr
    have a1 : d2 A B = t * t * d2 A C := by unfold d2; grind
    have a2 : d2 B C = (1 - t) * (1 - t) * d2 A C := by unfold d2; grind
    have b1 : d2 A' B' = s * s * d2 A' C' := by unfold d2; grind
    have b2 : d2 B' C' = (1 - s) * (1 - s) * d2 A' C' := by unfold d2; grind
    rw [a1, b1] at k1
    rw [a2, b2] at k2
    have p := d2_pos hne
    have p' := d2_pos hne'
    generalize d2 A C = L at *
    generalize d2 A' C' = L' at *
    have q : L * L' ≠ 0 := by have := mul_pos p p'; grind
    have e : (t * (1 - s)) * (t * (1 - s)) = (s * (1 - t)) * (s * (1 - t)) := by
      have : L * L' * ((t * (1 - s)) * (t * (1 - s)) - (s * (1 - t)) * (s * (1 - t))) = 0 := by
        have : L * L' * ((t * (1 - s)) * (t * (1 - s)) - (s * (1 - t)) * (s * (1 - t)))
            = (t * t * L) * ((1 - s) * (1 - s) * L') - (s * s * L') * ((1 - t) * (1 - t) * L) := by
          grind
        rw [this, k1, k2]; grind
      have := eq_zero_of_mul this q
      grind
    have e := sq_inj (mul_pos t0 (by grind)) (mul_pos s0 (by grind)) e
    have e : t = s := by grind
    subst e
    have : t * t ≠ 0 := by have := mul_pos t0 t0; grind
    have := eq_zero_of_mul (a := t * t) (b := L - L') (by grind) this
    grind
  ang_transport {A B C O X S l} t hne lO lX lS := by
    have hAB := t.ne.1
    have n := d2_pos hAB.symm
    have ⟨r, r0, hr⟩ := scale_to n (d2_pos hne)
    have hS : det O X S ≠ 0 := fun e => by
      have ⟨m, a, b, c⟩ := (col_iff hne).mpr e
      exact lS (line_unique hne a b lO lX ▸ c)
    have hc := (tri_iff hAB).mp t
    -- 依 S 所在側選擇正負號
    have ⟨c, hc2, hcs⟩ : ∃ c : K, c * c = crs A B C * crs A B C ∧
        ((0 < det O X S ∧ 0 < c) ∨ (det O X S < 0 ∧ c < 0)) := by
      by_cases a : 0 < crs A B C <;> by_cases b : 0 < det O X S
      · exact ⟨crs A B C, rfl, by grind⟩
      · exact ⟨-crs A B C, by grind, by grind⟩
      · exact ⟨-crs A B C, by grind, by grind⟩
      · exact ⟨crs A B C, rfl, by grind⟩
    let N := d2 B A
    let u := r * (X.x - O.x)
    let v := r * (X.y - O.y)
    let α := dot A B C * N⁻¹
    let β := c * N⁻¹
    let X' : Pt K := ⟨O.x + u, O.y + v⟩
    let Y : Pt K := ⟨O.x + (α * u - β * v), O.y + (α * v + β * u)⟩
    have hN : N * N⁻¹ = 1 := by have : N ≠ 0 := by grind
                                grind
    have huv : u * u + v * v = N := by
      show _ = d2 B A
      rw [← hr]; simp only [u, v, d2]; grind
    have hray : SameRay O X X' := (ray_iff hne.symm).mpr ⟨r, r0, rfl, rfl⟩
    have hdet : det O X Y = r * d2 O X * β := by simp only [det, Y, u, v, d2]; grind
    have p : 0 < r * d2 O X * N⁻¹ := mul_pos (mul_pos r0 (d2_pos hne)) (inv_pos n)
    have hside : (0 < det O X S ∧ 0 < det O X Y) ∨ (det O X S < 0 ∧ det O X Y < 0) := by
      have := pos_mul_iff (a := c) p
      have e : det O X Y = r * d2 O X * N⁻¹ * c := by rw [hdet]; simp only [β]; grind
      rw [e]; grind
    have ss := (sameSide_iff hne lO lX).mpr hside
    have tY : Tri X O Y := tri_of_off hne.symm lX lO ss.2.1
    refine ⟨Y, ss, A, B, C, X', O, Y, t, tY.ray hray, rfl, ang_ray hray Y, ?_, ?_, ?_⟩
    · have : d2 X' O = u * u + v * v := by simp only [d2, X']; grind
      rw [this, huv, d2_comm]
    · have e1 : d2 O Y = (α * α + β * β) * (u * u + v * v) := by simp only [d2, Y]; grind
      have e2 := lagrange A B C
      have e3 : (α * α + β * β) * N = (dot A B C * dot A B C + c * c) * N⁻¹ := by
        simp only [α, β]; grind
      rw [e1, huv, e3, hc2, e2]
      show d2 B C = N * d2 B C * N⁻¹
      grind
    · have e1 : d2 X' Y = (u * u + v * v) + (α * α + β * β) * (u * u + v * v)
          - 2 * α * (u * u + v * v) := by simp only [d2, X', Y]; grind
      have e2 := lagrange A B C
      have e3 : (α * α + β * β) * N = (dot A B C * dot A B C + c * c) * N⁻¹ := by
        simp only [α, β]; grind
      have e4 : 2 * α * N = 2 * dot A B C := by simp only [α]; grind
      have e5 : N * d2 B C * N⁻¹ = d2 B C := by grind
      rw [e1, huv, e3, hc2, e2, e4]
      show _ = N + N * d2 B C * N⁻¹ - _
      rw [e5]
      show _ = d2 B A + d2 B C - 2 * dot A B C
      unfold d2 dot; grind
  ang_unique {A B C O X Y Z l} t hne lO lX s h k := by
    have tY : Tri X O Y := tri_of_off hne.symm lX lO s.1
    have tZ : Tri X O Z := tri_of_off hne.symm lX lO s.2.1
    have c1 := ac_cosEq t tY h
    have c2 := ac_cosEq t tZ k
    have side := (sameSide_iff hne lO lX).mp s
    have dY : det O X Y = crs X O Y := by unfold det crs; grind
    have dZ : det O X Z = crs X O Z := by unfold det crs; grind
    rw [dY, dZ] at side
    have lY := lagrange X O Y
    have lZ := lagrange X O Z
    have nX := d2_pos hne
    have nY := d2_pos tY.ne.2.1
    have nZ := d2_pos tZ.ne.2.1
    have n1 := mul_pos (d2_pos t.ne.1.symm) (d2_pos t.ne.2.1)
    obtain ⟨a1, a2, a3⟩ := c1
    obtain ⟨b1, b2, b3⟩ := c2
    -- a = 內積、b = 外積；化成 (a_Y b_Z)² = (a_Z b_Y)²
    have key : dot X O Y * crs X O Z = dot X O Z * crs X O Y := by
      have hsq : (dot X O Y * crs X O Z) * (dot X O Y * crs X O Z)
          = (dot X O Z * crs X O Y) * (dot X O Z * crs X O Y) := by
        rw [← lY] at a1
        rw [← lZ] at b1
        generalize dot X O Y = p at *
        generalize dot X O Z = q at *
        generalize crs X O Y = y at *
        generalize crs X O Z = z at *
        generalize dot A B C = w at *
        generalize d2 B A * d2 B C = n at *
        have : n * (p * z * (p * z) - q * y * (q * y)) = 0 := by
          have e1 : p * p * n * (q * q + z * z) = w * w * (p * p + y * y) * (q * q + z * z) := by
            rw [← a1]
          have e2 : q * q * n * (p * p + y * y) = w * w * (q * q + z * z) * (p * p + y * y) := by
            rw [← b1]
          grind
        have := eq_zero_of_mul this (by grind)
        grind
      apply eq_of_sq_sign hsq
      · rcases side with ⟨i, j⟩ | ⟨i, j⟩
        · have r1 := pos_mul_iff (a := dot X O Y) j
          have r2 := pos_mul_iff (a := dot X O Z) i
          grind
        · have r1 := pos_mul_iff (k := -crs X O Z) (a := dot X O Y) (by grind)
          have r2 := pos_mul_iff (k := -crs X O Y) (a := dot X O Z) (by grind)
          grind
      · rcases side with ⟨i, j⟩ | ⟨i, j⟩
        · have r1 := pos_mul_iff (a := dot X O Y) j
          have r2 := pos_mul_iff (a := dot X O Z) i
          grind
        · have r1 := pos_mul_iff (k := -crs X O Z) (a := dot X O Y) (by grind)
          have r2 := pos_mul_iff (k := -crs X O Y) (a := dot X O Z) (by grind)
          grind
    have hy : crs X O Y ≠ 0 := by grind
    have hk : 0 < crs X O Z * (crs X O Y)⁻¹ := by
      rcases side with ⟨i, j⟩ | ⟨i, j⟩
      · exact mul_pos j (inv_pos i)
      · have := mul_pos (a := -crs X O Z) (b := (-crs X O Y)⁻¹) (by grind) (inv_pos (by grind))
        grind
    refine (ray_iff tY.ne.2.1.symm).mpr ⟨_, hk, ?_, ?_⟩
    · have : d2 O X * crs X O Y * (Z.x - O.x - crs X O Z * (crs X O Y)⁻¹ * (Y.x - O.x)) = 0 := by
        have e : d2 O X * crs X O Y * (Z.x - O.x - crs X O Z * (crs X O Y)⁻¹ * (Y.x - O.x))
            = d2 O X * (crs X O Y * (Z.x - O.x) - crs X O Z * (Y.x - O.x)) := by grind
        rw [e]; clear e
        unfold dot crs at key; unfold d2 crs; grind
      have := eq_zero_of_mul this (by have := eq_zero_of_mul (a := d2 O X) (b := crs X O Y); grind)
      grind
    · have : d2 O X * crs X O Y * (Z.y - O.y - crs X O Z * (crs X O Y)⁻¹ * (Y.y - O.y)) = 0 := by
        have e : d2 O X * crs X O Y * (Z.y - O.y - crs X O Z * (crs X O Y)⁻¹ * (Y.y - O.y))
            = d2 O X * (crs X O Y * (Z.y - O.y) - crs X O Z * (Y.y - O.y)) := by grind
        rw [e]; clear e
        unfold dot crs at key; unfold d2 crs; grind
      have := eq_zero_of_mul this (by have := eq_zero_of_mul (a := d2 O X) (b := crs X O Y); grind)
      grind
  ang_refl {A B C} t := ⟨A, B, C, A, B, C, t, t, rfl, rfl, rfl, rfl, rfl⟩
  sas_axiom {A B C A' B' C'} t t' h1 h2 h3 := by
    have h1 := sc_iff.mp h1
    have h2 := sc_iff.mp h2
    have s : Tri B A C := tri_perm t
    have s' : Tri B' A' C' := tri_perm t'
    have e := dot_eq s (ac_cosEq s s' h3) h1 h2
    refine ⟨A, B, C, A', B', C', t, t', rfl, rfl, h1, ?_, h2⟩
    unfold dot at e; unfold d2 at h1 h2 ⊢; grind

/-- **相容性定理**：K² 同時滿足公理組 I–IV。 -/
instance euclidean [HasSqrt K] : EuclideanPlane (Pt K) where
  playfair := playfair_model

end Hilbert.Model
