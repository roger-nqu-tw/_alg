import Hilbert.Axioms

/-!
# 公理組 I、II 的推論

從關聯與順序公理證出：線段稠密（定理 3）、共線三點必有一點居中（定理 4）、
四點的順序（定理 5）、任兩點間有無窮多點（定理 7）、
直線把平面分成兩側（定理 8），以及橫截定理（crossbar）。
-/

namespace Hilbert

universe u

/-! ## 關聯 -/

section Incidence
variable {P : Type u} [IncidencePlane P]

grind_pattern IncidencePlane.line_unique => On A l, On B l, On A m, On B m

/-- 定理 1：相異兩直線至多一個交點。 -/
theorem meet_unique {A B : P} {l m : Line P} (h : l ≠ m)
    (h1 : On A l) (h2 : On A m) (h3 : On B l) (h4 : On B m) : A = B := by grind

theorem exists_ne (A : P) : ∃ B : P, B ≠ A := by
  have ⟨X, Y, _, ⟨h, _⟩, _⟩ := IncidencePlane.three_points (P := P)
  by_cases e : X = A
  · exact ⟨Y, fun h' => h (e.trans h'.symm)⟩
  · exact ⟨X, e⟩

/-- 過任兩點（可以相同）都有直線。 -/
theorem line_through (A B : P) : ∃ l : Line P, On A l ∧ On B l := by
  by_cases h : A = B
  · have ⟨C, hC⟩ := exists_ne A
    have ⟨l, h1, h2⟩ := line_exists hC
    exact ⟨l, h2, h ▸ h2⟩
  · exact line_exists h

/-- 每條直線外都有點。 -/
theorem exists_off (l : Line P) : ∃ A : P, ¬ On A l := by
  have ⟨X, Y, Z, _, h⟩ := IncidencePlane.three_points (P := P)
  apply Classical.byContradiction
  intro hn
  have hn : ∀ A : P, On A l := by simpa using hn
  exact h ⟨l, hn X, hn Y, hn Z⟩

/-- 每條直線上，除了給定點之外還有別的點。 -/
theorem exists_on_ne (l : Line P) (A : P) : ∃ B : P, On B l ∧ B ≠ A := by
  have ⟨X, Y, h, h1, h2⟩ := IncidencePlane.two_points l
  by_cases e : X = A
  · exact ⟨Y, h2, fun h' => h (e.trans h'.symm)⟩
  · exact ⟨X, h1, e⟩

theorem Tri.ne {A B C : P} (h : Tri A B C) : A ≠ B ∧ B ≠ C ∧ A ≠ C := by
  refine ⟨?_, ?_, ?_⟩ <;> intro e <;> subst e
  · have ⟨l, a, b⟩ := line_through A C; exact h ⟨l, a, a, b⟩
  · have ⟨l, a, b⟩ := line_through A B; exact h ⟨l, a, b, b⟩
  · have ⟨l, a, b⟩ := line_through A B; exact h ⟨l, a, b, a⟩

theorem Tri.rot {A B C : P} (h : Tri A B C) : Tri B C A :=
  fun ⟨l, a, b, c⟩ => h ⟨l, c, a, b⟩
theorem Tri.swap {A B C : P} (h : Tri A B C) : Tri C B A :=
  fun ⟨l, a, b, c⟩ => h ⟨l, c, b, a⟩

/-- 三角形的頂點順序可以任意調換。 -/
macro "tri_perm " h:term : term => `(by
  have t := $h
  first
    | exact t | exact t.swap | exact t.rot | exact t.rot.rot
    | exact t.rot.swap | exact t.rot.rot.swap)

theorem Tri.off {A B C : P} (h : Tri A B C) {l : Line P} (a : On A l) (b : On B l) : ¬ On C l :=
  fun c => h ⟨l, a, b, c⟩

theorem tri_of_off {A B C : P} {l : Line P} (hne : A ≠ B) (a : On A l) (b : On B l)
    (c : ¬ On C l) : Tri A B C :=
  fun ⟨_, a', b', c'⟩ => c (line_unique hne a b a' b' ▸ c')

end Incidence

/-! ## 順序 -/

section Order
variable {P : Type u} [OrderedPlane P]

theorem btw_on {A B C : P} (h : Btw A B C) {l : Line P} :
    (On A l → On B l → On C l) ∧ (On A l → On C l → On B l) ∧ (On B l → On C l → On A l) := by
  have ⟨m, a, b, c⟩ := btw_col h
  have ⟨h1, h2, h3⟩ := btw_ne h
  refine ⟨fun x y => ?_, fun x y => ?_, fun x y => ?_⟩
  · exact line_unique h1 a b x y ▸ c
  · exact line_unique h3 a c x y ▸ b
  · exact line_unique h2 b c x y ▸ a

grind_pattern btw_on => Btw A B C, OrderedPlane.toIncidencePlane.On A l
grind_pattern btw_on => Btw A B C, OrderedPlane.toIncidencePlane.On B l
grind_pattern OrderedPlane.btw_ne => Btw A B C
grind_pattern OrderedPlane.btw_symm => Btw A B C
grind_pattern OrderedPlane.btw_not => Btw A B C

/-- 定理 3：相異兩點之間必有點。 -/
theorem btw_dense {A C : P} (h : A ≠ C) : ∃ B, Btw A B C := by
  have ⟨m, hA, hC⟩ := line_exists h
  have ⟨E, hE⟩ := exists_off m
  have ⟨F, hF⟩ := btw_extend (A := A) (B := E) (by grind)
  have ⟨G, hG⟩ := btw_extend (A := F) (B := C) (by grind)
  have ⟨g, gE, gG⟩ := line_through E G
  have ⟨k, kF, kC⟩ := line_through F C
  have hAg : ¬ On A g := by grind
  have hFg : ¬ On F g := by grind
  have hCg : ¬ On C g := by grind
  have hFm : ¬ On F m := by grind
  have ⟨X, hX, h'⟩ := pasch (A := A) (B := F) (C := C) (l := g)
    (fun ⟨l, a, b, c⟩ => hFm (line_unique h a c hA hC ▸ b)) hAg hFg hCg hF gE
  rcases h' with h' | h'
  · exact ⟨X, h'⟩
  · have : X = G := by grind
    grind

/-- 定理 4：共線的相異三點中，必有一點在另兩點之間。 -/
theorem btw_total {A B C : P} (hc : Col A B C) (h1 : A ≠ B) (h2 : B ≠ C) (h3 : A ≠ C) :
    Btw A B C ∨ Btw B A C ∨ Btw A C B := by
  apply Classical.byContradiction
  intro hn
  have ⟨hn1, hn2, hn3⟩ : ¬ Btw A B C ∧ ¬ Btw B A C ∧ ¬ Btw A C B := by grind
  have ⟨m, mA, mB, mC⟩ := hc
  have ⟨D, hD⟩ := exists_off m
  have ⟨G, hG⟩ := btw_extend (A := B) (B := D) (by grind)
  have ⟨a, aA, aD⟩ := line_through A D
  have ⟨c, cC, cD⟩ := line_through C D
  have ⟨b, bB, bD⟩ := line_through B D
  have bG : On G b := (btw_on hG).1 bB bD
  have hGm : ¬ On G m := by grind
  have aB : ¬ On B a := by grind
  have aC : ¬ On C a := by grind
  have aG : ¬ On G a := by grind
  have cA : ¬ On A c := by grind
  have cB : ¬ On B c := by grind
  have cG : ¬ On G c := by grind
  have bA : ¬ On A b := by grind
  have bC : ¬ On C b := by grind
  -- 直線 AD 交 GC 於 E
  have ⟨E, aE, hE⟩ := pasch (C := C) (tri_of_off (by grind) bB bG bC) aB aG aC hG aD
  have ⟨g, gG, gC⟩ := line_through G C
  have hE : Btw G E C := by
    rcases hE with hE | hE
    · have : E = A := by grind
      grind
    · exact hE
  -- 直線 CD 交 GA 於 F
  have ⟨F, cF, hF⟩ := pasch (C := A) (tri_of_off (by grind) bB bG bA) cB cG cA hG cD
  have hF : Btw G F A := by
    rcases hF with hF | hF
    · have : F = C := by grind
      grind
    · exact hF
  have gE : On E g := (btw_on hE).2.1 gG gC
  have gA : ¬ On A g := by grind
  -- 直線 CF 交 AE 於 D
  have ⟨X, cX, hX⟩ := pasch (A := G) (B := A) (C := E) (l := c)
    (fun ⟨l, x, y, z⟩ => gA (line_unique (by grind) x z gG gE ▸ y)) cG cA (by grind) hF cF
  have hX : Btw A D E := by
    rcases hX with hX | hX
    · have : X = C := by grind
      grind
    · have aX : On X a := (btw_on hX).2.1 aA aE
      have : X = D := meet_unique (l := a) (m := c) (by grind) aX cX aD cD
      grind
  -- 直線 BD 交 AC 於 B
  have ⟨Y, bY, hY⟩ := pasch (A := A) (B := E) (C := C) (l := b)
    (fun ⟨l, x, y, z⟩ => gA (line_unique (by grind) y z gE gC ▸ x)) bA (by grind) bC hX bD
  rcases hY with hY | hY
  · have : Y = B := meet_unique (l := b) (m := m) (fun e => bA (e ▸ mA)) bY
      ((btw_on hY).2.1 mA mC) bB mB
    grind
  · have : Y = G := meet_unique (l := b) (m := g) (fun e => bC (e ▸ gC)) bY
      ((btw_on hY).2.1 gE gC) bG gG
    grind

/-! ### 直線把平面分成兩側 -/

theorem Meets.symm {l : Line P} {A B : P} : Meets l A B → Meets l B A :=
  fun ⟨X, h, k⟩ => ⟨X, h, btw_symm k⟩

theorem meets_comm {l : Line P} {A B : P} : Meets l A B ↔ Meets l B A := ⟨.symm, .symm⟩

theorem not_meets_self {l : Line P} {A : P} : ¬ Meets l A A :=
  fun ⟨_, _, h⟩ => (btw_ne h).2.2 rfl

theorem three_sides_aux {A B C D E F : P} (h : Tri A B C) (hD : Btw B D C) (hE : Btw A E C)
    (hF : Btw A F B) : ¬ Btw E D F := by
  intro hb
  have ⟨n, nB, nC⟩ := line_through B C
  have ⟨p, pA, pB⟩ := line_through A B
  have ⟨q, qA, qC⟩ := line_through A C
  have nD : On D n := (btw_on hD).2.1 nB nC
  have pF : On F p := (btw_on hF).2.1 pA pB
  have qE : On E q := (btw_on hE).2.1 qA qC
  have nA : ¬ On A n := fun a => h ⟨n, a, nB, nC⟩
  have pC : ¬ On C p := h.off pA pB
  have qB : ¬ On B q := fun b => h ⟨q, qA, b, qC⟩
  have ⟨h1, h2, h3⟩ := btw_ne hD
  have ⟨h4, h5, h6⟩ := btw_ne hE
  have ⟨h7, h8, h9⟩ := btw_ne hF
  have nE : ¬ On E n := fun e => nA ((btw_on hE).2.2 e nC)
  have nF : ¬ On F n := fun e => nA ((btw_on hF).2.2 e nB)
  have qF : ¬ On F q := fun e => qB ((btw_on hF).1 qA e)
  have t : Tri E F A := tri_perm (tri_of_off (Ne.symm h4) qE qA qF)
  have ⟨X, nX, hX⟩ := pasch t nE nF nA hb nD
  rcases hX with hX | hX
  · have : X = C := meet_unique (l := n) (m := q) (fun e => nA (e ▸ qA)) nX
      ((btw_on hX).2.1 qE qA) nC qC
    subst this
    exact btw_not hE (btw_symm hX)
  · have : X = B := meet_unique (l := n) (m := p) (fun e => nA (e ▸ pA)) nX
      ((btw_on hX).2.1 pF pA) nB pB
    subst this
    exact btw_not hF (btw_symm hX)

/-- 一條直線不能同時穿過三角形的三邊。 -/
theorem not_three_sides {A B C : P} {l : Line P} (h : Tri A B C)
    (h1 : Meets l A B) (h2 : Meets l B C) (h3 : Meets l A C) : False := by
  have ⟨F, lF, hF⟩ := h1
  have ⟨D, lD, hD⟩ := h2
  have ⟨E, lE, hE⟩ := h3
  have ⟨n, nB, nC⟩ := line_through B C
  have ⟨p, pA, pB⟩ := line_through A B
  have ⟨q, qA, qC⟩ := line_through A C
  have nD : On D n := (btw_on hD).2.1 nB nC
  have pF : On F p := (btw_on hF).2.1 pA pB
  have qE : On E q := (btw_on hE).2.1 qA qC
  have nA : ¬ On A n := fun a => h ⟨n, a, nB, nC⟩
  have pC : ¬ On C p := h.off pA pB
  have hDE : D ≠ E := by
    intro e; subst e
    have := meet_unique (l := n) (m := q) (fun e => nA (e ▸ qA)) nD qE nC qC
    exact (btw_ne hD).2.1 this
  have hDF : D ≠ F := by
    intro e; subst e
    have := meet_unique (l := n) (m := p) (fun e => nA (e ▸ pA)) nD pF nB pB
    exact (btw_ne hD).1 this.symm
  have hEF : E ≠ F := by
    intro e; subst e
    have := meet_unique (l := q) (m := p) (fun e => pC (e ▸ qC)) qE pF qA pA
    exact (btw_ne hE).1 this.symm
  rcases btw_total ⟨l, lE, lD, lF⟩ hDE.symm hDF hEF with hb | hb | hb
  · exact three_sides_aux h hD hE hF hb
  · -- E 在 D、F 之間
    exact three_sides_aux (A := B) (B := A) (C := C) (tri_perm h) hE hD (btw_symm hF) hb
  · -- F 在 E、D 之間
    exact three_sides_aux (A := C) (B := A) (C := B) (tri_perm h) hF (btw_symm hD) (btw_symm hE)
      (btw_symm hb)

/-- 三角形情形的奇偶律：三邊中被 l 穿過的邊數必為 0 或 2。 -/
theorem tri_parity {A B C : P} {l : Line P} (h : Tri A B C) (hA : ¬ On A l) (hB : ¬ On B l)
    (hC : ¬ On C l) : Meets l A C ↔ (Meets l A B ↔ ¬ Meets l B C) := by
  have p1 : Meets l A B → Meets l A C ∨ Meets l B C := by
    intro ⟨D, lD, hD⟩
    have ⟨E, lE, hE⟩ := pasch h hA hB hC hD lD
    exact hE.imp (⟨E, lE, ·⟩) (⟨E, lE, ·⟩)
  have p2 : Meets l B C → Meets l B A ∨ Meets l C A := by
    intro ⟨D, lD, hD⟩
    have ⟨E, lE, hE⟩ := pasch h.rot hB hC hA hD lD
    exact hE.imp (⟨E, lE, ·⟩) (⟨E, lE, ·⟩)
  have p3 : Meets l C A → Meets l C B ∨ Meets l A B := by
    intro ⟨D, lD, hD⟩
    have ⟨E, lE, hE⟩ := pasch h.rot.rot hC hA hB hD lD
    exact hE.imp (⟨E, lE, ·⟩) (⟨E, lE, ·⟩)
  have p4 := not_three_sides (l := l) h
  rw [meets_comm (A := C) (B := A)] at p2 p3
  rw [meets_comm (A := B) (B := A)] at p2
  rw [meets_comm (A := C) (B := B)] at p3
  grind

/-- 定理 8 的核心：奇偶律對任意三點成立（不論是否共線、是否相異）。 -/
theorem parity {A B C : P} {l : Line P} (hA : ¬ On A l) (hB : ¬ On B l) (hC : ¬ On C l) :
    Meets l A C ↔ (Meets l A B ↔ ¬ Meets l B C) := by
  by_cases h : Tri A B C
  · exact tri_parity h hA hB hC
  have ⟨m, mA, mB, mC⟩ : Col A B C := Classical.not_not.mp h
  -- 取一個既不在 m 上也不在 l 上的點 E
  have ⟨E, mE, lE⟩ : ∃ E, ¬ On E m ∧ ¬ On E l := by
    have ⟨D, lD, mD⟩ : ∃ D, On D l ∧ ¬ On D m := by
      have ⟨X, Y, hXY, hX, hY⟩ := IncidencePlane.two_points l
      by_cases hx : On X m
      · refine ⟨Y, hY, fun hy => hA ?_⟩
        exact line_unique hXY hx hy hX hY ▸ mA
      · exact ⟨X, hX, hx⟩
    have ⟨E, hE⟩ := btw_extend (A := D) (B := A) fun e => mD (e ▸ mA)
    exact ⟨E, fun e => mD ((btw_on hE).2.2 mA e), fun e => hA ((btw_on hE).2.1 lD e)⟩
  -- 對同在 m 上的任兩點，經由 E 使用三角形情形
  have key : ∀ {X Y : P}, On X m → On Y m → ¬ On X l → ¬ On Y l →
      (Meets l X Y ↔ (Meets l X E ↔ ¬ Meets l Y E)) := by
    intro X Y mX mY lX lY
    by_cases e : X = Y
    · subst e
      have := not_meets_self (l := l) (A := X)
      grind
    · have := tri_parity (l := l) (tri_of_off e mX mY mE) lX lY lE
      grind
  have k1 := key mA mB hA hB
  have k2 := key mB mC hB hC
  have k3 := key mA mC hA hC
  grind

theorem SameSide.refl {l : Line P} {A : P} (h : ¬ On A l) : SameSide l A A :=
  ⟨h, h, not_meets_self⟩
theorem SameSide.symm {l : Line P} {A B : P} (h : SameSide l A B) : SameSide l B A :=
  ⟨h.2.1, h.1, fun m => h.2.2 m.symm⟩
theorem OppSide.symm {l : Line P} {A B : P} (h : OppSide l A B) : OppSide l B A :=
  ⟨h.2.1, h.1, h.2.2.symm⟩

/-- 定理 8（平面分割）：同側是遞移的。 -/
theorem SameSide.trans {l : Line P} {A B C : P} (h : SameSide l A B) (k : SameSide l B C) :
    SameSide l A C := by
  have := parity h.1 h.2.1 k.2.1
  exact ⟨h.1, k.2.1, by grind [SameSide]⟩

theorem OppSide.trans {l : Line P} {A B C : P} (h : OppSide l A B) (k : OppSide l B C) :
    SameSide l A C := by
  have := parity h.1 h.2.1 k.2.1
  exact ⟨h.1, k.2.1, by grind [OppSide]⟩

theorem SameSide.trans_opp {l : Line P} {A B C : P} (h : SameSide l A B) (k : OppSide l B C) :
    OppSide l A C := by
  have := parity h.1 h.2.1 k.2.1
  exact ⟨h.1, k.2.1, by grind [OppSide, SameSide]⟩

theorem OppSide.trans_same {l : Line P} {A B C : P} (h : OppSide l A B) (k : SameSide l B C) :
    OppSide l A C := (k.symm.trans_opp h.symm).symm

/-- 不在 l 上的兩點，不是同側就是異側。 -/
theorem side_cases {l : Line P} {A B : P} (hA : ¬ On A l) (hB : ¬ On B l) :
    SameSide l A B ∨ OppSide l A B := by
  by_cases h : Meets l A B
  · exact .inr ⟨hA, hB, h⟩
  · exact .inl ⟨hA, hB, h⟩

theorem SameSide.not_opp {l : Line P} {A B : P} (h : SameSide l A B) : ¬ OppSide l A B :=
  fun k => h.2.2 k.2.2

/-! ### 直線上的順序 -/

/-- 過直線上一點 X 可取另一條直線；l 是否穿過 PQ 就等於 X 是否介於 P、Q。 -/
theorem meets_iff_btw {l m : Line P} {X A B : P} (hne : l ≠ m) (lX : On X l) (mX : On X m)
    (mA : On A m) (mB : On B m) : Meets l A B ↔ Btw A X B := by
  constructor
  · intro ⟨Y, lY, h⟩
    have : Y = X := meet_unique hne lY ((btw_on h).2.1 mA mB) lX mX
    exact this ▸ h
  · exact fun h => ⟨X, lX, h⟩

/-- 直線上的奇偶律。 -/
theorem btw_parity {m : Line P} {X A B C : P} (mX : On X m) (mA : On A m) (mB : On B m)
    (mC : On C m) (hA : A ≠ X) (hB : B ≠ X) (hC : C ≠ X) :
    Btw A X C ↔ (Btw A X B ↔ ¬ Btw B X C) := by
  have ⟨D, hD⟩ := exists_off m
  have ⟨l, lX, lD⟩ := line_through X D
  have hne : l ≠ m := fun e => hD (e ▸ lD)
  have off : ∀ {Y : P}, On Y m → Y ≠ X → ¬ On Y l := fun mY hY lY =>
    hY (meet_unique hne lY mY lX mX)
  have := parity (off mA hA) (off mB hB) (off mC hC)
  simpa only [meets_iff_btw hne lX mX mA mB, meets_iff_btw hne lX mX mB mC,
    meets_iff_btw hne lX mX mA mC] using this

/-- 定理 5 之一：A–B–C 且 B–C–D，則四點依序排列。 -/
theorem btw_chain {A B C D : P} (h : Btw A B C) (k : Btw B C D) : Btw A B D ∧ Btw A C D := by
  have ⟨m, mA, mB, mC⟩ := btw_col h
  have mD := (btw_on k).1 mB mC
  have ⟨a1, a2, a3⟩ := btw_ne h
  have ⟨b1, b2, b3⟩ := btw_ne k
  have h1 := btw_parity mB mA mC mD a1 a2.symm b3.symm
  have h2 : ¬ Btw C B D := fun x => btw_not (btw_symm k) (btw_symm x)
  have h3 : Btw A B D := by grind
  have h4 := btw_parity mC mA mB mD a3 b1 b2.symm
  have h5 : ¬ Btw A C B := btw_not h
  exact ⟨h3, by grind⟩

/-- 定理 5 之二：A–B–D 且 B–C–D，則四點依序排列。 -/
theorem btw_inner {A B C D : P} (h : Btw A B D) (k : Btw B C D) : Btw A B C ∧ Btw A C D := by
  have ⟨m, mA, mB, mD⟩ := btw_col h
  have mC := (btw_on k).2.1 mB mD
  have ⟨a1, a2, a3⟩ := btw_ne h
  have ⟨b1, b2, b3⟩ := btw_ne k
  have h1 := btw_parity mB mA mD mC a1 a2.symm b1.symm
  have h2 : ¬ Btw D B C := fun x => btw_not (btw_symm k) x
  have h3 : Btw A B C := by grind
  exact ⟨h3, (btw_chain h3 k).2⟩

/-- 定理 7：任兩點之間有無窮多點（避開任何有限集合仍找得到）。 -/
theorem btw_infinite {A B : P} (h : A ≠ B) (S : List P) : ∃ X, Btw A X B ∧ X ∉ S := by
  -- 縮短線段，使 AC 之間沒有 S 的點
  have key : ∃ C, (Btw A C B) ∧ ∀ X, Btw A X C → X ∉ S := by
    induction S with
    | nil => have ⟨C, hC⟩ := btw_dense h; exact ⟨C, hC, by simp⟩
    | cons s S ih =>
      have ⟨C, hC, hS⟩ := ih
      by_cases hs : Btw A s C
      · refine ⟨s, btw_symm (btw_inner (btw_symm hC) (btw_symm hs)).2, fun X hX => ?_⟩
        have h1 : Btw A X C := btw_symm (btw_inner (btw_symm hs) (btw_symm hX)).2
        simpa using ⟨(btw_ne hX).2.1, hS X h1⟩
      · refine ⟨C, hC, fun X hX => ?_⟩
        have : X ≠ s := fun e => hs (e ▸ hX)
        simpa using ⟨this, hS X hX⟩
  have ⟨C, hC, hS⟩ := key
  have ⟨X, hX⟩ := btw_dense (btw_ne hC).1
  exact ⟨X, btw_symm (btw_inner (btw_symm hC) (btw_symm hX)).2, hS X hX⟩

/-! ### 射線 -/

theorem SameRay.refl {O A : P} (h : A ≠ O) : SameRay O A A :=
  have ⟨l, a, b⟩ := line_through O A
  ⟨h, h, ⟨l, a, b, b⟩, fun k => (btw_ne k).2.2 rfl⟩

theorem SameRay.symm {O A B : P} (h : SameRay O A B) : SameRay O B A :=
  have ⟨l, a, b, c⟩ := h.2.2.1
  ⟨h.2.1, h.1, ⟨l, a, c, b⟩, fun k => h.2.2.2 (btw_symm k)⟩

theorem SameRay.on {O A B : P} (h : SameRay O A B) {l : Line P} (a : On O l) (b : On A l) :
    On B l :=
  have ⟨_, a', b', c'⟩ := h.2.2.1
  line_unique h.1.symm a' b' a b ▸ c'

theorem SameRay.trans {O A B C : P} (h : SameRay O A B) (k : SameRay O B C) : SameRay O A C := by
  have ⟨l, a, b, c⟩ := h.2.2.1
  have d := k.on a c
  have := btw_parity a b c d h.1 h.2.1 k.2.1
  have h1 := h.2.2.2
  have h2 := k.2.2.2
  exact ⟨h.1, k.2.1, ⟨l, a, b, d⟩, by grind⟩

theorem sameRay_of_btw {O A B : P} (h : Btw O A B) : SameRay O A B :=
  have ⟨h1, _, h3⟩ := btw_ne h
  ⟨h1.symm, h3.symm, btw_col h, fun k => btw_not (btw_symm k) (btw_symm h)⟩

/-- 同一射線上的兩點：相同，或其中一點較近。 -/
theorem SameRay.cases {O A B : P} (h : SameRay O A B) : A = B ∨ Btw O A B ∨ Btw O B A := by
  by_cases e : A = B
  · exact .inl e
  · rcases btw_total h.2.2.1 h.1.symm e h.2.1.symm with k | k | k
    · exact .inr (.inl k)
    · exact absurd k h.2.2.2
    · exact .inr (.inr k)

/-- 端點在 l 上的射線，整條（端點除外）在 l 的同一側。 -/
theorem SameRay.sameSide {O A B : P} (h : SameRay O A B) {l : Line P} (lO : On O l)
    (lA : ¬ On A l) : SameSide l A B := by
  have ⟨m, mO, mA, mB⟩ := h.2.2.1
  have hne : l ≠ m := fun e => lA (e ▸ mA)
  refine ⟨lA, fun lB => h.2.1 (meet_unique hne lB mB lO mO), fun k => h.2.2.2 ?_⟩
  exact (meets_iff_btw hne lO mO mA mB).mp k

/-- 端點兩邊的點在異側。 -/
theorem oppSide_of_btw {A O B : P} (h : Btw A O B) {l : Line P} (lO : On O l) (lA : ¬ On A l) :
    OppSide l A B :=
  ⟨lA, fun lB => lA ((btw_on h).2.2 lO lB), ⟨O, lO, h⟩⟩

/-- 反過來：與 O 共線的兩點，若在過 O 的直線同側，則在同一射線上。 -/
theorem sameRay_of_sameSide {O A B : P} {l : Line P} (lO : On O l) (hc : Col O A B)
    (h : SameSide l A B) : SameRay O A B :=
  ⟨fun e => h.1 (e ▸ lO), fun e => h.2.1 (e ▸ lO), hc, fun k => h.2.2 ⟨O, lO, k⟩⟩

/-- 換成同一射線上的點，仍是三角形。 -/
theorem Tri.ray {A B C A' : P} (h : Tri A B C) (r : SameRay B A A') : Tri A' B C := by
  have ⟨l, a, b⟩ := line_through A B
  exact tri_of_off r.2.1 (r.on b a) b (h.off a b)

theorem Tri.ray' {A B C C' : P} (h : Tri A B C) (r : SameRay B C C') : Tri A B C' :=
  (h.swap.ray r).swap

/-- 延長線上的點構成鄰補角的三角形。 -/
theorem Tri.ext {A B C D : P} (h : Tri A B C) (k : Btw A B D) : Tri C B D := by
  have ⟨l, a, b⟩ := line_through A B
  exact tri_perm (tri_of_off (btw_ne k).2.1 b ((btw_on k).1 a b) (h.off a b))

omit [OrderedPlane P] in
/-- 線段與角與寫法無關：這些在本架構中是定理。 -/
theorem seg_comm (A B : P) : seg A B = seg B A := by
  funext X; exact propext Or.comm

theorem ang_comm (A B C : P) : ang A B C = ang C B A := by
  funext X; exact propext Or.comm

theorem ang_ray {A B A' : P} (r : SameRay B A A') (C : P) : ang A B C = ang A' B C := by
  funext X
  exact propext ⟨Or.imp_left r.symm.trans, Or.imp_left r.trans⟩

/-! ### 角的內部與橫截定理 -/

/-- D 在角 ∠BAC 的內部。 -/
def Inside (D B A C : P) : Prop :=
  ∃ l m : Line P, On A l ∧ On B l ∧ On A m ∧ On C m ∧ SameSide l C D ∧ SameSide m B D

/-- **橫截定理**：角內部的射線 AD 必交線段 BC。 -/
theorem crossbar {A B C D : P} (h : Tri B A C) (hD : Inside D B A C) :
    ∃ X, Btw B X C ∧ SameRay A D X := by
  have ⟨l, m, lA, lB, mA, mC, hl, hm⟩ := hD
  have ⟨n, nA, nD⟩ := line_through A D
  have ⟨E, hE⟩ := btw_extend (A := C) (B := A) h.ne.2.1.symm
  have nl : n ≠ l := fun e => hl.2.1 (e ▸ nD)
  have nm : n ≠ m := fun e => hm.2.1 (e ▸ nD)
  have nB : ¬ On B n := fun b => h.ne.1 (meet_unique nl b lB nA lA)
  have nC : ¬ On C n := fun c => h.ne.2.1 (meet_unique nm nA mA c mC)
  have hCE : OppSide n C E := oppSide_of_btw hE nA nC
  have mE : On E m := (btw_on hE).1 mC mA
  -- B 與 E 在 AD 同側：否則交點既在 D 側又在對側
  have hBE : SameSide n B E := by
    rcases side_cases nB hCE.2.1 with k | ⟨_, _, X, nX, hX⟩
    · exact k
    · exfalso
      have mX : SameSide m B X := by
        have : SameRay E X B := sameRay_of_btw (btw_symm hX)
        exact (this.symm.sameSide mE hm.1)
      have lE : ¬ On E l := fun e => hl.1 ((btw_on hE).2.2 lA e)
      have lX : SameSide l E X := (sameRay_of_btw hX).symm.sameSide lB lE
      have hr : SameRay A D X :=
        sameRay_of_sameSide mA ⟨n, nA, nD, nX⟩ (hm.symm.trans mX)
      have h1 : SameSide l D X := hr.sameSide lA hl.2.1
      have h2 : OppSide l C E := oppSide_of_btw hE lA hl.1
      exact ((hl.trans h1).trans lX.symm).not_opp h2
  have ⟨_, _, X, nX, hX⟩ := hBE.trans_opp hCE.symm
  refine ⟨X, hX, sameRay_of_sameSide mA ⟨n, nA, nD, nX⟩ ?_⟩
  exact hm.symm.trans ((sameRay_of_btw (btw_symm hX)).symm.sameSide mC hm.1)

/-- 反之，線段 BC 上的點都在角 ∠BAC 內部。 -/
theorem inside_of_btw {A B C X : P} (h : Tri B A C) (hX : Btw B X C) : Inside X B A C := by
  have ⟨l, lB, lA⟩ := line_through B A
  have ⟨m, mA, mC⟩ := line_through A C
  have lC := h.off lB lA
  have mB : ¬ On B m := fun b => h ⟨m, b, mA, mC⟩
  exact ⟨l, m, lA, lB, mA, mC, (sameRay_of_btw hX).symm.sameSide lB lC,
    (sameRay_of_btw (btw_symm hX)).symm.sameSide mC mB⟩

end Order
end Hilbert
