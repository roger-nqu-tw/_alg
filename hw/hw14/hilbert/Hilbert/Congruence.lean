import Hilbert.Order

/-!
# 公理組 III 的推論（絕對幾何，不用平行公理）

順序依 Hilbert 原書。特別注意：角全等的對稱性與遞移性在這裡是**定理**
（原書定理 19，由 SSS 推出），不是公理。
-/

namespace Hilbert

universe u

variable {P : Type u} [HilbertPlane P]

/-! ## 線段全等 -/

theorem SCong.refl {A B : P} (h : A ≠ B) : SCong A B A B :=
  have ⟨_, r, h1⟩ := HilbertPlane.seg_transport h h
  ⟨h, h, HilbertPlane.seg_common h h r.2.1.symm h1 h1⟩

theorem SCong.symm {A B C D : P} (h : SCong A B C D) : SCong C D A B :=
  ⟨h.2.1, h.1, HilbertPlane.seg_common h.2.1 h.1 h.2.1 (SCong.refl h.2.1).2.2 h.2.2⟩

theorem SCong.trans {A B C D E F : P} (h : SCong A B C D) (k : SCong C D E F) : SCong A B E F :=
  ⟨h.1, k.2.1, HilbertPlane.seg_common h.1 k.2.1 h.2.1 h.2.2 k.symm.2.2⟩

/-- AB ≅ CD 則 BA ≅ CD：由線段的定義直接得到。 -/
theorem SCong.left {A B C D : P} (h : SCong A B C D) : SCong B A C D :=
  ⟨h.1.symm, h.2.1, seg_comm A B ▸ h.2.2⟩
theorem SCong.right {A B C D : P} (h : SCong A B C D) : SCong A B D C :=
  ⟨h.1, h.2.1.symm, seg_comm C D ▸ h.2.2⟩
theorem SCong.both {A B C D : P} (h : SCong A B C D) : SCong B A D C := h.left.right

theorem SCong.add {A B C A' B' C' : P} (b : Btw A B C) (b' : Btw A' B' C')
    (h : SCong A B A' B') (k : SCong B C B' C') : SCong A C A' C' :=
  ⟨(btw_ne b).2.2, (btw_ne b').2.2, HilbertPlane.seg_add b b' h.2.2 k.2.2⟩

theorem seg_transport {A B O X : P} (h : A ≠ B) (k : O ≠ X) :
    ∃ Y, SameRay O X Y ∧ SCong A B O Y :=
  have ⟨Y, r, c⟩ := HilbertPlane.seg_transport h k
  ⟨Y, r, h, r.2.1.symm, c⟩

/-! ## 角全等的基本操作 -/

theorem ACong.refl {A B C : P} (h : Tri A B C) : ACong A B C A B C :=
  ⟨h, h, HilbertPlane.ang_refl h⟩
theorem ACong.left {A B C D E F : P} (h : ACong A B C D E F) : ACong C B A D E F :=
  ⟨h.1.swap, h.2.1, ang_comm A B C ▸ h.2.2⟩
theorem ACong.right {A B C D E F : P} (h : ACong A B C D E F) : ACong A B C F E D :=
  ⟨h.1, h.2.1.swap, ang_comm D E F ▸ h.2.2⟩
theorem ACong.both {A B C D E F : P} (h : ACong A B C D E F) : ACong C B A F E D := h.left.right

/-- 把四條邊上的點換成同一射線上的其他點。 -/
theorem ACong.ray1 {A B C D E F X : P} (h : ACong A B C D E F) (r : SameRay B A X) :
    ACong X B C D E F := ⟨h.1.ray r, h.2.1, ang_ray r C ▸ h.2.2⟩
theorem ACong.ray2 {A B C D E F X : P} (h : ACong A B C D E F) (r : SameRay B C X) :
    ACong A B X D E F := (h.left.ray1 r).left
theorem ACong.ray3 {A B C D E F X : P} (h : ACong A B C D E F) (r : SameRay E D X) :
    ACong A B C X E F := ⟨h.1, h.2.1.ray r, ang_ray r F ▸ h.2.2⟩
theorem ACong.ray4 {A B C D E F X : P} (h : ACong A B C D E F) (r : SameRay E F X) :
    ACong A B C D E X := (h.right.ray3 r).right

theorem ang_transport {A B C O X S : P} {l : Line P} (h : Tri A B C) (hne : O ≠ X) (lO : On O l)
    (lX : On X l) (lS : ¬ On S l) : ∃ Y, SameSide l S Y ∧ ACong A B C X O Y :=
  have ⟨Y, s, c⟩ := HilbertPlane.ang_transport h hne lO lX lS
  ⟨Y, s, h, tri_of_off hne.symm lX lO s.2.1, c⟩

theorem ang_unique {A B C O X Y Z : P} {l : Line P} (lO : On O l) (lX : On X l)
    (s : SameSide l Y Z) (h : ACong A B C X O Y) (k : ACong A B C X O Z) : SameRay O Y Z :=
  HilbertPlane.ang_unique h.1 h.2.1.ne.1.symm lO lX s h.2.2 k.2.2

/-- 從兩個頂點看出去都在同一射線上的兩點是同一點。 -/
theorem ray_meet {A B C D : P} (h : Tri A B C) (r : SameRay A C D) (s : SameRay B C D) : C = D := by
  have ⟨p, pA, pC⟩ := line_through A C
  have ⟨q, qB, qC⟩ := line_through B C
  exact meet_unique (l := p) (m := q) (fun e => h ⟨p, pA, e ▸ qB, pC⟩) pC qC (r.on pA pC)
    (s.on qB qC)

/-! ## 線段截取的唯一性（Hilbert 由 III.4、III.5 推出） -/

theorem seg_unique {A B O Y Z : P} (r : SameRay O Y Z) (h : SCong A B O Y) (k : SCong A B O Z) :
    Y = Z := by
  have ⟨l, lO, lY, lZ⟩ := r.2.2.1
  have ⟨C, hC⟩ := exists_off l
  have t1 : Tri O C Y := tri_perm (tri_of_off h.2.1 lO lY hC)
  have t2 : Tri O C Z := tri_perm (tri_of_off k.2.1 lO lZ hC)
  have a : ACong C O Y C O Z := (ACong.refl (tri_perm t1)).ray4 r
  have c : ACong O C Y O C Z :=
    ⟨t1, t2, HilbertPlane.sas_axiom t1 t2 (SCong.refl t1.ne.1).2.2 (h.symm.trans k).2.2 a.2.2⟩
  have ⟨m, mO, mC⟩ := line_through O C
  have mY := t1.off mO mC
  have r' := ang_unique mC mO (r.sameSide mO mY) (ACong.refl t1) c
  exact ray_meet t1 r r'

/-! ## 三角形全等：SAS、ASA、等腰三角形 -/

theorem TriCong.symm_of {A B C A' B' C' : P} (h : TriCong A B C A' B' C') :
    TriCong A C B A' C' B' :=
  ⟨h.ca.both, h.bc.both, h.ab.both, h.a.both, h.c.both, h.b.both⟩

theorem TriCong.rot {A B C A' B' C' : P} (h : TriCong A B C A' B' C') :
    TriCong B C A B' C' A' := ⟨h.bc, h.ca, h.ab, h.b, h.c, h.a⟩

/-- 定理 12（SAS）：兩邊夾一角全等，則三角形全等（包含第三邊）。 -/
theorem sas {A B C A' B' C' : P} (h1 : SCong A B A' B') (h2 : SCong A C A' C')
    (h3 : ACong B A C B' A' C') : TriCong A B C A' B' C' := by
  have t : Tri A B C := tri_perm h3.1
  have t' : Tri A' B' C' := tri_perm h3.2.1
  have hb : ACong A B C A' B' C' :=
    ⟨t, t', HilbertPlane.sas_axiom t t' h1.2.2 h2.2.2 h3.2.2⟩
  have hc : ACong A C B A' C' B' :=
    have s : Tri A C B := tri_perm t
    have s' : Tri A' C' B' := tri_perm t'
    ⟨s, s', HilbertPlane.sas_axiom s s' h2.2.2 h1.2.2 h3.both.2.2⟩
  -- 第三邊：在射線 B'C' 上截 BD' ≅ BC，再用唯一性證 D' = C'
  have ⟨D, r, hD⟩ := seg_transport t.ne.2.1 t'.ne.2.1
  have u' : Tri B' A' D := tri_perm (t'.ray' r)
  have u : Tri B A C := h3.1
  have e : ACong B A C B' A' D :=
    ⟨u, u', HilbertPlane.sas_axiom u u' h1.both.2.2 hD.2.2 (hb.ray4 r).2.2⟩
  have ⟨l, lA, lB⟩ := line_through A' B'
  have r' := ang_unique lA lB (r.sameSide lB (t'.off lA lB)) h3 e
  have : C' = D := ray_meet t' r' r
  subst this
  exact ⟨h1, hD, h2.both, h3.both, hb, hc.both⟩

/-- 定理 11：等腰三角形兩底角相等。 -/
theorem isosceles {O A B : P} (t : Tri O A B) (h : SCong O A O B) : ACong O A B O B A :=
  (sas h h.symm (ACong.refl (tri_perm t)).right).b

/-- 定理 13（ASA）。 -/
theorem asa {A B C A' B' C' : P} (h1 : SCong A B A' B') (h2 : ACong B A C B' A' C')
    (h3 : ACong A B C A' B' C') : TriCong A B C A' B' C' := by
  have ⟨D, r, hD⟩ := seg_transport h3.1.ne.2.2 h3.2.1.ne.2.2
  have k := sas h1 hD (h2.ray4 r)
  have ⟨l, lA, lB⟩ := line_through A' B'
  have r' := ang_unique lB lA (r.sameSide lA (h3.2.1.off lA lB)) h3 k.b
  have : C' = D := ray_meet h3.2.1 r r'
  subst this
  exact k

/-! ## 鄰補角與對頂角 -/

theorem btw_rays {A B D X Y : P} (h : Btw A B D) (r : SameRay B A X) (s : SameRay B D Y) :
    Btw X B Y := by
  have ⟨l, a, b, d⟩ := btw_col h
  have x := r.on b a
  have y := s.on b d
  have h1 := btw_parity b a d y r.1 s.1 s.2.1
  have h2 := btw_parity b x a y r.2.1 r.1 s.2.1
  have h3 := s.2.2.2
  have h4 := r.symm.2.2.2
  grind

/-- 定理 14：全等的角，鄰補角也全等。 -/
theorem supplement {A B C D A' B' C' D' : P} (h : ACong A B C A' B' C') (b : Btw A B D)
    (b' : Btw A' B' D') : ACong C B D C' B' D' := by
  have ⟨X, rX, hX⟩ := seg_transport (btw_ne b).1.symm (btw_ne b').1.symm
  have ⟨Z, rZ, hZ⟩ := seg_transport h.1.ne.2.1 h.2.1.ne.2.1
  have ⟨Y, rY, hY⟩ := seg_transport (btw_ne b).2.1 (btw_ne b').2.1
  have bb := btw_rays b' rX rY
  have k1 := sas hX hZ ((h.ray3 rX).ray4 rZ)
  have h2 := SCong.add b bb hX.both hY
  have k2 := sas k1.bc h2
    ((k1.b.both.ray2 (sameRay_of_btw b)).ray4 (sameRay_of_btw bb))
  have k3 := sas k2.bc.both hY.both
    ((k2.c.ray2 (sameRay_of_btw (btw_symm b)).symm).ray4 (sameRay_of_btw (btw_symm bb)).symm)
  exact (k3.c.ray3 rZ.symm).ray4 rY.symm

/-- 對頂角相等。 -/
theorem vertical {A B C D O : P} (h : Tri A O B) (b1 : Btw A O C) (b2 : Btw B O D) :
    ACong B O C A O D := supplement (ACong.refl h).right b1 b2

/-! ## 角的加法與減法 -/

theorem OppSide.ray {l : Line P} {O A B X : P} (h : OppSide l A B) (lO : On O l)
    (r : SameRay O A X) : OppSide l X B := (r.sameSide lO h.1).symm.trans_opp h

/-- 定理 15（角的加法）。左側以 A–B–C 表示 OB 在角 AOC 內；右側只需 A'、C' 在 O'B' 異側。 -/
theorem ang_add {O A B C O' A' B' C' : P} {l : Line P} (b : Btw A B C)
    (lO : On O' l) (lB : On B' l) (s : OppSide l A' C')
    (h : ACong A O B A' O' B') (k : ACong B O C B' O' C') : ACong A O C A' O' C' := by
  have ⟨X, rX, hX⟩ := seg_transport h.1.ne.1.symm h.2.1.ne.1.symm
  have ⟨Y, rY, hY⟩ := seg_transport h.1.ne.2.1 h.2.1.ne.2.1
  have ⟨Z, rZ, hZ⟩ := seg_transport k.1.ne.2.1 k.2.1.ne.2.1
  have lY := rY.on lO lB
  have sXZ : OppSide l X Z := ((s.ray lO rX).symm.ray lO rZ).symm
  have k1 := sas hX hY ((h.ray3 rX).ray4 rY)
  have k2 := sas hY hZ ((k.ray3 rY).ray4 rZ)
  -- A'B' 延長線與 B'C' 是同一射線
  have ⟨W, hW⟩ := btw_extend k1.bc.2.1
  have a1 := supplement k1.c b hW   -- ∠OBC ≅ ∠O'B'W
  have sW : OppSide l X W := oppSide_of_btw hW lY sXZ.1
  have r := ang_unique lY lO (sXZ.symm.trans sW) k2.b a1
  have bb : Btw X Y Z := btw_rays hW (SameRay.refl k1.bc.2.1) r.symm
  have hAC := SCong.add b bb k1.bc k2.bc
  have k3 := sas k1.ab.both hAC
    ((k1.b.ray2 (sameRay_of_btw b)).ray4 (sameRay_of_btw bb))
  exact (k3.b.ray3 rX.symm).ray4 rZ.symm

/-- 線段的減法：把 AC 上的點 B 對應到全等線段 A'C' 上。 -/
theorem seg_split {A B C A' C' : P} (b : Btw A B C) (h : SCong A C A' C') :
    ∃ B', Btw A' B' C' ∧ SCong A B A' B' ∧ SCong B C B' C' := by
  have ⟨X, rX, hX⟩ := seg_transport (btw_ne b).1 h.2.1
  have ⟨E, hE⟩ := btw_extend hX.2.1
  have ⟨Z, rZ, hZ⟩ := seg_transport (btw_ne b).2.1 (btw_ne hE).2.1
  have bb : Btw A' X Z := btw_rays hE (SameRay.refl hX.2.1) rZ
  have := seg_unique (rX.trans (sameRay_of_btw bb)) h (SCong.add b bb hX hZ)
  subst this
  exact ⟨X, bb, hX, hZ⟩

/-- 角的減法。 -/
theorem ang_sub {O M X Y O' M' X' Y' : P} {l : Line P} (b : Btw M X Y)
    (lO : On O' l) (lM : On M' l) (s : SameSide l X' Y')
    (h : ACong M O Y M' O' Y') (k : ACong M O X M' O' X') : ACong X O Y X' O' Y' := by
  have ⟨N, rN, hN⟩ := seg_transport h.1.ne.1.symm h.2.1.ne.1.symm
  have ⟨Z, rZ, hZ⟩ := seg_transport h.1.ne.2.1 h.2.1.ne.2.1
  have k1 := sas hN hZ ((h.ray3 rN).ray4 rZ)
  have ⟨W, bW, hMW, hWZ⟩ := seg_split b k1.bc
  have k2 := sas k1.ab.both hMW
    ((k1.b.ray2 (sameRay_of_btw b).symm).ray4 (sameRay_of_btw bW).symm)
  have k3 := sas k1.ca hWZ.both
    ((k1.c.both.ray2 (sameRay_of_btw (btw_symm b)).symm).ray4 (sameRay_of_btw (btw_symm bW)).symm)
  have lN := rN.on lO lM
  have sZ : SameSide l X' Z := s.trans (rZ.sameSide lO s.2.1)
  have sW : SameSide l X' W := sZ.trans ((sameRay_of_btw bW).symm.sameSide lN sZ.2.1)
  have r := ang_unique lO lN sW (k.ray3 rN) k2.b
  exact (k3.b.both.ray3 r.symm).ray4 rZ.symm

/-! ## SSS 與角全等的等價性 -/

/-- 定理 17（箏形）：X、Y 到 Z₁、Z₂ 等距且 Z₁、Z₂ 在 XY 異側，則 ∠XZ₁Y ≅ ∠XZ₂Y。 -/
theorem kite {X Y Z W : P} {l : Line P} (hXY : X ≠ Y) (lX : On X l) (lY : On Y l)
    (s : OppSide l Z W) (h : SCong X Z X W) (k : SCong Y Z Y W) : ACong X Z Y X W Y := by
  have ⟨lZ, lW, M, lM, hM⟩ := s
  have ⟨n, nZ, nM, nW⟩ := btw_col hM
  have hne : n ≠ l := fun e => lZ (e ▸ nZ)
  have hZW := (btw_ne hM).2.2
  -- 對 l 上任一點 X ≠ M，等腰三角形 XZW 給出 ∠XZM ≅ ∠XWM
  have key : ∀ {X : P}, On X l → X ≠ M → SCong X Z X W → ACong X Z M X W M := by
    intro X lX hX h
    have nX : ¬ On X n := fun e => hX (meet_unique hne e lX nM lM)
    have t : Tri X Z W := (tri_of_off hZW nZ nW nX).rot.rot
    exact ((isosceles t h).ray2 (sameRay_of_btw hM).symm).ray4 (sameRay_of_btw (btw_symm hM)).symm
  by_cases e1 : X = M
  · subst e1; exact (key lY hXY.symm k).both
  by_cases e2 : Y = M
  · subst e2; exact key lX hXY h
  have a := key lX e1 h
  have b := key lY e2 k
  have ⟨m, mW, mM⟩ := line_through W M
  have hml : m ≠ l := fun e => lW (e ▸ mW)
  have mX : ¬ On X m := fun e => e1 (meet_unique hml e lX mM lM)
  have mY : ¬ On Y m := fun e => e2 (meet_unique hml e lY mM lM)
  rcases btw_total ⟨l, lX, lM, lY⟩ e1 (Ne.symm e2) hXY with c | c | c
  · exact ang_add c mW mM (oppSide_of_btw c mM mX) a b.both
  · exact ang_sub c mW mM ((sameRay_of_btw c).sameSide mM mX) b.both a.both
  · exact (ang_sub (btw_symm c) mW mM ((sameRay_of_btw (btw_symm c)).sameSide mM mY)
      a.both b.both).both

/-- 定理 18（SSS）：三邊全等則三角形全等。 -/
theorem sss {A B C A' B' C' : P} (t : Tri A B C) (t' : Tri A' B' C') (h1 : SCong A B A' B')
    (h2 : SCong B C B' C') (h3 : SCong A C A' C') : TriCong A B C A' B' C' := by
  have ⟨l, lA, lC⟩ := line_through A' C'
  have lB : ¬ On B' l := Tri.off (tri_perm t') lA lC
  have ⟨T, hT⟩ := btw_extend t'.ne.1.symm
  have sT := oppSide_of_btw hT lA lB
  have tA : Tri C A B := tri_perm t
  -- 在 A'C' 兩側各作一個與 ABC 全等的三角形
  have ⟨Y, sY, aY⟩ := ang_transport tA t'.ne.2.2 lA lC lB
  have ⟨Z, sZ, aZ⟩ := ang_transport tA t'.ne.2.2 lA lC sT.2.1
  have ⟨U, rU, hU⟩ := seg_transport t.ne.1 aY.2.1.ne.2.1
  have ⟨V, rV, hV⟩ := seg_transport t.ne.1 aZ.2.1.ne.2.1
  have kU := sas h3 hU (aY.ray4 rU)
  have kV := sas h3 hV (aZ.ray4 rV)
  have sU : SameSide l B' U := sY.trans (rU.sameSide lA sY.2.1)
  have sV : SameSide l T V := sZ.trans (rV.sameSide lA sZ.2.1)
  have oV : OppSide l B' V := (sV.symm.trans_opp sT.symm).symm
  have oUV : OppSide l U V := sU.symm.trans_opp oV
  -- 箏形定理：V 與 U、V 與 B' 看 A'C' 的角都全等
  have q1 := kite t'.ne.2.2 lA lC oUV.symm (hV.symm.trans hU) (kV.bc.symm.trans kU.bc)
  have q2 := kite t'.ne.2.2 lA lC oV.symm (hV.symm.trans h1) (kV.bc.symm.trans h2.both)
  have k1 := sas (hV.symm.trans hU).both (kV.bc.symm.trans kU.bc).both q1
  have k2 := sas (hV.symm.trans h1).both (kV.bc.symm.trans h2.both).both q2
  have r := ang_unique lA lC sU.symm k1.b.both k2.b.both
  exact sas h1 h3 ((aY.ray4 rU).ray4 r).both

/-- 定理 19：與同一角全等的兩角彼此全等。 -/
theorem ACong.common {A B C D E F G H I : P} (h : ACong A B C D E F) (k : ACong A B C G H I) :
    ACong D E F G H I := by
  have ⟨X, rX, hX⟩ := seg_transport h.1.ne.1.symm h.2.1.ne.1.symm
  have ⟨Y, rY, hY⟩ := seg_transport h.1.ne.2.1 h.2.1.ne.2.1
  have ⟨Z, rZ, hZ⟩ := seg_transport h.1.ne.1.symm k.2.1.ne.1.symm
  have ⟨W, rW, hW⟩ := seg_transport h.1.ne.2.1 k.2.1.ne.2.1
  have k1 := sas hX hY ((h.ray3 rX).ray4 rY)
  have k2 := sas hZ hW ((k.ray3 rZ).ray4 rW)
  have q := sss (tri_perm k1.b.2.1) (tri_perm k2.b.2.1)
    (hX.symm.trans hZ).both (hY.symm.trans hW) (k1.bc.symm.trans k2.bc)
  exact (((q.b.ray1 rX.symm).ray2 rY.symm).ray3 rZ.symm).ray4 rW.symm

theorem ACong.symm {A B C D E F : P} (h : ACong A B C D E F) : ACong D E F A B C :=
  h.common (ACong.refl h.1)
theorem ACong.trans {A B C D E F G H I : P} (h : ACong A B C D E F) (k : ACong D E F G H I) :
    ACong A B C G H I := h.symm.common k

/-- 等腰三角形的逆定理：兩底角相等則兩腰相等。 -/
theorem isosceles_converse {O A B : P} (h : ACong O A B O B A) : SCong O A O B :=
  (asa (SCong.refl h.1.ne.2.1).right h.both h.symm.both).ca

/-! ## 直角 -/

/-- 直角的定義與所選的延長點無關。 -/
theorem RightAngle.ext {A B C D : P} (h : RightAngle A B C) (b : Btw A B D) :
    ACong A B C D B C := by
  have ⟨E, hE, k⟩ := h
  have ⟨l, a, b', e⟩ := btw_col hE
  have d := (btw_on b).1 a b'
  have p := btw_parity b' e a d (btw_ne hE).2.1.symm (btw_ne hE).1 (btw_ne b).2.1.symm
  have hE' := btw_symm hE
  refine k.ray3 ⟨(btw_ne hE).2.1.symm, (btw_ne b).2.1.symm, ⟨l, b', e, d⟩, ?_⟩
  grind

theorem RightAngle.tri {A B C : P} (h : RightAngle A B C) : Tri A B C :=
  have ⟨_, _, k⟩ := h; k.1

theorem RightAngle.other {A B C D : P} (h : RightAngle A B C) (b : Btw A B D) :
    RightAngle D B C := ⟨A, btw_symm b, (h.ext b).symm⟩

theorem RightAngle.symm {A B C : P} (h : RightAngle A B C) : RightAngle C B A := by
  have ⟨D, hD, k⟩ := h
  have ⟨E, hE⟩ := btw_extend h.tri.ne.2.1.symm
  exact ⟨E, hE, k.left.right.trans (vertical h.tri hD hE).both.left.right.both.left⟩

theorem RightAngle.ray {A B C X : P} (h : RightAngle A B C) (r : SameRay B A X) :
    RightAngle X B C := by
  have ⟨D, hD, k⟩ := h
  exact ⟨D, btw_rays hD r (SameRay.refl (btw_ne hD).2.1.symm), k.ray1 r⟩

/-- 與直角全等的角是直角。 -/
theorem RightAngle.congr {A B C A' B' C' : P} (h : RightAngle A B C) (k : ACong A B C A' B' C') :
    RightAngle A' B' C' := by
  have ⟨D, hD, e⟩ := h
  have ⟨D', hD'⟩ := btw_extend k.2.1.ne.1
  exact ⟨D', hD', k.symm.trans (e.trans (supplement k hD hD').both)⟩

theorem right_unique_aux {A B C Y D : P} {l n : Line P} (lA : On A l) (lB : On B l)
    (hC : RightAngle A B C) (hY : RightAngle A B Y) (s : SameSide l C Y) (b : Btw A B D)
    (e : SCong B A B D) (nB : On B n) (nC : On C n) (o : OppSide n Y D) : False := by
  have ⟨nY, nD, Q, nQ, hQ⟩ := o
  have lD := (btw_on b).1 lA lB
  -- Q 在射線 BC 上，於是 QA ≅ QD
  have sQ : SameSide l C Q := s.trans ((sameRay_of_btw (btw_symm hQ)).symm.sameSide lD s.2.1)
  have rQ := sameRay_of_sameSide lB ⟨n, nB, nC, nQ⟩ sQ
  have q1 := sas e (SCong.refl rQ.2.1.symm) (((hC.ext b).ray2 rQ).ray4 rQ)
  have q2 := sas e (SCong.refl hY.tri.ne.2.1) (hY.ext b)
  have hAD := (btw_ne b).2.2
  have i1 := isosceles (tri_perm (tri_of_off hAD lA lD sQ.2.1)) q1.bc.both
  have i2 := isosceles (tri_perm (tri_of_off hAD lA lD s.2.1)) q2.bc.both
  -- ∠QAD ≅ ∠QDA = ∠YDA ≅ ∠YAD，所以 AQ、AY 同一射線
  have i3 := i2.symm.ray1 (sameRay_of_btw (btw_symm hQ)).symm
  have r := ang_unique lA lD (sQ.symm.trans s) i1.symm.right i3.right
  have : Q = Y := ray_meet (tri_of_off hAD lA lD sQ.2.1) r (sameRay_of_btw (btw_symm hQ))
  exact nY (this ▸ nQ)

/-- 過直線上一點，在同一側只有一條垂線。 -/
theorem right_unique {A B C Y : P} {l : Line P} (lA : On A l) (lB : On B l)
    (hC : RightAngle A B C) (hY : RightAngle A B Y) (s : SameSide l C Y) : SameRay B C Y := by
  have hBA := hC.tri.ne.1.symm
  have ⟨E, hE⟩ := btw_extend hBA.symm
  have ⟨D, rD, hD⟩ := seg_transport hBA (btw_ne hE).2.1
  have b := btw_rays hE (SameRay.refl hBA.symm) rD
  have ⟨n, nB, nC⟩ := line_through B C
  have nA : ¬ On A n := fun e => hC.tri ⟨n, e, nB, nC⟩
  by_cases nY : On Y n
  · exact sameRay_of_sameSide lB ⟨n, nB, nC, nY⟩ s
  exfalso
  have oAD := oppSide_of_btw b nB nA
  rcases side_cases nY oAD.2.1 with k | k
  · exact right_unique_aux ((btw_on b).1 lA lB) lB (hC.other b) (hY.other b) s (btw_symm b)
      hD.symm nB nC (k.trans_opp oAD.symm)
  · exact right_unique_aux lA lB hC hY s b hD nB nC k

/-- 定理 21：**所有直角都全等**（Euclid 的第四公設在這裡是定理）。 -/
theorem right_congr {A B C A' B' C' : P} (h : RightAngle A B C) (k : RightAngle A' B' C') :
    ACong A B C A' B' C' := by
  have ⟨l, lA, lB⟩ := line_through A B
  have ⟨Y, s, a⟩ := ang_transport k.tri h.tri.ne.1.symm lB lA (h.tri.off lA lB)
  have r := right_unique lA lB h (k.congr a) s
  exact (a.ray4 r.symm).symm

/-! ## 內錯角與平行（不用平行公理） -/

theorem alt_interior_aux {A B C D E : P} {l p q : Line P} (lA : On A l) (lB : On B l)
    (o : OppSide l C D) (h : ACong C A B D B A) (pA : On A p) (pC : On C p) (qB : On B q)
    (qD : On D q) (pE : On E p) (qE : On E q) (s : SameSide l C E) : False := by
  have hAB := h.1.ne.2.1
  have r := sameRay_of_sameSide lA ⟨p, pA, pC, pE⟩ s
  have ⟨F, rF, hF⟩ := seg_transport r.2.1.symm h.2.1.ne.1.symm
  have oEF : OppSide l E F := (s.symm.trans_opp o).symm.ray lB rF |>.symm
  have qF := rF.on qB qD
  have hpq : l ≠ q := fun e => oEF.1 (e ▸ qE)
  have bE : Btw E B F := (meets_iff_btw hpq lB qB qE qF).mp oEF.2.2
  have a1 := (h.ray1 r).ray3 rF               -- ∠EAB ≅ ∠FBA
  have k1 := sas hF (SCong.refl hAB).right a1  -- 三角形 AEB ≅ BFA
  have ⟨G, hG⟩ := btw_extend r.2.1
  have a2 := supplement a1 hG (btw_symm bE)    -- ∠BAG ≅ ∠ABE
  have oEG := oppSide_of_btw hG lA oEF.1
  have r2 := ang_unique lA lB (oEG.symm.trans oEF) a2.symm k1.c.both
  have pF := r2.on pA ((btw_on hG).1 pE pA)
  have : p = q := line_unique (btw_ne bE).2.2 pE pF qE qF
  subst this
  exact h.1 ⟨p, pC, pA, qB⟩

/-- 內錯角相等則平行：這個方向不需要平行公理。 -/
theorem parallel_of_alt {A B C D : P} {l p q : Line P} (lA : On A l) (lB : On B l)
    (o : OppSide l C D) (h : ACong C A B D B A) (pA : On A p) (pC : On C p) (qB : On B q)
    (qD : On D q) : Parallel p q := by
  intro ⟨E, pE, qE⟩
  have hp : l ≠ p := fun e => o.1 (e ▸ pC)
  have hq : l ≠ q := fun e => o.2.1 (e ▸ qD)
  have lE : ¬ On E l := by
    intro lE
    have e1 : E = A := meet_unique hp lE pE lA pA
    have e2 : E = B := meet_unique hq lE qE lB qB
    exact h.1.ne.2.1 (e1.symm.trans e2)
  rcases side_cases o.1 lE with s | s
  · exact alt_interior_aux lA lB o h pA pC qB qD pE qE s
  · exact alt_interior_aux lB lA o.symm h.symm qB qD pA pC qE pE (o.symm.trans s)

/-- 過直線外一點必有平行線：Hilbert 因此只需假設「至多一條」。 -/
theorem parallel_exists {A : P} {l : Line P} (h : ¬ On A l) : ∃ m, On A m ∧ Parallel l m := by
  have ⟨B, C, hBC, lB, lC⟩ := IncidencePlane.two_points l
  have ⟨n, nB, nA⟩ := line_through B A
  have t : Tri B C A := tri_of_off hBC lB lC h
  have nC : ¬ On C n := Tri.off (tri_perm t) nB nA
  have ⟨T, hT⟩ := btw_extend hBC.symm
  have oT := oppSide_of_btw hT nB nC
  have ⟨D, s, a⟩ := ang_transport (A := A) (B := B) (C := C) (tri_perm t) t.ne.2.2.symm nA nB oT.2.1
  have ⟨m, mA, mD⟩ := line_through A D
  exact ⟨m, mA, parallel_of_alt nB nA (s.symm.trans_opp oT.symm).symm a.both lB lC mA mD⟩

/-! ## 中點、垂線、外角 -/

/-- 定理 26：每條線段都有中點。 -/
theorem midpoint {A B : P} (h : A ≠ B) : ∃ M, Btw A M B ∧ SCong A M M B := by
  have ⟨l, lA, lB⟩ := line_exists h
  have ⟨C, lC⟩ := exists_off l
  have t : Tri A B C := tri_of_off h lA lB lC
  have ⟨T, hT⟩ := btw_extend t.ne.2.2.symm
  have oT := oppSide_of_btw hT lA lC
  have ⟨D', s, a⟩ := ang_transport (A := B) (B := A) (C := C) (tri_perm t) h.symm lB lA oT.2.1
  have ⟨D, rD, hD⟩ := seg_transport t.ne.2.2 a.2.1.ne.2.1
  have a := a.ray4 rD
  have o : OppSide l C D := oT.trans_same (s.trans (rD.sameSide lB s.2.1))
  -- 三角形 ABC ≅ BAD
  have k := sas (SCong.refl h).right hD a
  have ⟨p, pA, pC⟩ := line_through A C
  have ⟨q, qB, qD⟩ := line_through B D
  have hpq := parallel_of_alt lA lB o a.both pA pC qB qD
  have ⟨_, lD, M, lM, hM⟩ := o
  have ⟨n, nC, nM, nD⟩ := btw_col hM
  -- M 不可能落在 AB 之外
  have aux : ∀ {A B C D : P} {p q : Line P}, On A l → On B l → A ≠ B → ¬ On C l → ¬ On D l →
      On A p → On C p → On B q → On D q → Parallel p q → Btw C M D → ¬ Btw M A B := by
    intro A B C D p q lA lB h lC lD pA pC qB qD hpq hM b
    have ⟨n, nC, nM, nD⟩ := btw_col hM
    have pB : ¬ On B p := fun e => hpq ⟨B, e, qB⟩
    have pD : ¬ On D p := fun e => hpq ⟨D, e, qD⟩
    have pM : ¬ On M p := fun e => pB ((btw_on b).1 e pA)
    have t : Tri M B D := tri_of_off (btw_ne b).2.2 ((btw_on b).2.2 lA lB) lB lD
    have ⟨X, pX, hX⟩ := pasch t pM pB pD b pA
    rcases hX with hX | hX
    · have : X = C := meet_unique (l := p) (m := n) (fun e => pD (e ▸ nD)) pX
        ((btw_on hX).2.1 nM nD) pC nC
      subst this
      exact btw_not (btw_symm hM) (btw_symm hX)
    · exact hpq ⟨X, pX, (btw_on hX).2.1 qB qD⟩
  have hMA : A ≠ M := by
    intro e; subst e
    exact hpq ⟨D, (btw_on hM).1 pC pA, qD⟩
  have hMB : M ≠ B := by
    intro e; subst e
    exact hpq ⟨C, pC, (btw_on hM).2.2 qB qD⟩
  have bM : Btw A M B := by
    rcases btw_total ⟨l, lA, lM, lB⟩ hMA hMB h with c | c | c
    · exact c
    · exact absurd c (aux lA lB h lC lD pA pC qB qD hpq hM)
    · refine absurd (btw_symm c) (aux lB lA h.symm lD lC qB qD pA pC ?_ (btw_symm hM))
      exact fun ⟨X, x, y⟩ => hpq ⟨X, y, x⟩
  refine ⟨M, bM, ?_⟩
  have pD : ¬ On D p := fun e => hpq ⟨D, e, qD⟩
  have qC : ¬ On C q := fun e => hpq ⟨C, pC, e⟩
  have k1 := sss (tri_of_off t.ne.2.2 pA pC pD) (tri_of_off hD.2.1 qB qD qC) hD
    (SCong.refl (btw_ne hM).2.2).right k.bc.symm
  have a1 : ACong C A M D B M :=
    (a.both.ray2 (sameRay_of_btw bM).symm).ray4 (sameRay_of_btw (btw_symm bM)).symm
  have a2 : ACong A C M B D M :=
    (k1.b.ray2 (sameRay_of_btw hM).symm).ray4 (sameRay_of_btw (btw_symm hM)).symm
  exact (asa hD a1 a2).ca.both.right

/-- 從直線外一點可作垂線，垂足為 M。 -/
theorem perp_drop {A : P} {l : Line P} (h : ¬ On A l) :
    ∃ M, On M l ∧ ∀ X, On X l → X ≠ M → RightAngle X M A := by
  have ⟨B, C, hBC, lB, lC⟩ := IncidencePlane.two_points l
  have t : Tri B C A := tri_of_off hBC lB lC h
  have ⟨T, hT⟩ := btw_extend t.ne.2.2.symm
  have oT := oppSide_of_btw hT lB h
  have ⟨D', s, a⟩ := ang_transport (A := C) (B := B) (C := A) (tri_perm t) hBC lB lC oT.2.1
  have ⟨D, rD, hD⟩ := seg_transport t.ne.2.2 a.2.1.ne.2.1
  have a := a.ray4 rD
  have o : OppSide l A D := oT.trans_same (s.trans (rD.sameSide lB s.2.1))
  have ⟨_, lD, M, lM, hM⟩ := o
  -- 先得到 l 上某一點 Y 的直角，再推廣到 l 上所有點
  have ⟨Y, lY, hY, rY⟩ : ∃ Y, On Y l ∧ Y ≠ M ∧ RightAngle Y M A := by
    by_cases e : B = M
    · subst e
      exact ⟨C, lC, hBC.symm, RightAngle.symm ⟨D, hM, a.both⟩⟩
    · refine ⟨B, lB, e, RightAngle.symm ⟨D, hM, ?_⟩⟩
      have a' : ACong M B A M B D := by
        by_cases e2 : C = M
        · exact e2 ▸ a
        rcases btw_total ⟨l, lC, lB, lM⟩ hBC.symm e e2 with c | c | c
        · exact (supplement a c c).both
        · exact (a.ray1 (sameRay_of_btw c)).ray3 (sameRay_of_btw c)
        · exact (a.ray1 (sameRay_of_btw (btw_symm c)).symm).ray3
            (sameRay_of_btw (btw_symm c)).symm
      exact (sas (SCong.refl e) hD a').b.both
  refine ⟨M, lM, fun X lX hX => ?_⟩
  by_cases b : Btw Y M X
  · exact rY.other b
  · exact rY.ray ⟨hY, hX, ⟨l, lM, lY, lX⟩, b⟩

/-- 過直線上一點可作垂線。 -/
theorem perp_erect {A B : P} (h : A ≠ B) : ∃ C, RightAngle A B C := by
  have ⟨l, lA, lB⟩ := line_exists h
  have ⟨S, lS⟩ := exists_off l
  have ⟨M, lM, hM⟩ := perp_drop lS
  have ⟨X, lX, hX⟩ := exists_on_ne l M
  have r := hM X lX hX
  have ⟨C, _, a⟩ := ang_transport r.tri h.symm lB lA lS
  exact ⟨C, r.congr a⟩

/-- `∠ABC < ∠DEF`：∠ABC 全等於 ∠DEF 內部的一個角。 -/
def ALt (A B C D E F : P) : Prop := ∃ X, Inside X D E F ∧ ACong A B C D E X

/-- 定理 22（**外角定理**）：外角 ∠ACD 大於不相鄰的內角 ∠BAC（不需要平行公理）。
另一個內角 ∠ABC 的情形，把 A、B 對調即得它小於 ∠ACD 的對頂角。 -/
theorem exterior_angle {A B C D : P} (t : Tri A B C) (h : Btw B C D) :
    ALt B A C A C D := by
  have ⟨M, bM, hM⟩ := midpoint t.ne.2.2
  have ⟨l, lA, lC⟩ := line_through A C
  have ⟨m, mB, mC⟩ := line_through B C
  have lB : ¬ On B l := Tri.off (tri_perm t) lA lC
  have mA : ¬ On A m := Tri.off t.rot mB mC
  have lM := (btw_on bM).2.1 lA lC
  have hBM : B ≠ M := fun e => lB (e ▸ lM)
  have ⟨E', bE'⟩ := btw_extend hBM
  have ⟨E, rE, hE⟩ := seg_transport hBM.symm (btw_ne bE').2.1
  have bE := btw_rays bE' (SameRay.refl hBM) rE
  have tM : Tri A M B := tri_of_off (btw_ne bM).1 lA lM lB
  -- 三角形 MAB ≅ MCE
  have v : ACong A M B C M E := 
    (vertical (tM.swap.ext bE) bM (btw_symm bE)).symm.right
  have k := sas hM.left hE v
  refine ⟨E, ⟨l, m, lC, lA, mC, (btw_on h).1 mB mC, ?_, ?_⟩, ?_⟩
  · exact (oppSide_of_btw h lC lB).symm.trans (oppSide_of_btw bE lM lB)
  · have h1 := (sameRay_of_btw (btw_symm bM)).symm.sameSide mC mA
    exact h1.trans ((sameRay_of_btw bE).sameSide mB h1.2.1)
  · exact (k.b.both.ray2 (sameRay_of_btw bM)).right.ray3 (sameRay_of_btw (btw_symm bM))

end Hilbert
