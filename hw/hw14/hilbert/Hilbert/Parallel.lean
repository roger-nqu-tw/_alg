import Hilbert.Congruence

/-!
# 公理組 IV 的推論（Euclid 幾何）

加上平行公理後：平行則內錯角相等、三角形內角和為平角、
平行四邊形對邊相等，以及 Thales 的半圓定理。
-/

namespace Hilbert

universe u

theorem Parallel.symm {P : Type u} [IncidencePlane P] {l m : Line P} (h : Parallel l m) :
    Parallel m l := fun ⟨X, a, b⟩ => h ⟨X, b, a⟩

variable {P : Type u} [EuclideanPlane P]

/-- 平行的遞移性。 -/
theorem Parallel.trans {l m n : Line P} (h : Parallel l m) (k : Parallel m n) (hne : l ≠ n) :
    Parallel l n := by
  intro ⟨A, lA, nA⟩
  exact hne (playfair (fun mA => h ⟨A, lA, mA⟩) lA nA h.symm k)

/-- 定理 30（內錯角定理的逆命題）：平行則內錯角相等。這裡必須用到平行公理。 -/
theorem alt_of_parallel {A B C D : P} {l p q : Line P} (lA : On A l) (lB : On B l) (hAB : A ≠ B)
    (o : OppSide l C D) (pA : On A p) (pC : On C p) (qB : On B q) (qD : On D q)
    (h : Parallel p q) : ACong C A B D B A := by
  have t : Tri A B C := tri_of_off hAB lA lB o.1
  have ⟨E, s, a⟩ := ang_transport (A := B) (B := A) (C := C) (tri_perm t) hAB.symm lB lA o.2.1
  have ⟨r, rB, rE⟩ := line_through B E
  have hr := parallel_of_alt lA lB (o.trans_same s) a.both pA pC rB rE
  have : q = r := playfair (fun e => h ⟨B, e, qB⟩) qB rB h hr
  subst this
  have ray := sameRay_of_sameSide lB ⟨q, qB, qD, rE⟩ s
  exact (a.ray4 ray.symm).both

/-- 同位角版本：平行則同位角相等。 -/
theorem corr_of_parallel {A B C D E : P} {l p q : Line P} (lA : On A l) (lB : On B l)
    (b : Btw A B E) (s : SameSide l C D) (pA : On A p) (pC : On C p) (qB : On B q) (qD : On D q)
    (h : Parallel p q) : ACong C A B D B E := by
  have ⟨F, hF⟩ := btw_extend (A := D) (B := B) fun e => s.2.1 (e ▸ lB)
  have o := oppSide_of_btw hF lB s.2.1
  have a := alt_of_parallel lA lB (btw_ne b).1 (s.trans_opp o) pA pC qB
    ((btw_on hF).1 qD qB) h
  have t : Tri F B A := a.2.1
  exact a.trans (vertical (t.swap.ext b).swap (btw_symm b) (btw_symm hF)).right

/-- 定理 31（**三角形內角和為平角**）。

過頂點 A 作 BC 的平行線 DE，則三個內角恰好並排成平角 D–A–E：
∠DAB ≅ ∠B、中間是 ∠BAC、∠CAE ≅ ∠C。 -/
theorem angle_sum {A B C : P} (t : Tri A B C) :
    ∃ D E, Btw D A E ∧ ACong D A B A B C ∧ ACong E A C A C B ∧ Inside B D A C ∧
      Inside C B A E := by
  have ⟨n, nB, nC⟩ := line_through B C
  have nA : ¬ On A n := Tri.off t.rot nB nC
  have ⟨m, mA, hm⟩ := parallel_exists nA
  have ⟨p, pA, pB⟩ := line_through A B
  have ⟨q, qA, qC⟩ := line_through A C
  have pC := t.off pA pB
  have qB : ¬ On B q := Tri.off (tri_perm t) qA qC
  have ⟨X, mX, hX⟩ := exists_on_ne m A
  have ⟨Y, hY⟩ := btw_extend hX
  have mY := (btw_on hY).1 mX mA
  have pne : m ≠ p := fun e => hm ⟨B, nB, e ▸ pB⟩
  have offp : ∀ {Z}, On Z m → Z ≠ A → ¬ On Z p := fun mZ hZ e =>
    hZ (meet_unique pne mZ e mA pA)
  -- 令 D 是 X、Y 中與 C 在 AB 異側的那一點
  have ⟨D, E, mD, mE, b, oD⟩ : ∃ D E, On D m ∧ On E m ∧ Btw D A E ∧ OppSide p C D := by
    have oXY := oppSide_of_btw hY pA (offp mX hX)
    rcases side_cases pC oXY.1 with s | o
    · exact ⟨Y, X, mY, mX, btw_symm hY, s.trans_opp oXY⟩
    · exact ⟨X, Y, mX, mY, hY, o⟩
  have mB : ¬ On B m := fun e => hm ⟨B, nB, e⟩
  have mC : ¬ On C m := fun e => hm ⟨C, nC, e⟩
  have sE : SameSide p C E := oD.trans (oppSide_of_btw b pA oD.2.1)
  -- B、C 都在平行線 m 的同一側
  have sBC : SameSide m B C := ⟨mB, mC, fun ⟨Z, mZ, hZ⟩ => hm ⟨Z, (btw_on hZ).2.1 nB nC, mZ⟩⟩
  -- 先證 B、E 在 AC 異側
  have iC : Inside C B A E := ⟨p, m, pA, pB, mA, mE, sE.symm, sBC⟩
  have ⟨Z, hZ, rZ⟩ := crossbar (tri_of_off t.ne.1.symm pB pA sE.2.1) iC
  have qZ := rZ.on qA qC
  have oBE : OppSide q B E := ⟨qB, fun e => qB ((btw_on hZ).2.2 qZ e), ⟨Z, qZ, hZ⟩⟩
  have sBD : SameSide q B D :=
    oBE.trans (oppSide_of_btw (btw_symm b) qA oBE.2.1)
  refine ⟨D, E, b, ?_, ?_, ⟨m, q, mA, mD, qA, qC, sBC.symm, sBD.symm⟩, iC⟩
  · exact (alt_of_parallel pB pA t.ne.1.symm oD nB nC mA mD hm).symm.right
  · exact (alt_of_parallel qC qA t.ne.2.2.symm oBE nC nB mA mE hm).symm.right

/-- 平行四邊形：兩雙對邊平行。 -/
structure Parallelogram (A B C D : P) : Prop where
  tri : Tri A B C
  ab_cd : ∃ l m : Line P, On A l ∧ On B l ∧ On C m ∧ On D m ∧ C ≠ D ∧ Parallel l m
  bc_da : ∃ l m : Line P, On B l ∧ On C l ∧ On D m ∧ On A m ∧ D ≠ A ∧ Parallel l m

/-- 平行四邊形的對角線把 B、D 分在兩側。 -/
theorem Parallelogram.opp {A B C D : P} (h : Parallelogram A B C D) {l : Line P} (lA : On A l)
    (lC : On C l) : OppSide l B D := by
  obtain ⟨t, ⟨p, q, pA, pB, qC, qD, hCD, h1⟩, ⟨r, s, rB, rC, sD, sA, hDA, h2⟩⟩ := h
  have lB : ¬ On B l := Tri.off (tri_perm t) lA lC
  have lD : ¬ On D l := fun e =>
    h1 ⟨A, pA, line_unique hCD lC e qC qD ▸ lA⟩
  rcases side_cases lB lD with k | k
  · exfalso
    -- 若同側，則 D 在角 BAC 內部或 B 在角 DAC 內部，橫截定理與平行矛盾
    have sp : SameSide p C D := ⟨fun e => h1 ⟨C, e, qC⟩, fun e => h1 ⟨D, e, qD⟩,
      fun ⟨X, pX, hX⟩ => h1 ⟨X, pX, (btw_on hX).2.1 qC qD⟩⟩
    have ⟨X, hX, rX⟩ := crossbar (A := A) (B := B) (C := C) (D := D) (tri_perm t)
      ⟨p, l, pA, pB, lA, lC, sp, k⟩
    exact h2 ⟨X, (btw_on hX).2.1 rB rC, rX.on sA sD⟩
  · exact k

/-- 平行四邊形的對角線分出兩個全等三角形。 -/
theorem Parallelogram.triCong {A B C D : P} (h : Parallelogram A B C D) :
    TriCong A C B C A D := by
  have ⟨l, lA, lC⟩ := line_through A C
  have o := h.opp lA lC
  have hAC := h.tri.ne.2.2
  obtain ⟨t, ⟨p, q, pA, pB, qC, qD, hCD, h1⟩, ⟨r, s, rB, rC, sD, sA, hDA, h2⟩⟩ := h
  have a1 := alt_of_parallel lA lC hAC o pA pB qC qD h1
  have a2 := alt_of_parallel lC lA hAC.symm o rC rB sA sD h2
  exact asa (SCong.refl hAC).right a1.both a2.both

/-- 平行四邊形對邊相等。 -/
theorem Parallelogram.sides {A B C D : P} (h : Parallelogram A B C D) :
    SCong A B C D ∧ SCong B C D A := by
  have k := h.triCong
  exact ⟨k.ca.both, k.bc.both⟩

/-- 平行四邊形對角相等。 -/
theorem Parallelogram.angles {A B C D : P} (h : Parallelogram A B C D) :
    ACong A B C C D A := h.triCong.c.both

/-- **Thales 半圓定理**（Euclid III.31）：AB 是圓心為 O 的直徑，C 在圓上，則 ∠ACB 是直角。 -/
theorem thales_semicircle {A B C O : P} (t : Tri A B C) (b : Btw A O B) (h1 : SCong O A O B)
    (h2 : SCong O A O C) : RightAngle A C B := by
  have ⟨l, lA, lB⟩ := line_through A B
  have lC := t.off lA lB
  have lO := (btw_on b).2.1 lA lB
  have hCO : C ≠ O := fun e => lC (e ▸ lO)
  -- 延長 CO 一倍到 D，則 ACBD 的對角線互相平分
  have ⟨D', hD'⟩ := btw_extend hCO
  have ⟨D, rD, hD⟩ := seg_transport hCO.symm (btw_ne hD').2.1
  have c := btw_rays hD' (SameRay.refl hCO) rD
  have oCD := oppSide_of_btw c lO lC
  have tA : Tri A O C := tri_of_off (btw_ne b).1 lA lO lC
  have tB : Tri B O C := tri_of_off (btw_ne b).2.1.symm lB lO lC
  -- 三角形 OAC ≅ OBD
  have k1 := sas h1 hD ((vertical (tA.swap.ext c) b (btw_symm c)).symm.right)
  -- 三角形 OBC ≅ OAD
  have k2 := sas h1.symm hD ((vertical (tB.swap.ext c) (btw_symm b) (btw_symm c)).symm.right)
  -- AC ∥ BD，因為內錯角 ∠CAB ≅ ∠DBA
  have a1 : ACong C A B D B A :=
    (k1.b.both.ray2 (sameRay_of_btw b)).ray4 (sameRay_of_btw (btw_symm b))
  have ⟨p, pA, pC⟩ := line_through A C
  have ⟨q, qB, qD⟩ := line_through B D
  have hpq := parallel_of_alt lA lB oCD a1 pA pC qB qD
  -- 兩條對角線等長：AB ≅ CD
  have hAB : SCong A B C D := SCong.add b c h2.both (h1.symm.trans (h2.trans hD))
  -- 三角形 ACB ≅ DBC（SSS），得 ∠ACB ≅ ∠DBC
  have tC : Tri A C B := tri_perm t
  have tD : Tri D B C := by
    have := k2.b.1
    exact fun ⟨n, nD, nB, nC⟩ => tB ⟨n, nB, (btw_on c).2.1 nC nD, nC⟩
  have k3 := sss tC tD k1.bc.right (SCong.refl tB.ne.2.2.symm).right hAB.right
  -- ∠DBC 與 C 點的鄰補角是內錯角
  have ⟨E, hE⟩ := btw_extend tC.ne.1
  have ⟨n, nC, nB⟩ := line_through C B
  have nA : ¬ On A n := fun e => t ⟨n, e, nB, nC⟩
  have pE := (btw_on hE).1 pA pC
  have oAE := oppSide_of_btw hE nC nA
  have s1 := (sameRay_of_btw (btw_symm b)).symm.sameSide nB nA
  have s2 := (sameRay_of_btw c).sameSide nC s1.2.1
  have a2 := alt_of_parallel nC nB tC.ne.2.1 (oAE.symm.trans_same (s1.trans s2)) pC pE qB qD hpq
  exact ⟨E, hE, k3.b.trans a2.symm⟩

end Hilbert
