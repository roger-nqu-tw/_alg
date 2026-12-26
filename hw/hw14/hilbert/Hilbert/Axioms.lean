/-!
# Hilbert《幾何學基礎》：公理

依 *Grundlagen der Geometrie* 的分組，寫出平面幾何的公理 I–V。
每一組是一個 `class`，後一組延伸前一組，因此每個定理的假設會直接顯示它用到哪幾組公理。

| class | 公理組 | 內容 |
|---|---|---|
| `IncidencePlane` | I | 關聯 |
| `OrderedPlane` | II | 順序（含 Pasch） |
| `HilbertPlane` | III | 全等（含 SAS） |
| `EuclideanPlane` | IV | 平行 |
| `ArchimedeanPlane`、`LineComplete` | V | 連續 |

## 設計重點：線段與角是「集合」

Hilbert 的線段是無序的兩點，角是無序的兩條射線。這裡照實定義：

* 線段 `seg A B` 是點集 `{A, B}`
* 角 `ang A B C` 是射線 BA 與射線 BC 的聯集

全等是這些集合之間的關係。於是「AB 與 BA 是同一線段」、「∠ABC 與 ∠CBA 是同一個角」、
「換成同一射線上的點，角不變」都是**定理**，不需要另立輔助公理。
-/

namespace Hilbert

universe u

/-! ## 公理組 I：關聯 -/

class IncidencePlane (P : Type u) where
  Line : Type u
  /-- 點在直線上 -/
  On : P → Line → Prop
  /-- I.1：過相異兩點有一直線 -/
  line_exists : ∀ {A B : P}, A ≠ B → ∃ l, On A l ∧ On B l
  /-- I.2：過相異兩點至多一直線 -/
  line_unique : ∀ {A B : P} {l m : Line}, A ≠ B → On A l → On B l → On A m → On B m → l = m
  /-- I.3（前半）：每條直線上至少有兩點 -/
  two_points : ∀ l : Line, ∃ A B : P, A ≠ B ∧ On A l ∧ On B l
  /-- I.3（後半）：至少有三個相異點不共線。
  「相異」必須寫明，否則「只有一個點、沒有直線」也會滿足這組公理。 -/
  three_points : ∃ A B C : P, (A ≠ B ∧ A ≠ C ∧ B ≠ C) ∧ ¬ ∃ l, On A l ∧ On B l ∧ On C l

export IncidencePlane (Line On line_exists line_unique)

section
variable {P : Type u} [IncidencePlane P]

/-- 三點共線 -/
def Col (A B C : P) : Prop := ∃ l : Line P, On A l ∧ On B l ∧ On C l

/-- 三點構成三角形（不共線） -/
def Tri (A B C : P) : Prop := ¬ Col A B C

/-- 兩直線平行：沒有公共點 -/
def Parallel (l m : Line P) : Prop := ¬ ∃ X : P, On X l ∧ On X m
end

/-! ## 公理組 II：順序 -/

class OrderedPlane (P : Type u) extends IncidencePlane P where
  /-- `Btw A B C`：B 在 A 與 C 之間 -/
  Btw : P → P → P → Prop
  /-- II.1：三點相異、共線，且兩端可以互換 -/
  btw_ne : ∀ {A B C : P}, Btw A B C → A ≠ B ∧ B ≠ C ∧ A ≠ C
  btw_col : ∀ {A B C : P}, Btw A B C → Col A B C
  btw_symm : ∀ {A B C : P}, Btw A B C → Btw C B A
  /-- II.2：線段可以延長 -/
  btw_extend : ∀ {A B : P}, A ≠ B → ∃ C, Btw A B C
  /-- II.3：三點中至多一點在另兩點之間 -/
  btw_not : ∀ {A B C : P}, Btw A B C → ¬ Btw A C B
  /-- II.4（Pasch）：直線不過三角形的頂點而穿過一邊，則必穿過另外兩邊之一 -/
  pasch : ∀ {A B C D : P} {l : Line}, Tri A B C → ¬ On A l → ¬ On B l → ¬ On C l →
    Btw A D B → On D l → ∃ E, On E l ∧ (Btw A E C ∨ Btw B E C)

export OrderedPlane (Btw btw_ne btw_col btw_symm btw_extend btw_not pasch)

section
variable {P : Type u} [OrderedPlane P]

/-- 直線 l 穿過開線段 AB -/
def Meets (l : Line P) (A B : P) : Prop := ∃ X, On X l ∧ Btw A X B

/-- A、B 在直線 l 的同側 -/
def SameSide (l : Line P) (A B : P) : Prop := ¬ On A l ∧ ¬ On B l ∧ ¬ Meets l A B

/-- A、B 在直線 l 的異側 -/
def OppSide (l : Line P) (A B : P) : Prop := ¬ On A l ∧ ¬ On B l ∧ Meets l A B

/-- A、B 在由 O 出發的同一條射線上 -/
def SameRay (O A B : P) : Prop := A ≠ O ∧ B ≠ O ∧ Col O A B ∧ ¬ Btw A O B

/-- 線段：兩個端點的集合 -/
def seg (A B : P) : P → Prop := fun X => X = A ∨ X = B

/-- 角 ∠ABC：射線 BA 與射線 BC 的聯集（頂點在中間） -/
def ang (A B C : P) : P → Prop := fun X => SameRay B A X ∨ SameRay B C X
end

/-! ## 公理組 III：全等 -/

class HilbertPlane (P : Type u) extends OrderedPlane P where
  /-- 線段（點集）之間的全等 -/
  SegCong : (P → Prop) → (P → Prop) → Prop
  /-- 角（點集）之間的全等 -/
  AngCong : (P → Prop) → (P → Prop) → Prop
  /-- III.1：在給定射線 OX 上可以截取與 AB 全等的線段 -/
  seg_transport : ∀ {A B O X : P}, A ≠ B → O ≠ X →
    ∃ Y, SameRay O X Y ∧ SegCong (seg A B) (seg O Y)
  /-- III.2：與同一線段全等的兩線段彼此全等 -/
  seg_common : ∀ {A B C D E F : P}, A ≠ B → C ≠ D → E ≠ F →
    SegCong (seg A B) (seg E F) → SegCong (seg C D) (seg E F) → SegCong (seg A B) (seg C D)
  /-- III.3：線段可以相加 -/
  seg_add : ∀ {A B C A' B' C' : P}, Btw A B C → Btw A' B' C' →
    SegCong (seg A B) (seg A' B') → SegCong (seg B C) (seg B' C') →
    SegCong (seg A C) (seg A' C')
  /-- III.4（存在）：在射線 OX 的指定一側（S 所在側）可以作出與 ∠ABC 全等的角 -/
  ang_transport : ∀ {A B C O X S : P} {l : Line}, Tri A B C → O ≠ X → On O l → On X l →
    ¬ On S l → ∃ Y, SameSide l S Y ∧ AngCong (ang A B C) (ang X O Y)
  /-- III.4（唯一）：這樣的射線只有一條 -/
  ang_unique : ∀ {A B C O X Y Z : P} {l : Line}, Tri A B C → O ≠ X → On O l → On X l →
    SameSide l Y Z → AngCong (ang A B C) (ang X O Y) → AngCong (ang A B C) (ang X O Z) →
    SameRay O Y Z
  /-- III.4（自反）：每個角與自己全等 -/
  ang_refl : ∀ {A B C : P}, Tri A B C → AngCong (ang A B C) (ang A B C)
  /-- III.5（SAS）：兩邊與夾角全等，則另一角也全等 -/
  sas_axiom : ∀ {A B C A' B' C' : P}, Tri A B C → Tri A' B' C' →
    SegCong (seg A B) (seg A' B') → SegCong (seg A C) (seg A' C') →
    AngCong (ang B A C) (ang B' A' C') → AngCong (ang A B C) (ang A' B' C')

section
variable {P : Type u} [HilbertPlane P]

/-- 線段全等 `AB ≅ CD`；依 Hilbert，線段的兩端點相異 -/
def SCong (A B C D : P) : Prop := A ≠ B ∧ C ≠ D ∧ HilbertPlane.SegCong (seg A B) (seg C D)

/-- 角全等 `∠ABC ≅ ∠DEF`；依 Hilbert，角的兩邊不共線 -/
def ACong (A B C D E F : P) : Prop :=
  Tri A B C ∧ Tri D E F ∧ HilbertPlane.AngCong (ang A B C) (ang D E F)

/-- 直角：與自己的鄰補角全等的角 -/
def RightAngle (A B C : P) : Prop := ∃ D, Btw A B D ∧ ACong A B C D B C

/-- 三角形全等：三邊三角都對應全等 -/
structure TriCong (A B C A' B' C' : P) : Prop where
  ab : SCong A B A' B'
  bc : SCong B C B' C'
  ca : SCong C A C' A'
  a : ACong C A B C' A' B'
  b : ACong A B C A' B' C'
  c : ACong B C A B' C' A'
end

/-! ## 公理組 IV：平行

Hilbert 只要求「至多一條」；存在性可由 I–III 證出（見 `parallel_exists`）。 -/

class EuclideanPlane (P : Type u) extends HilbertPlane P where
  /-- IV：過直線外一點至多有一條平行線 -/
  playfair : ∀ {A : P} {l m n : Line}, ¬ On A l → On A m → On A n →
    (¬ ∃ X, On X l ∧ On X m) → (¬ ∃ X, On X l ∧ On X n) → m = n

export EuclideanPlane (playfair)

/-! ## 公理組 V：連續 -/

/-- V.1（Archimedes）：從 A 出發沿射線 AB 反覆截取 CD，有限次後會超過 B。 -/
class ArchimedeanPlane (P : Type u) extends EuclideanPlane P where
  archimedes : ∀ {A B C D : P}, A ≠ B → C ≠ D → ∃ (n : Nat) (s : Nat → P),
    s 0 = A ∧ (∀ i, SCong C D (s i) (s (i + 1))) ∧ (∀ i, Btw (s i) (s (i + 1)) (s (i + 2))) ∧
    SameRay A B (s 1) ∧ Btw A B (s n)

/-- V.2（完備性）：保持所有關係的前提下，這個平面不能再加入新的點。

這是關於「所有擴張」的敘述，所以寫成性質而不是 class 的欄位。 -/
def LineComplete (P : Type u) [ArchimedeanPlane P] : Prop :=
  ∀ (Q : Type u) [ArchimedeanPlane Q] (f : P → Q),
    (∀ A B, f A = f B → A = B) →
    (∀ A B C, Col A B C ↔ Col (f A) (f B) (f C)) →
    (∀ A B C, Btw A B C ↔ Btw (f A) (f B) (f C)) →
    (∀ A B C D, SCong A B C D ↔ SCong (f A) (f B) (f C) (f D)) →
    (∀ A B C D E F, ACong A B C D E F ↔ ACong (f A) (f B) (f C) (f D) (f E) (f F)) →
    ∀ X : Q, ∃ A, f A = X

end Hilbert
