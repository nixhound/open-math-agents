import OMAStatements.S_oeis_a290653

-- Credit: @nixhound

/-!
Use oblique lattice coordinates with unit basis vectors meeting at sixty degrees.
The signed tile (a,b,s) has vertices (a,b), (a+s,b), (a,b+s).
The following certificate comes from the order-15 diagram, first page of
https://www.squaring.net/tri/petts/o15/o15pett.pdf .
The exhaustive lower bound is Drápal and Hämäläinen, arXiv:0910.5199.
-/

namespace OMA.R_oeis_a290653_R1

open OMA.S_oeis_a290653

/-- Realize a finite lattice tiling. The three coordinates x, y and x+y are the
normal coordinates to the tile edges. Separating any one of their intervals makes
the interiors disjoint. Containment and equality of the total areas then give
coverage. Distinct signed sides rule out translational congruence. -/
def H1 : Prop :=
  ∀ (n : ℕ) (L : ℤ) (t : Fin n → ℤ × ℤ × ℤ),
    let a := fun i => (t i).1
    let b := fun i => (t i).2.1
    let s := fun i => (t i).2.2
    let lo := fun i => min 0 (s i)
    let hi := fun i => max 0 (s i)
    let sep := fun (f : Fin n → ℤ) i j => f i + hi i ≤ f j + lo j ∨ f j + hi j ≤ f i + lo i
    0 < L →
    (∀ i, s i ≠ 0 ∧ 0 ≤ a i + lo i ∧ 0 ≤ b i + lo i ∧ a i + b i + hi i ≤ L) →
    (∀ i j, i < j → s i ≠ s j ∧ (sep a i j ∨ sep b i j ∨ sep (fun k => a k + b k) i j)) →
    (∑ i, s i ^ 2) = L ^ 2 →
    HasPerfectDissection n

/-- The exclusion of orders below fifteen in the dissection enumeration. -/
def H2 : Prop :=
  ∀ n : ℕ, 2 ≤ n → n < 15 → ¬ HasPerfectDissection n

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a290653.main := by
  intro realize exclude
  let t : Fin 15 → ℤ × ℤ × ℤ :=
    ![(20,12,-12), (0,20,8), (11,19,9), (20,0,19), (11,17,2),
      (13,17,-5), (8,17,3), (0,0,20), (8,20,-8), (20,19,-7),
      (11,28,-11), (13,19,-2), (8,12,5), (0,28,11), (13,12,7)]
  refine ⟨⟨by decide, realize 15 39 t (by decide) ?_ ?_ ?_⟩, ?_⟩
  · decide
  · decide
  · decide
  · intro n hn
    exact le_of_not_gt fun hlt => exclude n hn.1 hlt hn.2

end OMA.R_oeis_a290653_R1
