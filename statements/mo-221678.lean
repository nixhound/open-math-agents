import Mathlib

/-!
# Connected cones in the boundary of a one-ended hyperbolic group

Source: https://mathoverflow.net/questions/221678
Credit: @nixhound

For a finite generating set we use the undirected Cayley graph. Its Gromov boundary
is the space of geodesic rays from the identity, with asymptotic rays identified.
The topology of pointwise convergence on vertex sequences is convergence on finite
initial segments, since the vertex set is discrete. The quotient gives the usual
boundary topology of a locally finite hyperbolic Cayley graph.
-/

namespace OMA.S_mo_221678

/-- The four-point condition on the word metric. An integral additive error suffices. -/
def FourPoint {G : Type*} (X : SimpleGraph G) : Prop :=
  ∃ D : ℕ, ∀ a b c d : G,
    X.dist a b + X.dist c d ≤
      max (X.dist a c + X.dist b d) (X.dist a d + X.dist b c) + D

/-- A locally finite connected graph has one end when deleting any finite set of vertices
leaves exactly one infinite component. -/
def OneEnded {G : Type*} (X : SimpleGraph G) : Prop :=
  ∀ K : Finset G, ∃! C : X.ComponentCompl (K : Set G), C.supp.Infinite

/-- Unit-speed geodesic rays based at the identity, parametrized by integer time. -/
abbrev BasedRay {G : Type*} [One G] (X : SimpleGraph G) :=
  {r : ℕ → G // r 0 = 1 ∧ ∀ i j : ℕ, i ≤ j → X.dist (r i) (r j) = j - i}

/-- Two rays from the same vertex are asymptotic if their synchronous distance stays bounded. -/
def Asymptotic {G : Type*} [One G] (X : SimpleGraph G) (r s : BasedRay X) : Prop :=
  ∃ B : ℕ, ∀ i, X.dist (r.val i) (s.val i) ≤ B

/-- The shadow of `g` consists of endpoints admitting at least one ray through `g`.
`IsPreconnected` is ordinary connectedness allowing the empty set, as can occur at a dead end. -/
def HasConnectedCones {G : Type*} [One G] (X : SimpleGraph G) : Prop :=
  letI : TopologicalSpace G := ⊥
  ∀ g : G, IsPreconnected
    (Quot.mk (Asymptotic X) '' {r : BasedRay X | ∃ i : ℕ, r.val i = g})

/-- Does every one-ended hyperbolic group admit a finite generating set for which all
cones in the boundary of its Cayley graph are connected? -/
theorem main :
    ∀ (G : Type) [Group G],
      (∃ S : Finset G, (SimpleGraph.mulCayley (S : Set G)).Connected ∧
        OneEnded (SimpleGraph.mulCayley (S : Set G)) ∧
        FourPoint (SimpleGraph.mulCayley (S : Set G))) →
      ∃ T : Finset G, (SimpleGraph.mulCayley (T : Set G)).Connected ∧
        HasConnectedCones (SimpleGraph.mulCayley (T : Set G)) := by
  sorry

end OMA.S_mo_221678
