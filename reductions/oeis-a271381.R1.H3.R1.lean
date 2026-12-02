import OMAReductions.R_oeis_a271381_R1

/-!
For the five-term Waring problem, removing a common fourth power rescales the two
squares and the three biquadrates by different factors. Another elementary family
of solutions comes from adding zero to three unit biquadrates to two squares.
On one primitive congruence class the identity
`x^4 + y^4 + (x+y)^4 = 2*(x^2+x*y+y^2)^2` leaves a binary quadratic norm
search. Compare Friedlander and Wooley, https://arxiv.org/abs/1211.1823.
-/

namespace OMA.R_oeis_a271381_R1_H3_R1

/-- On the class 3 mod 4 excluding 2 mod 3, seek a binary norm whose doubled
square leaves a sum of two squares. -/
def H1 : Prop :=
  ∀ n : ℕ, 256 ≤ n → (∀ d : ℕ, 2 ≤ d → ¬ d^4 ∣ n) →
    (∀ j ≤ 3, ∀ u v : ℕ, n ≠ u^2 + v^2 + j) →
    n % 4 = 3 → n % 3 ≠ 2 →
    ∃ a b u v : ℕ, n = u^2 + v^2 + 2 * (a^2 + a*b + b^2)^2

/-- The complementary primitive integers, after removing all shifts by up to
three unit biquadrates, need a representation using a nonunit biquadrate. -/
def H2 : Prop :=
  ∀ n : ℕ, 256 ≤ n → (∀ d : ℕ, 2 ≤ d → ¬ d^4 ∣ n) →
    (∀ j ≤ 3, ∀ u v : ℕ, n ≠ u^2 + v^2 + j) →
    (n % 4 ≠ 3 ∨ n % 3 = 2) →
    ∃ u v x y z : ℕ, 2 ≤ z ∧ n = u^2 + v^2 + x^4 + y^4 + z^4

section

set_option maxRecDepth 4096 in
set_option maxHeartbeats 1000000 in
private theorem small (n : ℕ) (hn : n < 256) :
    ∃ u v x y z : ℕ, n = u^2 + v^2 + x^4 + y^4 + z^4 := by
  let shifts : List (ℕ × ℕ × ℕ) :=
    [(0,0,0), (0,0,1), (0,1,1), (1,1,1), (0,1,2), (1,1,3), (0,1,3),
     (0,0,2), (1,2,2), (1,1,2)]
  have check : ∀ t : Fin 256, ∃ i : Fin 10, ∃ u : Fin 16,
      let q := shifts.getD i.val (0,0,0)
      let s := u.val^2 + q.1^4 + q.2.1^4 + q.2.2^4
      t.val = (t.val - s).sqrt^2 + s := by decide +kernel
  obtain ⟨i,u,h⟩ := check ⟨n,hn⟩
  let q := shifts.getD i.val (0,0,0)
  let s := u.val^2 + q.1^4 + q.2.1^4 + q.2.2^4
  refine ⟨(n-s).sqrt, u.val, q.1, q.2.1, q.2.2, ?_⟩
  change n = (n-s).sqrt^2 + s at h
  dsimp [s] at h ⊢
  omega

private theorem represent (h1 : H1) (h2 : H2) (n : ℕ) :
    ∃ u v x y z : ℕ, n = u^2 + v^2 + x^4 + y^4 + z^4 := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    by_cases hn : n < 256
    · exact small n hn
    by_cases prim : ∀ d : ℕ, 2 ≤ d → ¬ d^4 ∣ n
    · by_cases hard : ∀ j ≤ 3, ∀ u v : ℕ, n ≠ u^2 + v^2 + j
      · by_cases classA : n % 4 = 3 ∧ n % 3 ≠ 2
        · obtain ⟨a,b,u,v,he⟩ := h1 n (by omega) prim hard classA.1 classA.2
          refine ⟨u,v,a,b,a+b, ?_⟩
          rw [he]
          ring
        · obtain ⟨u,v,x,y,z,_,he⟩ := h2 n (by omega) prim hard (by omega)
          exact ⟨u,v,x,y,z,he⟩
      · push Not at hard
        obtain ⟨j,hj,u,v,he⟩ := hard
        interval_cases j
        · exact ⟨u,v,0,0,0,by simpa [add_assoc] using he⟩
        · exact ⟨u,v,0,0,1,by simpa [add_assoc] using he⟩
        · exact ⟨u,v,0,1,1,by simpa [add_assoc] using he⟩
        · exact ⟨u,v,1,1,1,by simpa [add_assoc] using he⟩
    · push Not at prim
      obtain ⟨d,hd,m,hm⟩ := prim
      have hd' : 1 < d^4 := one_lt_pow₀ (by omega) (by decide)
      have hmpos : 0 < m := by
        by_contra! h
        have : m = 0 := by omega
        simp [this] at hm
        omega
      obtain ⟨u,v,x,y,z,he⟩ := ih m (by nlinarith)
      refine ⟨d^2*u,d^2*v,d*x,d*y,d*z, ?_⟩
      rw [hm, he]
      ring

end

theorem main : H1 → H2 → OMA.R_oeis_a271381_R1.H3 := by
  intro h1 h2 n _
  obtain ⟨u,v,x,y,z,he⟩ := represent h1 h2 n
  refine ⟨x,y,z,by omega, Nat.eq_sq_add_sq_iff.mp ⟨u,v,by omega⟩⟩

end OMA.R_oeis_a271381_R1_H3_R1
