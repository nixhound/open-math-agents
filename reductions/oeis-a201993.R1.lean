import OMAStatements.S_oeis_a201993

-- Reduction oeis-a201993.R1 of A201993: Conjectured lower bound for the number of circles of radius 1 that can be packed into a circle of radius n.
-- Credit: @nixhound
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.

namespace OMA.R_oeis_a201993_R1

open OMA.S_oeis_a201993 Filter Topology

/-- At the tabulated radii, one exact rational configuration suffices. -/
def H1 : Prop := ∀ r : ℕ, r ≤ 26 → ∃ (s : ℕ) (G : Finset (Fin 2 → ℤ)),
  0 < s ∧ 1 + rho * ((r : ℝ)+1) * ((r : ℝ)-1) + ((r : ℝ)+1)/2 ≤ G.card ∧
  (∀ p ∈ G, ∑ i, p i^2 ≤ ((s:ℤ)*r)^2) ∧
  ∀ p ∈ G, ∀ q ∈ G, p ≠ q → (2*(s:ℤ))^2 ≤ ∑ i, (p i-q i)^2

/-- Beyond the tables, each precision asks for an independent set in a finite
integer disc. The relaxed inequalities also allow rigid irrational packings. -/
def H2 : Prop := ∀ r : ℕ, 27 ≤ r → ∀ s : ℕ, 2 ≤ s →
  ∃ G : Finset (Fin 2 → ℤ),
    1 + rho * ((r : ℝ)+1) * ((r : ℝ)-1) + ((r : ℝ)+1)/2 ≤ G.card ∧
    (∀ p ∈ G, ∑ i, p i^2 ≤ ((s:ℤ)*r+1)^2) ∧
    ∀ p ∈ G, ∀ q ∈ G, p ≠ q → (2*(s:ℤ)-2)^2 ≤ ∑ i, (p i-q i)^2

-- The demand identity and compactness argument build on earlier @nixhound desk notes.
theorem a_closed {n : ℕ} (hn : 1 ≤ n) : a n = ⌈1 + rho * n * ((n:ℝ)-2) + n/2⌉₊ := by
  have hr : 0 < rho := by unfold rho; positivity
  have hd : 0 < 4*rho := by positivity
  have hn' : 1 ≤ (n : ℝ) := by exact_mod_cast hn
  have hp : 0 < ((n : ℝ)-1)*(4*rho)+1 := by
    have := mul_nonneg (sub_nonneg.mpr hn') hd.le
    linarith
  unfold a
  have he : {k : ℕ | (n : ℝ) ≤ 1 + (Real.sqrt ((4*rho-1)^2+16*rho*((k:ℝ)-1))-1)/(4*rho)} =
      Set.Ici ⌈1 + rho * n * ((n:ℝ)-2) + n/2⌉₊ := by
    ext k
    simp only [Set.mem_ofPred_eq, Set.mem_Ici, Nat.ceil_le]
    rw [← sub_le_iff_le_add', le_div_iff₀ hd, le_sub_iff_add_le, Real.le_sqrt' hp]
    have hi : ((4*rho-1)^2+16*rho*((k:ℝ)-1)) - (((n:ℝ)-1)*(4*rho)+1)^2 =
        (16*rho)*((k:ℝ)-(1 + rho*n*((n:ℝ)-2)+n/2)) := by ring
    rw [← sub_nonneg, hi, mul_nonneg_iff_of_pos_left (by positivity : 0 < 16*rho), sub_nonneg]
  rw [he, csInf_Ici]

theorem exact_of_approx {k : ℕ} (R : ℝ)
    (h : ∀ m : ℕ, ∃ c : Fin k → EuclideanSpace ℝ (Fin 2),
      (∀ i, ‖c i‖ ≤ R + 1/((m:ℝ)+1)) ∧
      ∀ i j, i ≠ j → 2 - 1/((m:ℝ)+1) ≤ dist (c i) (c j)) :
    ∃ c : Fin k → EuclideanSpace ℝ (Fin 2), (∀ i, ‖c i‖ ≤ R) ∧ ∀ i j, i ≠ j → 2 ≤ dist (c i) (c j) := by
  choose c hn hd using h
  have K := isCompact_univ_pi (fun _ : Fin k => isCompact_closedBall (0:EuclideanSpace ℝ (Fin 2)) (R+1))
  obtain ⟨p, _, φ, hφ, hp⟩ := K.tendsto_subseq (x := c) (by
    intro m i _
    rw [Metric.mem_closedBall, dist_zero_right]
    exact (hn m i).trans (by gcongr; exact (div_le_one (by positivity)).mpr (by linarith [Nat.cast_nonneg (α := ℝ) m])))
  have lim (i : Fin k) : Tendsto (fun m => c (φ m) i) atTop (𝓝 (p i)) :=
    (tendsto_pi_nhds.mp hp) i
  have eps : Tendsto (fun m => 1/((φ m:ℝ)+1)) atTop (𝓝 0) :=
    tendsto_one_div_add_atTop_nhds_zero_nat.comp hφ.tendsto_atTop
  refine ⟨p, fun i => ?_, fun i j hij => ?_⟩
  · have H := le_of_tendsto_of_tendsto' (lim i).norm (tendsto_const_nhds.add eps)
        (fun m => hn (φ m) i)
    simpa using H
  · have H := le_of_tendsto_of_tendsto' (tendsto_const_nhds.sub eps) ((lim i).dist (lim j))
        (fun m => hd (φ m) i j hij)
    simpa using H


lemma select_points {r : ℕ} (G : Finset (Fin 2 → ℤ))
    (h : 1 + rho*((r:ℝ)+1)*((r:ℝ)-1) + ((r:ℝ)+1)/2 ≤ G.card) :
    ∃ e : Fin (a (r+1)) ↪ (Fin 2 → ℤ), ∀ i, e i ∈ G := by
  have hc : a (r+1) ≤ G.card := by
    rw [a_closed (by omega), Nat.ceil_le]
    push_cast
    simpa only [show (r:ℝ)+1-2 = (r:ℝ)-1 by ring] using h
  let f := (Fin.castLEEmb hc).trans (Finset.equivFin G).symm.toEmbedding
  exact ⟨f.trans (Function.Embedding.subtype _), fun i => (f i).property⟩

lemma grid_norm {p : Fin 2 → ℤ} {b : ℤ} (hb : 0 ≤ b) (hw : ∑ i, p i^2 ≤ b^2) :
    ‖(WithLp.toLp 2 fun i => (p i:ℝ))‖ ≤ (b:ℝ) := by
  have he := EuclideanSpace.real_norm_sq_eq (WithLp.toLp 2 fun i => (p i:ℝ))
  have h : ∑ i, (p i:ℝ)^2 ≤ (b:ℝ)^2 := by exact_mod_cast hw
  change ‖_‖^2 = ∑ i, (p i:ℝ)^2 at he
  nlinarith [show (0:ℝ) ≤ b by exact_mod_cast hb]

lemma grid_dist {p q : Fin 2 → ℤ} {b : ℤ} (hd : b^2 ≤ ∑ i, (p i-q i)^2) :
    (b:ℝ) ≤ dist (WithLp.toLp 2 fun i => (p i:ℝ)) (WithLp.toLp 2 fun i => (q i:ℝ)) := by
  rw [dist_eq_norm]
  have he := EuclideanSpace.real_norm_sq_eq ((WithLp.toLp 2 fun i => (p i:ℝ)) -
    (WithLp.toLp 2 fun i => (q i:ℝ)))
  change ‖_‖^2 = ∑ i, ((p i:ℝ)-(q i:ℝ))^2 at he
  have h : (b:ℝ)^2 ≤ ∑ i, ((p i:ℝ)-(q i:ℝ))^2 := by exact_mod_cast hd
  nlinarith [norm_nonneg ((WithLp.toLp 2 fun i => (p i:ℝ)) - (WithLp.toLp 2 fun i => (q i:ℝ)))]

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a201993.main := by
  intro small tail n hn
  obtain ⟨r,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n ≠ 0)
  simp only [Nat.succ_eq_add_one, Nat.cast_add, Nat.cast_one, add_sub_cancel_right]
  by_cases hr : r ≤ 26
  · obtain ⟨s,G,hs,hc,hw,hd⟩ := small r hr
    obtain ⟨e,he⟩ := select_points G hc
    have hs' : (0:ℝ) < s := by exact_mod_cast hs
    refine ⟨fun i => (s:ℝ)⁻¹ • WithLp.toLp 2 (fun t => (e i t:ℝ)), fun i => ?_, fun i j hij => ?_⟩
    · rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hs'), inv_mul_le_iff₀ hs']
      exact_mod_cast grid_norm (by positivity) (hw _ (he i))
    · rw [dist_smul₀, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hs'), le_inv_mul_iff₀ hs', mul_comm]
      exact_mod_cast grid_dist (hd _ (he i) _ (he j) (e.injective.ne hij))
  · apply exact_of_approx
    intro m
    let s := 2*(m+1)
    have hscale : (s:ℝ) = 2*((m:ℝ)+1) := by simp [s]
    have hs : (0:ℝ) < s := by rw [hscale]; positivity
    obtain ⟨G,hc,hw,hd⟩ := tail r (by omega) s (by dsimp [s]; omega)
    obtain ⟨e,he⟩ := select_points G hc
    refine ⟨fun i => (s:ℝ)⁻¹ • WithLp.toLp 2 (fun t => (e i t:ℝ)), fun i => ?_, fun i j hij => ?_⟩
    · have h := grid_norm (by positivity) (hw _ (he i))
      push_cast at h
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hs), inv_mul_le_iff₀ hs]
      have hm : 0 < (m:ℝ)+1 := by positivity
      rw [hscale] at h ⊢
      field_simp [hm.ne']
      nlinarith [mul_le_mul_of_nonneg_right h hm.le]
    · have h := grid_dist (hd _ (he i) _ (he j) (e.injective.ne hij))
      push_cast at h
      rw [dist_smul₀, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hs), le_inv_mul_iff₀ hs]
      have hm : 0 < (m:ℝ)+1 := by positivity
      rw [hscale] at h ⊢
      field_simp [hm.ne']
      nlinarith [mul_le_mul_of_nonneg_right h hm.le]

end OMA.R_oeis_a201993_R1
