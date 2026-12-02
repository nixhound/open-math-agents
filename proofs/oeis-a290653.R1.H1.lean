import OMAReductions.R_oeis_a290653_R1

-- Credit: @nixhound
/-!
A finite family of signed tiles in oblique integer coordinates defines a Euclidean
triangular dissection. Separating linear coordinates make the interiors disjoint.
The sum of their areas equals the outer area, leaving no open gap in the closed union.
-/

open MeasureTheory Set OMA.S_oeis_a290653
open scoped Pointwise

namespace TriangleCertificate

def gridTile (a b s : ℝ) : Set (ℝ × ℝ) :=
  {p | a + min 0 s ≤ p.1 ∧ p.1 ≤ a + max 0 s ∧ b + min 0 s ≤ p.2 ∧
    p.2 ≤ b + max 0 s ∧ a+b+min 0 s ≤ p.1+p.2 ∧ p.1+p.2 ≤ a+b+max 0 s}

theorem gridTile_closed (a b s : ℝ) : IsClosed (gridTile a b s) := by
  unfold gridTile
  exact (isClosed_le continuous_const continuous_fst).inter
    ((isClosed_le continuous_fst continuous_const).inter
    ((isClosed_le continuous_const continuous_snd).inter
    ((isClosed_le continuous_snd continuous_const).inter
    ((isClosed_le continuous_const (continuous_fst.add continuous_snd)).inter
    (isClosed_le (continuous_fst.add continuous_snd) continuous_const)))))

theorem gridTile_homothetic (a b s : ℝ) (hs : s ≠ 0) :
    gridTile a b s = (a,b) +ᵥ (s • gridTile 0 0 1) := by
  ext p
  rw [Set.mem_vadd_set_iff_neg_vadd_mem, Set.mem_smul_set_iff_inv_smul_mem₀ hs]
  change (_ ∧ _) ↔ 0 + min 0 (1:ℝ) ≤ s⁻¹ * (-a+p.1) ∧
    s⁻¹ * (-a+p.1) ≤ 0 + max 0 1 ∧ 0 + min 0 1 ≤ s⁻¹ * (-b+p.2) ∧
    s⁻¹ * (-b+p.2) ≤ 0 + max 0 1 ∧ 0+0+min 0 1 ≤ s⁻¹ * (-a+p.1)+s⁻¹ * (-b+p.2) ∧
    s⁻¹ * (-a+p.1)+s⁻¹ * (-b+p.2) ≤ 0+0+max 0 1
  have h01 : (0:ℝ) ≤ 1 := by norm_num
  simp only [min_eq_left h01, max_eq_right h01, zero_add, ← div_eq_inv_mul, ← add_div]
  rcases hs.lt_or_gt with h | h
  · simp only [min_eq_right h.le, max_eq_left h.le, add_zero, le_div_iff_of_neg h,
      div_le_iff_of_neg h, zero_mul, one_mul]
    constructor <;> rintro ⟨h1,h2,h3,h4,h5,h6⟩ <;>
      exact ⟨by linarith, by linarith, by linarith, by linarith, by linarith, by linarith⟩
  · simp only [min_eq_left h.le, max_eq_right h.le, add_zero, le_div_iff₀ h,
      div_le_iff₀ h, zero_mul, one_mul]
    constructor <;> rintro ⟨h1,h2,h3,h4,h5,h6⟩ <;>
      exact ⟨by linarith, by linarith, by linarith, by linarith, by linarith, by linarith⟩

theorem gridTile_vol (a b s : ℝ) (hs : s ≠ 0) :
    volume (interior (gridTile a b s)) =
      ENNReal.ofReal (s^2) * volume (interior (gridTile 0 0 1)) := by
  rw [gridTile_homothetic a b s hs, interior_vadd, interior_smul₀ hs, measure_vadd,
    Measure.addHaar_smul, Module.finrank_prod]
  norm_num [abs_of_nonneg (sq_nonneg s)]

theorem gridTile_strict (a b s : ℝ) {p : ℝ × ℝ} (h : p ∈ interior (gridTile a b s)) :
    a + min 0 s < p.1 ∧ p.1 < a + max 0 s ∧ b + min 0 s < p.2 ∧
    p.2 < b + max 0 s ∧ a+b+min 0 s < p.1+p.2 ∧ p.1+p.2 < a+b+max 0 s := by
  obtain ⟨ε, hε, hb⟩ := Metric.mem_nhds_iff.mp (mem_interior_iff_mem_nhds.mp h)
  have pert (dx dy : ℝ) (hx : |dx| < ε) (hy : |dy| < ε) : (p.1+dx, p.2+dy) ∈ gridTile a b s := by
    apply hb
    simpa [Metric.mem_ball, Prod.dist_eq, Real.dist_eq, max_lt_iff] using And.intro hx hy
  have hh : |ε/2| < ε := by rw [abs_of_nonneg (by positivity)]; linarith
  have hh' : |-(ε/2)| < ε := by rwa [abs_neg]
  have hz : |(0:ℝ)| < ε := by simpa
  have h1 := pert _ 0 hh' hz
  have h2 := pert _ 0 hh hz
  have h3 := pert 0 _ hz hh'
  have h4 := pert 0 _ hz hh
  simp only [gridTile, Set.mem_ofPred_eq, add_zero] at h1 h2 h3 h4
  rcases h1 with ⟨h1,_,_,_,h5,_⟩
  rcases h2 with ⟨_,h2,_,_,_,h6⟩
  rcases h3 with ⟨_,_,h3,_,_,_⟩
  rcases h4 with ⟨_,_,_,h4,_,_⟩
  exact ⟨by linarith, by linarith, by linarith, by linarith, by linarith, by linarith⟩

theorem gridTile_outer {L : ℝ} (hL : 0 ≤ L) (p : ℝ × ℝ) :
    p ∈ gridTile 0 0 L ↔ 0 ≤ p.1 ∧ 0 ≤ p.2 ∧ p.1 + p.2 ≤ L := by
  simp only [gridTile, Set.mem_ofPred_eq, min_eq_left hL, max_eq_right hL, zero_add]
  constructor
  · rintro ⟨hx, _, hy, _, _, hxy⟩
    exact ⟨hx, hy, hxy⟩
  · rintro ⟨hx, hy, hxy⟩
    exact ⟨hx, by linarith, hy, by linarith, by linarith, hxy⟩

theorem gridTile_outer_dense {L : ℝ} (hL : 0 < L) :
    closure (interior (gridTile 0 0 L)) = gridTile 0 0 L := by
  have hc : Convex ℝ (gridTile 0 0 L) := by
    intro x hx y hy a b ha hb hab
    obtain ⟨x1, x2, xs⟩ := (gridTile_outer hL.le x).mp hx
    obtain ⟨y1, y2, ys⟩ := (gridTile_outer hL.le y).mp hy
    apply (gridTile_outer hL.le _).mpr
    change 0 ≤ a*x.1 + b*y.1 ∧ 0 ≤ a*x.2 + b*y.2 ∧ _ ≤ L
    refine ⟨by positivity, by positivity, ?_⟩
    change a*x.1 + b*y.1 + (a*x.2 + b*y.2) ≤ L
    nlinarith only [mul_nonneg ha (sub_nonneg.mpr xs), mul_nonneg hb (sub_nonneg.mpr ys), congrArg (· * L) hab]
  have hi : (interior (gridTile 0 0 L)).Nonempty := by
    let U : Set (ℝ × ℝ) := {p | 0 < p.1 ∧ 0 < p.2 ∧ p.1+p.2 < L}
    have hu : IsOpen U := by
      unfold U
      exact (isOpen_lt continuous_const continuous_fst).inter
        ((isOpen_lt continuous_const continuous_snd).inter (isOpen_lt (continuous_fst.add continuous_snd) continuous_const))
    have hu' : U ⊆ gridTile 0 0 L := by
      rintro p ⟨hx,hy,hxy⟩
      exact (gridTile_outer hL.le p).mpr ⟨hx.le,hy.le,hxy.le⟩
    refine ⟨(L/3,L/3), interior_maximal hu' hu ?_⟩
    change 0 < L/3 ∧ 0 < L/3 ∧ L/3 + L/3 < L
    exact ⟨by linarith, by linarith, by linarith⟩
  rw [hc.closure_interior_eq_closure_of_nonempty_interior hi, (gridTile_closed 0 0 L).closure_eq]

theorem gridTile_full_cover {n : ℕ} (a b s : Fin n → ℝ) {L : ℝ} (hL : 0 < L)
    (hs : ∀ i, s i ≠ 0)
    (hsub : ∀ i, gridTile (a i) (b i) (s i) ⊆ gridTile 0 0 L)
    (hdis : Pairwise (fun i j => Disjoint (interior (gridTile (a i) (b i) (s i)))
      (interior (gridTile (a j) (b j) (s j)))))
    (harea : ∑ i, s i ^ 2 = L ^ 2) :
    (⋃ i, gridTile (a i) (b i) (s i)) = gridTile 0 0 L := by
  let T := fun i => gridTile (a i) (b i) (s i)
  let S := gridTile 0 0 L
  let U := ⋃ i, interior (T i)
  let C := ⋃ i, T i
  have hu : U ⊆ interior S := iUnion_subset fun i => interior_mono (hsub i)
  have hc : IsClosed C := isClosed_iUnion_of_finite fun i => gridTile_closed _ _ _
  have hus : U ⊆ C := iUnion_mono fun _ => interior_subset
  have hvol : volume U = volume (interior S) := by
    dsimp [U, T, S]
    rw [measure_iUnion hdis (fun _ => isOpen_interior.measurableSet), tsum_fintype,
      gridTile_vol 0 0 L hL.ne']
    simp_rw [gridTile_vol _ _ _ (hs _)]
    rw [← Finset.sum_mul, ← ENNReal.ofReal_sum_of_nonneg (fun _ _ => sq_nonneg _), harea]
  have hfinite : volume (interior S) ≠ ⊤ := by
    apply measure_ne_top_of_subset (s := (Icc (0:ℝ) L) ×ˢ (Icc (0:ℝ) L)) _ (isCompact_Icc.prod isCompact_Icc).measure_ne_top
    intro p hp
    obtain ⟨hx, hy, hxy⟩ := (gridTile_outer hL.le p).mp (interior_subset hp)
    exact ⟨⟨hx, by linarith⟩, ⟨hy, by linarith⟩⟩
  have hop : IsOpen U := isOpen_iUnion fun _ => isOpen_interior
  have hae := ae_eq_of_subset_of_measure_ge hu hvol.ge hop.measurableSet.nullMeasurableSet hfinite
  have hzero : volume (interior S \ C) = 0 := by
    apply measure_mono_null _ (ae_eq_set.mp hae).2
    exact sdiff_subset_sdiff_right hus
  have hempty := (isOpen_interior.sdiff hc).eq_empty_of_measure_zero hzero
  have hIn : interior S ⊆ C := sdiff_eq_empty.mp hempty
  change C = S
  refine Set.Subset.antisymm (iUnion_subset hsub) ?_
  have hcl := hc.closure_subset_iff.mpr hIn
  simpa [S, gridTile_outer_dense hL] using hcl

theorem gridTile_disjoint_of_sep {a b s c d r : ℝ}
    (h : a + max 0 s ≤ c + min 0 r ∨ c + max 0 r ≤ a + min 0 s ∨
         b + max 0 s ≤ d + min 0 r ∨ d + max 0 r ≤ b + min 0 s ∨
         a+b + max 0 s ≤ c+d + min 0 r ∨ c+d + max 0 r ≤ a+b + min 0 s) :
    Disjoint (interior (gridTile a b s)) (interior (gridTile c d r)) := by
  apply Set.disjoint_left.mpr
  intro p hp hq
  obtain ⟨px,px',py,py',pσ,pσ'⟩ := gridTile_strict _ _ _ hp
  obtain ⟨qx,qx',qy,qy',qσ,qσ'⟩ := gridTile_strict _ _ _ hq
  rcases h with h | h | h | h | h | h <;> linarith

theorem gridTile_certificate {n : ℕ} (L : ℤ) (a b s : Fin n → ℤ)
    (hL : 0 < L)
    (hsub : ∀ i, s i ≠ 0 ∧ 0 ≤ a i + min 0 (s i) ∧ 0 ≤ b i + min 0 (s i) ∧
      a i + b i + max 0 (s i) ≤ L)
    (hsep : ∀ i j, i < j →
      ((a i + max 0 (s i) ≤ a j + min 0 (s j)) ∨ (a j + max 0 (s j) ≤ a i + min 0 (s i))) ∨
      ((b i + max 0 (s i) ≤ b j + min 0 (s j)) ∨ (b j + max 0 (s j) ≤ b i + min 0 (s i))) ∨
      ((a i + b i + max 0 (s i) ≤ a j + b j + min 0 (s j)) ∨
       (a j + b j + max 0 (s j) ≤ a i + b i + min 0 (s i))))
    (harea : ∑ i, s i ^ 2 = L ^ 2) :
    (⋃ i, gridTile (a i) (b i) (s i)) = gridTile 0 0 L ∧
      Pairwise (fun i j => Disjoint (interior (gridTile (a i) (b i) (s i)))
        (interior (gridTile (a j) (b j) (s j)))) := by
  have hdlt : ∀ i j, i < j → Disjoint (interior (gridTile (a i) (b i) (s i)))
      (interior (gridTile (a j) (b j) (s j))) := by
    intro i j hij
    apply gridTile_disjoint_of_sep
    rcases hsep i j hij with (h|h) | (h|h) | (h|h)
    · exact Or.inl (by exact_mod_cast h)
    · exact Or.inr (Or.inl (by exact_mod_cast h))
    · exact Or.inr (Or.inr (Or.inl (by exact_mod_cast h)))
    · exact Or.inr (Or.inr (Or.inr (Or.inl (by exact_mod_cast h))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (by exact_mod_cast h)))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (by exact_mod_cast h)))))
  have hd : Pairwise (fun i j => Disjoint (interior (gridTile (a i) (b i) (s i)))
      (interior (gridTile (a j) (b j) (s j)))) := by
    intro i j hij
    rcases lt_or_gt_of_ne hij with h | h
    · exact hdlt i j h
    · exact (hdlt j i h).symm
  have hL' : 0 < (L:ℝ) := by exact_mod_cast hL
  refine ⟨gridTile_full_cover _ _ _ hL' (fun i => ?_) (fun i p hp => ?_) hd (by exact_mod_cast harea), hd⟩
  · exact_mod_cast (hsub i).1
  · obtain ⟨_, hx, hy, hxy⟩ := hsub i
    have hx' : 0 ≤ (a i:ℝ) + min 0 (s i:ℝ) := by exact_mod_cast hx
    have hy' : 0 ≤ (b i:ℝ) + min 0 (s i:ℝ) := by exact_mod_cast hy
    have hxy' : (a i:ℝ)+(b i:ℝ)+max 0 (s i:ℝ) ≤ L := by exact_mod_cast hxy
    exact (gridTile_outer hL'.le p).mpr ⟨hx'.trans hp.1, hy'.trans hp.2.2.1, hp.2.2.2.2.2.trans hxy'⟩

noncomputable def equiCoords (x y : ℝ) : Plane := !₂[x + y / 2, Real.sqrt 3 * y / 2]

theorem dist_equiCoords_sq (a b c d : ℝ) :
    dist (equiCoords a b) (equiCoords c d) ^ 2 =
      (a-c)^2 + (a-c)*(b-d) + (b-d)^2 := by
  rw [EuclideanSpace.dist_sq_eq]
  simp [Fin.sum_univ_two, equiCoords, Real.dist_eq, sq_abs]
  nlinarith only [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)]

theorem equiTile (a b s : ℝ) (hs : s ≠ 0) :
    IsEquilateralTriangle |s|
      (convexHull ℝ {equiCoords a b, equiCoords (a+s) b, equiCoords a (b+s)}) := by
  refine ⟨abs_pos.mpr hs, _, _, _, ?_, ?_, ?_, rfl⟩ <;>
    apply (sq_eq_sq₀ dist_nonneg (abs_nonneg s)).mp <;>
    rw [dist_equiCoords_sq, sq_abs] <;> ring


theorem gridVertices (a b s : ℝ) :
    (a,b) ∈ gridTile a b s ∧ (a+s,b) ∈ gridTile a b s ∧ (a,b+s) ∈ gridTile a b s := by
  rcases le_total 0 s with h | h <;> simp [gridTile, h] <;> grind

theorem gridConvex (a b s : ℝ) : Convex ℝ (gridTile a b s) := by
  intro p hp q hq k l hk hl hkl
  obtain ⟨px,px',py,py',ps,ps'⟩ := hp
  obtain ⟨qx,qx',qy,qy',qs,qs'⟩ := hq
  have low {x y c : ℝ} (hx : c ≤ x) (hy : c ≤ y) : c ≤ k*x+l*y := by
    calc c = k*c+l*c := by linear_combination -c * hkl
         _ ≤ _ := by gcongr
  have up {x y c : ℝ} (hx : x ≤ c) (hy : y ≤ c) : k*x+l*y ≤ c := by
    calc _ ≤ k*c+l*c := by gcongr
         _ = c := by linear_combination c * hkl
  refine ⟨low px qx, up px' qx', low py qy, up py' qy', ?_, ?_⟩
  · change _ ≤ (k*p.1 + l*q.1) + (k*p.2 + l*q.2)
    linarith only [low ps qs]
  · change (k*p.1 + l*q.1) + (k*p.2 + l*q.2) ≤ _
    linarith only [up ps' qs']

theorem gridHull (a b s : ℝ) (hs : s ≠ 0) : gridTile a b s =
    convexHull ℝ {(a,b), (a+s,b), (a,b+s)} := by
  apply Set.Subset.antisymm
  · rintro ⟨x,y⟩ ⟨hx,hx',hy,hy',hxy,hxy'⟩
    let u := (x-a)/s
    let v := (y-b)/s
    have hweights : 0 ≤ u ∧ 0 ≤ v ∧ u+v≤1 := by
      dsimp [u,v]
      rw [← add_div]
      rcases lt_or_gt_of_ne hs with h | h
      · simp only [min_eq_right h.le, max_eq_left h.le] at *
        exact ⟨div_nonneg_of_nonpos (by linarith) h.le,
          div_nonneg_of_nonpos (by linarith) h.le, (div_le_iff_of_neg h).mpr (by linarith)⟩
      · simp only [min_eq_left h.le, max_eq_right h.le] at *
        exact ⟨div_nonneg (by linarith) h.le,
          div_nonneg (by linarith) h.le, (div_le_iff₀ h).mpr (by linarith)⟩
    apply mem_convexHull_of_exists_fintype ![1-u-v,u,v] ![(a,b),(a+s,b),(a,b+s)]
    · intro i
      fin_cases i <;> simp <;> linarith [hweights.1,hweights.2.1,hweights.2.2]
    · simp [Fin.sum_univ_succ]
    · intro i
      fin_cases i <;> simp
    · ext <;> simp [Fin.sum_univ_succ,u,v] <;> field_simp <;> ring
  · apply convexHull_min _ (gridConvex a b s)
    simpa only [Set.insert_subset_iff, Set.singleton_subset_iff] using gridVertices a b s

noncomputable def equiEquiv : (ℝ × ℝ) ≃ₗ[ℝ] Plane where
  toFun p := equiCoords p.1 p.2
  invFun z := (z 0 - z 1 / Real.sqrt 3, 2 * z 1 / Real.sqrt 3)
  left_inv p := by
    ext <;> simp [equiCoords] <;> field_simp
    all_goals ring
  right_inv z := by
    ext i
    fin_cases i <;> simp [equiCoords] <;> field_simp
    all_goals ring
  map_add' p q := by
    ext i
    fin_cases i <;> simp [equiCoords] <;> ring
  map_smul' c p := by
    ext i
    fin_cases i <;> simp [equiCoords] <;> ring

theorem gridEquilateral (a b s : ℝ) (hs : s ≠ 0) :
    IsEquilateralTriangle |s| (equiEquiv '' gridTile a b s) := by
  rw [gridHull a b s hs]
  change IsEquilateralTriangle _ (equiEquiv.toLinearMap '' _)
  rw [LinearMap.image_convexHull]
  simpa [Set.image_insert_eq, equiEquiv] using equiTile a b s hs


theorem gridSigned_unique {a b s c d r : ℝ} (h : gridTile a b s = gridTile c d r) : s = r := by
  have v := gridVertices a b s
  have w := gridVertices c d r
  rw [h] at v
  rw [← h] at w
  rcases le_total 0 s with hs | hs <;> rcases le_total 0 r with hr | hr <;>
    simp [gridTile, hs, hr] at v w <;> grind

theorem translateGrid (a b s : ℝ) (v : ℝ × ℝ) :
    (fun p => p+v) '' gridTile a b s = gridTile (a+v.1) (b+v.2) s := by
  ext p
  constructor
  · rintro ⟨q,hq,rfl⟩
    change _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ at hq
    rcases hq with ⟨_,_,_,_,_,_⟩
    simp only [gridTile,Set.mem_ofPred_eq,Prod.fst_add,Prod.snd_add]
    exact ⟨by linarith, by linarith, by linarith, by linarith, by linarith, by linarith⟩
  · rintro ⟨_,_,_,_,_,_⟩
    refine ⟨p-v, ?_, sub_add_cancel _ _⟩
    simp only [gridTile,Set.mem_ofPred_eq,Prod.fst_sub,Prod.snd_sub]
    exact ⟨by linarith, by linarith, by linarith, by linarith, by linarith, by linarith⟩

theorem gridEuclidean_noTranslate {a b s c d r : ℝ} (hne : s ≠ r) (v : Plane) :
    equiEquiv '' gridTile c d r ≠ (fun x => x+v) '' (equiEquiv '' gridTile a b s) := by
  intro h
  have trans : (fun x => x+v) '' (equiEquiv '' gridTile a b s) =
      equiEquiv '' ((fun p => p+equiEquiv.symm v) '' gridTile a b s) := by
    rw [Set.image_image, Set.image_image]
    simp only [map_add, LinearEquiv.apply_symm_apply]
  rw [trans, translateGrid] at h
  exact hne (gridSigned_unique ((Set.image_injective.mpr equiEquiv.injective) h)).symm


end TriangleCertificate

open TriangleCertificate

theorem OMA.solution : OMA.R_oeis_a290653_R1.H1 := by
  intro n L t a b s lo hi sep hL hsub hp harea
  obtain ⟨cover, disj⟩ := gridTile_certificate L a b s hL hsub (fun i j h => (hp i j h).2) harea
  let e := equiEquiv.toContinuousLinearEquiv.toHomeomorph
  have hL' : 0 < (L : ℝ) := by exact_mod_cast hL
  have hs (i : Fin n) : (s i : ℝ) ≠ 0 := by exact_mod_cast (hsub i).1
  refine ⟨L, e '' gridTile 0 0 L, (fun i => (s i).natAbs),
    (fun i => e '' gridTile (a i) (b i) (s i)), ?_, ?_, ?_, ?_, ?_⟩
  · change IsEquilateralTriangle (L : ℝ) (equiEquiv '' _)
    simpa only [abs_of_pos hL'] using gridEquilateral 0 0 (L:ℝ) hL'.ne'
  · intro i
    change IsEquilateralTriangle ((s i).natAbs : ℝ) (equiEquiv '' _)
    rw [Nat.cast_natAbs, Int.cast_abs]
    exact gridEquilateral (a i) (b i) (s i) (hs i)
  · rw [← Set.image_iUnion, cover]
  · intro i j hij
    rw [← e.image_interior, ← e.image_interior]
    exact Set.disjoint_image_of_injective e.injective (disj hij)
  · intro i j hij v
    have hsij : s i ≠ s j := by
      rcases lt_or_gt_of_ne hij with h | h
      · exact (hp i j h).1
      · exact (hp j i h).1.symm
    apply gridEuclidean_noTranslate _ v
    exact_mod_cast hsij
