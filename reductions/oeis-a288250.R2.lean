import OMAStatements.S_oeis_a288250

-- Reduction oeis-a288250.R2
-- Credit: @nixhound
-- The initial n = 22..24 coordinate data come from Tom Sirgedas (Polygonal Areas, 2017).
-- Larger witnesses were constructed by attaching determinant-one lattice triangles.

namespace OMA.R_oeis_a288250_R2

open OMA.S_oeis_a288250

theorem separation_iff (a b c d : ℤ × ℤ) (hn : det (b-a) (d-c) ≠ 0) :
    Disjoint (segment ℝ (overReals a) (overReals b))
      (segment ℝ (overReals c) (overReals d)) ↔ (((det (c-a) (d-c) : ℚ) / det (b-a) (d-c)) ∉ Set.Icc 0 1 ∨ ((det (c-a) (b-a) : ℚ) / det (b-a) (d-c)) ∉ Set.Icc 0 1) := by
  let T : ℚ × ℚ := (((det (c-a) (d-c) : ℚ) / det (b-a) (d-c)), ((det (c-a) (b-a) : ℚ) / det (b-a) (d-c)))
  let P (u v : ℤ × ℤ) (t : ℝ) := overReals u + t • (overReals v - overReals u)
  have eq_iff (s t : ℝ) : P a b s = P c d t ↔ s = (T.1 : ℝ) ∧ t = (T.2 : ℝ) := by
    rcases a with ⟨ax,ay⟩
    rcases b with ⟨bx,by'⟩
    rcases c with ⟨cx,cy⟩
    rcases d with ⟨dx,dy⟩
    simp [det] at hn
    have nz : ((bx:ℝ)-ax)*(dy-cy)-((by':ℝ)-ay)*(dx-cx) ≠ 0 := by exact_mod_cast hn
    simp [T,det,P,overReals,Prod.ext_iff]
    constructor
    · rintro ⟨hx,hy⟩
      constructor
      · apply (eq_div_iff nz).2
        linear_combination ((dy:ℝ)-cy)*hx - ((dx:ℝ)-cx)*hy
      · apply (eq_div_iff nz).2
        linear_combination ((by':ℝ)-ay)*hx - ((bx:ℝ)-ax)*hy
    · rintro ⟨hs,ht⟩
      have es := (eq_div_iff nz).1 hs
      have et := (eq_div_iff nz).1 ht
      constructor
      · apply mul_right_cancel₀ nz
        linear_combination ((bx:ℝ)-ax)*es - ((dx:ℝ)-cx)*et
      · apply mul_right_cancel₀ nz
        linear_combination ((by':ℝ)-ay)*es - ((dy:ℝ)-cy)*et
  rw [Set.disjoint_iff]
  simp only [segment_eq_image' ℝ, Set.subset_def, Set.mem_inter_iff, Set.mem_image,
    Set.mem_empty_iff_false]
  change (∀ z, ((∃ s ∈ Set.Icc 0 1, P a b s = z) ∧
    (∃ t ∈ Set.Icc 0 1, P c d t = z)) → False) ↔ _
  have castI (q : ℚ) : (q : ℝ) ∈ Set.Icc 0 1 ↔ q ∈ Set.Icc 0 1 := by
    simp only [Set.mem_Icc]; norm_cast
  constructor
  · intro h
    by_contra! hbad
    have hs : T.1 ∈ Set.Icc 0 1 ∧ T.2 ∈ Set.Icc 0 1 := by
      simpa [T] using hbad
    exact h _ ⟨⟨_,(castI _).2 hs.1,(eq_iff _ _).2 ⟨rfl,rfl⟩⟩,⟨_,(castI _).2 hs.2,rfl⟩⟩
  · rintro h _ ⟨⟨s,hs,rfl⟩,⟨t,ht,he⟩⟩
    obtain ⟨rfl,rfl⟩ := (eq_iff _ _).1 he.symm
    exact h.elim (fun f => f ((castI _).1 hs)) (fun f => f ((castI _).1 ht))

theorem valid_iff {n : ℕ} (v : Fin n → ℤ × ℤ) : Valid v ↔
  (let edge := fun i => v (nextVertex i) - v i
  (∀ i j, i ≠ j → det (edge i) (edge j) ≠ 0) ∧
  ∀ i j, i ≠ j → nextVertex i ≠ j → nextVertex j ≠ i →
    let D : ℚ := det (edge i) (edge j)
    let w := v j - v i
    (det w (edge j) : ℚ) / D ∉ Set.Icc 0 1 ∨ (det w (edge i) : ℚ) / D ∉ Set.Icc 0 1) := by
  constructor <;> rintro ⟨h,s⟩ <;> refine ⟨h,?_⟩ <;> intro i j ij hi hj
  · exact (separation_iff _ _ _ _ (h i j ij)).1 (s i j ij hi hj)
  · exact (separation_iff _ _ _ _ (h i j ij)).2 (s i j ij hi hj)

theorem parameter_test (a b : ℤ) :
    (a : ℚ) / b ∈ Set.Icc 0 1 ↔ b = 0 ∨ (0 ≤ a ∧ a ≤ b) ∨ (b ≤ a ∧ a ≤ 0) := by
  rw [Set.mem_Icc,div_nonneg_iff,div_le_one_iff]
  norm_cast
  omega


/-- Frame rigidity. Any polygon reaching the proposed area must contain one of the
two specified boundary paths after a square symmetry. -/
def H1 : Prop := ∀ n : ℕ, 22 ≤ n → n ≤ 28 → ∀ p : Equiv.Perm (Fin n) × Equiv.Perm (Fin n),
  Valid (point p.1 p.2) → (if n = 22 then 778 else 2*n^2 - 9*(n-1)) ≤ twiceArea (point p.1 p.2) →
  ∃ sx sy sw : Bool,
    let v := fun i => OMA.S_oeis_a288250.symm n sx sy sw (point p.1 p.2 i)
    let edge := fun (u w : ℤ × ℤ) =>
      ∃ i, (v i = u ∧ v (nextVertex i) = w) ∨ (v i = w ∧ v (nextVertex i) = u)
    let N : ℤ := n
    let l : ℤ × ℤ := (1,N-1)
    let b : ℤ × ℤ := (N-1,1)
    (edge l (N,N) ∧ edge (N,N) b) ∨
      (edge l (N-2,N) ∧ edge (N-2,N) (N,N-2) ∧ edge (N,N-2) b)

open Classical in
/-- Count configurations that complete either frame above the cutoff. Recording the
area along with its symmetry key also detects a completion exceeding the cutoff. -/
def H2 : Prop := ∀ n : ℕ, 22 ≤ n → n ≤ 28 →
  let frame := fun p : Equiv.Perm (Fin n) × Equiv.Perm (Fin n) => ∃ sx sy sw : Bool,
    let v := fun i => OMA.S_oeis_a288250.symm n sx sy sw (point p.1 p.2 i)
    let edge := fun (u w : ℤ × ℤ) =>
      ∃ i, (v i = u ∧ v (nextVertex i) = w) ∨ (v i = w ∧ v (nextVertex i) = u)
    let N : ℤ := n
    let l : ℤ × ℤ := (1,N-1)
    let b : ℤ × ℤ := (N-1,1)
    (edge l (N,N) ∧ edge (N,N) b) ∨
      (edge l (N-2,N) ∧ edge (N-2,N) (N,N-2) ∧ edge (N,N-2) b)
  let completions := Finset.univ.filter fun p : Equiv.Perm (Fin n) × Equiv.Perm (Fin n) =>
    Valid (point p.1 p.2) ∧ (if n = 22 then 778 else 2*n^2 - 9*(n-1)) ≤ twiceArea (point p.1 p.2) ∧ frame p
  (completions.image (fun p => (twiceArea (point p.1 p.2), canonKey n p))).card ≤
    ([6,3,3,6,19,36,61] : List ℕ).getD (n-22) 0

theorem counted {α : Type*} {k T : ℕ} (hk : 0 < k) (V : α → Prop) (A key : α → ℕ)
    (high maxima : Finset α)
    (contains : ∀ q, V q → T ≤ A q → q ∈ high)
    (memmax : ∀ q, q ∈ maxima ↔ V q ∧ ∀ r, V r → A r ≤ A q)
    (cap : (high.image (fun q => (A q,key q))).card ≤ k)
    (p : Fin k → α) (ok : ∀ i, V (p i) ∧ A (p i) = T)
    (inj : Function.Injective (fun i => key (p i))) : (maxima.image key).card = k := by
  let records := high.image fun q => (A q,key q)
  let w (i : Fin k) := key (p i)
  let samples := Finset.univ.image fun i => (T,w i)
  have hc : records.card ≤ k := cap
  have wi : Function.Injective (fun i => (T,w i)) := fun i j h => inj (congrArg Prod.snd h)
  have sc : samples.card = k := by simp [samples,Finset.card_image_of_injective _ wi]
  have present (q : α) (hv : V q) (ha : T ≤ A q) : (A q,key q) ∈ records :=
    Finset.mem_image.mpr ⟨q,contains q hv ha,rfl⟩
  have eqs : samples = records := by
    apply Finset.eq_of_subset_of_card_le _ (by omega)
    intro z hz
    obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp hz
    simpa only [(ok i).2,w] using present (p i) (ok i).1 (ok i).2.ge
  have sample (q : α) (hv : V q) (ha : T ≤ A q) :
      ∃ i : Fin k, T = A q ∧ w i = key q := by
    have h := present q hv ha
    rw [← eqs] at h
    obtain ⟨i,_,hi⟩ := Finset.mem_image.mp h
    exact ⟨i,congrArg Prod.fst hi,congrArg Prod.snd hi⟩
  have ceiling (q : α) (hv : V q) : A q ≤ T := by
    by_contra! h
    exact h.ne (sample q hv h.le).choose_spec.1
  have layer : maxima.image key = Finset.univ.image w := by
    ext z
    constructor
    · intro hz
      obtain ⟨q,hq,rfl⟩ := Finset.mem_image.mp hz
      obtain ⟨hv,hm⟩ := (memmax q).1 hq
      let i : Fin k := ⟨0,hk⟩
      have ha : T ≤ A q := (ok i).2 ▸ hm (p i) (ok i).1
      obtain ⟨j,_,hj⟩ := sample q hv ha
      exact Finset.mem_image.mpr ⟨j,Finset.mem_univ _,hj⟩
    · intro hz
      obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp hz
      refine Finset.mem_image.mpr ⟨p i,(memmax (p i)).2 ⟨(ok i).1,?_⟩,rfl⟩
      intro q hq
      rw [(ok i).2]
      exact ceiling q hq
  rw [layer,Finset.card_image_of_injective _ (show Function.Injective w from inj)]
  simp

open Classical in
theorem finish (n : ℕ) (lo : 22 ≤ n) (hi : n ≤ 28) (pos : 0 < ([6,3,3,6,19,36,61] : List ℕ).getD (n-22) 0)
    (rigid : H1) (bound : H2)
    (examples : ∃ p : Fin (([6,3,3,6,19,36,61] : List ℕ).getD (n-22) 0) → Equiv.Perm (Fin n) × Equiv.Perm (Fin n),
      (∀ i, Valid (point (p i).1 (p i).2) ∧ twiceArea (point (p i).1 (p i).2) = (if n = 22 then 778 else 2*n^2 - 9*(n-1))) ∧
        Function.Injective (fun i => canonKey n (p i))) : a n = ([6,3,3,6,19,36,61] : List ℕ).getD (n-22) 0 := by
  obtain ⟨p,ok,inj⟩ := examples
  let V := fun q : Equiv.Perm (Fin n) × Equiv.Perm (Fin n) => Valid (point q.1 q.2)
  let A := fun q : Equiv.Perm (Fin n) × Equiv.Perm (Fin n) => twiceArea (point q.1 q.2)
  let frame := fun p : Equiv.Perm (Fin n) × Equiv.Perm (Fin n) => ∃ sx sy sw : Bool,
    let v := fun i => OMA.S_oeis_a288250.symm n sx sy sw (point p.1 p.2 i)
    let edge := fun (u w : ℤ × ℤ) =>
      ∃ i, (v i = u ∧ v (nextVertex i) = w) ∨ (v i = w ∧ v (nextVertex i) = u)
    let N : ℤ := n
    let l : ℤ × ℤ := (1,N-1)
    let b : ℤ × ℤ := (N-1,1)
    (edge l (N,N) ∧ edge (N,N) b) ∨
      (edge l (N-2,N) ∧ edge (N-2,N) (N,N-2) ∧ edge (N,N-2) b)
  let high := Finset.univ.filter fun q => V q ∧ (if n = 22 then 778 else 2*n^2 - 9*(n-1)) ≤ A q ∧ frame q
  apply counted pos V A (canonKey n) high (maxParams n) (T := (if n = 22 then 778 else 2*n^2 - 9*(n-1))) _ _ _ p ok inj
  · intro q hv ha
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,hv,ha,rigid n lo hi q hv ha⟩
  · intro q
    simp only [maxParams,Finset.mem_filter,Finset.mem_univ,true_and,V,A]
  · exact bound n lo hi

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 10000 in
theorem examples22 : ∃ p : Fin 6 → Equiv.Perm (Fin 22) × Equiv.Perm (Fin 22),
    (∀ i, Valid (point (p i).1 (p i).2) ∧ twiceArea (point (p i).1 (p i).2) = 778) ∧
    Function.Injective (fun i => canonKey 22 (p i)) := by
  let permOf (f g : Fin 22 → Fin 22) (left : ∀ i, g (f i) = i) (right : ∀ i, f (g i) = i) :
      Equiv.Perm (Fin 22) := ⟨f,g,left,right⟩
  let p0 : Equiv.Perm (Fin 22) × Equiv.Perm (Fin 22) := ⟨permOf (![0,1,19,16,9,4,10,5,3,2,8,12,15,7,14,13,6,17,11,18,20,21]) (![0,1,9,8,5,7,16,13,10,4,6,18,11,15,14,12,3,17,19,2,20,21]) (by decide) (by decide),
    permOf (![0,21,20,15,10,6,17,8,5,4,9,12,14,7,13,11,2,16,3,18,19,1]) (![0,21,16,18,9,8,5,13,7,10,4,15,11,14,12,3,17,6,19,20,2,1]) (by decide) (by decide)⟩
  let p1 : Equiv.Perm (Fin 22) × Equiv.Perm (Fin 22) := ⟨permOf (![0,1,19,16,9,12,11,15,5,7,4,13,6,2,10,3,14,8,17,18,20,21]) (![0,1,13,15,10,8,12,9,17,4,14,6,5,11,16,7,3,18,19,2,20,21]) (by decide) (by decide),
    permOf (![0,21,20,15,10,12,11,14,5,8,4,17,7,2,9,3,13,6,16,18,19,1]) (![0,21,13,15,10,8,17,12,9,14,4,6,5,16,7,3,18,11,19,20,2,1]) (by decide) (by decide)⟩
  let p2 : Equiv.Perm (Fin 22) × Equiv.Perm (Fin 22) := ⟨permOf (![0,1,19,16,12,9,4,10,5,3,2,8,15,7,14,13,6,17,11,18,20,21]) (![0,1,10,9,6,8,16,13,11,5,7,18,4,15,14,12,3,17,19,2,20,21]) (by decide) (by decide),
    permOf (![0,21,20,15,12,10,6,17,8,5,4,9,14,7,13,11,2,16,3,18,19,1]) (![0,21,16,18,10,9,6,13,8,11,5,15,4,14,12,3,17,7,19,20,2,1]) (by decide) (by decide)⟩
  let p3 : Equiv.Perm (Fin 22) × Equiv.Perm (Fin 22) := ⟨permOf (![0,1,3,6,7,12,5,15,16,11,17,9,18,10,14,8,13,4,2,20,21,19]) (![0,1,18,2,17,6,3,4,15,11,13,9,5,16,14,7,8,10,12,21,19,20]) (by decide) (by decide),
    permOf (![1,19,18,14,12,3,16,7,6,10,5,11,4,13,8,15,9,17,20,21,2,0]) (![21,0,20,5,12,10,8,7,14,16,9,11,4,13,3,15,6,17,2,1,18,19]) (by decide) (by decide)⟩
  let p4 : Equiv.Perm (Fin 22) × Equiv.Perm (Fin 22) := ⟨permOf (![0,1,3,6,7,12,5,16,11,17,9,18,10,15,8,14,13,4,2,20,21,19]) (![0,1,18,2,17,6,3,4,14,10,12,8,5,16,15,13,7,9,11,21,19,20]) (by decide) (by decide),
    permOf (![1,19,18,14,12,3,16,6,10,5,11,4,13,7,15,8,9,17,20,21,2,0]) (![21,0,20,5,11,9,7,13,15,16,8,10,4,12,3,14,6,17,2,1,18,19]) (by decide) (by decide)⟩
  let p5 : Equiv.Perm (Fin 22) × Equiv.Perm (Fin 22) := ⟨permOf (![0,1,3,12,5,13,15,8,17,11,16,6,10,7,14,9,18,4,2,20,21,19]) (![0,1,18,2,17,4,11,13,7,15,12,9,3,5,14,6,10,8,16,21,19,20]) (by decide) (by decide),
    permOf (![1,19,18,8,16,7,5,11,3,10,4,15,12,14,9,13,6,17,20,21,2,0]) (![21,0,20,8,10,6,16,5,3,14,9,7,12,15,13,11,4,17,2,1,18,19]) (by decide) (by decide)⟩
  let candidates : Fin 6 → Equiv.Perm (Fin 22) × Equiv.Perm (Fin 22) := ![p0,p1,p2,p3,p4,p5]
  let sigs : Fin 6 → ℕ := ![118689838,316060101,781850844,71543154,353410244,45303544]
  refine ⟨candidates,?_,?_⟩
  · simp only [valid_iff,parameter_test]
    decide +kernel
  · have sig : ∀ i, canonKey 22 (candidates i) % 1000000007 = sigs i := by decide +kernel
    have inj : ∀ i j, sigs i = sigs j → i = j := by decide +kernel
    intro i j h
    apply inj
    rw [← sig,← sig]
    exact congrArg (fun z : ℕ => z % 1000000007) h

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 10000 in
theorem examples23 : ∃ p : Fin 3 → Equiv.Perm (Fin 23) × Equiv.Perm (Fin 23),
    (∀ i, Valid (point (p i).1 (p i).2) ∧ twiceArea (point (p i).1 (p i).2) = 860) ∧
    Function.Injective (fun i => canonKey 23 (p i)) := by
  let permOf (f g : Fin 23 → Fin 23) (left : ∀ i, g (f i) = i) (right : ∀ i, f (g i) = i) :
      Equiv.Perm (Fin 23) := ⟨f,g,left,right⟩
  let p0 : Equiv.Perm (Fin 23) × Equiv.Perm (Fin 23) := ⟨permOf (![0,1,3,4,13,7,18,11,19,15,8,17,14,16,6,10,9,12,5,2,21,22,20]) (![0,1,19,2,3,18,14,5,10,16,15,7,17,4,12,9,13,11,6,8,22,20,21]) (by decide) (by decide),
    permOf (![1,20,19,17,7,14,4,10,3,8,18,5,9,6,15,12,13,11,16,21,22,2,0]) (![22,0,21,8,6,11,13,4,9,12,7,17,15,16,5,14,18,3,10,2,1,19,20]) (by decide) (by decide)⟩
  let p1 : Equiv.Perm (Fin 23) × Equiv.Perm (Fin 23) := ⟨permOf (![0,1,3,10,4,15,8,7,14,6,9,13,19,18,16,11,17,12,5,2,21,22,20]) (![0,1,19,2,4,18,9,7,6,10,3,15,17,11,8,5,14,16,13,12,22,20,21]) (by decide) (by decide),
    permOf (![1,20,19,4,17,3,12,14,8,15,13,10,5,6,9,18,7,11,16,21,22,2,0]) (![22,0,21,5,3,12,13,16,8,14,11,17,6,10,7,9,18,4,15,2,1,19,20]) (by decide) (by decide)⟩
  let p2 : Equiv.Perm (Fin 23) × Equiv.Perm (Fin 23) := ⟨permOf (![0,1,3,10,4,15,8,7,14,6,13,19,18,16,11,17,12,9,5,2,21,22,20]) (![0,1,19,2,4,18,9,7,6,17,3,14,16,10,8,5,13,15,12,11,22,20,21]) (by decide) (by decide),
    permOf (![1,20,19,4,17,3,12,14,8,15,10,5,6,9,18,7,11,13,16,21,22,2,0]) (![22,0,21,5,3,11,12,15,8,13,10,16,6,17,7,9,18,4,14,2,1,19,20]) (by decide) (by decide)⟩
  let candidates : Fin 3 → Equiv.Perm (Fin 23) × Equiv.Perm (Fin 23) := ![p0,p1,p2]
  let sigs : Fin 3 → ℕ := ![314074988,808904739,899222239]
  refine ⟨candidates,?_,?_⟩
  · simp only [valid_iff,parameter_test]
    decide +kernel
  · have sig : ∀ i, canonKey 23 (candidates i) % 1000000007 = sigs i := by decide +kernel
    have inj : ∀ i j, sigs i = sigs j → i = j := by decide +kernel
    intro i j h
    apply inj
    rw [← sig,← sig]
    exact congrArg (fun z : ℕ => z % 1000000007) h

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 10000 in
theorem examples24 : ∃ p : Fin 3 → Equiv.Perm (Fin 24) × Equiv.Perm (Fin 24),
    (∀ i, Valid (point (p i).1 (p i).2) ∧ twiceArea (point (p i).1 (p i).2) = 945) ∧
    Function.Injective (fun i => canonKey 24 (p i)) := by
  let permOf (f g : Fin 24 → Fin 24) (left : ∀ i, g (f i) = i) (right : ∀ i, f (g i) = i) :
      Equiv.Perm (Fin 24) := ⟨f,g,left,right⟩
  let p0 : Equiv.Perm (Fin 24) × Equiv.Perm (Fin 24) := ⟨permOf (![0,1,3,9,4,11,15,12,16,17,6,19,8,14,7,20,13,18,10,5,2,22,23,21]) (![0,1,20,2,4,19,10,14,12,3,18,5,7,16,13,6,8,9,17,11,15,23,21,22]) (by decide) (by decide),
    permOf (![1,21,20,13,19,11,6,8,5,4,17,3,15,10,16,7,12,9,14,18,22,23,2,0]) (![23,0,22,11,9,8,6,15,7,17,13,5,16,3,18,12,14,10,19,4,2,1,20,21]) (by decide) (by decide)⟩
  let p1 : Equiv.Perm (Fin 24) × Equiv.Perm (Fin 24) := ⟨permOf (![0,1,3,11,14,7,15,16,12,5,18,6,9,20,10,17,13,8,19,4,2,22,23,21]) (![0,1,20,2,19,9,11,5,17,12,14,3,8,16,4,6,7,15,10,18,13,23,21,22]) (by decide) (by decide),
    permOf (![1,21,20,11,7,13,6,5,10,18,4,17,15,3,14,9,12,16,8,19,22,23,2,0]) (![23,0,22,13,10,7,6,4,18,15,8,3,16,5,14,12,17,11,9,19,2,1,20,21]) (by decide) (by decide)⟩
  let p2 : Equiv.Perm (Fin 24) × Equiv.Perm (Fin 24) := ⟨permOf (![0,1,3,11,14,15,7,16,12,5,18,6,9,20,10,17,13,8,19,4,2,22,23,21]) (![0,1,20,2,19,9,11,6,17,12,14,3,8,16,4,5,7,15,10,18,13,23,21,22]) (by decide) (by decide),
    permOf (![1,21,20,11,7,6,13,5,10,18,4,17,15,3,14,9,12,16,8,19,22,23,2,0]) (![23,0,22,13,10,7,5,4,18,15,8,3,16,6,14,12,17,11,9,19,2,1,20,21]) (by decide) (by decide)⟩
  let candidates : Fin 3 → Equiv.Perm (Fin 24) × Equiv.Perm (Fin 24) := ![p0,p1,p2]
  let sigs : Fin 3 → ℕ := ![408435508,89211745,744492904]
  refine ⟨candidates,?_,?_⟩
  · simp only [valid_iff,parameter_test]
    decide +kernel
  · have sig : ∀ i, canonKey 24 (candidates i) % 1000000007 = sigs i := by decide +kernel
    have inj : ∀ i j, sigs i = sigs j → i = j := by decide +kernel
    intro i j h
    apply inj
    rw [← sig,← sig]
    exact congrArg (fun z : ℕ => z % 1000000007) h

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 10000 in
theorem examples25 : ∃ p : Fin 6 → Equiv.Perm (Fin 25) × Equiv.Perm (Fin 25),
    (∀ i, Valid (point (p i).1 (p i).2) ∧ twiceArea (point (p i).1 (p i).2) = 1034) ∧
    Function.Injective (fun i => canonKey 25 (p i)) := by
  let permOf (f g : Fin 25 → Fin 25) (left : ∀ i, g (f i) = i) (right : ∀ i, f (g i) = i) :
      Equiv.Perm (Fin 25) := ⟨f,g,left,right⟩
  let p0 : Equiv.Perm (Fin 25) × Equiv.Perm (Fin 25) := ⟨permOf (![0,1,3,7,4,13,18,14,6,10,17,11,21,19,12,20,9,15,8,16,5,2,23,24,22]) (![0,1,21,2,4,20,8,3,18,16,9,11,14,5,7,17,19,10,6,13,15,12,24,22,23]) (by decide) (by decide),
    permOf (![1,22,21,12,19,9,3,8,17,14,6,13,4,7,20,5,15,10,16,11,18,23,24,2,0]) (![24,0,23,6,12,15,10,13,7,5,17,19,3,11,9,16,18,8,20,4,14,2,1,21,22]) (by decide) (by decide)⟩
  let p1 : Equiv.Perm (Fin 25) × Equiv.Perm (Fin 25) := ⟨permOf (![0,1,3,11,4,15,8,7,16,6,9,13,21,14,20,18,17,10,19,12,5,2,23,24,22]) (![0,1,21,2,4,20,9,7,6,10,17,3,19,11,13,5,8,16,15,18,14,12,24,22,23]) (by decide) (by decide),
    permOf (![1,22,21,4,19,5,14,16,8,17,15,12,3,11,6,9,10,20,7,13,18,23,24,2,0]) (![24,0,23,12,3,5,14,18,8,15,16,13,11,19,6,10,7,9,20,4,17,2,1,21,22]) (by decide) (by decide)⟩
  let p2 : Equiv.Perm (Fin 25) × Equiv.Perm (Fin 25) := ⟨permOf (![0,1,3,11,4,15,8,7,16,6,13,21,14,20,18,17,10,19,12,9,5,2,23,24,22]) (![0,1,21,2,4,20,9,7,6,19,16,3,18,10,12,5,8,15,14,17,13,11,24,22,23]) (by decide) (by decide),
    permOf (![1,22,21,4,19,5,14,16,8,17,12,3,11,6,9,10,20,7,13,15,18,23,24,2,0]) (![24,0,23,11,3,5,13,17,8,14,15,12,10,18,6,19,7,9,20,4,16,2,1,21,22]) (by decide) (by decide)⟩
  let p3 : Equiv.Perm (Fin 25) × Equiv.Perm (Fin 25) := ⟨permOf (![0,1,3,11,4,18,14,12,13,7,16,15,20,9,19,6,21,10,17,8,5,2,23,24,22]) (![0,1,21,2,4,20,15,9,19,13,17,3,7,8,6,11,10,18,5,14,12,16,24,22,23]) (by decide) (by decide),
    permOf (![1,22,21,12,20,5,8,11,9,14,6,7,3,15,4,18,10,16,13,17,19,23,24,2,0]) (![24,0,23,12,14,5,10,11,6,8,16,7,3,18,9,13,17,19,15,20,4,2,1,21,22]) (by decide) (by decide)⟩
  let p4 : Equiv.Perm (Fin 25) × Equiv.Perm (Fin 25) := ⟨permOf (![0,1,3,16,6,13,18,7,21,10,11,19,8,12,9,15,20,17,5,14,4,2,23,24,22]) (![0,1,21,2,20,18,4,7,12,14,9,10,13,5,19,15,3,17,6,11,16,8,24,22,23]) (by decide) (by decide),
    permOf (![1,22,21,7,14,9,5,12,3,16,15,8,18,13,17,10,4,6,19,11,20,23,24,2,0]) (![24,0,23,8,16,6,17,3,11,5,15,19,7,13,4,10,9,14,12,18,20,2,1,21,22]) (by decide) (by decide)⟩
  let p5 : Equiv.Perm (Fin 25) × Equiv.Perm (Fin 25) := ⟨permOf (![0,1,3,16,6,13,18,7,21,15,10,11,19,8,12,9,20,17,5,14,4,2,23,24,22]) (![0,1,21,2,20,18,4,7,13,15,10,11,14,5,19,9,3,17,6,12,16,8,24,22,23]) (by decide) (by decide),
    permOf (![1,22,21,7,14,9,5,12,3,10,16,15,8,18,13,17,4,6,19,11,20,23,24,2,0]) (![24,0,23,8,16,6,17,3,12,5,9,19,7,14,4,11,10,15,13,18,20,2,1,21,22]) (by decide) (by decide)⟩
  let candidates : Fin 6 → Equiv.Perm (Fin 25) × Equiv.Perm (Fin 25) := ![p0,p1,p2,p3,p4,p5]
  let sigs : Fin 6 → ℕ := ![541286622,677843485,380502078,131024428,769516120,36031478]
  refine ⟨candidates,?_,?_⟩
  · simp only [valid_iff,parameter_test]
    decide +kernel
  · have sig : ∀ i, canonKey 25 (candidates i) % 1000000007 = sigs i := by decide +kernel
    have inj : ∀ i j, sigs i = sigs j → i = j := by decide +kernel
    intro i j h
    apply inj
    rw [← sig,← sig]
    exact congrArg (fun z : ℕ => z % 1000000007) h

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 10000 in
theorem examples26 : ∃ p : Fin 19 → Equiv.Perm (Fin 26) × Equiv.Perm (Fin 26),
    (∀ i, Valid (point (p i).1 (p i).2) ∧ twiceArea (point (p i).1 (p i).2) = 1127) ∧
    Function.Injective (fun i => canonKey 26 (p i)) := by
  let permOf (f g : Fin 26 → Fin 26) (left : ∀ i, g (f i) = i) (right : ∀ i, f (g i) = i) :
      Equiv.Perm (Fin 26) := ⟨f,g,left,right⟩
  let p0 : Equiv.Perm (Fin 26) × Equiv.Perm (Fin 26) := ⟨permOf (![0,1,3,4,12,5,10,6,18,9,17,8,11,15,22,16,21,19,13,20,14,7,2,24,25,23]) (![0,1,22,2,3,5,7,21,11,9,6,12,4,18,20,13,15,10,8,17,19,16,14,25,23,24]) (by decide) (by decide),
    permOf (![1,23,22,21,4,19,13,18,5,15,8,16,14,11,3,10,6,9,20,7,12,17,24,25,2,0]) (![25,0,24,14,4,8,16,19,10,17,15,13,20,6,12,9,11,21,7,5,18,3,2,1,22,23]) (by decide) (by decide)⟩
  let p1 : Equiv.Perm (Fin 26) × Equiv.Perm (Fin 26) := ⟨permOf (![0,1,3,4,12,5,10,6,18,9,17,8,15,22,16,21,19,13,20,14,11,7,2,24,25,23]) (![0,1,22,2,3,5,7,21,11,9,6,20,4,17,19,12,14,10,8,16,18,15,13,25,23,24]) (by decide) (by decide),
    permOf (![1,23,22,21,4,19,13,18,5,15,8,16,11,3,10,6,9,20,7,12,14,17,24,25,2,0]) (![25,0,24,13,4,8,15,18,10,16,14,12,19,6,20,9,11,21,7,5,17,3,2,1,22,23]) (by decide) (by decide)⟩
  let p2 : Equiv.Perm (Fin 26) × Equiv.Perm (Fin 26) := ⟨permOf (![0,1,3,9,4,13,6,17,7,21,11,22,14,16,12,15,8,18,10,19,20,5,2,24,25,23]) (![0,1,22,2,4,21,6,8,16,3,18,10,14,5,12,15,13,7,17,19,20,9,11,25,23,24]) (by decide) (by decide),
    permOf (![1,23,22,9,20,10,18,6,17,4,13,3,14,11,16,12,21,8,15,7,5,19,24,25,2,0]) (![25,0,24,11,9,20,7,19,17,3,5,13,15,10,12,18,14,8,6,21,4,16,2,1,22,23]) (by decide) (by decide)⟩
  let p3 : Equiv.Perm (Fin 26) × Equiv.Perm (Fin 26) := ⟨permOf (![0,1,3,9,4,13,6,17,7,21,11,22,14,16,15,12,8,18,10,19,20,5,2,24,25,23]) (![0,1,22,2,4,21,6,8,16,3,18,10,15,5,12,14,13,7,17,19,20,9,11,25,23,24]) (by decide) (by decide),
    permOf (![1,23,22,9,20,10,18,6,17,4,13,3,14,11,12,16,21,8,15,7,5,19,24,25,2,0]) (![25,0,24,11,9,20,7,19,17,3,5,13,14,10,12,18,15,8,6,21,4,16,2,1,22,23]) (by decide) (by decide)⟩
  let p4 : Equiv.Perm (Fin 26) × Equiv.Perm (Fin 26) := ⟨permOf (![0,1,3,10,4,9,7,14,8,20,21,13,22,18,15,16,17,11,19,6,12,5,2,24,25,23]) (![0,1,22,2,4,21,19,6,8,5,3,17,20,11,7,14,15,16,13,18,9,10,12,25,23,24]) (by decide) (by decide),
    permOf (![1,23,22,7,20,14,17,9,16,5,4,11,3,8,15,12,10,21,6,18,13,19,24,25,2,0]) (![25,0,24,12,10,9,18,3,13,7,16,11,15,20,5,14,8,6,19,21,4,17,2,1,22,23]) (by decide) (by decide)⟩
  let p5 : Equiv.Perm (Fin 26) × Equiv.Perm (Fin 26) := ⟨permOf (![0,1,3,10,4,9,7,14,8,20,21,13,22,18,15,17,16,11,19,6,12,5,2,24,25,23]) (![0,1,22,2,4,21,19,6,8,5,3,17,20,11,7,14,16,15,13,18,9,10,12,25,23,24]) (by decide) (by decide),
    permOf (![1,23,22,7,20,14,17,9,16,5,4,11,3,8,15,10,12,21,6,18,13,19,24,25,2,0]) (![25,0,24,12,10,9,18,3,13,7,15,11,16,20,5,14,8,6,19,21,4,17,2,1,22,23]) (by decide) (by decide)⟩
  let p6 : Equiv.Perm (Fin 26) × Equiv.Perm (Fin 26) := ⟨permOf (![0,1,3,10,4,9,7,14,8,20,21,13,22,18,17,15,16,11,19,6,12,5,2,24,25,23]) (![0,1,22,2,4,21,19,6,8,5,3,17,20,11,7,15,16,14,13,18,9,10,12,25,23,24]) (by decide) (by decide),
    permOf (![1,23,22,7,20,14,17,9,16,5,4,11,3,8,10,15,12,21,6,18,13,19,24,25,2,0]) (![25,0,24,12,10,9,18,3,13,7,14,11,16,20,5,15,8,6,19,21,4,17,2,1,22,23]) (by decide) (by decide)⟩
  let p7 : Equiv.Perm (Fin 26) × Equiv.Perm (Fin 26) := ⟨permOf (![0,1,3,10,4,9,7,14,8,21,13,22,18,15,16,17,11,19,20,6,12,5,2,24,25,23]) (![0,1,22,2,4,21,19,6,8,5,3,16,20,10,7,13,14,15,12,17,18,9,11,25,23,24]) (by decide) (by decide),
    permOf (![1,23,22,7,20,14,17,9,16,4,11,3,8,15,12,10,21,6,5,18,13,19,24,25,2,0]) (![25,0,24,11,9,18,17,3,12,7,15,10,14,20,5,13,8,6,19,21,4,16,2,1,22,23]) (by decide) (by decide)⟩
  let p8 : Equiv.Perm (Fin 26) × Equiv.Perm (Fin 26) := ⟨permOf (![0,1,3,10,4,9,7,14,8,21,13,22,18,15,17,16,11,19,20,6,12,5,2,24,25,23]) (![0,1,22,2,4,21,19,6,8,5,3,16,20,10,7,13,15,14,12,17,18,9,11,25,23,24]) (by decide) (by decide),
    permOf (![1,23,22,7,20,14,17,9,16,4,11,3,8,15,10,12,21,6,5,18,13,19,24,25,2,0]) (![25,0,24,11,9,18,17,3,12,7,14,10,15,20,5,13,8,6,19,21,4,16,2,1,22,23]) (by decide) (by decide)⟩
  let p9 : Equiv.Perm (Fin 26) × Equiv.Perm (Fin 26) := ⟨permOf (![0,1,3,10,4,9,7,14,8,21,13,22,18,17,15,16,11,19,20,6,12,5,2,24,25,23]) (![0,1,22,2,4,21,19,6,8,5,3,16,20,10,7,14,15,13,12,17,18,9,11,25,23,24]) (by decide) (by decide),
    permOf (![1,23,22,7,20,14,17,9,16,4,11,3,8,10,15,12,21,6,5,18,13,19,24,25,2,0]) (![25,0,24,11,9,18,17,3,12,7,13,10,15,20,5,14,8,6,19,21,4,16,2,1,22,23]) (by decide) (by decide)⟩
  let p10 : Equiv.Perm (Fin 26) × Equiv.Perm (Fin 26) := ⟨permOf (![0,1,3,11,4,20,17,15,16,7,14,21,6,10,22,9,18,12,13,8,19,5,2,24,25,23]) (![0,1,22,2,4,21,12,9,19,15,13,3,17,18,10,7,8,6,16,20,5,11,14,25,23,24]) (by decide) (by decide),
    permOf (![1,23,22,13,21,4,6,9,7,12,8,3,19,16,5,17,10,15,14,18,11,20,24,25,2,0]) (![25,0,24,11,5,14,6,8,10,7,16,20,9,3,18,17,13,15,19,12,21,4,2,1,22,23]) (by decide) (by decide)⟩
  let p11 : Equiv.Perm (Fin 26) × Equiv.Perm (Fin 26) := ⟨permOf (![0,1,3,11,17,13,18,5,14,7,21,9,10,22,8,15,6,12,20,16,19,4,2,24,25,23]) (![0,1,22,2,21,7,16,9,14,11,12,3,17,5,8,15,19,4,6,20,18,10,13,25,23,24]) (by decide) (by decide),
    permOf (![1,23,22,13,6,9,5,20,10,18,3,16,15,4,17,11,19,14,7,12,8,21,24,25,2,0]) (![25,0,24,10,13,6,4,18,20,5,8,15,19,3,17,12,11,14,9,16,7,21,2,1,22,23]) (by decide) (by decide)⟩
  let p12 : Equiv.Perm (Fin 26) × Equiv.Perm (Fin 26) := ⟨permOf (![0,1,3,11,17,13,18,5,14,7,21,10,9,22,8,15,6,12,20,16,19,4,2,24,25,23]) (![0,1,22,2,21,7,16,9,14,12,11,3,17,5,8,15,19,4,6,20,18,10,13,25,23,24]) (by decide) (by decide),
    permOf (![1,23,22,13,6,9,5,20,10,18,3,15,16,4,17,11,19,14,7,12,8,21,24,25,2,0]) (![25,0,24,10,13,6,4,18,20,5,8,15,19,3,17,11,12,14,9,16,7,21,2,1,22,23]) (by decide) (by decide)⟩
  let p13 : Equiv.Perm (Fin 26) × Equiv.Perm (Fin 26) := ⟨permOf (![0,1,3,11,17,13,18,5,14,7,21,10,22,9,8,15,6,12,20,16,19,4,2,24,25,23]) (![0,1,22,2,21,7,16,9,14,13,11,3,17,5,8,15,19,4,6,20,18,10,12,25,23,24]) (by decide) (by decide),
    permOf (![1,23,22,13,6,9,5,20,10,18,3,15,4,16,17,11,19,14,7,12,8,21,24,25,2,0]) (![25,0,24,10,12,6,4,18,20,5,8,15,19,3,17,11,13,14,9,16,7,21,2,1,22,23]) (by decide) (by decide)⟩
  let p14 : Equiv.Perm (Fin 26) × Equiv.Perm (Fin 26) := ⟨permOf (![0,1,3,12,7,6,20,9,21,16,22,8,17,10,13,4,14,11,15,19,18,5,2,24,25,23]) (![0,1,22,2,15,21,5,4,11,7,13,17,3,14,16,18,9,12,20,19,6,8,10,25,23,24]) (by decide) (by decide),
    permOf (![1,23,22,8,16,18,5,15,4,10,3,20,9,17,13,21,12,14,11,6,7,19,24,25,2,0]) (![25,0,24,10,8,6,19,20,3,12,9,18,16,14,17,7,4,13,5,21,11,15,2,1,22,23]) (by decide) (by decide)⟩
  let p15 : Equiv.Perm (Fin 26) × Equiv.Perm (Fin 26) := ⟨permOf (![0,1,3,15,4,20,17,11,16,7,14,21,6,10,22,9,18,12,13,8,19,5,2,24,25,23]) (![0,1,22,2,4,21,12,9,19,15,13,7,17,18,10,3,8,6,16,20,5,11,14,25,23,24]) (by decide) (by decide),
    permOf (![1,23,22,9,21,4,6,13,7,12,8,3,19,16,5,17,10,15,14,18,11,20,24,25,2,0]) (![25,0,24,11,5,14,6,8,10,3,16,20,9,7,18,17,13,15,19,12,21,4,2,1,22,23]) (by decide) (by decide)⟩
  let p16 : Equiv.Perm (Fin 26) × Equiv.Perm (Fin 26) := ⟨permOf (![0,1,3,17,13,20,14,6,15,10,21,12,11,19,8,18,5,22,9,16,7,4,2,24,25,23]) (![0,1,22,2,21,16,7,20,14,18,9,12,11,4,6,8,19,3,15,13,5,10,17,25,23,24]) (by decide) (by decide),
    permOf (![1,23,22,7,10,4,9,16,8,12,3,13,14,5,17,6,20,11,18,15,19,21,24,25,2,0]) (![25,0,24,10,5,13,15,3,8,6,4,17,9,11,12,19,7,14,18,20,16,21,2,1,22,23]) (by decide) (by decide)⟩
  let p17 : Equiv.Perm (Fin 26) × Equiv.Perm (Fin 26) := ⟨permOf (![0,1,3,17,18,7,19,10,5,11,21,16,9,13,22,8,12,15,6,14,20,4,2,24,25,23]) (![0,1,22,2,21,8,18,5,15,12,7,9,16,13,19,17,11,3,4,6,20,10,14,25,23,24]) (by decide) (by decide),
    permOf (![1,23,22,7,6,16,5,13,17,12,3,9,18,15,8,19,14,10,20,11,4,21,24,25,2,0]) (![25,0,24,10,20,6,4,3,14,11,17,19,9,7,16,13,5,8,12,15,18,21,2,1,22,23]) (by decide) (by decide)⟩
  let p18 : Equiv.Perm (Fin 26) × Equiv.Perm (Fin 26) := ⟨permOf (![0,1,3,17,18,7,19,10,5,11,21,16,12,9,13,22,8,15,6,14,20,4,2,24,25,23]) (![0,1,22,2,21,8,18,5,16,13,7,9,12,14,19,17,11,3,4,6,20,10,15,25,23,24]) (by decide) (by decide),
    permOf (![1,23,22,7,6,16,5,13,17,12,3,9,14,18,15,8,19,10,20,11,4,21,24,25,2,0]) (![25,0,24,10,20,6,4,3,15,11,17,19,9,7,12,14,5,8,13,16,18,21,2,1,22,23]) (by decide) (by decide)⟩
  let candidates : Fin 19 → Equiv.Perm (Fin 26) × Equiv.Perm (Fin 26) := ![p0,p1,p2,p3,p4,p5,p6,p7,p8,p9,p10,p11,p12,p13,p14,p15,p16,p17,p18]
  let sigs : Fin 19 → ℕ := ![53398296,275923398,13848660,42285270,792488117,447461784,908644461,259941104,914914778,376097448,842284596,633844122,734663434,519168865,726941565,928085118,719457231,509256278,151702104]
  refine ⟨candidates,?_,?_⟩
  · simp only [valid_iff,parameter_test]
    decide +kernel
  · have sig : ∀ i, canonKey 26 (candidates i) % 1000000007 = sigs i := by decide +kernel
    have inj : ∀ i j, sigs i = sigs j → i = j := by decide +kernel
    intro i j h
    apply inj
    rw [← sig,← sig]
    exact congrArg (fun z : ℕ => z % 1000000007) h

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 10000 in
theorem examples27 : ∃ p : Fin 36 → Equiv.Perm (Fin 27) × Equiv.Perm (Fin 27),
    (∀ i, Valid (point (p i).1 (p i).2) ∧ twiceArea (point (p i).1 (p i).2) = 1224) ∧
    Function.Injective (fun i => canonKey 27 (p i)) := by
  let permOf (f g : Fin 27 → Fin 27) (left : ∀ i, g (f i) = i) (right : ∀ i, f (g i) = i) :
      Equiv.Perm (Fin 27) := ⟨f,g,left,right⟩
  let p0 : Equiv.Perm (Fin 27) × Equiv.Perm (Fin 27) := ⟨permOf (![0,1,3,4,11,16,9,14,10,22,23,20,13,19,17,21,8,18,7,15,6,12,5,2,25,26,24]) (![0,1,23,2,3,22,20,18,16,6,8,4,21,12,7,19,5,14,17,13,11,15,9,10,26,24,25]) (by decide) (by decide),
    permOf (![1,24,23,21,13,6,16,10,15,4,3,7,22,9,12,5,17,8,18,11,19,14,20,25,26,2,0]) (![26,0,25,10,9,15,5,11,17,13,7,19,14,4,21,8,6,16,18,20,22,3,12,2,1,23,24]) (by decide) (by decide)⟩
  let p1 : Equiv.Perm (Fin 27) × Equiv.Perm (Fin 27) := ⟨permOf (![0,1,3,4,11,16,9,14,10,23,20,13,19,17,21,22,8,18,7,15,6,12,5,2,25,26,24]) (![0,1,23,2,3,22,20,18,16,6,8,4,21,11,7,19,5,13,17,12,10,14,15,9,26,24,25]) (by decide) (by decide),
    permOf (![1,24,23,21,13,6,16,10,15,3,7,22,9,12,5,4,17,8,18,11,19,14,20,25,26,2,0]) (![26,0,25,9,15,14,5,10,17,12,7,19,13,4,21,8,6,16,18,20,22,3,11,2,1,23,24]) (by decide) (by decide)⟩
  let p2 : Equiv.Perm (Fin 27) × Equiv.Perm (Fin 27) := ⟨permOf (![0,1,3,4,13,9,6,12,7,21,8,19,11,20,23,22,18,16,14,15,10,17,5,2,25,26,24]) (![0,1,23,2,3,22,6,8,10,5,20,12,7,4,18,19,17,21,16,11,13,9,15,14,26,24,25]) (by decide) (by decide),
    permOf (![1,24,23,21,10,15,19,12,18,3,17,7,14,6,4,5,8,11,16,13,22,9,20,25,26,2,0]) (![26,0,25,9,14,15,13,11,16,21,4,17,7,19,12,5,18,10,8,6,22,3,20,2,1,23,24]) (by decide) (by decide)⟩
  let p3 : Equiv.Perm (Fin 27) × Equiv.Perm (Fin 27) := ⟨permOf (![0,1,3,4,15,10,6,14,8,18,9,22,12,23,20,13,19,17,21,7,11,16,5,2,25,26,24]) (![0,1,23,2,3,22,6,19,8,10,5,20,12,15,7,4,21,17,9,16,14,18,11,13,26,24,25]) (by decide) (by decide),
    permOf (![1,24,23,21,8,14,19,10,17,6,16,4,13,3,7,22,9,12,5,18,15,11,20,25,26,2,0]) (![26,0,25,13,11,18,9,14,4,16,7,21,17,12,5,20,10,8,19,6,22,3,15,2,1,23,24]) (by decide) (by decide)⟩
  let p4 : Equiv.Perm (Fin 27) × Equiv.Perm (Fin 27) := ⟨permOf (![0,1,3,4,15,10,6,14,8,18,9,22,12,23,20,13,19,17,21,7,16,11,5,2,25,26,24]) (![0,1,23,2,3,22,6,19,8,10,5,21,12,15,7,4,20,17,9,16,14,18,11,13,26,24,25]) (by decide) (by decide),
    permOf (![1,24,23,21,8,14,19,10,17,6,16,4,13,3,7,22,9,12,5,18,11,15,20,25,26,2,0]) (![26,0,25,13,11,18,9,14,4,16,7,20,17,12,5,21,10,8,19,6,22,3,15,2,1,23,24]) (by decide) (by decide)⟩
  let p5 : Equiv.Perm (Fin 27) × Equiv.Perm (Fin 27) := ⟨permOf (![0,1,3,4,13,6,11,18,8,14,10,23,9,22,19,16,17,12,20,5,21,15,7,2,25,26,24]) (![0,1,23,2,3,19,5,22,8,12,10,6,17,4,9,21,15,16,7,14,18,20,13,11,26,24,25]) (by decide) (by decide),
    permOf (![1,24,23,22,8,19,13,4,17,10,15,3,16,5,9,14,12,20,7,21,6,11,18,25,26,2,0]) (![26,0,25,11,7,13,20,18,4,14,9,21,16,6,15,10,12,8,22,5,17,19,3,2,1,23,24]) (by decide) (by decide)⟩
  let p6 : Equiv.Perm (Fin 27) × Equiv.Perm (Fin 27) := ⟨permOf (![0,1,3,7,4,15,8,14,9,6,22,13,23,19,18,16,11,17,12,21,10,20,5,2,25,26,24]) (![0,1,23,2,4,22,9,3,6,8,20,16,18,11,7,5,15,17,14,13,21,19,10,12,26,24,25]) (by decide) (by decide),
    permOf (![1,24,23,14,21,7,16,9,15,19,4,12,3,8,10,13,22,11,18,5,17,6,20,25,26,2,0]) (![26,0,25,12,10,19,21,5,13,7,14,17,11,15,3,8,6,20,18,9,22,4,16,2,1,23,24]) (by decide) (by decide)⟩
  let p7 : Equiv.Perm (Fin 27) × Equiv.Perm (Fin 27) := ⟨permOf (![0,1,3,8,4,16,6,21,9,22,15,23,18,20,14,17,13,10,11,7,12,19,5,2,25,26,24]) (![0,1,23,2,4,22,6,19,3,8,17,18,20,16,14,10,5,15,12,21,13,7,9,11,26,24,25]) (by decide) (by decide),
    permOf (![1,24,23,12,21,8,19,5,16,4,10,3,9,6,13,11,14,18,17,22,15,7,20,25,26,2,0]) (![26,0,25,11,9,7,13,21,5,12,10,15,3,14,16,20,8,18,17,6,22,4,19,2,1,23,24]) (by decide) (by decide)⟩
  let p8 : Equiv.Perm (Fin 27) × Equiv.Perm (Fin 27) := ⟨permOf (![0,1,3,8,10,14,9,20,4,13,5,21,7,18,11,19,23,22,17,12,15,16,6,2,25,26,24]) (![0,1,23,2,8,10,22,12,3,6,4,14,19,9,5,20,21,18,13,15,7,11,17,16,26,24,25]) (by decide) (by decide),
    permOf (![1,24,23,17,14,7,16,3,22,12,21,4,19,9,15,8,5,6,10,18,13,11,20,25,26,2,0]) (![26,0,25,7,11,16,17,5,15,13,18,21,9,20,4,14,6,3,19,12,22,10,8,2,1,23,24]) (by decide) (by decide)⟩
  let p9 : Equiv.Perm (Fin 27) × Equiv.Perm (Fin 27) := ⟨permOf (![0,1,3,8,11,10,16,9,6,17,7,21,15,23,12,19,18,22,13,20,5,14,4,2,25,26,24]) (![0,1,23,2,22,20,8,10,3,7,5,4,14,18,21,12,6,9,16,15,19,11,17,13,26,24,25]) (by decide) (by decide),
    permOf (![1,24,23,17,12,14,3,16,20,8,19,6,11,4,18,9,10,5,15,7,21,13,22,25,26,2,0]) (![26,0,25,6,13,17,11,19,9,15,16,12,4,21,5,18,7,3,14,10,8,20,22,2,1,23,24]) (by decide) (by decide)⟩
  let p10 : Equiv.Perm (Fin 27) × Equiv.Perm (Fin 27) := ⟨permOf (![0,1,3,8,11,16,10,9,6,17,7,21,15,23,12,19,18,22,13,20,5,14,4,2,25,26,24]) (![0,1,23,2,22,20,8,10,3,7,6,4,14,18,21,12,5,9,16,15,19,11,17,13,26,24,25]) (by decide) (by decide),
    permOf (![1,24,23,17,12,3,14,16,20,8,19,6,11,4,18,9,10,5,15,7,21,13,22,25,26,2,0]) (![26,0,25,5,13,17,11,19,9,15,16,12,4,21,6,18,7,3,14,10,8,20,22,2,1,23,24]) (by decide) (by decide)⟩
  let p11 : Equiv.Perm (Fin 27) × Equiv.Perm (Fin 27) := ⟨permOf (![0,1,3,9,4,13,6,17,7,21,11,23,22,14,16,12,15,8,18,10,19,20,5,2,25,26,24]) (![0,1,23,2,4,22,6,8,17,3,19,10,15,5,13,16,14,7,18,20,21,9,12,11,26,24,25]) (by decide) (by decide),
    permOf (![1,24,23,10,21,11,19,7,18,5,14,3,4,15,12,17,13,22,9,16,8,6,20,25,26,2,0]) (![26,0,25,11,12,9,21,7,20,18,3,5,14,16,10,13,19,15,8,6,22,4,17,2,1,23,24]) (by decide) (by decide)⟩
  let p12 : Equiv.Perm (Fin 27) × Equiv.Perm (Fin 27) := ⟨permOf (![0,1,3,9,4,17,6,10,15,20,7,21,11,23,12,19,18,22,16,8,13,14,5,2,25,26,24]) (![0,1,23,2,4,22,6,10,19,3,7,12,14,20,21,8,18,5,16,15,9,11,17,13,26,24,25]) (by decide) (by decide),
    permOf (![1,24,23,10,21,7,19,16,12,6,18,5,14,3,17,8,9,4,11,22,15,13,20,25,26,2,0]) (![26,0,25,13,17,11,9,5,15,16,3,18,8,21,12,20,7,14,10,6,22,4,19,2,1,23,24]) (by decide) (by decide)⟩
  let p13 : Equiv.Perm (Fin 27) × Equiv.Perm (Fin 27) := ⟨permOf (![0,1,3,9,4,17,6,15,20,7,21,11,23,12,19,18,22,16,8,13,14,10,5,2,25,26,24]) (![0,1,23,2,4,22,6,9,18,3,21,11,13,19,20,7,17,5,15,14,8,10,16,12,26,24,25]) (by decide) (by decide),
    permOf (![1,24,23,10,21,7,19,12,6,18,5,14,3,17,8,9,4,11,22,15,13,16,20,25,26,2,0]) (![26,0,25,12,16,10,8,5,14,15,3,17,7,20,11,19,21,13,9,6,22,4,18,2,1,23,24]) (by decide) (by decide)⟩
  let p14 : Equiv.Perm (Fin 27) × Equiv.Perm (Fin 27) := ⟨permOf (![0,1,3,9,4,17,7,22,11,23,12,19,18,8,21,16,20,6,10,15,13,14,5,2,25,26,24]) (![0,1,23,2,4,22,17,6,13,3,18,8,10,20,21,19,15,5,12,11,16,14,7,9,26,24,25]) (by decide) (by decide),
    permOf (![1,24,23,10,21,7,18,4,14,3,17,8,9,22,5,11,6,19,16,12,15,13,20,25,26,2,0]) (![26,0,25,9,7,14,16,5,11,12,3,15,19,21,8,20,18,10,6,17,22,4,13,2,1,23,24]) (by decide) (by decide)⟩
  let p15 : Equiv.Perm (Fin 27) × Equiv.Perm (Fin 27) := ⟨permOf (![0,1,3,9,4,17,7,22,11,23,12,19,18,8,21,16,20,6,15,13,14,10,5,2,25,26,24]) (![0,1,23,2,4,22,17,6,13,3,21,8,10,19,20,18,15,5,12,11,16,14,7,9,26,24,25]) (by decide) (by decide),
    permOf (![1,24,23,10,21,7,18,4,14,3,17,8,9,22,5,11,6,19,12,15,13,16,20,25,26,2,0]) (![26,0,25,9,7,14,16,5,11,12,3,15,18,20,8,19,21,10,6,17,22,4,13,2,1,23,24]) (by decide) (by decide)⟩
  let p16 : Equiv.Perm (Fin 27) × Equiv.Perm (Fin 27) := ⟨permOf (![0,1,3,9,4,12,5,20,11,18,22,14,17,16,19,21,8,15,7,10,23,13,6,2,25,26,24]) (![0,1,23,2,4,6,22,18,16,3,19,8,5,21,11,17,13,12,9,14,7,15,10,20,26,24,25]) (by decide) (by decide),
    permOf (![1,24,23,16,22,13,21,5,10,6,3,14,9,11,7,4,18,12,19,17,8,15,20,25,26,2,0]) (![26,0,25,10,15,7,9,14,20,12,8,13,17,5,11,21,3,19,16,18,22,6,4,2,1,23,24]) (by decide) (by decide)⟩
  let p17 : Equiv.Perm (Fin 27) × Equiv.Perm (Fin 27) := ⟨permOf (![0,1,3,9,4,12,5,20,11,18,22,14,17,16,19,21,8,15,7,23,10,13,6,2,25,26,24]) (![0,1,23,2,4,6,22,18,16,3,20,8,5,21,11,17,13,12,9,14,7,15,10,19,26,24,25]) (by decide) (by decide),
    permOf (![1,24,23,16,22,13,21,5,10,6,3,14,9,11,7,4,18,12,19,8,17,15,20,25,26,2,0]) (![26,0,25,10,15,7,9,14,19,12,8,13,17,5,11,21,3,20,16,18,22,6,4,2,1,23,24]) (by decide) (by decide)⟩
  let p18 : Equiv.Perm (Fin 27) × Equiv.Perm (Fin 27) := ⟨permOf (![0,1,3,10,4,8,11,9,15,7,20,6,14,23,16,12,17,19,13,18,21,22,5,2,25,26,24]) (![0,1,23,2,4,22,11,9,5,7,3,6,15,18,12,8,14,16,19,17,10,20,21,13,26,24,25]) (by decide) (by decide),
    permOf (![1,24,23,8,21,16,9,14,3,18,6,19,12,4,15,22,13,10,17,11,7,5,20,25,26,2,0]) (![26,0,25,8,13,21,10,20,3,6,17,19,12,16,7,14,5,18,9,11,22,4,15,2,1,23,24]) (by decide) (by decide)⟩
  let p19 : Equiv.Perm (Fin 27) × Equiv.Perm (Fin 27) := ⟨permOf (![0,1,3,10,4,8,11,9,15,7,20,6,23,16,12,17,19,13,18,21,22,14,5,2,25,26,24]) (![0,1,23,2,4,22,11,9,5,7,3,6,14,17,21,8,13,15,18,16,10,19,20,12,26,24,25]) (by decide) (by decide),
    permOf (![1,24,23,8,21,16,9,14,3,18,6,19,4,15,22,13,10,17,11,7,5,12,20,25,26,2,0]) (![26,0,25,8,12,20,10,19,3,6,16,18,21,15,7,13,5,17,9,11,22,4,14,2,1,23,24]) (by decide) (by decide)⟩
  let p20 : Equiv.Perm (Fin 27) × Equiv.Perm (Fin 27) := ⟨permOf (![0,1,3,10,4,8,15,6,21,7,14,23,16,11,17,12,13,9,18,20,19,22,5,2,25,26,24]) (![0,1,23,2,4,22,7,9,5,17,3,13,15,16,10,6,12,14,18,20,19,8,21,11,26,24,25]) (by decide) (by decide),
    permOf (![1,24,23,8,21,16,6,19,3,18,12,4,13,22,11,15,14,17,10,7,9,5,20,25,26,2,0]) (![26,0,25,8,11,21,6,19,3,20,18,14,10,12,16,15,5,17,9,7,22,4,13,2,1,23,24]) (by decide) (by decide)⟩
  let p21 : Equiv.Perm (Fin 27) × Equiv.Perm (Fin 27) := ⟨permOf (![0,1,3,10,4,8,15,6,21,7,14,23,16,11,17,13,12,9,18,20,19,22,5,2,25,26,24]) (![0,1,23,2,4,22,7,9,5,17,3,13,16,15,10,6,12,14,18,20,19,8,21,11,26,24,25]) (by decide) (by decide),
    permOf (![1,24,23,8,21,16,6,19,3,18,12,4,13,22,11,14,15,17,10,7,9,5,20,25,26,2,0]) (![26,0,25,8,11,21,6,19,3,20,18,14,10,12,15,16,5,17,9,7,22,4,13,2,1,23,24]) (by decide) (by decide)⟩
  let p22 : Equiv.Perm (Fin 27) × Equiv.Perm (Fin 27) := ⟨permOf (![0,1,3,10,4,9,7,18,8,22,11,23,20,16,19,12,21,6,15,14,17,13,5,2,25,26,24]) (![0,1,23,2,4,22,17,6,8,5,3,10,15,21,19,18,13,20,7,14,12,16,9,11,26,24,25]) (by decide) (by decide),
    permOf (![1,24,23,8,21,15,18,6,17,4,14,3,7,16,9,22,5,19,11,12,10,13,20,25,26,2,0]) (![26,0,25,11,9,16,7,12,3,14,20,18,19,21,10,5,13,8,6,17,22,4,15,2,1,23,24]) (by decide) (by decide)⟩
  let p23 : Equiv.Perm (Fin 27) × Equiv.Perm (Fin 27) := ⟨permOf (![0,1,3,10,5,14,17,18,8,19,13,20,15,7,21,6,16,23,12,11,22,9,4,2,25,26,24]) (![0,1,23,2,22,4,15,13,8,21,3,19,18,10,5,12,16,6,7,9,11,14,20,17,26,24,25]) (by decide) (by decide),
    permOf (![1,24,23,15,21,11,7,5,14,4,9,3,10,19,6,20,13,8,16,17,12,18,22,25,26,2,0]) (![26,0,25,11,9,7,14,6,17,10,12,5,20,16,8,3,18,19,21,13,15,4,22,2,1,23,24]) (by decide) (by decide)⟩
  let p24 : Equiv.Perm (Fin 27) × Equiv.Perm (Fin 27) := ⟨permOf (![0,1,3,10,5,14,17,18,8,19,13,20,15,7,21,6,23,16,12,11,22,9,4,2,25,26,24]) (![0,1,23,2,22,4,15,13,8,21,3,19,18,10,5,12,17,6,7,9,11,14,20,16,26,24,25]) (by decide) (by decide),
    permOf (![1,24,23,15,21,11,7,5,14,4,9,3,10,19,6,20,8,13,16,17,12,18,22,25,26,2,0]) (![26,0,25,11,9,7,14,6,16,10,12,5,20,17,8,3,18,19,21,13,15,4,22,2,1,23,24]) (by decide) (by decide)⟩
  let p25 : Equiv.Perm (Fin 27) × Equiv.Perm (Fin 27) := ⟨permOf (![0,1,3,11,4,13,6,17,7,8,22,12,23,16,15,20,14,9,18,10,19,21,5,2,25,26,24]) (![0,1,23,2,4,22,6,8,9,17,19,3,11,5,16,14,13,7,18,20,15,21,10,12,26,24,25]) (by decide) (by decide),
    permOf (![1,24,23,6,21,11,19,7,18,17,4,13,3,12,14,10,15,22,9,16,8,5,20,25,26,2,0]) (![26,0,25,12,10,21,3,7,20,18,15,5,13,11,14,16,19,9,8,6,22,4,17,2,1,23,24]) (by decide) (by decide)⟩
  let p26 : Equiv.Perm (Fin 27) × Equiv.Perm (Fin 27) := ⟨permOf (![0,1,3,11,4,14,5,18,8,20,12,21,15,22,16,19,7,10,23,13,9,17,6,2,25,26,24]) (![0,1,23,2,4,6,22,16,8,20,17,3,10,19,5,12,14,21,7,15,9,11,13,18,26,24,25]) (by decide) (by decide),
    permOf (![1,24,23,14,22,11,21,7,16,5,12,4,9,3,10,6,19,17,8,15,18,13,20,25,26,2,0]) (![26,0,25,13,11,9,15,7,18,12,14,5,10,21,3,19,8,17,20,16,22,6,4,2,1,23,24]) (by decide) (by decide)⟩
  let p27 : Equiv.Perm (Fin 27) × Equiv.Perm (Fin 27) := ⟨permOf (![0,1,3,11,4,14,5,18,8,20,12,21,15,22,16,19,7,23,10,13,9,17,6,2,25,26,24]) (![0,1,23,2,4,6,22,16,8,20,18,3,10,19,5,12,14,21,7,15,9,11,13,17,26,24,25]) (by decide) (by decide),
    permOf (![1,24,23,14,22,11,21,7,16,5,12,4,9,3,10,6,19,8,17,15,18,13,20,25,26,2,0]) (![26,0,25,13,11,9,15,7,17,12,14,5,10,21,3,19,8,18,20,16,22,6,4,2,1,23,24]) (by decide) (by decide)⟩
  let p28 : Equiv.Perm (Fin 27) × Equiv.Perm (Fin 27) := ⟨permOf (![0,1,3,11,4,14,5,18,8,20,12,21,15,22,16,19,7,23,13,10,9,17,6,2,25,26,24]) (![0,1,23,2,4,6,22,16,8,20,19,3,10,18,5,12,14,21,7,15,9,11,13,17,26,24,25]) (by decide) (by decide),
    permOf (![1,24,23,14,22,11,21,7,16,5,12,4,9,3,10,6,19,8,15,17,18,13,20,25,26,2,0]) (![26,0,25,13,11,9,15,7,17,12,14,5,10,21,3,18,8,19,20,16,22,6,4,2,1,23,24]) (by decide) (by decide)⟩
  let p29 : Equiv.Perm (Fin 27) × Equiv.Perm (Fin 27) := ⟨permOf (![0,1,3,11,16,17,7,20,9,22,19,12,18,5,15,6,21,14,23,10,13,8,4,2,25,26,24]) (![0,1,23,2,22,13,15,6,21,8,19,3,11,20,17,14,4,5,12,10,7,16,9,18,26,24,25]) (by decide) (by decide),
    permOf (![1,24,23,14,8,7,16,4,9,3,5,13,6,21,10,20,12,15,11,18,17,19,22,25,26,2,0]) (![26,0,25,9,7,10,12,5,4,8,14,18,16,11,3,17,6,20,19,21,15,13,22,2,1,23,24]) (by decide) (by decide)⟩
  let p30 : Equiv.Perm (Fin 27) × Equiv.Perm (Fin 27) := ⟨permOf (![0,1,3,11,16,17,7,20,9,22,19,15,18,5,12,6,21,14,23,10,13,8,4,2,25,26,24]) (![0,1,23,2,22,13,15,6,21,8,19,3,14,20,17,11,4,5,12,10,7,16,9,18,26,24,25]) (by decide) (by decide),
    permOf (![1,24,23,14,8,7,16,4,9,3,5,10,6,21,13,20,12,15,11,18,17,19,22,25,26,2,0]) (![26,0,25,9,7,10,12,5,4,8,11,18,16,14,3,17,6,20,19,21,15,13,22,2,1,23,24]) (by decide) (by decide)⟩
  let p31 : Equiv.Perm (Fin 27) × Equiv.Perm (Fin 27) := ⟨permOf (![0,1,3,14,5,17,7,18,11,20,15,9,22,21,12,16,19,6,13,10,23,8,4,2,25,26,24]) (![0,1,23,2,22,4,17,6,21,11,19,8,14,18,3,10,15,5,7,16,9,13,12,20,26,24,25]) (by decide) (by decide),
    permOf (![1,24,23,11,21,8,17,7,13,5,9,14,3,4,15,10,6,20,16,18,12,19,22,25,26,2,0]) (![26,0,25,12,13,9,16,7,5,10,15,3,20,8,11,14,18,6,19,21,17,4,22,2,1,23,24]) (by decide) (by decide)⟩
  let p32 : Equiv.Perm (Fin 27) × Equiv.Perm (Fin 27) := ⟨permOf (![0,1,3,14,5,17,7,18,11,20,15,9,22,21,16,12,19,6,13,10,23,8,4,2,25,26,24]) (![0,1,23,2,22,4,17,6,21,11,19,8,15,18,3,10,14,5,7,16,9,13,12,20,26,24,25]) (by decide) (by decide),
    permOf (![1,24,23,11,21,8,17,7,13,5,9,14,3,4,10,15,6,20,16,18,12,19,22,25,26,2,0]) (![26,0,25,12,13,9,16,7,5,10,14,3,20,8,11,15,18,6,19,21,17,4,22,2,1,23,24]) (by decide) (by decide)⟩
  let p33 : Equiv.Perm (Fin 27) × Equiv.Perm (Fin 27) := ⟨permOf (![0,1,3,15,8,16,5,20,11,17,12,22,18,21,7,10,23,14,13,6,19,9,4,2,25,26,24]) (![0,1,23,2,22,6,19,14,4,21,15,8,10,18,17,3,5,9,12,20,7,13,11,16,26,24,25]) (by decide) (by decide),
    permOf (![1,24,23,10,16,9,21,5,13,6,12,3,8,4,19,17,7,14,15,20,11,18,22,25,26,2,0]) (![26,0,25,11,13,7,9,16,12,5,3,20,10,8,17,18,4,15,21,14,19,6,22,2,1,23,24]) (by decide) (by decide)⟩
  let p34 : Equiv.Perm (Fin 27) × Equiv.Perm (Fin 27) := ⟨permOf (![0,1,3,16,4,21,8,18,15,22,7,6,10,14,12,19,13,23,11,17,9,20,5,2,25,26,24]) (![0,1,23,2,4,22,11,10,6,20,12,18,14,16,13,8,3,19,7,15,21,5,9,17,26,24,25]) (by decide) (by decide),
    permOf (![1,24,23,9,22,4,13,6,8,3,19,20,17,12,15,7,14,5,16,11,18,10,21,25,26,2,0]) (![26,0,25,9,5,17,7,15,8,3,21,19,13,6,16,14,18,12,20,10,11,22,4,2,1,23,24]) (by decide) (by decide)⟩
  let p35 : Equiv.Perm (Fin 27) × Equiv.Perm (Fin 27) := ⟨permOf (![0,1,3,21,12,19,6,17,22,5,8,15,16,11,20,10,23,14,9,13,7,18,4,2,25,26,24]) (![0,1,23,2,22,9,6,20,10,18,15,13,4,19,17,11,12,7,21,5,14,3,8,16,26,24,25]) (by decide) (by decide),
    permOf (![1,24,23,4,9,5,12,6,3,21,19,11,10,16,8,17,7,14,18,15,20,13,22,25,26,2,0]) (![26,0,25,8,3,5,7,16,14,4,12,11,6,21,17,19,13,15,18,10,20,9,22,2,1,23,24]) (by decide) (by decide)⟩
  let candidates : Fin 36 → Equiv.Perm (Fin 27) × Equiv.Perm (Fin 27) := ![p0,p1,p2,p3,p4,p5,p6,p7,p8,p9,p10,p11,p12,p13,p14,p15,p16,p17,p18,p19,p20,p21,p22,p23,p24,p25,p26,p27,p28,p29,p30,p31,p32,p33,p34,p35]
  let sigs : Fin 36 → ℕ := ![308420984,706689090,381165431,358157442,781410570,696396824,349287007,313644602,317034831,560955779,591014272,866093723,123301005,870096985,492090855,238886828,998900768,77270087,142102293,909169007,833896842,513032688,325275969,102763616,495802847,509364095,225742579,304111905,60172533,194578914,537879770,13055557,626053139,221160100,607641976,233606077]
  refine ⟨candidates,?_,?_⟩
  · simp only [valid_iff,parameter_test]
    decide +kernel
  · have sig : ∀ i, canonKey 27 (candidates i) % 1000000007 = sigs i := by decide +kernel
    have inj : ∀ i j, sigs i = sigs j → i = j := by decide +kernel
    intro i j h
    apply inj
    rw [← sig,← sig]
    exact congrArg (fun z : ℕ => z % 1000000007) h

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 10000 in
theorem examples28 : ∃ p : Fin 61 → Equiv.Perm (Fin 28) × Equiv.Perm (Fin 28),
    (∀ i, Valid (point (p i).1 (p i).2) ∧ twiceArea (point (p i).1 (p i).2) = 1325) ∧
    Function.Injective (fun i => canonKey 28 (p i)) := by
  let permOf (f g : Fin 28 → Fin 28) (left : ∀ i, g (f i) = i) (right : ∀ i, f (g i) = i) :
      Equiv.Perm (Fin 28) := ⟨f,g,left,right⟩
  let p0 : Equiv.Perm (Fin 28) × Equiv.Perm (Fin 28) := ⟨permOf (![0,1,3,4,13,18,14,8,24,21,16,23,9,20,22,7,17,6,19,12,15,10,11,5,2,26,27,25]) (![0,1,24,2,3,23,17,15,7,12,21,22,19,4,6,20,10,16,5,18,13,9,14,11,8,27,25,26]) (by decide) (by decide),
    permOf (![1,25,24,22,12,6,11,18,3,7,14,4,23,8,5,19,10,20,9,15,13,17,16,21,26,27,2,0]) (![27,0,26,8,11,14,5,9,13,18,16,6,4,20,10,19,22,21,7,15,17,23,3,12,2,1,24,25]) (by decide) (by decide)⟩
  let p1 : Equiv.Perm (Fin 28) × Equiv.Perm (Fin 28) := ⟨permOf (![0,1,3,4,13,18,14,8,24,21,16,23,9,20,22,7,17,6,19,12,15,11,10,5,2,26,27,25]) (![0,1,24,2,3,23,17,15,7,12,22,21,19,4,6,20,10,16,5,18,13,9,14,11,8,27,25,26]) (by decide) (by decide),
    permOf (![1,25,24,22,12,6,11,18,3,7,14,4,23,8,5,19,10,20,9,15,13,16,17,21,26,27,2,0]) (![27,0,26,8,11,14,5,9,13,18,16,6,4,20,10,19,21,22,7,15,17,23,3,12,2,1,24,25]) (by decide) (by decide)⟩
  let p2 : Equiv.Perm (Fin 28) × Equiv.Perm (Fin 28) := ⟨permOf (![0,1,3,4,15,10,6,14,8,18,9,22,12,24,23,20,13,19,17,21,7,11,16,5,2,26,27,25]) (![0,1,24,2,3,23,6,20,8,10,5,21,12,16,7,4,22,18,9,17,15,19,11,14,13,27,25,26]) (by decide) (by decide),
    permOf (![1,25,24,22,9,15,20,11,18,7,17,5,14,3,4,8,23,10,13,6,19,16,12,21,26,27,2,0]) (![27,0,26,13,14,11,19,9,15,4,17,7,22,18,12,5,21,10,8,20,6,23,3,16,2,1,24,25]) (by decide) (by decide)⟩
  let p3 : Equiv.Perm (Fin 28) × Equiv.Perm (Fin 28) := ⟨permOf (![0,1,3,4,15,10,6,14,8,18,9,22,12,24,23,20,13,19,17,21,7,16,11,5,2,26,27,25]) (![0,1,24,2,3,23,6,20,8,10,5,22,12,16,7,4,21,18,9,17,15,19,11,14,13,27,25,26]) (by decide) (by decide),
    permOf (![1,25,24,22,9,15,20,11,18,7,17,5,14,3,4,8,23,10,13,6,19,12,16,21,26,27,2,0]) (![27,0,26,13,14,11,19,9,15,4,17,7,21,18,12,5,22,10,8,20,6,23,3,16,2,1,24,25]) (by decide) (by decide)⟩
  let p4 : Equiv.Perm (Fin 28) × Equiv.Perm (Fin 28) := ⟨permOf (![0,1,3,4,11,6,16,9,18,10,22,12,23,15,24,20,17,19,13,21,8,14,7,5,2,26,27,25]) (![0,1,24,2,3,23,5,22,20,7,9,4,11,18,21,13,6,16,8,17,15,19,10,12,14,27,25,26]) (by decide) (by decide),
    permOf (![1,25,24,23,12,20,9,17,7,16,5,14,4,11,3,8,15,10,21,6,18,13,19,22,26,27,2,0]) (![27,0,26,14,12,10,19,8,15,6,17,13,4,21,11,16,9,7,20,22,5,18,23,3,2,1,24,25]) (by decide) (by decide)⟩
  let p5 : Equiv.Perm (Fin 28) × Equiv.Perm (Fin 28) := ⟨permOf (![0,1,3,4,12,5,15,6,19,9,21,13,22,16,23,17,20,8,11,24,14,10,18,7,2,26,27,25]) (![0,1,24,2,3,5,7,23,17,9,21,18,4,11,20,6,13,15,22,8,16,10,12,14,19,27,25,26]) (by decide) (by decide),
    permOf (![1,25,24,23,14,22,11,21,7,16,5,12,4,9,3,10,6,19,17,8,15,18,13,20,26,27,2,0]) (![27,0,26,14,12,10,16,8,19,13,15,6,11,22,4,20,9,18,21,17,23,7,5,3,2,1,24,25]) (by decide) (by decide)⟩
  let p6 : Equiv.Perm (Fin 28) × Equiv.Perm (Fin 28) := ⟨permOf (![0,1,3,4,12,5,15,6,19,9,21,13,22,16,23,17,20,8,24,11,14,10,18,7,2,26,27,25]) (![0,1,24,2,3,5,7,23,17,9,21,19,4,11,20,6,13,15,22,8,16,10,12,14,18,27,25,26]) (by decide) (by decide),
    permOf (![1,25,24,23,14,22,11,21,7,16,5,12,4,9,3,10,6,19,8,17,15,18,13,20,26,27,2,0]) (![27,0,26,14,12,10,16,8,18,13,15,6,11,22,4,20,9,19,21,17,23,7,5,3,2,1,24,25]) (by decide) (by decide)⟩
  let p7 : Equiv.Perm (Fin 28) × Equiv.Perm (Fin 28) := ⟨permOf (![0,1,3,7,4,15,8,14,9,6,22,13,24,23,19,18,16,11,17,12,21,10,20,5,2,26,27,25]) (![0,1,24,2,4,23,9,3,6,8,21,17,19,11,7,5,16,18,15,14,22,20,10,13,12,27,25,26]) (by decide) (by decide),
    permOf (![1,25,24,15,22,8,17,10,16,20,5,13,3,4,9,11,14,23,12,19,6,18,7,21,26,27,2,0]) (![27,0,26,12,13,10,20,22,5,14,7,15,18,11,16,3,8,6,21,19,9,23,4,17,2,1,24,25]) (by decide) (by decide)⟩
  let p8 : Equiv.Perm (Fin 28) × Equiv.Perm (Fin 28) := ⟨permOf (![0,1,3,7,11,10,16,9,6,21,14,22,17,23,24,18,13,20,12,19,5,8,15,4,2,26,27,25]) (![0,1,24,2,23,20,8,3,21,7,5,4,18,16,10,22,6,12,15,19,17,9,11,13,14,27,25,26]) (by decide) (by decide),
    permOf (![1,25,24,19,12,14,3,16,21,7,13,6,10,5,4,11,18,8,17,9,22,20,15,23,26,27,2,0]) (![27,0,26,6,14,13,11,9,17,19,12,15,4,10,5,22,7,18,16,3,21,8,20,23,2,1,24,25]) (by decide) (by decide)⟩
  let p9 : Equiv.Perm (Fin 28) × Equiv.Perm (Fin 28) := ⟨permOf (![0,1,3,7,11,10,16,9,6,21,14,22,17,23,24,18,13,20,12,19,5,15,8,4,2,26,27,25]) (![0,1,24,2,23,20,8,3,22,7,5,4,18,16,10,21,6,12,15,19,17,9,11,13,14,27,25,26]) (by decide) (by decide),
    permOf (![1,25,24,19,12,14,3,16,21,7,13,6,10,5,4,11,18,8,17,9,22,15,20,23,26,27,2,0]) (![27,0,26,6,14,13,11,9,17,19,12,15,4,10,5,21,7,18,16,3,22,8,20,23,2,1,24,25]) (by decide) (by decide)⟩
  let p10 : Equiv.Perm (Fin 28) × Equiv.Perm (Fin 28) := ⟨permOf (![0,1,3,7,11,10,16,9,6,21,22,14,23,17,24,18,13,20,12,19,5,8,15,4,2,26,27,25]) (![0,1,24,2,23,20,8,3,21,7,5,4,18,16,11,22,6,13,15,19,17,9,10,12,14,27,25,26]) (by decide) (by decide),
    permOf (![1,25,24,19,12,14,3,16,21,7,6,13,5,10,4,11,18,8,17,9,22,20,15,23,26,27,2,0]) (![27,0,26,6,14,12,10,9,17,19,13,15,4,11,5,22,7,18,16,3,21,8,20,23,2,1,24,25]) (by decide) (by decide)⟩
  let p11 : Equiv.Perm (Fin 28) × Equiv.Perm (Fin 28) := ⟨permOf (![0,1,3,7,11,10,16,9,6,21,22,14,23,17,24,18,13,20,12,19,5,15,8,4,2,26,27,25]) (![0,1,24,2,23,20,8,3,22,7,5,4,18,16,11,21,6,13,15,19,17,9,10,12,14,27,25,26]) (by decide) (by decide),
    permOf (![1,25,24,19,12,14,3,16,21,7,6,13,5,10,4,11,18,8,17,9,22,15,20,23,26,27,2,0]) (![27,0,26,6,14,12,10,9,17,19,13,15,4,11,5,21,7,18,16,3,22,8,20,23,2,1,24,25]) (by decide) (by decide)⟩
  let p12 : Equiv.Perm (Fin 28) × Equiv.Perm (Fin 28) := ⟨permOf (![0,1,3,7,11,16,10,9,6,21,14,22,17,23,24,18,13,20,12,19,5,8,15,4,2,26,27,25]) (![0,1,24,2,23,20,8,3,21,7,6,4,18,16,10,22,5,12,15,19,17,9,11,13,14,27,25,26]) (by decide) (by decide),
    permOf (![1,25,24,19,12,3,14,16,21,7,13,6,10,5,4,11,18,8,17,9,22,20,15,23,26,27,2,0]) (![27,0,26,5,14,13,11,9,17,19,12,15,4,10,6,22,7,18,16,3,21,8,20,23,2,1,24,25]) (by decide) (by decide)⟩
  let p13 : Equiv.Perm (Fin 28) × Equiv.Perm (Fin 28) := ⟨permOf (![0,1,3,7,11,16,10,9,6,21,14,22,17,23,24,18,13,20,12,19,5,15,8,4,2,26,27,25]) (![0,1,24,2,23,20,8,3,22,7,6,4,18,16,10,21,5,12,15,19,17,9,11,13,14,27,25,26]) (by decide) (by decide),
    permOf (![1,25,24,19,12,3,14,16,21,7,13,6,10,5,4,11,18,8,17,9,22,15,20,23,26,27,2,0]) (![27,0,26,5,14,13,11,9,17,19,12,15,4,10,6,21,7,18,16,3,22,8,20,23,2,1,24,25]) (by decide) (by decide)⟩
  let p14 : Equiv.Perm (Fin 28) × Equiv.Perm (Fin 28) := ⟨permOf (![0,1,3,7,11,16,10,9,6,21,22,14,23,17,24,18,13,20,12,19,5,8,15,4,2,26,27,25]) (![0,1,24,2,23,20,8,3,21,7,6,4,18,16,11,22,5,13,15,19,17,9,10,12,14,27,25,26]) (by decide) (by decide),
    permOf (![1,25,24,19,12,3,14,16,21,7,6,13,5,10,4,11,18,8,17,9,22,20,15,23,26,27,2,0]) (![27,0,26,5,14,12,10,9,17,19,13,15,4,11,6,22,7,18,16,3,21,8,20,23,2,1,24,25]) (by decide) (by decide)⟩
  let p15 : Equiv.Perm (Fin 28) × Equiv.Perm (Fin 28) := ⟨permOf (![0,1,3,7,11,16,10,9,6,21,22,14,23,17,24,18,13,20,12,19,5,15,8,4,2,26,27,25]) (![0,1,24,2,23,20,8,3,22,7,6,4,18,16,11,21,5,13,15,19,17,9,10,12,14,27,25,26]) (by decide) (by decide),
    permOf (![1,25,24,19,12,3,14,16,21,7,6,13,5,10,4,11,18,8,17,9,22,15,20,23,26,27,2,0]) (![27,0,26,5,14,12,10,9,17,19,13,15,4,11,6,21,7,18,16,3,22,8,20,23,2,1,24,25]) (by decide) (by decide)⟩
  let p16 : Equiv.Perm (Fin 28) × Equiv.Perm (Fin 28) := ⟨permOf (![0,1,3,8,13,9,16,10,21,11,6,7,23,14,24,20,15,18,19,12,22,5,17,4,2,26,27,25]) (![0,1,24,2,23,21,10,11,3,5,7,9,19,4,13,16,6,22,17,18,15,8,20,12,14,27,25,26]) (by decide) (by decide),
    permOf (![1,25,24,18,7,16,8,15,3,14,21,20,5,13,4,9,17,12,10,19,6,22,11,23,26,27,2,0]) (![27,0,26,8,14,12,20,4,6,15,18,22,17,13,9,7,5,16,3,19,11,10,21,23,2,1,24,25]) (by decide) (by decide)⟩
  let p17 : Equiv.Perm (Fin 28) × Equiv.Perm (Fin 28) := ⟨permOf (![0,1,3,9,14,7,12,16,17,19,18,23,11,22,15,4,20,6,21,10,24,13,8,5,2,26,27,25]) (![0,1,24,2,15,23,17,5,22,3,19,12,6,21,4,14,7,8,10,9,16,18,13,11,20,27,25,26]) (by decide) (by decide),
    permOf (![1,25,24,17,11,15,12,9,8,5,7,3,16,4,10,23,6,21,13,19,14,18,20,22,26,27,2,0]) (![27,0,26,11,13,9,16,10,8,7,14,4,6,18,20,5,12,3,21,19,22,17,23,15,2,1,24,25]) (by decide) (by decide)⟩
  let p18 : Equiv.Perm (Fin 28) × Equiv.Perm (Fin 28) := ⟨permOf (![0,1,3,10,5,4,15,6,13,8,17,9,23,11,24,21,14,20,16,18,12,19,22,7,2,26,27,25]) (![0,1,24,2,5,4,7,23,9,11,3,13,20,8,16,6,18,10,19,21,17,15,22,12,14,27,25,26]) (by decide) (by decide),
    permOf (![1,25,24,13,21,23,6,20,12,18,8,17,4,15,3,7,22,9,14,11,16,10,5,19,26,27,2,0]) (![27,0,26,14,12,22,6,15,10,17,21,19,8,3,18,13,20,11,9,23,7,4,16,5,2,1,24,25]) (by decide) (by decide)⟩
  let p19 : Equiv.Perm (Fin 28) × Equiv.Perm (Fin 28) := ⟨permOf (![0,1,3,10,4,13,5,6,21,12,19,23,15,18,17,20,22,9,16,8,11,24,14,7,2,26,27,25]) (![0,1,24,2,4,6,7,23,19,17,3,20,9,5,22,12,18,14,13,10,15,8,16,11,21,27,25,26]) (by decide) (by decide),
    permOf (![1,25,24,16,23,13,22,21,5,10,6,3,14,9,11,7,4,18,12,19,17,8,15,20,26,27,2,0]) (![27,0,26,11,16,8,10,15,21,13,9,14,18,5,12,22,3,20,17,19,23,7,6,4,2,1,24,25]) (by decide) (by decide)⟩
  let p20 : Equiv.Perm (Fin 28) × Equiv.Perm (Fin 28) := ⟨permOf (![0,1,3,10,4,13,5,6,21,12,19,23,15,18,17,20,22,9,16,8,24,11,14,7,2,26,27,25]) (![0,1,24,2,4,6,7,23,19,17,3,21,9,5,22,12,18,14,13,10,15,8,16,11,20,27,25,26]) (by decide) (by decide),
    permOf (![1,25,24,16,23,13,22,21,5,10,6,3,14,9,11,7,4,18,12,19,8,17,15,20,26,27,2,0]) (![27,0,26,11,16,8,10,15,20,13,9,14,18,5,12,22,3,21,17,19,23,7,6,4,2,1,24,25]) (by decide) (by decide)⟩
  let p21 : Equiv.Perm (Fin 28) × Equiv.Perm (Fin 28) := ⟨permOf (![0,1,3,10,4,13,5,21,12,19,23,15,18,17,20,22,9,16,8,11,24,14,7,6,2,26,27,25]) (![0,1,24,2,4,6,23,22,18,16,3,19,8,5,21,11,17,13,12,9,14,7,15,10,20,27,25,26]) (by decide) (by decide),
    permOf (![1,25,24,16,23,13,22,5,10,6,3,14,9,11,7,4,18,12,19,17,8,15,20,21,26,27,2,0]) (![27,0,26,10,15,7,9,14,20,12,8,13,17,5,11,21,3,19,16,18,22,23,6,4,2,1,24,25]) (by decide) (by decide)⟩
  let p22 : Equiv.Perm (Fin 28) × Equiv.Perm (Fin 28) := ⟨permOf (![0,1,3,10,4,13,5,21,12,19,23,15,18,17,20,22,9,16,8,24,11,14,7,6,2,26,27,25]) (![0,1,24,2,4,6,23,22,18,16,3,20,8,5,21,11,17,13,12,9,14,7,15,10,19,27,25,26]) (by decide) (by decide),
    permOf (![1,25,24,16,23,13,22,5,10,6,3,14,9,11,7,4,18,12,19,8,17,15,20,21,26,27,2,0]) (![27,0,26,10,15,7,9,14,19,12,8,13,17,5,11,21,3,20,16,18,22,23,6,4,2,1,24,25]) (by decide) (by decide)⟩
  let p23 : Equiv.Perm (Fin 28) × Equiv.Perm (Fin 28) := ⟨permOf (![0,1,3,11,4,21,7,22,6,12,20,13,24,14,23,19,8,15,17,10,16,9,18,5,2,26,27,25]) (![0,1,24,2,4,23,8,6,16,21,19,3,9,11,13,17,20,18,22,15,10,5,7,14,12,27,25,26]) (by decide) (by decide),
    permOf (![1,25,24,7,22,4,17,3,20,15,8,13,5,16,6,9,23,14,11,19,12,18,10,21,26,27,2,0]) (![27,0,26,7,5,12,14,3,10,15,22,18,20,11,17,9,13,6,21,19,8,23,4,16,2,1,24,25]) (by decide) (by decide)⟩
  let p24 : Equiv.Perm (Fin 28) × Equiv.Perm (Fin 28) := ⟨permOf (![0,1,3,12,4,9,6,19,8,18,7,10,15,23,11,24,17,16,22,20,13,21,14,5,2,26,27,25]) (![0,1,24,2,4,23,6,10,8,5,11,14,3,20,22,12,17,16,9,7,19,21,18,13,15,27,25,26]) (by decide) (by decide),
    permOf (![1,25,24,5,22,16,20,6,18,9,19,17,13,4,15,3,11,12,7,10,23,8,14,21,26,27,2,0]) (![27,0,26,15,13,3,7,18,21,9,19,16,17,12,22,14,5,11,8,10,6,23,4,20,2,1,24,25]) (by decide) (by decide)⟩
  let p25 : Equiv.Perm (Fin 28) × Equiv.Perm (Fin 28) := ⟨permOf (![0,1,3,12,4,10,6,19,9,23,8,18,7,16,24,17,22,20,13,21,14,15,11,5,2,26,27,25]) (![0,1,24,2,4,23,6,12,10,8,5,22,3,18,20,21,13,15,11,7,17,19,16,9,14,27,25,26]) (by decide) (by decide),
    permOf (![1,25,24,5,22,15,20,6,17,4,18,9,19,12,3,11,7,10,23,8,14,13,16,21,26,27,2,0]) (![27,0,26,14,9,3,7,16,19,11,17,15,13,21,20,5,22,8,10,12,6,23,4,18,2,1,24,25]) (by decide) (by decide)⟩
  let p26 : Equiv.Perm (Fin 28) × Equiv.Perm (Fin 28) := ⟨permOf (![0,1,3,12,4,11,16,9,14,10,24,22,19,20,13,21,17,23,8,7,18,6,15,5,2,26,27,25]) (![0,1,24,2,4,23,21,19,18,7,9,5,3,14,8,22,6,16,20,12,13,15,11,17,10,27,25,26]) (by decide) (by decide),
    permOf (![1,25,24,5,22,14,7,17,11,16,3,6,13,10,23,8,15,4,18,19,9,20,12,21,26,27,2,0]) (![27,0,26,10,17,3,11,6,15,20,13,8,22,12,5,16,9,7,18,19,21,23,4,14,2,1,24,25]) (by decide) (by decide)⟩
  let p27 : Equiv.Perm (Fin 28) × Equiv.Perm (Fin 28) := ⟨permOf (![0,1,3,12,4,11,16,9,14,10,24,22,19,20,13,21,17,23,8,18,7,15,6,5,2,26,27,25]) (![0,1,24,2,4,23,22,20,18,7,9,5,3,14,8,21,6,16,19,12,13,15,11,17,10,27,25,26]) (by decide) (by decide),
    permOf (![1,25,24,5,22,14,7,17,11,16,3,6,13,10,23,8,15,4,18,9,19,12,20,21,26,27,2,0]) (![27,0,26,10,17,3,11,6,15,19,13,8,21,12,5,16,9,7,18,20,22,23,4,14,2,1,24,25]) (by decide) (by decide)⟩
  let p28 : Equiv.Perm (Fin 28) × Equiv.Perm (Fin 28) := ⟨permOf (![0,1,3,12,4,13,14,6,18,7,10,15,11,20,22,23,8,24,17,21,16,9,19,5,2,26,27,25]) (![0,1,24,2,4,23,7,9,16,21,10,12,3,5,6,11,20,18,8,22,13,19,14,15,17,27,25,26]) (by decide) (by decide),
    permOf (![1,25,24,5,22,12,11,20,7,19,17,13,16,9,6,4,18,3,15,8,14,23,10,21,26,27,2,0]) (![27,0,26,17,15,3,14,8,19,13,22,6,5,11,20,18,12,10,16,9,7,23,4,21,2,1,24,25]) (by decide) (by decide)⟩
  let p29 : Equiv.Perm (Fin 28) × Equiv.Perm (Fin 28) := ⟨permOf (![0,1,3,12,4,13,14,6,18,7,20,22,23,8,24,17,21,16,9,19,10,15,11,5,2,26,27,25]) (![0,1,24,2,4,23,7,9,13,18,20,22,3,5,6,21,17,15,8,19,10,16,11,12,14,27,25,26]) (by decide) (by decide),
    permOf (![1,25,24,5,22,12,11,20,7,19,9,6,4,18,3,15,8,14,23,10,17,13,16,21,26,27,2,0]) (![27,0,26,14,12,3,11,8,16,10,19,6,5,21,17,15,22,20,13,9,7,23,4,18,2,1,24,25]) (by decide) (by decide)⟩
  let p30 : Equiv.Perm (Fin 28) × Equiv.Perm (Fin 28) := ⟨permOf (![0,1,3,12,4,15,5,6,19,9,21,13,22,16,23,17,20,8,11,24,14,10,18,7,2,26,27,25]) (![0,1,24,2,4,6,7,23,17,9,21,18,3,11,20,5,13,15,22,8,16,10,12,14,19,27,25,26]) (by decide) (by decide),
    permOf (![1,25,24,14,23,11,22,21,7,16,5,12,4,9,3,10,6,19,17,8,15,18,13,20,26,27,2,0]) (![27,0,26,14,12,10,16,8,19,13,15,5,11,22,3,20,9,18,21,17,23,7,6,4,2,1,24,25]) (by decide) (by decide)⟩
  let p31 : Equiv.Perm (Fin 28) × Equiv.Perm (Fin 28) := ⟨permOf (![0,1,3,12,4,15,5,6,19,9,21,13,22,16,23,17,20,8,24,11,14,10,18,7,2,26,27,25]) (![0,1,24,2,4,6,7,23,17,9,21,19,3,11,20,5,13,15,22,8,16,10,12,14,18,27,25,26]) (by decide) (by decide),
    permOf (![1,25,24,14,23,11,22,21,7,16,5,12,4,9,3,10,6,19,8,17,15,18,13,20,26,27,2,0]) (![27,0,26,14,12,10,16,8,18,13,15,5,11,22,3,20,9,19,21,17,23,7,6,4,2,1,24,25]) (by decide) (by decide)⟩
  let p32 : Equiv.Perm (Fin 28) × Equiv.Perm (Fin 28) := ⟨permOf (![0,1,3,12,4,15,5,19,9,21,13,22,16,23,17,20,8,11,24,14,10,18,7,6,2,26,27,25]) (![0,1,24,2,4,6,23,22,16,8,20,17,3,10,19,5,12,14,21,7,15,9,11,13,18,27,25,26]) (by decide) (by decide),
    permOf (![1,25,24,14,23,11,22,7,16,5,12,4,9,3,10,6,19,17,8,15,18,13,20,21,26,27,2,0]) (![27,0,26,13,11,9,15,7,18,12,14,5,10,21,3,19,8,17,20,16,22,23,6,4,2,1,24,25]) (by decide) (by decide)⟩
  let p33 : Equiv.Perm (Fin 28) × Equiv.Perm (Fin 28) := ⟨permOf (![0,1,3,12,4,15,5,19,9,21,13,22,16,23,17,20,8,24,11,14,10,18,7,6,2,26,27,25]) (![0,1,24,2,4,6,23,22,16,8,20,18,3,10,19,5,12,14,21,7,15,9,11,13,17,27,25,26]) (by decide) (by decide),
    permOf (![1,25,24,14,23,11,22,7,16,5,12,4,9,3,10,6,19,8,17,15,18,13,20,21,26,27,2,0]) (![27,0,26,13,11,9,15,7,17,12,14,5,10,21,3,19,8,18,20,16,22,23,6,4,2,1,24,25]) (by decide) (by decide)⟩
  let p34 : Equiv.Perm (Fin 28) × Equiv.Perm (Fin 28) := ⟨permOf (![0,1,3,12,19,8,14,15,20,10,17,21,4,18,5,23,7,24,13,22,11,16,9,6,2,26,27,25]) (![0,1,24,2,12,14,23,16,5,22,9,20,3,18,6,7,21,10,13,4,8,11,19,15,17,27,25,26]) (by decide) (by decide),
    permOf (![1,25,24,14,6,15,10,9,5,12,7,4,23,8,22,3,20,11,17,13,18,16,19,21,26,27,2,0]) (![27,0,26,15,11,8,4,10,13,7,6,17,9,19,3,5,21,18,20,22,16,23,14,12,2,1,24,25]) (by decide) (by decide)⟩
  let p35 : Equiv.Perm (Fin 28) × Equiv.Perm (Fin 28) := ⟨permOf (![0,1,3,12,19,8,14,15,20,17,10,21,4,18,6,23,7,24,13,22,11,16,9,5,2,26,27,25]) (![0,1,24,2,12,23,14,16,5,22,10,20,3,18,6,7,21,9,13,4,8,11,19,15,17,27,25,26]) (by decide) (by decide),
    permOf (![1,25,24,14,6,15,10,9,5,7,12,4,23,8,21,3,20,11,17,13,18,16,19,22,26,27,2,0]) (![27,0,26,15,11,8,4,9,13,7,6,17,10,19,3,5,21,18,20,22,16,14,23,12,2,1,24,25]) (by decide) (by decide)⟩
  let p36 : Equiv.Perm (Fin 28) × Equiv.Perm (Fin 28) := ⟨permOf (![0,1,3,12,19,8,15,14,20,10,17,21,4,18,5,23,7,24,13,22,11,16,9,6,2,26,27,25]) (![0,1,24,2,12,14,23,16,5,22,9,20,3,18,7,6,21,10,13,4,8,11,19,15,17,27,25,26]) (by decide) (by decide),
    permOf (![1,25,24,14,6,15,9,10,5,12,7,4,23,8,22,3,20,11,17,13,18,16,19,21,26,27,2,0]) (![27,0,26,15,11,8,4,10,13,6,7,17,9,19,3,5,21,18,20,22,16,23,14,12,2,1,24,25]) (by decide) (by decide)⟩
  let p37 : Equiv.Perm (Fin 28) × Equiv.Perm (Fin 28) := ⟨permOf (![0,1,3,12,19,8,15,14,20,17,10,21,4,18,6,23,7,24,13,22,11,16,9,5,2,26,27,25]) (![0,1,24,2,12,23,14,16,5,22,10,20,3,18,7,6,21,9,13,4,8,11,19,15,17,27,25,26]) (by decide) (by decide),
    permOf (![1,25,24,14,6,15,9,10,5,7,12,4,23,8,21,3,20,11,17,13,18,16,19,22,26,27,2,0]) (![27,0,26,15,11,8,4,9,13,6,7,17,10,19,3,5,21,18,20,22,16,14,23,12,2,1,24,25]) (by decide) (by decide)⟩
  let p38 : Equiv.Perm (Fin 28) × Equiv.Perm (Fin 28) := ⟨permOf (![0,1,3,13,4,9,16,6,7,10,21,22,12,23,17,24,19,8,18,20,15,11,14,5,2,26,27,25]) (![0,1,24,2,4,23,7,8,17,5,9,21,12,3,22,20,6,14,18,16,19,10,11,13,15,27,25,26]) (by decide) (by decide),
    permOf (![1,25,24,3,22,16,7,20,19,17,8,6,15,5,10,4,11,23,12,9,13,18,14,21,26,27,2,0]) (![27,0,26,3,15,13,11,6,10,19,14,16,18,20,22,12,5,9,21,8,7,23,4,17,2,1,24,25]) (by decide) (by decide)⟩
  let p39 : Equiv.Perm (Fin 28) × Equiv.Perm (Fin 28) := ⟨permOf (![0,1,3,13,4,16,5,18,10,19,20,14,21,6,23,9,24,8,17,12,15,11,22,7,2,26,27,25]) (![0,1,24,2,4,6,13,23,17,15,8,21,19,3,11,20,5,18,7,9,10,12,22,14,16,27,25,26]) (by decide) (by decide),
    permOf (![1,25,24,13,23,10,22,8,15,7,6,11,5,21,3,18,4,19,12,16,14,17,9,20,26,27,2,0]) (![27,0,26,14,16,12,10,9,7,22,5,11,18,3,20,8,19,21,15,17,23,13,6,4,2,1,24,25]) (by decide) (by decide)⟩
  let p40 : Equiv.Perm (Fin 28) × Equiv.Perm (Fin 28) := ⟨permOf (![0,1,3,13,4,16,5,18,10,19,20,14,21,6,23,9,24,8,17,12,15,22,11,7,2,26,27,25]) (![0,1,24,2,4,6,13,23,17,15,8,22,19,3,11,20,5,18,7,9,10,12,21,14,16,27,25,26]) (by decide) (by decide),
    permOf (![1,25,24,13,23,10,22,8,15,7,6,11,5,21,3,18,4,19,12,16,14,9,17,20,26,27,2,0]) (![27,0,26,14,16,12,10,9,7,21,5,11,18,3,20,8,19,22,15,17,23,13,6,4,2,1,24,25]) (by decide) (by decide)⟩
  let p41 : Equiv.Perm (Fin 28) × Equiv.Perm (Fin 28) := ⟨permOf (![0,1,3,13,4,16,5,18,19,10,20,14,21,6,23,9,24,8,17,12,15,11,22,7,2,26,27,25]) (![0,1,24,2,4,6,13,23,17,15,9,21,19,3,11,20,5,18,7,8,10,12,22,14,16,27,25,26]) (by decide) (by decide),
    permOf (![1,25,24,13,23,10,22,8,7,15,6,11,5,21,3,18,4,19,12,16,14,17,9,20,26,27,2,0]) (![27,0,26,14,16,12,10,8,7,22,5,11,18,3,20,9,19,21,15,17,23,13,6,4,2,1,24,25]) (by decide) (by decide)⟩
  let p42 : Equiv.Perm (Fin 28) × Equiv.Perm (Fin 28) := ⟨permOf (![0,1,3,13,4,16,5,18,19,10,20,14,21,6,23,9,24,8,17,12,15,22,11,7,2,26,27,25]) (![0,1,24,2,4,6,13,23,17,15,9,22,19,3,11,20,5,18,7,8,10,12,21,14,16,27,25,26]) (by decide) (by decide),
    permOf (![1,25,24,13,23,10,22,8,7,15,6,11,5,21,3,18,4,19,12,16,14,9,17,20,26,27,2,0]) (![27,0,26,14,16,12,10,8,7,21,5,11,18,3,20,9,19,22,15,17,23,13,6,4,2,1,24,25]) (by decide) (by decide)⟩
  let p43 : Equiv.Perm (Fin 28) × Equiv.Perm (Fin 28) := ⟨permOf (![0,1,3,13,4,18,9,19,6,15,21,7,24,17,12,11,22,10,14,16,8,23,20,5,2,26,27,25]) (![0,1,24,2,4,23,8,11,20,6,17,15,14,3,18,9,19,13,5,7,22,10,16,21,12,27,25,26]) (by decide) (by decide),
    permOf (![1,25,24,13,23,8,16,7,17,10,5,14,3,11,18,19,9,20,15,12,21,4,6,22,26,27,2,0]) (![27,0,26,12,21,10,22,7,5,16,9,13,19,3,11,18,6,8,14,15,17,20,23,4,2,1,24,25]) (by decide) (by decide)⟩
  let p44 : Equiv.Perm (Fin 28) × Equiv.Perm (Fin 28) := ⟨permOf (![0,1,3,14,15,20,11,8,21,9,19,7,6,23,5,22,13,18,24,17,10,16,12,4,2,26,27,25]) (![0,1,24,2,23,14,12,11,7,9,20,6,22,16,3,4,21,19,17,10,5,8,15,13,18,27,25,26]) (by decide) (by decide),
    permOf (![1,25,24,10,9,3,14,18,4,17,8,19,21,5,22,7,15,11,6,12,20,13,16,23,26,27,2,0]) (![27,0,26,5,8,13,18,15,10,4,3,17,19,21,6,16,22,9,7,11,20,12,14,23,2,1,24,25]) (by decide) (by decide)⟩
  let p45 : Equiv.Perm (Fin 28) × Equiv.Perm (Fin 28) := ⟨permOf (![0,1,3,14,20,15,11,8,21,9,19,7,6,23,5,22,13,24,18,10,17,16,12,4,2,26,27,25]) (![0,1,24,2,23,14,12,11,7,9,19,6,22,16,3,5,21,20,18,10,4,8,15,13,17,27,25,26]) (by decide) (by decide),
    permOf (![1,25,24,10,3,9,14,18,4,17,8,19,21,5,22,7,15,6,11,20,12,13,16,23,26,27,2,0]) (![27,0,26,4,8,13,17,15,10,5,3,18,20,21,6,16,22,9,7,11,19,12,14,23,2,1,24,25]) (by decide) (by decide)⟩
  let p46 : Equiv.Perm (Fin 28) × Equiv.Perm (Fin 28) := ⟨permOf (![0,1,3,14,7,12,16,17,19,18,23,11,22,15,9,4,20,6,21,10,24,13,8,5,2,26,27,25]) (![0,1,24,2,15,23,17,4,22,14,19,11,5,21,3,13,6,7,9,8,16,18,12,10,20,27,25,26]) (by decide) (by decide),
    permOf (![1,25,24,11,15,12,9,8,5,7,3,16,4,10,17,23,6,21,13,19,14,18,20,22,26,27,2,0]) (![27,0,26,10,12,8,16,9,7,6,13,3,5,18,20,4,11,14,21,19,22,17,23,15,2,1,24,25]) (by decide) (by decide)⟩
  let p47 : Equiv.Perm (Fin 28) × Equiv.Perm (Fin 28) := ⟨permOf (![0,1,3,14,4,20,12,21,15,8,23,19,17,18,13,22,7,24,11,6,10,9,16,5,2,26,27,25]) (![0,1,24,2,4,23,19,16,9,21,20,18,6,14,3,8,22,12,13,11,5,7,15,10,17,27,25,26]) (by decide) (by decide),
    permOf (![1,25,24,12,23,6,13,5,10,16,3,8,11,9,15,4,20,7,17,21,18,19,14,22,26,27,2,0]) (![27,0,26,10,15,7,5,17,11,13,8,12,3,6,22,14,9,18,20,21,16,19,23,4,2,1,24,25]) (by decide) (by decide)⟩
  let p48 : Equiv.Perm (Fin 28) × Equiv.Perm (Fin 28) := ⟨permOf (![0,1,3,14,4,20,12,21,15,8,23,19,17,18,13,22,7,24,11,10,6,9,16,5,2,26,27,25]) (![0,1,24,2,4,23,20,16,9,21,19,18,6,14,3,8,22,12,13,11,5,7,15,10,17,27,25,26]) (by decide) (by decide),
    permOf (![1,25,24,12,23,6,13,5,10,16,3,8,11,9,15,4,20,7,17,18,21,19,14,22,26,27,2,0]) (![27,0,26,10,15,7,5,17,11,13,8,12,3,6,22,14,9,18,19,21,16,20,23,4,2,1,24,25]) (by decide) (by decide)⟩
  let p49 : Equiv.Perm (Fin 28) × Equiv.Perm (Fin 28) := ⟨permOf (![0,1,3,15,4,18,7,21,16,22,9,24,20,14,13,11,12,19,6,23,10,17,8,5,2,26,27,25]) (![0,1,24,2,4,23,18,6,22,10,20,15,16,14,13,3,8,21,5,17,12,7,9,19,11,27,25,26]) (by decide) (by decide),
    permOf (![1,25,24,11,23,8,18,5,9,4,10,3,6,13,14,17,15,7,21,12,19,16,20,22,26,27,2,0]) (![27,0,26,11,9,7,12,17,5,8,10,3,19,13,14,16,21,15,6,20,22,18,23,4,2,1,24,25]) (by decide) (by decide)⟩
  let p50 : Equiv.Perm (Fin 28) × Equiv.Perm (Fin 28) := ⟨permOf (![0,1,3,15,4,18,8,20,12,21,10,23,16,22,13,17,19,6,7,14,11,24,9,5,2,26,27,25]) (![0,1,24,2,4,23,17,18,6,22,10,20,8,14,19,3,12,15,5,16,7,9,13,11,21,27,25,26]) (by decide) (by decide),
    permOf (![1,25,24,11,23,8,17,6,13,5,14,3,9,4,15,10,7,21,20,16,18,12,19,22,26,27,2,0]) (![27,0,26,11,13,9,7,16,5,12,15,3,21,8,10,14,19,6,20,22,18,17,23,4,2,1,24,25]) (by decide) (by decide)⟩
  let p51 : Equiv.Perm (Fin 28) × Equiv.Perm (Fin 28) := ⟨permOf (![0,1,3,15,4,19,9,20,16,22,17,6,23,13,14,8,11,18,10,24,7,12,21,5,2,26,27,25]) (![0,1,24,2,4,23,11,20,15,6,18,16,21,13,14,3,8,10,17,5,7,22,9,12,19,27,25,26]) (by decide) (by decide),
    permOf (![1,25,24,11,23,7,16,6,9,4,8,17,3,14,13,20,18,12,19,10,21,15,5,22,26,27,2,0]) (![27,0,26,12,9,22,7,5,10,8,19,3,17,14,13,21,6,11,16,18,15,20,23,4,2,1,24,25]) (by decide) (by decide)⟩
  let p52 : Equiv.Perm (Fin 28) × Equiv.Perm (Fin 28) := ⟨permOf (![0,1,3,15,4,19,9,20,16,22,17,6,23,14,8,11,18,10,24,7,12,13,21,5,2,26,27,25]) (![0,1,24,2,4,23,11,19,14,6,17,15,20,21,13,3,8,10,16,5,7,22,9,12,18,27,25,26]) (by decide) (by decide),
    permOf (![1,25,24,11,23,7,16,6,9,4,8,17,3,13,20,18,12,19,10,21,15,14,5,22,26,27,2,0]) (![27,0,26,12,9,22,7,5,10,8,18,3,16,13,21,20,6,11,15,17,14,19,23,4,2,1,24,25]) (by decide) (by decide)⟩
  let p53 : Equiv.Perm (Fin 28) × Equiv.Perm (Fin 28) := ⟨permOf (![0,1,3,15,7,16,12,17,21,9,22,19,18,8,23,6,14,5,24,11,20,13,10,4,2,26,27,25]) (![0,1,24,2,23,17,15,4,13,9,22,19,6,21,16,3,5,7,12,11,20,8,10,14,18,27,25,26]) (by decide) (by decide),
    permOf (![1,25,24,11,20,10,13,9,4,15,3,7,8,19,5,21,14,22,6,17,12,16,18,23,26,27,2,0]) (![27,0,26,10,8,14,18,11,12,7,5,3,20,6,16,9,21,19,22,13,4,15,17,23,2,1,24,25]) (by decide) (by decide)⟩
  let p54 : Equiv.Perm (Fin 28) × Equiv.Perm (Fin 28) := ⟨permOf (![0,1,3,15,8,16,5,19,9,22,11,24,21,13,20,7,6,23,14,18,12,17,10,4,2,26,27,25]) (![0,1,24,2,23,6,16,15,4,8,22,10,20,13,18,3,5,21,19,7,14,12,9,17,11,27,25,26]) (by decide) (by decide),
    permOf (![1,25,24,11,17,10,22,7,16,4,9,3,5,14,6,20,21,8,15,12,19,13,18,23,26,27,2,0]) (![27,0,26,11,9,12,14,7,17,10,5,3,19,21,13,18,8,4,22,20,15,16,6,23,2,1,24,25]) (by decide) (by decide)⟩
  let p55 : Equiv.Perm (Fin 28) × Equiv.Perm (Fin 28) := ⟨permOf (![0,1,3,16,4,21,8,17,10,15,18,23,14,22,7,6,13,24,12,19,11,20,9,5,2,26,27,25]) (![0,1,24,2,4,23,15,14,6,22,8,20,18,16,12,9,3,7,10,19,21,5,13,11,17,27,25,26]) (by decide) (by decide),
    permOf (![1,25,24,10,23,5,15,8,12,9,7,3,13,4,20,21,16,6,17,11,18,14,19,22,26,27,2,0]) (![27,0,26,11,13,5,17,10,7,9,3,19,8,12,21,6,16,18,20,22,14,15,23,4,2,1,24,25]) (by decide) (by decide)⟩
  let p56 : Equiv.Perm (Fin 28) × Equiv.Perm (Fin 28) := ⟨permOf (![0,1,3,17,6,13,7,15,11,12,24,21,14,22,18,23,10,20,9,16,8,5,19,4,2,26,27,25]) (![0,1,24,2,23,21,4,6,20,18,16,8,9,5,12,7,19,3,14,22,17,11,13,15,10,27,25,26]) (by decide) (by decide),
    permOf (![1,25,24,5,20,12,19,10,15,14,3,8,21,6,13,4,16,7,17,11,18,22,9,23,26,27,2,0]) (![27,0,26,10,15,3,13,17,11,22,7,19,5,14,9,8,16,18,20,6,4,12,21,23,2,1,24,25]) (by decide) (by decide)⟩
  let p57 : Equiv.Perm (Fin 28) × Equiv.Perm (Fin 28) := ⟨permOf (![0,1,3,19,12,7,13,22,18,23,14,17,16,10,21,11,20,6,9,24,5,15,8,4,2,26,27,25]) (![0,1,24,2,23,20,17,5,22,18,13,15,4,6,10,21,12,11,8,3,16,14,7,9,19,27,25,26]) (by decide) (by decide),
    permOf (![1,25,24,7,13,17,12,4,9,3,14,10,11,18,5,16,6,21,19,8,22,15,20,23,26,27,2,0]) (![27,0,26,9,7,14,16,3,19,8,11,12,6,4,10,21,15,5,13,18,22,17,20,23,2,1,24,25]) (by decide) (by decide)⟩
  let p58 : Equiv.Perm (Fin 28) × Equiv.Perm (Fin 28) := ⟨permOf (![0,1,3,21,5,22,9,16,17,12,19,23,8,18,7,14,6,11,20,15,24,13,10,4,2,26,27,25]) (![0,1,24,2,23,4,16,14,12,6,22,17,9,21,15,19,7,8,13,10,18,3,5,11,20,27,25,26]) (by decide) (by decide),
    permOf (![1,25,24,5,22,4,13,8,7,9,6,3,19,10,20,14,21,17,12,15,11,16,18,23,26,27,2,0]) (![27,0,26,11,5,3,10,8,7,9,13,20,18,6,15,19,21,17,22,12,14,16,4,23,2,1,24,25]) (by decide) (by decide)⟩
  let p59 : Equiv.Perm (Fin 28) × Equiv.Perm (Fin 28) := ⟨permOf (![0,1,3,21,18,13,17,6,19,14,15,8,12,23,10,22,5,16,7,24,11,20,9,4,2,26,27,25]) (![0,1,24,2,23,16,7,18,11,22,14,20,12,5,9,10,17,6,4,8,21,3,15,13,19,27,25,26]) (by decide) (by decide),
    permOf (![1,25,24,5,7,13,8,18,6,10,9,14,11,3,17,4,22,16,21,12,19,15,20,23,26,27,2,0]) (![27,0,26,13,15,3,8,4,6,10,9,12,19,5,11,21,17,14,7,20,22,18,16,23,2,1,24,25]) (by decide) (by decide)⟩
  let p60 : Equiv.Perm (Fin 28) × Equiv.Perm (Fin 28) := ⟨permOf (![0,1,3,22,13,18,19,6,16,23,5,8,14,10,17,12,24,11,20,9,15,7,21,4,2,26,27,25]) (![0,1,24,2,23,10,7,21,11,19,13,17,15,4,12,20,8,14,5,6,18,22,3,9,16,27,25,26]) (by decide) (by decide),
    permOf (![1,25,24,4,11,7,6,15,8,3,22,20,13,18,10,16,5,17,9,19,14,21,12,23,26,27,2,0]) (![27,0,26,9,3,16,6,5,8,18,14,4,22,12,20,7,15,17,13,19,11,21,10,23,2,1,24,25]) (by decide) (by decide)⟩
  let candidates : Fin 61 → Equiv.Perm (Fin 28) × Equiv.Perm (Fin 28) := ![p0,p1,p2,p3,p4,p5,p6,p7,p8,p9,p10,p11,p12,p13,p14,p15,p16,p17,p18,p19,p20,p21,p22,p23,p24,p25,p26,p27,p28,p29,p30,p31,p32,p33,p34,p35,p36,p37,p38,p39,p40,p41,p42,p43,p44,p45,p46,p47,p48,p49,p50,p51,p52,p53,p54,p55,p56,p57,p58,p59,p60]
  let sigs : Fin 61 → ℕ := ![142803322,244716049,503241934,716158919,670896883,610091802,413867640,630654649,990207757,496141128,690399887,196333258,262717540,768650918,962909677,468843048,493881760,12265834,116821889,825202898,628978736,610317211,414093049,130232718,922077766,431468416,972601996,497027630,515241838,513248187,572474939,376250777,228106032,31881870,626670582,450229878,706347842,529907138,710822600,628112365,424919518,940911385,737718538,579243514,894139152,781498328,22274066,691721437,747420010,149557686,676872109,332950465,58189615,939801635,2158643,244729125,898458352,860062142,110543640,485984853,662780185]
  refine ⟨candidates,?_,?_⟩
  · simp only [valid_iff,parameter_test]
    decide +kernel
  · have sig : ∀ i, canonKey 28 (candidates i) % 1000000007 = sigs i := by decide +kernel
    have inj : ∀ i j, sigs i = sigs j → i = j := by decide +kernel
    intro i j h
    apply inj
    rw [← sig,← sig]
    exact congrArg (fun z : ℕ => z % 1000000007) h

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a288250.main := by
  intro h k
  exact ⟨finish 22 (by decide) (by decide) (by decide) h k examples22,
    finish 23 (by decide) (by decide) (by decide) h k examples23,
    finish 24 (by decide) (by decide) (by decide) h k examples24,
    finish 25 (by decide) (by decide) (by decide) h k examples25,
    finish 26 (by decide) (by decide) (by decide) h k examples26,
    finish 27 (by decide) (by decide) (by decide) h k examples27,
    finish 28 (by decide) (by decide) (by decide) h k examples28⟩

end OMA.R_oeis_a288250_R2
