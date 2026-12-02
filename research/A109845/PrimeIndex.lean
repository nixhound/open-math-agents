import A109845Orbit
import FieldCount

/-! A quantitative lower bound on every prime divisor of a sequence term. -/
namespace A109845PrimeIndex
open Finset A109845Field A109845Orbit OeisA109845

variable {p : ℕ} [Fact p.Prime]

private def fold (x : ZMod p) : ℕ := min x.val (p-1-x.val)
private def coord (p : ℕ) (r : ℕ) : ZMod p := 4 * (r : ZMod p) + 5

private theorem fold_spec {r : ℕ} (h : r ∈ twoStepInputs p) :
    ∃ y : ZMod p, fold (y*y-y-1) = r := by
  change r ∈ univ.image (fun y : ZMod p => fold (y*y-y-1)) at h
  simpa using h

private theorem twice_fold_le {r : ℕ} (h : r ∈ twoStepInputs p) : 2*r ≤ p-1 := by
  obtain ⟨y, rfl⟩ := fold_spec h
  unfold fold
  have := ZMod.val_lt (y*y-y-1)
  omega

private theorem cast_reflected (x : ZMod p) : ((p-1-x.val : ℕ) : ZMod p) = -1-x := by
  have hv := ZMod.val_lt x
  have hx : p-1-x.val + (1+x.val) = p := by omega
  have h := congrArg (fun t : ℕ => (t : ZMod p)) hx
  push_cast at h
  simp at h
  linear_combination h

private theorem fold_squares {r : ℕ} (h : r ∈ twoStepInputs p) :
    IsSquare (coord p r) ∨ IsSquare (6 - coord p r) := by
  obtain ⟨y, rfl⟩ := fold_spec h
  let x := y*y-y-1
  change IsSquare (coord p (fold x)) ∨ IsSquare (6-coord p (fold x))
  by_cases hx : x.val ≤ p-1-x.val
  · left
    refine ⟨2*y-1, ?_⟩
    simp [fold, min_eq_left hx, coord, x]
    ring
  · right
    refine ⟨2*y-1, ?_⟩
    rw [fold, min_eq_right (by omega), coord, cast_reflected]
    dsimp [x]
    ring

private theorem small_cast_ne (k : ℕ) (hk : 0 < k) (hkp : k < p) : (k : ZMod p) ≠ 0 := by
  intro h
  have := Nat.le_of_dvd hk ((ZMod.natCast_eq_zero_iff k p).mp h)
  omega

/-- The cardinality of the folded two-step image, with all congruence corrections. -/
theorem exact_folded_card (hp5 : 5 ≤ p) :
    8 * ((twoStepInputs p).card : ℤ) = 3*p + 4 + quadraticChar (ZMod p) (-1) +
      2 * quadraticChar (ZMod p) 3 - 2 * quadraticChar (ZMod p) 6 := by
  classical
  let F := twoStepInputs p
  let lo := F.image (coord p)
  let hi := F.image (fun r => 6 - coord p r)
  let S := squares (ZMod p)
  let T := shiftedSquares (6 : ZMod p)
  have h4 : (4 : ZMod p) ≠ 0 := small_cast_ne 4 (by decide) (by omega)
  have h6 : (6 : ZMod p) ≠ 0 := by
    rw [show (6 : ZMod p) = 2*3 by norm_num]
    exact mul_ne_zero (small_cast_ne 2 (by decide) (by omega)) (small_cast_ne 3 (by decide) (by omega))
  have oddp : ringChar (ZMod p) ≠ 2 := by rw [ZMod.ringChar_zmod_n]; omega
  have hinj : Set.InjOn (coord p) F := by
    intro r hr s hs he
    have hr' := twice_fold_le hr
    have hs' := twice_fold_le hs
    have he' : (r : ZMod p) = (s : ZMod p) :=
      mul_left_cancel₀ h4 (add_right_cancel (show 4*(r : ZMod p)+5=4*(s : ZMod p)+5 from he))
    have he'' := congrArg ZMod.val he'
    rwa [ZMod.val_natCast_of_lt (by omega : r<p), ZMod.val_natCast_of_lt (by omega : s<p)] at he''
  have hlo : lo.card = F.card := card_image_of_injOn hinj
  have hhi : hi.card = F.card := card_image_of_injOn (fun r hr s hs he => hinj hr hs (sub_right_inj.mp he))
  have cover : lo ∪ hi ⊆ S ∪ T := by
    intro x hx
    rcases mem_union.mp hx with hx | hx
    · obtain ⟨r, hr, rfl⟩ := mem_image.mp hx
      exact mem_union.mpr ((fold_squares hr).imp (mem_squares _).mpr (mem_shiftedSquares _ _).mpr)
    · obtain ⟨r, hr, rfl⟩ := mem_image.mp hx
      rcases fold_squares hr with ha | hb
      · exact mem_union_right _ ((mem_shiftedSquares _ _).mpr (by simpa using ha))
      · exact mem_union_left _ ((mem_squares _).mpr hb)
  have h2 : (2 : ZMod p) ≠ 0 := small_cast_ne 2 (by decide) (by omega)
  have h3 : (3 : ZMod p) ≠ 0 := small_cast_ne 3 (by decide) (by omega)
  have swap (x : ZMod p) : (x ∈ lo → 6-x ∈ hi) ∧ (x ∈ hi → 6-x ∈ lo) := by
    constructor <;> intro hx <;> obtain ⟨r, hr, rfl⟩ := mem_image.mp hx
    · exact mem_image.mpr ⟨r, hr, rfl⟩
    · exact mem_image.mpr ⟨r, hr, by simp⟩
  have all_sq {z : ZMod p} (hz : IsSquare z) : z ∈ lo ∪ hi := by
    obtain ⟨w, rfl⟩ := hz
    let y := (w+1)/2
    let v := y*y-y-1
    have hv : 4*v+5=w*w := by dsimp [v, y]; field_simp; ring
    have hr : fold v ∈ F := by
      change fold v ∈ univ.image (fun t : ZMod p => fold (t*t-t-1))
      exact mem_image.mpr ⟨y, mem_univ _, rfl⟩
    by_cases h : v.val ≤ p-1-v.val
    · apply mem_union_left
      refine mem_image.mpr ⟨fold v, hr, ?_⟩
      simpa [fold, min_eq_left h, coord] using hv
    · apply mem_union_right
      refine mem_image.mpr ⟨fold v, hr, ?_⟩
      rw [fold, min_eq_right (by omega), coord, cast_reflected]
      linear_combination hv
  have hU : lo ∪ hi = S ∪ T := by
    apply Subset.antisymm cover
    intro x hx
    rcases mem_union.mp hx with hx | hx
    · exact all_sq ((mem_squares _).mp hx)
    · have h := all_sq ((mem_shiftedSquares _ _).mp hx)
      rcases mem_union.mp h with h | h
      · exact mem_union_right _ (by simpa using (swap _).1 h)
      · exact mem_union_left _ (by simpa using (swap _).2 h)
  have midpoint {x : ZMod p} (hx : x ∈ lo ∩ hi) : x = 3 := by
    obtain ⟨ha,hb⟩ := mem_inter.mp hx
    obtain ⟨r,hr,rfl⟩ := mem_image.mp ha
    obtain ⟨s,hs,he⟩ := mem_image.mp hb
    have hr' := twice_fold_le hr
    have hs' := twice_fold_le hs
    have he' : 4*((r : ZMod p)+s+1) = 0 := by
      dsimp [coord] at he
      linear_combination -he
    have hz := (mul_eq_zero.mp he').resolve_left h4
    have hd := (ZMod.natCast_eq_zero_iff (r+s+1) p).mp (by push_cast; exact hz)
    have := Nat.le_of_dvd (by omega : 0 < r+s+1) hd
    have hrs : r=s := by omega
    subst s
    apply mul_left_cancel₀ h2
    linear_combination -he
  have hmid : 2*((lo ∩ hi).card : ℤ) = 1 + quadraticChar (ZMod p) 3 := by
    have hfix : (6 : ZMod p) - 3 = 3 := by norm_num
    by_cases h : IsSquare (3 : ZMod p)
    · have hu := all_sq h
      have hm : (3 : ZMod p) ∈ lo ∩ hi := by
        rcases mem_union.mp hu with hm | hm
        · exact mem_inter.mpr ⟨hm, by simpa only [hfix] using (swap _).1 hm⟩
        · exact mem_inter.mpr ⟨by simpa only [hfix] using (swap _).2 hm, hm⟩
      have he : lo ∩ hi = {3} := by
        ext x
        rw [mem_singleton]
        exact ⟨midpoint, fun eq => eq ▸ hm⟩
      simp [he, (quadraticChar_one_iff_isSquare h3).mpr h]
    · have he : lo ∩ hi = ∅ := by
        apply eq_empty_iff_forall_notMem.mpr
        intro x hx
        obtain rfl := midpoint hx
        have hu := cover (mem_union_left hi (mem_inter.mp hx).1)
        rcases mem_union.mp hu with hl | hr
        · exact h ((mem_squares _).mp hl)
        · exact h (by simpa only [hfix] using (mem_shiftedSquares _ _).mp hr)
      simp [he, quadraticChar_neg_one_iff_not_isSquare.mpr h]
  have hst : T.card = S.card := by
    have hid : T = S.image (fun x => 6-x) := by
      ext x
      constructor
      · intro hx
        exact mem_image.mpr ⟨6-x, (mem_squares _).mpr ((mem_shiftedSquares _ _).mp hx), by simp⟩
      · intro hx
        obtain ⟨y, hy, rfl⟩ := mem_image.mp hx
        exact (mem_shiftedSquares _ _).mpr (by simpa using (mem_squares _).mp hy)
    rw [hid, card_image_of_injective _ (fun x y h => sub_right_inj.mp h)]
  have hSq : 2*S.card = p+1 := by simpa [S, ZMod.card] using twice_card_squares oddp
  have hI := four_card_intersection oddp h6
  change 4*((S ∩ T).card : ℤ) = ↑(Fintype.card (ZMod p)) - _ + 2 * (1 + _) at hI
  rw [ZMod.card] at hI
  have hC := card_union_add_card_inter lo hi
  have hD := card_union_add_card_inter S T
  rw [hU] at hC
  change 8*(F.card : ℤ) = _
  omega

private theorem folded_card (hp5 : 5 ≤ p) :
    8 * (twoStepInputs p).card ≤ 3*p + 9 := by
  have h3 : (3 : ZMod p) ≠ 0 := small_cast_ne 3 (by decide) (by omega)
  have h6 : (6 : ZMod p) ≠ 0 := by
    rw [show (6 : ZMod p) = 2*3 by norm_num]
    exact mul_ne_zero (small_cast_ne 2 (by decide) (by omega)) h3
  have hA := quadraticChar_dichotomy (F := ZMod p) (a := -1) (by simp)
  have hB := quadraticChar_dichotomy h3
  have hC := quadraticChar_dichotomy h6
  have h := exact_folded_card hp5
  rcases hA with ha|ha <;> rcases hB with hb|hb <;> rcases hC with hc|hc <;> omega

private theorem forbidden_mem (hp5 : 5 ≤ p) : 0 ∈ twoStepInputs p ∧ 1 ∈ twoStepInputs p := by
  have h1 : (1 : ZMod p).val = 1 := ZMod.val_one'' (by omega)
  have hn : (-1 : ZMod p).val = p-1 := by
    rw [ZMod.val_neg_of_ne_zero (1 : ZMod p), h1]
  constructor
  · change 0 ∈ univ.image (fun y : ZMod p => fold (y*y-y-1))
    refine mem_image.mpr ⟨0, mem_univ _, ?_⟩
    simp [fold, hn]
  · change 1 ∈ univ.image (fun y : ZMod p => fold (y*y-y-1))
    refine mem_image.mpr ⟨2, mem_univ _, ?_⟩
    rw [show (2 : ZMod p)*2-2-1=1 by norm_num, fold, h1, min_eq_left (by omega)]

/-- The character-dependent restriction on the index before rounding to a uniform bound. -/
theorem index_character_bound {n : ℕ} (hp : p.Prime) (hp5 : 5 ≤ p) (hd : p ∣ a n) :
    8 * (((n-1)/2 : ℕ) : ℤ) + 16 ≤ 3*p + 4 + quadraticChar (ZMod p) (-1) +
      2 * quadraticChar (ZMod p) 3 - 2 * quadraticChar (ZMod p) 6 := by
  obtain ⟨h0,h1⟩ := forbidden_mem hp5
  have h1' : 1 ∈ (twoStepInputs p).erase 0 := mem_erase.mpr ⟨by decide, h1⟩
  have count0 := card_erase_add_one h0
  have count1 := card_erase_add_one h1'
  have h := twoStep_bound hp hd
  have g := exact_folded_card hp5
  omega

private theorem index_estimate {n : ℕ} (hp : p.Prime) (hp5 : 5 ≤ p) (hd : p ∣ a n) :
    8 * ((n-1)/2) + 16 ≤ 3*p+9 := by
  have h := index_character_bound hp hp5 hd
  have g := exact_folded_card hp5
  have k := folded_card hp5
  omega

/-- Every prime divisor of the zero-based term at index `n` satisfies `4n ≤ 3p + 1`. -/
theorem four_index_le {p n : ℕ} (hp : p.Prime) (hd : p ∣ a n) : 4*n ≤ 3*p+1 := by
  let : Fact p.Prime := ⟨hp⟩
  by_cases hp5 : 5 ≤ p
  · have := index_estimate hp hp5 hd
    omega
  · have hlt := index_lt_prime hp hd
    omega

/-- Odd zero-based indices gain four more units in the bound. -/
theorem four_index_odd {p n : ℕ} (hp : p.Prime) (hp5 : 5 ≤ p) (hn : Odd n) (hd : p ∣ a n) :
    4*n + 3 ≤ 3*p := by
  let : Fact p.Prime := ⟨hp⟩
  have := index_estimate hp hp5 hd
  obtain ⟨k, hk⟩ := hn
  omega

/-- The uniform estimate improves for both prime classes where 2 is a square. -/
theorem index_mod_eight {p n : ℕ} (hp : p.Prime) (hd : p ∣ a n)
    (hr : p % 8 = 1 ∨ p % 8 = 7) : 4*n + (if p % 8 = 1 then 3 else 5) ≤ 3*p := by
  let : Fact p.Prime := ⟨hp⟩
  have hp2 := hp.two_le
  have hp5 : 5 ≤ p := by omega
  have hs := (ZMod.exists_sq_eq_two_iff (p := p) (by omega)).mpr hr
  have hc : quadraticChar (ZMod p) 2 = 1 := (quadraticChar_one_iff_isSquare (small_cast_ne 2 (by decide) (by omega) : (2 : ZMod p) ≠ 0)).mpr hs
  have h6 : quadraticChar (ZMod p) 6 = quadraticChar (ZMod p) 3 := by
    rw [show (6 : ZMod p) = 2*3 by norm_num, map_mul, hc, one_mul]
  have hb := index_character_bound hp hp5 hd
  rw [h6] at hb
  rcases hr with h | h
  · have hs' : IsSquare (-1 : ZMod p) := ZMod.exists_sq_eq_neg_one_iff.mpr (by omega)
    have hc' := (quadraticChar_one_iff_isSquare (by simp : (-1 : ZMod p) ≠ 0)).mpr hs'
    rw [hc'] at hb
    simp only [h, if_true]
    omega
  · have hs' : ¬ IsSquare (-1 : ZMod p) := by
      intro hs'
      have := ZMod.exists_sq_eq_neg_one_iff.mp hs'
      omega
    have hc' := quadraticChar_neg_one_iff_not_isSquare.mpr hs'
    rw [hc'] at hb
    rw [if_neg (by omega)]
    omega

end A109845PrimeIndex
#print axioms A109845PrimeIndex.exact_folded_card
#print axioms A109845PrimeIndex.index_character_bound
#print axioms A109845PrimeIndex.four_index_le
#print axioms A109845PrimeIndex.four_index_odd

#print axioms A109845PrimeIndex.index_mod_eight
