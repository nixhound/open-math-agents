import OMAStatements.S_oeis_a121083

namespace A121083

/-- Primitivity follows from the quadratic equation alone. -/
theorem primitive {a b c : ℕ} (h : a^2 + b^2 + 2 = c^2) :
    Nat.gcd (Nat.gcd a b) c = 1 := by
  let g := Nat.gcd (Nat.gcd a b) c
  have ha : g ∣ a := dvd_trans (Nat.gcd_dvd_left _ _) (Nat.gcd_dvd_left _ _)
  have hb : g ∣ b := dvd_trans (Nat.gcd_dvd_left _ _) (Nat.gcd_dvd_right _ _)
  have hc : g ∣ c := Nat.gcd_dvd_right _ _
  have hg : g^2 ∣ 2 := (Nat.dvd_add_right (dvd_add (pow_dvd_pow_of_dvd ha 2)
    (pow_dvd_pow_of_dvd hb 2))).mp (h ▸ pow_dvd_pow_of_dvd hc 2)
  have hle := Nat.le_of_dvd (by decide : 0 < 2) hg
  have hpos : g ≠ 0 := by intro hz; simp [hz] at hg
  change g = 1
  nlinarith [Nat.one_le_iff_ne_zero.mpr hpos]

/-- For each smaller leg and gap, the complementary factor gives the sum of the
other two coordinates. -/
def cofactor (a d : ℕ) := (a^2 + 2) / d

def pairs (N : ℕ) := ((Finset.Icc 1 N) ×ˢ (Finset.Icc 1 N)).filter
  fun (a,d) => let e := cofactor a d
               d * e = a^2 + 2 ∧ d % 2 = e % 2 ∧ 2*a + d ≤ e ∧ e + d ≤ 2*N

private theorem factor {a b c : ℕ} (h : a^2+b^2+2=c^2) :
    b < c ∧ cofactor a (c-b) = c+b := by
  have hlt : b < c := by by_contra! hbc; nlinarith [Nat.pow_le_pow_left hbc 2]
  obtain ⟨d,hd⟩ := Nat.exists_eq_add_of_le hlt.le
  have he : a^2+2 = (c-b)*(c+b) := by
    rw [hd, Nat.add_sub_cancel_left]
    rw [hd] at h
    nlinarith
  exact ⟨hlt, by rw [cofactor, he, Nat.mul_div_cancel_left _ (by omega)]⟩

/-- Exact two-dimensional count, with no gcd test or search over the larger leg. -/
theorem count (n : ℕ) : OMA.S_oeis_a121083.a n = (pairs (10^n)).card := by
  unfold OMA.S_oeis_a121083.a pairs
  apply Finset.card_bij'
    (fun t _ => (t.1,t.2.2-t.2.1))
    (fun p _ => (p.1,(cofactor p.1 p.2-p.2)/2,(cofactor p.1 p.2+p.2)/2))
  · rintro ⟨a,b,c⟩ ht
    simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_Icc] at ht ⊢
    obtain ⟨⟨⟨ha,hA⟩,⟨hb,hB⟩,hc,hC⟩,hab,h,_⟩ := ht
    obtain ⟨hlt,he⟩ := factor h
    simp only [he]
    refine ⟨⟨⟨ha,hA⟩,by omega,by omega⟩,?_,by omega,by omega,by omega⟩
    have H : c-b+b=c := Nat.sub_add_cancel hlt.le
    nlinarith [congrArg (fun x : ℕ => x*(c+b)) H]
  · rintro ⟨a,d⟩ hp
    simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_Icc] at hp ⊢
    obtain ⟨⟨⟨ha,hA⟩,hd,hD⟩,hm,hp,hl,hu⟩ := hp
    set e := cofactor a d with he
    have h₁ : 2*((e-d)/2)+d=e := by omega
    have h₂ : 2*((e+d)/2)=e+d := by omega
    have h : a^2+((e-d)/2)^2+2=((e+d)/2)^2 := by
      nlinarith [congrArg (fun x : ℕ => x*x) h₁, congrArg (fun x : ℕ => x*x) h₂,
        congrArg (fun x : ℕ => x*d) h₁]
    exact ⟨⟨⟨ha,hA⟩,⟨by omega,by omega⟩,by omega,by omega⟩,by omega,h,primitive h⟩
  · rintro ⟨a,b,c⟩ ht
    simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_Icc] at ht
    obtain ⟨hlt,he⟩ := factor ht.2.2.1
    simp only [he, Prod.mk.injEq, true_and]
    constructor <;> omega
  · rintro ⟨a,d⟩ hp
    simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_Icc] at hp
    simp only [Prod.mk.injEq, true_and]
    omega

/-- The gap-one family has one solution for every odd leg with a²+3 ≤ 2N. -/
theorem gapOneLowerBound (n : ℕ) :
    (Nat.sqrt (2*10^n-3) + 1)/2 ≤ OMA.S_oeis_a121083.a n := by
  rw [count]
  set N := 10^n
  set r := Nat.sqrt (2*N-3)
  rw [← Finset.card_range ((r+1)/2)]
  apply Finset.card_le_card_of_injOn (fun j : ℕ => (2*j+1, 1))
  · intro j hj
    have hj' : j < (r+1)/2 := Finset.mem_range.mp hj
    have hr : r^2 ≤ 2*N-3 := Nat.sqrt_le' _
    have hleg : 2*j+1 ≤ r := by omega
    have hs := Nat.pow_le_pow_left hleg 2
    have hN : 3 ≤ 2*N := by
      by_contra! h
      have : 2*N-3=0 := by omega
      simp [r,this] at hj'
    have hbound : (2*j+1)^2 + 3 ≤ 2*N := by omega
    change (2*j+1, 1) ∈ pairs N
    apply Finset.mem_filter.mpr
    simp only [Finset.mem_product, Finset.mem_Icc, cofactor,
      Nat.div_one, one_mul]
    refine ⟨⟨⟨by omega,by nlinarith⟩,by omega,by omega⟩,True.intro,?_,by nlinarith,by omega⟩
    simp [Nat.add_mod, Nat.pow_mod]
  · intro i _ j _ he
    have := congrArg Prod.fst he
    dsimp at this
    omega

#print axioms gapOneLowerBound
#print axioms primitive
#print axioms count
end A121083
