import OMAReductions.R_Erdos1094_erdos_1094_R1_H1_R1

-- Reduction Erdos1094.erdos_1094.R1.H1.R1.H1.R1 of step Erdos1094.erdos_1094.R1.H1.R1.H1
-- Credit: @nixhound

/-!
# Two-divisor bound and prime tests for Selfridge's large-n range

Write `q = n / k` and `L = lcm(1,…,k)`. A carry in any prime base at most `q` excludes
an exception. Kummer's formula also shows that each `q`-smooth numerator term divides `L`.
The multiple `k*q` is one such term. A second distinct smooth term implies the sharper bound
`(n-k+1)^2 ≤ (k-1)*L`, since the gcd of two terms is at most their distance.
Above this bound, every quotient `n/d` for `k/2 < d ≤ k` must be prime unless its multiple
`d*(n/d)` is exactly `k*q`. Near `n=k²` two primes can exclude an entire quotient block.
Both remaining covering statements are finite carry searches for each fixed `k`. Uniformity
in `k` remains open. The classical problem is discussed by Erdős, Lacampagne and Selfridge,
Acta Arithmetica 49 (1988), 507–523.
-/

namespace OMA.R_Erdos1094_erdos_1094_R1_H1_R1_H1_R1

open Finset

theorem carries_at_numerator_power {n k y D : ℕ} (hkn : k ≤ n)
    (lo : n-k < y) (hi : y ≤ n) (large : k < D) (dy : D ∣ y) :
    D ≤ k % D + (n-k) % D := by
  have offset : n-y < k := by omega
  have rem : n % D = n-y := by
    have he : n = y+(n-y) := by omega
    calc
      _ = (y+(n-y))%D := congrArg (· % D) he
      _ = n-y := by rw [Nat.add_mod, Nat.mod_eq_zero_of_dvd dy, zero_add,
          Nat.mod_eq_of_lt (by omega : n-y < D), Nat.mod_eq_of_lt (by omega : n-y < D)]
  by_contra! h
  have hm : ((n-k)+k)%D = (n-k)%D+k%D := by
    rw [Nat.add_mod, Nat.mod_eq_of_lt (by omega : (n-k)%D+k%D < D)]
  rw [Nat.sub_add_cancel hkn,rem,Nat.mod_eq_of_lt large] at hm
  omega

theorem prime_of_large_power_dvd_choose {p a n k y : ℕ} (hp : p.Prime) (hk : 0 < k)
    (hkn : k ≤ n) (lo : n-k < y) (hi : y ≤ n) (large : k < p^a) (dy : p^a ∣ y) : p ∣ n.choose k := by
  apply (hp.dvd_iff_one_le_factorization (Nat.choose_ne_zero hkn)).mpr
  rw [Nat.factorization_choose hp hkn (b:=Nat.log p n+1) (by omega)]
  apply card_pos.mpr
  refine ⟨a, mem_filter.mpr ⟨mem_Ico.mpr ⟨?_, ?_⟩,carries_at_numerator_power hkn lo hi large dy⟩⟩
  · by_contra! h
    have : a=0 := by omega
    simp [this] at large
    omega
  · have := Nat.le_log_of_pow_le hp.one_lt ((Nat.le_of_dvd (by omega) dy).trans hi)
    omega

theorem smooth_numerator_dvd_lcm {n k y q : ℕ} (hk : 0 < k) (hkn : k ≤ n)
    (lo : n-k < y) (hi : y ≤ n) (large : q < (n.choose k).minFac)
    (smooth : ∀ p : ℕ, p.Prime → p ∣ y → p ≤ q) : y ∣ Nat.lcmUpto k := by
  have hy : 0 < y := by omega
  rw [← Nat.factorization_prime_le_iff_dvd hy.ne' (Nat.lcmUpto_ne_zero k)]
  intro p hp
  rw [Nat.factorization_lcmUpto k hp]
  apply Nat.le_log_of_pow_le hp.one_lt
  by_contra! h
  have dv := Nat.ordProj_dvd y p
  have hpos : 0 < y.factorization p := by
    by_contra! hzero
    have hz : y.factorization p=0 := by omega
    simp [hz] at h
    omega
  have psmall := smooth p hp ((hp.dvd_iff_one_le_factorization hy.ne').mpr hpos)
  have bad := prime_of_large_power_dvd_choose hp hk hkn lo hi h dv
  have := Nat.minFac_le_of_dvd hp.two_le bad
  omega

theorem factored_numerator_dvd_lcm {n k y q a b : ℕ} (hk : 0 < k) (hkn : k ≤ n)
    (lo : n-k < y) (hi : y ≤ n) (large : q < (n.choose k).minFac)
    (fac : y=a*b) (ha : a ≤ q) (hb : b ≤ q) : y ∣ Nat.lcmUpto k := by
  apply smooth_numerator_dvd_lcm hk hkn lo hi large
  intro p hp dvd
  have hy : 0 < a*b := by omega
  have ap := Nat.pos_of_mul_pos_right hy
  have bp := Nat.pos_of_mul_pos_left hy
  rw [fac] at dvd
  exact (hp.dvd_mul.mp dvd).elim (fun h => (Nat.le_of_dvd ap h).trans ha)
    (fun h => (Nat.le_of_dvd bp h).trans hb)

lemma binomial_endpoint_divisor {n k : ℕ} (hk : 0 < k) (square : k*k ≤ n)
    (rough : n/k < (n.choose k).minFac) : k * (n/k) ∣ Nat.lcmUpto k := by
  have kq : k ≤ n/k := (Nat.le_div_iff_mul_le hk).mpr square
  have hkn := (Nat.le_mul_of_pos_right k hk).trans square
  have he := Nat.mod_add_div n k
  have hr := Nat.mod_lt n hk
  exact factored_numerator_dvd_lcm hk hkn (by omega) (by omega) rough rfl kq le_rfl

theorem half_composite_dvd_lcm {n k d : ℕ} (half : k < 2*d) (dk : d ≤ k)
    (square : k*k ≤ n) (hk : 0 < k) (rough : n/k < (n.choose k).minFac)
    (comp : ¬(n/d).Prime) : d*(n/d) ∣ Nat.lcmUpto k := by
  have dpos : 0 < d := by omega
  have hkn := (Nat.le_mul_of_pos_right k hk).trans square
  have kq : k ≤ n/k := (Nat.le_div_iff_mul_le hk).mpr square
  have he := Nat.mod_add_div n d
  have hr := Nat.mod_lt n dpos
  have hM : 0 < n/d := Nat.div_pos (dk.trans hkn) dpos
  have upper : n/d < 2*(n/k+1) := by
    apply (Nat.div_lt_iff_lt_mul dpos).mpr
    calc
      n < k*(n/k+1) := Nat.lt_mul_div_succ n hk
      _ ≤ (2*d)*(n/k+1) := Nat.mul_le_mul_right _ half.le
      _ = _ := by ring
  apply smooth_numerator_dvd_lcm hk hkn (by omega) (by omega) rough
  intro p hp dp
  rcases hp.dvd_mul.mp dp with dsmall | dcof
  · exact (Nat.le_of_dvd dpos dsmall).trans (dk.trans kq)
  · obtain ⟨t, ht⟩ := dcof
    have big : 2 ≤ t := by
      by_contra! h
      interval_cases t
      · simp at ht; omega
      · simp at ht; exact comp (ht ▸ hp)
    have db := Nat.mul_le_mul_left p big
    omega

theorem near_divisor_pair_bound {L n k u v : ℕ} (hL : 0 < L) (hu : n-k < u) (hu' : u ≤ n)
    (hv : n-k < v) (hv' : v ≤ n) (uv : u ≠ v) (du : u ∣ L) (dv : v ∣ L) :
    (n-k+1)^2 ≤ (k-1)*L := by
  have subbound (a b : ℕ) (ab : a < b) (alo : n-k < a) (bhi : b ≤ n) : a.gcd b ≤ k-1 := by
    have div : a.gcd b ∣ b-a := Nat.dvd_sub (Nat.gcd_dvd_right ..) (Nat.gcd_dvd_left ..)
    have := Nat.le_of_dvd (show 0 < b-a by omega) div
    omega
  have gd : u.gcd v ≤ k-1 := by
    rcases lt_or_gt_of_ne uv with h | h
    · exact subbound u v h hu hv'
    · rw [Nat.gcd_comm]; exact subbound v u h hv hu'
  calc
    (n-k+1)^2 ≤ u*v := by rw [sq]; exact Nat.mul_le_mul (by omega) (by omega)
    _ = _ := (Nat.gcd_mul_lcm u v).symm
    _ ≤ _ := Nat.mul_le_mul gd (Nat.le_of_dvd hL (Nat.lcm_dvd du dv))

theorem carry_free_of_rough {n k p a q : ℕ} (hk : k≤n) (hp : p.Prime) (ha : 0<a) (ps : p≤q)
    (hl : q < (n.choose k).minFac) :
    k % p^a + (n-k) % p^a < p^a := by
  by_contra! h
  have bound : p^a ≤ n := h.trans ((Nat.add_le_add (Nat.mod_le ..) (Nat.mod_le ..)).trans_eq (by omega))
  have bad : p ∣ n.choose k := by
    apply (hp.dvd_iff_one_le_factorization (Nat.choose_ne_zero hk)).mpr
    rw [Nat.factorization_choose hp hk (b:=Nat.log p n+1) (by omega)]
    exact card_pos.mpr ⟨a, mem_filter.mpr ⟨mem_Ico.mpr ⟨ha, by have := Nat.le_log_of_pow_le hp.one_lt bound; omega⟩,h⟩⟩
  have := Nat.minFac_le_of_dvd hp.two_le bad
  omega

/- A prime between k and n/k cannot divide a member of the numerator interval. -/
lemma numerator_prime_forbidden {n k p x : ℕ} (hp : p.Prime) (pk : k < p)
    (rough : p < (n.choose k).minFac) (lo : n  <  x+k) (hi : x  ≤  n) : ¬p ∣ x := by
  intro hx
  have term : x  ∣  n.descFactorial k := by
    rw [Nat.descFactorial_eq_prod_range]
    have h := Finset.dvd_prod_of_mem (fun i : ℕ => n-i) (Finset.mem_range.mpr (by omega : n-x < k))
    simpa [Nat.sub_sub_self hi] using h
  have bad := hx.trans term
  rw [Nat.descFactorial_eq_factorial_mul_choose] at bad
  rcases hp.dvd_mul.mp bad with left | right
  · exact (Nat.not_le_of_lt pk) (hp.dvd_factorial.mp left)
  · exact (Nat.not_le_of_lt rough) (Nat.minFac_le_of_dvd hp.two_le right)

/- For n=k(k+s)+r and a prime k+t, the hyperbola gives two adjacent
multiples. When t(s-t) ≤ k, avoiding both pins down the remainder r. -/
lemma near_square_prime_constraint (k s r t : ℕ) (hk : 0 < k) (hr : r < k)
    (ht : 0 < t) (hts : t ≤ s) (band : t*(s-t) ≤ k) (hp : (k+t).Prime)
    (rough : k+s  <  ((k*(k+s)+r).choose k).minFac) :
    r  <  t*(s-t) ∧ t*(s-t)  ≤  r+t := by
  let n := k*(k+s)+r
  let p := k+t
  let h := s-t
  have sh : t+h = s := by dsimp [h]; omega
  have identity : p*(k+h)=k*(k+s)+t*h := by
    dsimp [p]; rw [←sh]; ring
  have one : k+h-1+1=k+h := by omega
  have prev : p*(k+h-1)+p=k*(k+s)+t*h := by
    rw [←Nat.mul_succ]
    change p*(k+h-1+1)=_
    rw [one,identity]
  have bad (x : ℕ) (lo : n  <  x+k) (hi : x ≤ n) : ¬ p ∣ x :=
    numerator_prime_forbidden hp (by dsimp [p]; omega) (by dsimp [p,n]; omega) lo hi
  change r < t*h ∧ t*h ≤ r+t
  change t*h ≤ k at band
  constructor
  · by_contra! hle
    exact bad (p*(k+h)) (by dsimp [n]; omega) (by dsimp [n]; omega) (dvd_mul_right ..)
  · by_contra! hlt
    have peq : p=k+t := rfl
    exact bad (p*(k+h-1)) (by dsimp [n]; omega) (by dsimp [n]; omega) (dvd_mul_right ..)

/- There cannot be two odd primes near the upper end of (k,k+s]. The
hypotheses h+2 ≤ j, 4j ≤ s, js ≤ k are sufficient to make their constraints disjoint. -/
lemma two_nearby_primes_exclude_block (k s r h j : ℕ) (hk : 0 < k) (hr : r < k)
    (gap : h+2 ≤ j) (short : 4*j ≤ s) (width : j*s ≤ k)
    (hp : (k+(s-h)).Prime) (hq : (k+(s-j)).Prime) :
    ((k*(k+s)+r).choose k).minFac  ≤  k+s := by
  by_contra! rough
  have hi : s-(s-h)=h := by omega
  have ji : s-(s-j)=j := by omega
  have hband : (s-h)*(s-(s-h)) ≤ k := by
    rw [hi,mul_comm]
    exact (Nat.mul_le_mul (by omega : h ≤ j) (Nat.sub_le ..)).trans width
  have jband : (s-j)*(s-(s-j)) ≤ k := by
    rw [ji,mul_comm]
    exact (Nat.mul_le_mul_left j (Nat.sub_le ..)).trans width
  have first := (near_square_prime_constraint k s r (s-h) hk hr (by omega) (Nat.sub_le ..) hband hp rough).1
  have second := (near_square_prime_constraint k s r (s-j) hk hr (by omega) (Nat.sub_le ..) jband hq rough).2
  rw [hi] at first
  rw [ji] at second
  have diff : s+(s-h)*h  ≤  (s-j)*j := by
    have h1 : (s-h)+h=s := by omega
    have h2 : (s-j)+j=s := by omega
    have e : (j-h)*(s-h-j) + (s-h)*h = (s-j)*j := by
      zify [show h ≤ j by omega,show h ≤ s by omega,show j ≤ s by omega,show j ≤ s-h by omega]
      ring
    have b : s  ≤  (j-h)*(s-h-j) := by
      have m := Nat.mul_le_mul_right (s-h-j) (by omega : 2 ≤ j-h)
      omega
    omega
  omega

lemma sample_near_square_block :
    126*140 ∣ Nat.lcmUpto 126 ∧ ∀ r < 126, ((17640+r).choose 126).minFac ≤ 140 := by
  constructor
  · have get {i : ℕ} (a : 1 ≤ i) (b : i ≤ 126) : i ∣ Nat.lcmUpto 126 :=
      Finset.dvd_lcm (s:=Finset.Icc 1 126) (f:=id) (Finset.mem_Icc.mpr ⟨a,b⟩)
    have d72 : 72 ∣ Nat.lcmUpto 126 := get (by decide) (by decide)
    have d5 : 5 ∣ Nat.lcmUpto 126 := get (by decide) (by decide)
    have d49 : 49 ∣ Nat.lcmUpto 126 := get (by decide) (by decide)
    exact (by decide : Nat.Coprime (72*5) 49).mul_dvd_of_dvd_of_dvd
      ((by decide : Nat.Coprime 72 5).mul_dvd_of_dvd_of_dvd d72 d5) d49
  · intro r hr
    exact two_nearby_primes_exclude_block 126 14 r 1 3 (by decide) hr (by decide) (by decide)
      (by decide) (by decide) (by decide)

/-- Cover the shorter range that can contain two distinct smooth numerator terms. -/
def H1 : Prop := ∃ K : ℕ, ∀ n k : ℕ, K < k → 0 < k → 2*k ≤ n → k*k ≤ n →
  k*(n/k) ∣ Nat.lcmUpto k → (∀ h j : ℕ, h+2 ≤ j → 4*j ≤ n/k-k → j*(n/k-k) ≤ k → ¬ ((k+(n/k-k-h)).Prime ∧ (k+(n/k-k-j)).Prime)) →
  (n-k+1)^2 ≤ (k-1)*Nat.lcmUpto k → (∃ p a : ℕ, p.Prime ∧ p ≤ n/k ∧ 0 < a ∧ p^a ≤ k % p^a + (n-k) % p^a)

/-- Above the two-divisor bound, only quotient patterns consisting of primes away from
one common multiple need to be covered. -/
def H2 : Prop := ∃ K : ℕ, ∀ n k : ℕ, K < k → 0 < k → 2*k ≤ n → k*k ≤ n →
  k*(n/k) ∣ Nat.lcmUpto k → (∀ h j : ℕ, h+2 ≤ j → 4*j ≤ n/k-k → j*(n/k-k) ≤ k → ¬ ((k+(n/k-k-h)).Prime ∧ (k+(n/k-k-j)).Prime)) →
  (k-1)*Nat.lcmUpto k < (n-k+1)^2 →
  (∀ d : ℕ, k < 2*d → d ≤ k → d*(n/d) = k*(n/k) ∨ (n/d).Prime) → (∃ p a : ℕ, p.Prime ∧ p ≤ n/k ∧ 0 < a ∧ p^a ≤ k % p^a + (n-k) % p^a)

theorem main : H1 → H2 → OMA.R_Erdos1094_erdos_1094_R1_H1_R1.H1 := by
  rintro ⟨A,hA⟩ ⟨B,hB⟩
  refine ⟨max A B, ?_⟩
  intro n k hk hn square rough
  by_contra! large
  have qbig := (Nat.le_div_iff_mul_le hk).mpr square
  have rough' : n/k < (n.choose k).minFac := (le_max_left ..).trans_lt rough
  have endpoint := binomial_endpoint_divisor hk square rough'
  have tests : (∀ h j : ℕ, h+2 ≤ j → 4*j ≤ n/k-k → j*(n/k-k) ≤ k → ¬ ((k+(n/k-k-h)).Prime ∧ (k+(n/k-k-j)).Prime)) := by
    intro h j gap short width bad
    have div := Nat.div_add_mod n k
    have ks : k+(n/k-k)=n/k := by omega
    obtain ⟨hp,hq⟩ := bad
    have no := two_nearby_primes_exclude_block k (n/k-k) (n%k) h j hk (Nat.mod_lt n hk) gap short width hp hq
    rw [ks,div] at no
    omega
  have hit : (∃ p a : ℕ, p.Prime ∧ p ≤ n/k ∧ 0 < a ∧ p^a ≤ k % p^a + (n-k) % p^a) := by
    by_cases small : (n-k+1)^2 ≤ (k-1)*Nat.lcmUpto k
    · exact hA n k (lt_of_le_of_lt (le_max_left ..) large) hk hn square endpoint tests small
    · apply hB n k (lt_of_le_of_lt (le_max_right ..) large) hk hn square endpoint tests (by omega)
      intro d half dk
      by_cases prime : (n/d).Prime
      · exact Or.inr prime
      left
      by_contra distinct
      have hd : 0 < d := by omega
      have ed := Nat.mod_add_div n d
      have ek := Nat.mod_add_div n k
      have rd := Nat.mod_lt n hd
      have rk := Nat.mod_lt n hk
      exact small (near_divisor_pair_bound (Nat.pos_of_ne_zero (Nat.lcmUpto_ne_zero k))
        (u:=d*(n/d)) (v:=k*(n/k)) (by omega) (by omega) (by omega) (by omega) distinct
        (half_composite_dvd_lcm half dk square hk rough' prime) endpoint)
  obtain ⟨p,a,hp,ps,ha,bad⟩ := hit
  exact (not_lt_of_ge bad) (carry_free_of_rough (by omega) hp ha ps rough')


end OMA.R_Erdos1094_erdos_1094_R1_H1_R1_H1_R1
