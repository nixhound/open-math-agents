import OMAReductions.R_oeis_a052999_R1

-- Credit: @nixhound. The two-witness strategy follows desk note 986683 by @shingokmg.
namespace DigitProof


def residue (m a : ℕ) : ℕ → ℕ → ℕ
  | 0, _ => 1 % m
  | f+1, e => ((residue m a f (e/16))^16 * a^(e%16)) % m

lemma residue_cast (m a f e : ℕ) (h : e < 16^f) :
    (residue m a f e : ZMod m) = (a : ZMod m)^e := by
  induction f generalizing e with
  | zero =>
    have : e=0 := by simpa using h
    simp [this,residue]
  | succ f ih =>
    have h' : e/16 < 16^f := (Nat.div_lt_iff_lt_mul (by decide)).2 (by simpa [pow_succ] using h)
    simp only [residue, ZMod.natCast_mod, Nat.cast_mul, Nat.cast_pow, ih _ h', ← pow_mul, ← pow_add]
    congr 1
    omega


lemma pow_one {m a e f : ℕ} (h : e < 16^f) (hr : residue m a f e = 1) :
    (a : ZMod m)^e = 1 := by rw [← residue_cast _ _ _ _ h, hr]; simp

lemma pow_ne_one {m a e f r : ℕ} (h : e < 16^f) (hr : residue m a f e = r)
    (hne : (r : ZMod m) ≠ 1) : (a : ZMod m)^e ≠ 1 := by
  rwa [← residue_cast _ _ _ _ h, hr]

lemma prime_413571622949 : Nat.Prime 413571622949 := by
  apply lucas_primality 413571622949 ((2:ℕ) : ZMod 413571622949)
  · exact pow_one (f:=10) (by decide) (by decide)
  · intro q hq hd
    rw [show 413571622949-1 = 2 * 2 * 11 * 49081 * 191507 by decide] at hd
    simp only [hq.dvd_mul] at hd
    have h2 : q ∣ 2 ↔ q = 2 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num))
    have h11 : q ∣ 11 ↔ q = 11 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num))
    have h49081 : q ∣ 49081 ↔ q = 49081 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num))
    have h191507 : q ∣ 191507 ↔ q = 191507 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num))
    simp only [h2, h11, h49081, h191507] at hd
    try simp only [or_assoc] at hd
    rcases hd with rfl|rfl|rfl|rfl|rfl
    · exact pow_ne_one (f:=10) (r:=413571622948) (by decide) (by decide) (by decide)
    · exact pow_ne_one (f:=10) (r:=413571622948) (by decide) (by decide) (by decide)
    · exact pow_ne_one (f:=10) (r:=127534379247) (by decide) (by decide) (by decide)
    · exact pow_ne_one (f:=10) (r:=124709245143) (by decide) (by decide) (by decide)
    · exact pow_ne_one (f:=10) (r:=154002098541) (by decide) (by decide) (by decide)

lemma prime_827143245899 : Nat.Prime 827143245899 := by
  apply lucas_primality 827143245899 ((2:ℕ) : ZMod 827143245899)
  · exact pow_one (f:=10) (by decide) (by decide)
  · intro q hq hd
    rw [show 827143245899-1 = 2 * 413571622949 by decide] at hd
    simp only [hq.dvd_mul] at hd
    have h2 : q ∣ 2 ↔ q = 2 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num))
    have h413571622949 : q ∣ 413571622949 ↔ q = 413571622949 := (Nat.prime_dvd_prime_iff_eq hq (prime_413571622949))
    simp only [h2, h413571622949] at hd
    try simp only [or_assoc] at hd
    rcases hd with rfl|rfl
    · exact pow_ne_one (f:=10) (r:=827143245898) (by decide) (by decide) (by decide)
    · exact pow_ne_one (f:=10) (r:=4) (by decide) (by decide) (by decide)

lemma prime_80000000000000000000000000000003 : Nat.Prime 80000000000000000000000000000003 := by
  apply lucas_primality 80000000000000000000000000000003 ((2:ℕ) : ZMod 80000000000000000000000000000003)
  · exact pow_one (f:=27) (by decide) (by decide)
  · intro q hq hd
    rw [show 80000000000000000000000000000003-1 = 2 * 41 * 659 * 1613 * 752459 * 1474663 * 827143245899 by decide] at hd
    simp only [hq.dvd_mul] at hd
    have h2 : q ∣ 2 ↔ q = 2 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num))
    have h41 : q ∣ 41 ↔ q = 41 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num))
    have h659 : q ∣ 659 ↔ q = 659 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num))
    have h1613 : q ∣ 1613 ↔ q = 1613 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num))
    have h752459 : q ∣ 752459 ↔ q = 752459 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num))
    have h1474663 : q ∣ 1474663 ↔ q = 1474663 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num))
    have h827143245899 : q ∣ 827143245899 ↔ q = 827143245899 := (Nat.prime_dvd_prime_iff_eq hq (prime_827143245899))
    simp only [h2, h41, h659, h1613, h752459, h1474663, h827143245899] at hd
    try simp only [or_assoc] at hd
    rcases hd with rfl|rfl|rfl|rfl|rfl|rfl|rfl
    · exact pow_ne_one (f:=27) (r:=80000000000000000000000000000002) (by decide) (by decide) (by decide)
    · exact pow_ne_one (f:=27) (r:=37577723923679508777916791185457) (by decide) (by decide) (by decide)
    · exact pow_ne_one (f:=27) (r:=34297595559760879698595242826702) (by decide) (by decide) (by decide)
    · exact pow_ne_one (f:=27) (r:=29707017590293584544635918320195) (by decide) (by decide) (by decide)
    · exact pow_ne_one (f:=27) (r:=14244796481225801696200630748833) (by decide) (by decide) (by decide)
    · exact pow_ne_one (f:=27) (r:=20180184258624896889804927643377) (by decide) (by decide) (by decide)
    · exact pow_ne_one (f:=27) (r:=27780936355747897836639970102745) (by decide) (by decide) (by decide)


open OMA.S_oeis_a052999

lemma zero_tail (ds : List ℕ) (h : ds.filter (fun d => decide (d ≠ 0)) = []) : Nat.ofDigits 10 ds = 0 := by
  induction ds with
  | nil => rfl
  | cons d ds ih =>
    by_cases hd : d=0
    · simp [hd, Nat.ofDigits_cons, ih (by simpa [hd] using h)]
    · simp [hd] at h

lemma sum_filter (ds : List ℕ) : (ds.filter (fun d => decide (d ≠ 0))).sum = ds.sum := by
  induction ds with
  | nil => rfl
  | cons d ds ih => by_cases hd : d=0 <;> simpa [hd] using ih

lemma divides_digits (ds : List ℕ) (h : ∀ d ∈ ds, 7 ∣ d) : 7 ∣ Nat.ofDigits 10 ds := by
  induction ds with
  | nil => exact dvd_zero _
  | cons d ds ih =>
    rw [Nat.ofDigits_cons]
    exact dvd_add (h d (by simp)) (dvd_mul_of_dvd_right (ih (fun d hd => h d (by simp [hd]))) _)

lemma digit_shape {p : ℕ} (hp : p.Prime) (hbig : 10 < p)
    (hlen : (nonzeroDigits p).length ≤ 2) :
    ∃ a b : Fin 10, nonzeroDigits p = [a.val,b.val] ∧
      (a.val = 1 ∨ a.val = 3 ∨ a.val = 7 ∨ a.val = 9) ∧ 0 < b.val ∧
      (a.val+b.val)%3 ≠ 0 ∧ ¬(a.val=7 ∧ b.val=7) := by
  have hn (r : ℕ) (hr : 1 < r) (hrp : r < p) : ¬r ∣ p := by
    intro hd
    rcases hp.eq_one_or_self_of_dvd r hd with h|h <;> omega
  have h2 := hn 2 (by decide) (by omega)
  have h5 := hn 5 (by decide) (by omega)
  have ha : p%10=1 ∨ p%10=3 ∨ p%10=7 ∨ p%10=9 := by omega
  let ds := Nat.digits 10 (p/10)
  have he : nonzeroDigits p = p%10 :: ds.filter (fun d => decide (d ≠ 0)) := by
    simp [nonzeroDigits,Nat.digits_eq_cons_digits_div (by decide : 1<10) hp.ne_zero,
      show p%10 ≠ 0 by omega,ds]
  cases hx : ds.filter (fun d => decide (d ≠ 0)) with
  | nil =>
    have hz := zero_tail ds hx
    change Nat.ofDigits 10 (Nat.digits 10 (p/10)) = 0 at hz
    rw [Nat.ofDigits_digits] at hz
    omega
  | cons b tail =>
    have htail : tail = [] := by
      rw [he,hx] at hlen
      simpa using hlen
    subst tail
    have hm : b ∈ ds.filter (fun d => decide (d ≠ 0)) := by rw [hx]; simp
    obtain ⟨hb,hpos⟩ := List.mem_filter.mp hm
    have hb' : b < 10 := Nat.digits_lt_base (by decide) hb
    have e : nonzeroDigits p = [p%10,b] := by rw [he,hx]
    refine ⟨⟨p%10,by omega⟩,⟨b,hb'⟩,e,ha,by simpa [Nat.pos_iff_ne_zero] using hpos,?_,?_⟩
    · have hsum := sum_filter (Nat.digits 10 p)
      change (nonzeroDigits p).sum = _ at hsum
      rw [e] at hsum
      have hh := hn 3 (by decide) (by omega)
      rw [Nat.three_dvd_iff, ← hsum] at hh
      simpa [Nat.dvd_iff_mod_eq_zero] using hh
    · rintro ⟨ha',hb''⟩
      apply hn 7 (by decide) (by omega)
      rw [← Nat.ofDigits_digits 10 p]
      apply divides_digits
      intro d hd
      by_cases h : d=0
      · simp [h]
      have hmem : d ∈ nonzeroDigits p := List.mem_filter.mpr ⟨hd,by simpa using h⟩
      change p%10=7 at ha'
      change b=7 at hb''
      rw [e,ha',hb''] at hmem
      simp only [List.mem_cons, List.not_mem_nil, or_false, or_self] at hmem
      simp [hmem]
def witnessPairs : List (ℕ × ℕ) :=
  [(11, 101), (13, 31), (41, 401), (61, 601), (17, 71), (19, 109), (23, 2003), (29, 200009), (43, 4003), (53, 503), (37, 73), (83, 80000000000000000000000000000003), (47, 4007), (409, 40009), (59, 509), (67, 607), (79, 97), (89, 809)]

lemma pair_primes (w : ℕ × ℕ) (hw : w ∈ witnessPairs) :
    w.1.Prime ∧ w.2.Prime ∧ w.1 ≠ w.2 := by
  simp only [witnessPairs, List.mem_cons, List.not_mem_nil, or_false] at hw
  rcases hw with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  all_goals refine ⟨?_,?_,by decide⟩
  all_goals first | exact prime_80000000000000000000000000000003 | norm_num

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
lemma finite_coverage : ∀ a b : Fin 10,
    (a.val = 1 ∨ a.val = 3 ∨ a.val = 7 ∨ a.val = 9) → 0 < b.val →
    (a.val+b.val)%3 ≠ 0 → ¬(a.val=7 ∧ b.val=7) →
    ∃ w ∈ witnessPairs, [a.val,b.val].Perm (nonzeroDigits w.1) ∧
      [a.val,b.val].Perm (nonzeroDigits w.2) := by
  decide +kernel

end DigitProof
open DigitProof OMA.S_oeis_a052999

theorem OMA.solution : OMA.R_oeis_a052999_R1.H2 := by
  intro n hn hlen
  have hp := Nat.prime_nth_prime (n-1)
  have hlo : n-1 ≤ prime n :=
    Nat.le_nth (fun hf => (Nat.infinite_setOfPred_prime hf).elim)
  obtain ⟨a,b,he,ha,hb,h3,h7⟩ := digit_shape hp (by omega : 10 < prime n) hlen
  change nonzeroDigits (prime n) = [a.val,b.val] at he
  obtain ⟨w,hw,hf,hs⟩ := finite_coverage a b ha hb h3 h7
  obtain ⟨hfp,hsp,hne⟩ := pair_primes w hw
  by_cases h : w.1 = prime n
  · exact ⟨w.2,hsp,fun hh => hne (h.trans hh.symm),by simpa [sameNonzeroDigits,he] using hs⟩
  · exact ⟨w.1,hfp,h,by simpa [sameNonzeroDigits,he] using hf⟩
