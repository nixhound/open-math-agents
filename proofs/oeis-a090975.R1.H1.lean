import OMAReductions.R_oeis_a090975_R1
import Mathlib.NumberTheory.LucasPrimality
import Mathlib.Tactic.ReduceModChar

/-! Prime witnesses in the lower square window for each factorial from 3! to 30!. The modular checks in each Lucas certificate use kernel proof terms. -/

namespace A090975Finite

private theorem prime_5 : Nat.Prime 5 := by norm_num

private theorem prime_89 : Nat.Prime 89 := by norm_num

private theorem prime_673 : Nat.Prime 673 := by norm_num

private theorem prime_4987 : Nat.Prime 4987 := by norm_num

private theorem prime_40241 : Nat.Prime 40241 := by norm_num

private theorem prime_2 : Nat.Prime 2 := by norm_num

private theorem prime_907 : Nat.Prime 907 := by norm_num

private theorem prime_362801 : Nat.Prime 362801 := by
  apply lucas_primality 362801 (6 : ZMod 362801)
  · change (6 : ZMod 362801) ^ 362800 = 1
    reduce_mod_char
  · intro q hq hd
    rw [show 362801-1 = 2^4 * 5^2 * 907 by decide] at hd
    simp only [or_assoc, hq.dvd_mul, hq.prime.dvd_pow_iff_dvd (by decide : (2 : ℕ) ≠ 0), hq.prime.dvd_pow_iff_dvd (by decide : (4 : ℕ) ≠ 0), Nat.prime_dvd_prime_iff_eq hq prime_2, Nat.prime_dvd_prime_iff_eq hq prime_5, Nat.prime_dvd_prime_iff_eq hq prime_907] at hd
    rcases hd with rfl | rfl | rfl
    · change (6 : ZMod 362801) ^ 181400 ≠ 1
      reduce_mod_char
      decide
    · change (6 : ZMod 362801) ^ 72560 ≠ 1
      reduce_mod_char
      decide
    · change (6 : ZMod 362801) ^ 400 ≠ 1
      reduce_mod_char
      decide

private theorem prime_19 : Nat.Prime 19 := by norm_num

private theorem prime_23873 : Nat.Prime 23873 := by norm_num

private theorem prime_3628697 : Nat.Prime 3628697 := by
  apply lucas_primality 3628697 (3 : ZMod 3628697)
  · change (3 : ZMod 3628697) ^ 3628696 = 1
    reduce_mod_char
  · intro q hq hd
    rw [show 3628697-1 = 2^3 * 19 * 23873 by decide] at hd
    simp only [or_assoc, hq.dvd_mul, hq.prime.dvd_pow_iff_dvd (by decide : (3 : ℕ) ≠ 0), Nat.prime_dvd_prime_iff_eq hq prime_2, Nat.prime_dvd_prime_iff_eq hq prime_19, Nat.prime_dvd_prime_iff_eq hq prime_23873] at hd
    rcases hd with rfl | rfl | rfl
    · change (3 : ZMod 3628697) ^ 1814348 ≠ 1
      reduce_mod_char
      decide
    · change (3 : ZMod 3628697) ^ 190984 ≠ 1
      reduce_mod_char
      decide
    · change (3 : ZMod 3628697) ^ 152 ≠ 1
      reduce_mod_char
      decide

private theorem prime_257 : Nat.Prime 257 := by norm_num

private theorem prime_77659 : Nat.Prime 77659 := by norm_num

private theorem prime_39916727 : Nat.Prime 39916727 := by
  apply lucas_primality 39916727 (5 : ZMod 39916727)
  · change (5 : ZMod 39916727) ^ 39916726 = 1
    reduce_mod_char
  · intro q hq hd
    rw [show 39916727-1 = 2 * 257 * 77659 by decide] at hd
    simp only [or_assoc, hq.dvd_mul, Nat.prime_dvd_prime_iff_eq hq prime_2, Nat.prime_dvd_prime_iff_eq hq prime_257, Nat.prime_dvd_prime_iff_eq hq prime_77659] at hd
    rcases hd with rfl | rfl | rfl
    · change (5 : ZMod 39916727) ^ 19958363 ≠ 1
      reduce_mod_char
      decide
    · change (5 : ZMod 39916727) ^ 155318 ≠ 1
      reduce_mod_char
      decide
    · change (5 : ZMod 39916727) ^ 514 ≠ 1
      reduce_mod_char
      decide

private theorem prime_29 : Nat.Prime 29 := by norm_num

private theorem prime_563 : Nat.Prime 563 := by norm_num

private theorem prime_14669 : Nat.Prime 14669 := by norm_num

private theorem prime_479001527 : Nat.Prime 479001527 := by
  apply lucas_primality 479001527 (5 : ZMod 479001527)
  · change (5 : ZMod 479001527) ^ 479001526 = 1
    reduce_mod_char
  · intro q hq hd
    rw [show 479001527-1 = 2 * 29 * 563 * 14669 by decide] at hd
    simp only [or_assoc, hq.dvd_mul, Nat.prime_dvd_prime_iff_eq hq prime_2, Nat.prime_dvd_prime_iff_eq hq prime_29, Nat.prime_dvd_prime_iff_eq hq prime_563, Nat.prime_dvd_prime_iff_eq hq prime_14669] at hd
    rcases hd with rfl | rfl | rfl | rfl
    · change (5 : ZMod 479001527) ^ 239500763 ≠ 1
      reduce_mod_char
      decide
    · change (5 : ZMod 479001527) ^ 16517294 ≠ 1
      reduce_mod_char
      decide
    · change (5 : ZMod 479001527) ^ 850802 ≠ 1
      reduce_mod_char
      decide
    · change (5 : ZMod 479001527) ^ 32654 ≠ 1
      reduce_mod_char
      decide

private theorem prime_211 : Nat.Prime 211 := by norm_num

private theorem prime_2711 : Nat.Prime 2711 := by norm_num

private theorem prime_5443 : Nat.Prime 5443 := by norm_num

private theorem prime_6227020607 : Nat.Prime 6227020607 := by
  apply lucas_primality 6227020607 (5 : ZMod 6227020607)
  · change (5 : ZMod 6227020607) ^ 6227020606 = 1
    reduce_mod_char
  · intro q hq hd
    rw [show 6227020607-1 = 2 * 211 * 2711 * 5443 by decide] at hd
    simp only [or_assoc, hq.dvd_mul, Nat.prime_dvd_prime_iff_eq hq prime_2, Nat.prime_dvd_prime_iff_eq hq prime_211, Nat.prime_dvd_prime_iff_eq hq prime_2711, Nat.prime_dvd_prime_iff_eq hq prime_5443] at hd
    rcases hd with rfl | rfl | rfl | rfl
    · change (5 : ZMod 6227020607) ^ 3113510303 ≠ 1
      reduce_mod_char
      decide
    · change (5 : ZMod 6227020607) ^ 29511946 ≠ 1
      reduce_mod_char
      decide
    · change (5 : ZMod 6227020607) ^ 2296946 ≠ 1
      reduce_mod_char
      decide
    · change (5 : ZMod 6227020607) ^ 1144042 ≠ 1
      reduce_mod_char
      decide

private theorem prime_7529 : Nat.Prime 7529 := by norm_num

private theorem prime_11579 : Nat.Prime 11579 := by norm_num

private theorem prime_87178291001 : Nat.Prime 87178291001 := by
  apply lucas_primality 87178291001 (3 : ZMod 87178291001)
  · change (3 : ZMod 87178291001) ^ 87178291000 = 1
    reduce_mod_char
  · intro q hq hd
    rw [show 87178291001-1 = 2^3 * 5^3 * 7529 * 11579 by decide] at hd
    simp only [or_assoc, hq.dvd_mul, hq.prime.dvd_pow_iff_dvd (by decide : (3 : ℕ) ≠ 0), Nat.prime_dvd_prime_iff_eq hq prime_2, Nat.prime_dvd_prime_iff_eq hq prime_5, Nat.prime_dvd_prime_iff_eq hq prime_7529, Nat.prime_dvd_prime_iff_eq hq prime_11579] at hd
    rcases hd with rfl | rfl | rfl | rfl
    · change (3 : ZMod 87178291001) ^ 43589145500 ≠ 1
      reduce_mod_char
      decide
    · change (3 : ZMod 87178291001) ^ 17435658200 ≠ 1
      reduce_mod_char
      decide
    · change (3 : ZMod 87178291001) ^ 11579000 ≠ 1
      reduce_mod_char
      decide
    · change (3 : ZMod 87178291001) ^ 7529000 ≠ 1
      reduce_mod_char
      decide

private theorem prime_3 : Nat.Prime 3 := by norm_num

private theorem prime_7 : Nat.Prime 7 := by norm_num

private theorem prime_5801 : Nat.Prime 5801 := by norm_num

private theorem prime_70621 : Nat.Prime 70621 := by norm_num

private theorem prime_1307674367833 : Nat.Prime 1307674367833 := by
  apply lucas_primality 1307674367833 (13 : ZMod 1307674367833)
  · change (13 : ZMod 1307674367833) ^ 1307674367832 = 1
    reduce_mod_char
  · intro q hq hd
    rw [show 1307674367833-1 = 2^3 * 3 * 7 * 19 * 5801 * 70621 by decide] at hd
    simp only [or_assoc, hq.dvd_mul, hq.prime.dvd_pow_iff_dvd (by decide : (3 : ℕ) ≠ 0), Nat.prime_dvd_prime_iff_eq hq prime_2, Nat.prime_dvd_prime_iff_eq hq prime_3, Nat.prime_dvd_prime_iff_eq hq prime_7, Nat.prime_dvd_prime_iff_eq hq prime_19, Nat.prime_dvd_prime_iff_eq hq prime_5801, Nat.prime_dvd_prime_iff_eq hq prime_70621] at hd
    rcases hd with rfl | rfl | rfl | rfl | rfl | rfl
    · change (13 : ZMod 1307674367833) ^ 653837183916 ≠ 1
      reduce_mod_char
      decide
    · change (13 : ZMod 1307674367833) ^ 435891455944 ≠ 1
      reduce_mod_char
      decide
    · change (13 : ZMod 1307674367833) ^ 186810623976 ≠ 1
      reduce_mod_char
      decide
    · change (13 : ZMod 1307674367833) ^ 68824966728 ≠ 1
      reduce_mod_char
      decide
    · change (13 : ZMod 1307674367833) ^ 225422232 ≠ 1
      reduce_mod_char
      decide
    · change (13 : ZMod 1307674367833) ^ 18516792 ≠ 1
      reduce_mod_char
      decide

private theorem prime_157 : Nat.Prime 157 := by norm_num

private theorem prime_53 : Nat.Prime 53 := by norm_num

private theorem prime_421 : Nat.Prime 421 := by norm_num

private theorem prime_33181 : Nat.Prime 33181 := by norm_num

private theorem prime_1480735307 : Nat.Prime 1480735307 := by
  apply lucas_primality 1480735307 (2 : ZMod 1480735307)
  · change (2 : ZMod 1480735307) ^ 1480735306 = 1
    reduce_mod_char
  · intro q hq hd
    rw [show 1480735307-1 = 2 * 53 * 421 * 33181 by decide] at hd
    simp only [or_assoc, hq.dvd_mul, Nat.prime_dvd_prime_iff_eq hq prime_2, Nat.prime_dvd_prime_iff_eq hq prime_53, Nat.prime_dvd_prime_iff_eq hq prime_421, Nat.prime_dvd_prime_iff_eq hq prime_33181] at hd
    rcases hd with rfl | rfl | rfl | rfl
    · change (2 : ZMod 1480735307) ^ 740367653 ≠ 1
      reduce_mod_char
      decide
    · change (2 : ZMod 1480735307) ^ 27938402 ≠ 1
      reduce_mod_char
      decide
    · change (2 : ZMod 1480735307) ^ 3517186 ≠ 1
      reduce_mod_char
      decide
    · change (2 : ZMod 1480735307) ^ 44626 ≠ 1
      reduce_mod_char
      decide

private theorem prime_20922789887911 : Nat.Prime 20922789887911 := by
  apply lucas_primality 20922789887911 (6 : ZMod 20922789887911)
  · change (6 : ZMod 20922789887911) ^ 20922789887910 = 1
    reduce_mod_char
  · intro q hq hd
    rw [show 20922789887911-1 = 2 * 3^2 * 5 * 157 * 1480735307 by decide] at hd
    simp only [or_assoc, hq.dvd_mul, hq.prime.dvd_pow_iff_dvd (by decide : (2 : ℕ) ≠ 0), Nat.prime_dvd_prime_iff_eq hq prime_2, Nat.prime_dvd_prime_iff_eq hq prime_3, Nat.prime_dvd_prime_iff_eq hq prime_5, Nat.prime_dvd_prime_iff_eq hq prime_157, Nat.prime_dvd_prime_iff_eq hq prime_1480735307] at hd
    rcases hd with rfl | rfl | rfl | rfl | rfl
    · change (6 : ZMod 20922789887911) ^ 10461394943955 ≠ 1
      reduce_mod_char
      decide
    · change (6 : ZMod 20922789887911) ^ 6974263295970 ≠ 1
      reduce_mod_char
      decide
    · change (6 : ZMod 20922789887911) ^ 4184557977582 ≠ 1
      reduce_mod_char
      decide
    · change (6 : ZMod 20922789887911) ^ 133266177630 ≠ 1
      reduce_mod_char
      decide
    · change (6 : ZMod 20922789887911) ^ 14130 ≠ 1
      reduce_mod_char
      decide

private theorem prime_11 : Nat.Prime 11 := by norm_num

private theorem prime_37 : Nat.Prime 37 := by norm_num

private theorem prime_17 : Nat.Prime 17 := by norm_num

private theorem prime_103 : Nat.Prime 103 := by norm_num

private theorem prime_251 : Nat.Prime 251 := by norm_num

private theorem prime_269 : Nat.Prime 269 := by norm_num

private theorem prime_2837418457 : Nat.Prime 2837418457 := by
  apply lucas_primality 2837418457 (7 : ZMod 2837418457)
  · change (7 : ZMod 2837418457) ^ 2837418456 = 1
    reduce_mod_char
  · intro q hq hd
    rw [show 2837418457-1 = 2^3 * 3 * 17 * 103 * 251 * 269 by decide] at hd
    simp only [or_assoc, hq.dvd_mul, hq.prime.dvd_pow_iff_dvd (by decide : (3 : ℕ) ≠ 0), Nat.prime_dvd_prime_iff_eq hq prime_2, Nat.prime_dvd_prime_iff_eq hq prime_3, Nat.prime_dvd_prime_iff_eq hq prime_17, Nat.prime_dvd_prime_iff_eq hq prime_103, Nat.prime_dvd_prime_iff_eq hq prime_251, Nat.prime_dvd_prime_iff_eq hq prime_269] at hd
    rcases hd with rfl | rfl | rfl | rfl | rfl | rfl
    · change (7 : ZMod 2837418457) ^ 1418709228 ≠ 1
      reduce_mod_char
      decide
    · change (7 : ZMod 2837418457) ^ 945806152 ≠ 1
      reduce_mod_char
      decide
    · change (7 : ZMod 2837418457) ^ 166906968 ≠ 1
      reduce_mod_char
      decide
    · change (7 : ZMod 2837418457) ^ 27547752 ≠ 1
      reduce_mod_char
      decide
    · change (7 : ZMod 2837418457) ^ 11304456 ≠ 1
      reduce_mod_char
      decide
    · change (7 : ZMod 2837418457) ^ 10548024 ≠ 1
      reduce_mod_char
      decide

private theorem prime_355687428095693 : Nat.Prime 355687428095693 := by
  apply lucas_primality 355687428095693 (2 : ZMod 355687428095693)
  · change (2 : ZMod 355687428095693) ^ 355687428095692 = 1
    reduce_mod_char
  · intro q hq hd
    rw [show 355687428095693-1 = 2^2 * 7 * 11^2 * 37 * 2837418457 by decide] at hd
    simp only [or_assoc, hq.dvd_mul, hq.prime.dvd_pow_iff_dvd (by decide : (2 : ℕ) ≠ 0), Nat.prime_dvd_prime_iff_eq hq prime_2, Nat.prime_dvd_prime_iff_eq hq prime_7, Nat.prime_dvd_prime_iff_eq hq prime_11, Nat.prime_dvd_prime_iff_eq hq prime_37, Nat.prime_dvd_prime_iff_eq hq prime_2837418457] at hd
    rcases hd with rfl | rfl | rfl | rfl | rfl
    · change (2 : ZMod 355687428095693) ^ 177843714047846 ≠ 1
      reduce_mod_char
      decide
    · change (2 : ZMod 355687428095693) ^ 50812489727956 ≠ 1
      reduce_mod_char
      decide
    · change (2 : ZMod 355687428095693) ^ 32335220735972 ≠ 1
      reduce_mod_char
      decide
    · change (2 : ZMod 355687428095693) ^ 9613173732316 ≠ 1
      reduce_mod_char
      decide
    · change (2 : ZMod 355687428095693) ^ 125356 ≠ 1
      reduce_mod_char
      decide

private theorem prime_13 : Nat.Prime 13 := by norm_num

private theorem prime_10847 : Nat.Prime 10847 := by norm_num

private theorem prime_29819 : Nat.Prime 29819 := by norm_num

private theorem prime_63443 : Nat.Prime 63443 := by norm_num

private theorem prime_6402373705727689 : Nat.Prime 6402373705727689 := by
  apply lucas_primality 6402373705727689 (11 : ZMod 6402373705727689)
  · change (11 : ZMod 6402373705727689) ^ 6402373705727688 = 1
    reduce_mod_char
  · intro q hq hd
    rw [show 6402373705727689-1 = 2^3 * 3 * 13 * 10847 * 29819 * 63443 by decide] at hd
    simp only [or_assoc, hq.dvd_mul, hq.prime.dvd_pow_iff_dvd (by decide : (3 : ℕ) ≠ 0), Nat.prime_dvd_prime_iff_eq hq prime_2, Nat.prime_dvd_prime_iff_eq hq prime_3, Nat.prime_dvd_prime_iff_eq hq prime_13, Nat.prime_dvd_prime_iff_eq hq prime_10847, Nat.prime_dvd_prime_iff_eq hq prime_29819, Nat.prime_dvd_prime_iff_eq hq prime_63443] at hd
    rcases hd with rfl | rfl | rfl | rfl | rfl | rfl
    · change (11 : ZMod 6402373705727689) ^ 3201186852863844 ≠ 1
      reduce_mod_char
      decide
    · change (11 : ZMod 6402373705727689) ^ 2134124568575896 ≠ 1
      reduce_mod_char
      decide
    · change (11 : ZMod 6402373705727689) ^ 492490285055976 ≠ 1
      reduce_mod_char
      decide
    · change (11 : ZMod 6402373705727689) ^ 590243726904 ≠ 1
      reduce_mod_char
      decide
    · change (11 : ZMod 6402373705727689) ^ 214707860952 ≠ 1
      reduce_mod_char
      decide
    · change (11 : ZMod 6402373705727689) ^ 100915368216 ≠ 1
      reduce_mod_char
      decide

private theorem prime_1613 : Nat.Prime 1613 := by norm_num

private theorem prime_331 : Nat.Prime 331 := by norm_num

private theorem prime_3697 : Nat.Prime 3697 := by norm_num

private theorem prime_589183104119 : Nat.Prime 589183104119 := by
  apply lucas_primality 589183104119 (7 : ZMod 589183104119)
  · change (7 : ZMod 589183104119) ^ 589183104118 = 1
    reduce_mod_char
  · intro q hq hd
    rw [show 589183104119-1 = 2 * 7^2 * 17^3 * 331 * 3697 by decide] at hd
    simp only [or_assoc, hq.dvd_mul, hq.prime.dvd_pow_iff_dvd (by decide : (2 : ℕ) ≠ 0), hq.prime.dvd_pow_iff_dvd (by decide : (3 : ℕ) ≠ 0), Nat.prime_dvd_prime_iff_eq hq prime_2, Nat.prime_dvd_prime_iff_eq hq prime_7, Nat.prime_dvd_prime_iff_eq hq prime_17, Nat.prime_dvd_prime_iff_eq hq prime_331, Nat.prime_dvd_prime_iff_eq hq prime_3697] at hd
    rcases hd with rfl | rfl | rfl | rfl | rfl
    · change (7 : ZMod 589183104119) ^ 294591552059 ≠ 1
      reduce_mod_char
      decide
    · change (7 : ZMod 589183104119) ^ 84169014874 ≠ 1
      reduce_mod_char
      decide
    · change (7 : ZMod 589183104119) ^ 34657829654 ≠ 1
      reduce_mod_char
      decide
    · change (7 : ZMod 589183104119) ^ 1780009378 ≠ 1
      reduce_mod_char
      decide
    · change (7 : ZMod 589183104119) ^ 159367894 ≠ 1
      reduce_mod_char
      decide

private theorem prime_18853859331809 : Nat.Prime 18853859331809 := by
  apply lucas_primality 18853859331809 (3 : ZMod 18853859331809)
  · change (3 : ZMod 18853859331809) ^ 18853859331808 = 1
    reduce_mod_char
  · intro q hq hd
    rw [show 18853859331809-1 = 2^5 * 589183104119 by decide] at hd
    simp only [hq.dvd_mul, hq.prime.dvd_pow_iff_dvd (by decide : (5 : ℕ) ≠ 0), Nat.prime_dvd_prime_iff_eq hq prime_2, Nat.prime_dvd_prime_iff_eq hq prime_589183104119] at hd
    rcases hd with rfl | rfl
    · change (3 : ZMod 18853859331809) ^ 9426929665904 ≠ 1
      reduce_mod_char
      decide
    · change (3 : ZMod 18853859331809) ^ 32 ≠ 1
      reduce_mod_char
      decide

private theorem prime_121645100408831669 : Nat.Prime 121645100408831669 := by
  apply lucas_primality 121645100408831669 (2 : ZMod 121645100408831669)
  · change (2 : ZMod 121645100408831669) ^ 121645100408831668 = 1
    reduce_mod_char
  · intro q hq hd
    rw [show 121645100408831669-1 = 2^2 * 1613 * 18853859331809 by decide] at hd
    simp only [or_assoc, hq.dvd_mul, hq.prime.dvd_pow_iff_dvd (by decide : (2 : ℕ) ≠ 0), Nat.prime_dvd_prime_iff_eq hq prime_2, Nat.prime_dvd_prime_iff_eq hq prime_1613, Nat.prime_dvd_prime_iff_eq hq prime_18853859331809] at hd
    rcases hd with rfl | rfl | rfl
    · change (2 : ZMod 121645100408831669) ^ 60822550204415834 ≠ 1
      reduce_mod_char
      decide
    · change (2 : ZMod 121645100408831669) ^ 75415437327236 ≠ 1
      reduce_mod_char
      decide
    · change (2 : ZMod 121645100408831669) ^ 6452 ≠ 1
      reduce_mod_char
      decide

private theorem prime_47 : Nat.Prime 47 := by norm_num

private theorem prime_73 : Nat.Prime 73 := by norm_num

private theorem prime_19463 : Nat.Prime 19463 := by norm_num

private theorem prime_1901 : Nat.Prime 1901 := by norm_num

private theorem prime_35491 : Nat.Prime 35491 := by norm_num

private theorem prime_134936783 : Nat.Prime 134936783 := by
  apply lucas_primality 134936783 (5 : ZMod 134936783)
  · change (5 : ZMod 134936783) ^ 134936782 = 1
    reduce_mod_char
  · intro q hq hd
    rw [show 134936783-1 = 2 * 1901 * 35491 by decide] at hd
    simp only [or_assoc, hq.dvd_mul, Nat.prime_dvd_prime_iff_eq hq prime_2, Nat.prime_dvd_prime_iff_eq hq prime_1901, Nat.prime_dvd_prime_iff_eq hq prime_35491] at hd
    rcases hd with rfl | rfl | rfl
    · change (5 : ZMod 134936783) ^ 67468391 ≠ 1
      reduce_mod_char
      decide
    · change (5 : ZMod 134936783) ^ 70982 ≠ 1
      reduce_mod_char
      decide
    · change (5 : ZMod 134936783) ^ 3802 ≠ 1
      reduce_mod_char
      decide

private theorem prime_2432902008176639731 : Nat.Prime 2432902008176639731 := by
  apply lucas_primality 2432902008176639731 (3 : ZMod 2432902008176639731)
  · change (3 : ZMod 2432902008176639731) ^ 2432902008176639730 = 1
    reduce_mod_char
  · intro q hq hd
    rw [show 2432902008176639731-1 = 2 * 3^3 * 5 * 47 * 73 * 19463 * 134936783 by decide] at hd
    simp only [or_assoc, hq.dvd_mul, hq.prime.dvd_pow_iff_dvd (by decide : (3 : ℕ) ≠ 0), Nat.prime_dvd_prime_iff_eq hq prime_2, Nat.prime_dvd_prime_iff_eq hq prime_3, Nat.prime_dvd_prime_iff_eq hq prime_5, Nat.prime_dvd_prime_iff_eq hq prime_47, Nat.prime_dvd_prime_iff_eq hq prime_73, Nat.prime_dvd_prime_iff_eq hq prime_19463, Nat.prime_dvd_prime_iff_eq hq prime_134936783] at hd
    rcases hd with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · change (3 : ZMod 2432902008176639731) ^ 1216451004088319865 ≠ 1
      reduce_mod_char
      decide
    · change (3 : ZMod 2432902008176639731) ^ 810967336058879910 ≠ 1
      reduce_mod_char
      decide
    · change (3 : ZMod 2432902008176639731) ^ 486580401635327946 ≠ 1
      reduce_mod_char
      decide
    · change (3 : ZMod 2432902008176639731) ^ 51763872514396590 ≠ 1
      reduce_mod_char
      decide
    · change (3 : ZMod 2432902008176639731) ^ 33327424769543010 ≠ 1
      reduce_mod_char
      decide
    · change (3 : ZMod 2432902008176639731) ^ 125001387667710 ≠ 1
      reduce_mod_char
      decide
    · change (3 : ZMod 2432902008176639731) ^ 18029939310 ≠ 1
      reduce_mod_char
      decide

private theorem prime_223 : Nat.Prime 223 := by norm_num

private theorem prime_353 : Nat.Prime 353 := by norm_num

private theorem prime_3833 : Nat.Prime 3833 := by norm_num

private theorem prime_23447 : Nat.Prime 23447 := by norm_num

private theorem prime_90271 : Nat.Prime 90271 := by norm_num

private theorem prime_51090942171709439921 : Nat.Prime 51090942171709439921 := by
  apply lucas_primality 51090942171709439921 (3 : ZMod 51090942171709439921)
  · change (3 : ZMod 51090942171709439921) ^ 51090942171709439920 = 1
    reduce_mod_char
  · intro q hq hd
    rw [show 51090942171709439921-1 = 2^4 * 5 * 223 * 353 * 3833 * 23447 * 90271 by decide] at hd
    simp only [or_assoc, hq.dvd_mul, hq.prime.dvd_pow_iff_dvd (by decide : (4 : ℕ) ≠ 0), Nat.prime_dvd_prime_iff_eq hq prime_2, Nat.prime_dvd_prime_iff_eq hq prime_5, Nat.prime_dvd_prime_iff_eq hq prime_223, Nat.prime_dvd_prime_iff_eq hq prime_353, Nat.prime_dvd_prime_iff_eq hq prime_3833, Nat.prime_dvd_prime_iff_eq hq prime_23447, Nat.prime_dvd_prime_iff_eq hq prime_90271] at hd
    rcases hd with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · change (3 : ZMod 51090942171709439921) ^ 25545471085854719960 ≠ 1
      reduce_mod_char
      decide
    · change (3 : ZMod 51090942171709439921) ^ 10218188434341887984 ≠ 1
      reduce_mod_char
      decide
    · change (3 : ZMod 51090942171709439921) ^ 229107363998697040 ≠ 1
      reduce_mod_char
      decide
    · change (3 : ZMod 51090942171709439921) ^ 144733547228638640 ≠ 1
      reduce_mod_char
      decide
    · change (3 : ZMod 51090942171709439921) ^ 13329230934440240 ≠ 1
      reduce_mod_char
      decide
    · change (3 : ZMod 51090942171709439921) ^ 2178996979217360 ≠ 1
      reduce_mod_char
      decide
    · change (3 : ZMod 51090942171709439921) ^ 565972927869520 ≠ 1
      reduce_mod_char
      decide

private theorem prime_32603 : Nat.Prime 32603 := by norm_num

private theorem prime_48371 : Nat.Prime 48371 := by norm_num

private theorem prime_2999 : Nat.Prime 2999 := by norm_num

private theorem prime_4949501617 : Nat.Prime 4949501617 := by
  apply lucas_primality 4949501617 (5 : ZMod 4949501617)
  · change (5 : ZMod 4949501617) ^ 4949501616 = 1
    reduce_mod_char
  · intro q hq hd
    rw [show 4949501617-1 = 2^4 * 3^2 * 73 * 157 * 2999 by decide] at hd
    simp only [or_assoc, hq.dvd_mul, hq.prime.dvd_pow_iff_dvd (by decide : (2 : ℕ) ≠ 0), hq.prime.dvd_pow_iff_dvd (by decide : (4 : ℕ) ≠ 0), Nat.prime_dvd_prime_iff_eq hq prime_2, Nat.prime_dvd_prime_iff_eq hq prime_3, Nat.prime_dvd_prime_iff_eq hq prime_73, Nat.prime_dvd_prime_iff_eq hq prime_157, Nat.prime_dvd_prime_iff_eq hq prime_2999] at hd
    rcases hd with rfl | rfl | rfl | rfl | rfl
    · change (5 : ZMod 4949501617) ^ 2474750808 ≠ 1
      reduce_mod_char
      decide
    · change (5 : ZMod 4949501617) ^ 1649833872 ≠ 1
      reduce_mod_char
      decide
    · change (5 : ZMod 4949501617) ^ 67801392 ≠ 1
      reduce_mod_char
      decide
    · change (5 : ZMod 4949501617) ^ 31525488 ≠ 1
      reduce_mod_char
      decide
    · change (5 : ZMod 4949501617) ^ 1650384 ≠ 1
      reduce_mod_char
      decide

private theorem prime_1915298741727257 : Nat.Prime 1915298741727257 := by
  apply lucas_primality 1915298741727257 (3 : ZMod 1915298741727257)
  · change (3 : ZMod 1915298741727257) ^ 1915298741727256 = 1
    reduce_mod_char
  · intro q hq hd
    rw [show 1915298741727257-1 = 2^3 * 48371 * 4949501617 by decide] at hd
    simp only [or_assoc, hq.dvd_mul, hq.prime.dvd_pow_iff_dvd (by decide : (3 : ℕ) ≠ 0), Nat.prime_dvd_prime_iff_eq hq prime_2, Nat.prime_dvd_prime_iff_eq hq prime_48371, Nat.prime_dvd_prime_iff_eq hq prime_4949501617] at hd
    rcases hd with rfl | rfl | rfl
    · change (3 : ZMod 1915298741727257) ^ 957649370863628 ≠ 1
      reduce_mod_char
      decide
    · change (3 : ZMod 1915298741727257) ^ 39596012936 ≠ 1
      reduce_mod_char
      decide
    · change (3 : ZMod 1915298741727257) ^ 386968 ≠ 1
      reduce_mod_char
      decide

private theorem prime_1124000727777607679479 : Nat.Prime 1124000727777607679479 := by
  apply lucas_primality 1124000727777607679479 (6 : ZMod 1124000727777607679479)
  · change (6 : ZMod 1124000727777607679479) ^ 1124000727777607679478 = 1
    reduce_mod_char
  · intro q hq hd
    rw [show 1124000727777607679479-1 = 2 * 3^2 * 32603 * 1915298741727257 by decide] at hd
    simp only [or_assoc, hq.dvd_mul, hq.prime.dvd_pow_iff_dvd (by decide : (2 : ℕ) ≠ 0), Nat.prime_dvd_prime_iff_eq hq prime_2, Nat.prime_dvd_prime_iff_eq hq prime_3, Nat.prime_dvd_prime_iff_eq hq prime_32603, Nat.prime_dvd_prime_iff_eq hq prime_1915298741727257] at hd
    rcases hd with rfl | rfl | rfl | rfl
    · change (6 : ZMod 1124000727777607679479) ^ 562000363888803839739 ≠ 1
      reduce_mod_char
      decide
    · change (6 : ZMod 1124000727777607679479) ^ 374666909259202559826 ≠ 1
      reduce_mod_char
      decide
    · change (6 : ZMod 1124000727777607679479) ^ 34475377351090626 ≠ 1
      reduce_mod_char
      decide
    · change (6 : ZMod 1124000727777607679479) ^ 586854 ≠ 1
      reduce_mod_char
      decide

private theorem prime_373 : Nat.Prime 373 := by norm_num

private theorem prime_709 : Nat.Prime 709 := by norm_num

private theorem prime_53617 : Nat.Prime 53617 := by norm_num

private theorem prime_659 : Nat.Prime 659 := by norm_num

private theorem prime_3463 : Nat.Prime 3463 := by norm_num

private theorem prime_1387527137 : Nat.Prime 1387527137 := by
  apply lucas_primality 1387527137 (3 : ZMod 1387527137)
  · change (3 : ZMod 1387527137) ^ 1387527136 = 1
    reduce_mod_char
  · intro q hq hd
    rw [show 1387527137-1 = 2^5 * 19 * 659 * 3463 by decide] at hd
    simp only [or_assoc, hq.dvd_mul, hq.prime.dvd_pow_iff_dvd (by decide : (5 : ℕ) ≠ 0), Nat.prime_dvd_prime_iff_eq hq prime_2, Nat.prime_dvd_prime_iff_eq hq prime_19, Nat.prime_dvd_prime_iff_eq hq prime_659, Nat.prime_dvd_prime_iff_eq hq prime_3463] at hd
    rcases hd with rfl | rfl | rfl | rfl
    · change (3 : ZMod 1387527137) ^ 693763568 ≠ 1
      reduce_mod_char
      decide
    · change (3 : ZMod 1387527137) ^ 73027744 ≠ 1
      reduce_mod_char
      decide
    · change (3 : ZMod 1387527137) ^ 2105504 ≠ 1
      reduce_mod_char
      decide
    · change (3 : ZMod 1387527137) ^ 400672 ≠ 1
      reduce_mod_char
      decide

private theorem prime_25852016738884976639443 : Nat.Prime 25852016738884976639443 := by
  apply lucas_primality 25852016738884976639443 (3 : ZMod 25852016738884976639443)
  · change (3 : ZMod 25852016738884976639443) ^ 25852016738884976639442 = 1
    reduce_mod_char
  · intro q hq hd
    rw [show 25852016738884976639443-1 = 2 * 3^2 * 73 * 373 * 709 * 53617 * 1387527137 by decide] at hd
    simp only [or_assoc, hq.dvd_mul, hq.prime.dvd_pow_iff_dvd (by decide : (2 : ℕ) ≠ 0), Nat.prime_dvd_prime_iff_eq hq prime_2, Nat.prime_dvd_prime_iff_eq hq prime_3, Nat.prime_dvd_prime_iff_eq hq prime_73, Nat.prime_dvd_prime_iff_eq hq prime_373, Nat.prime_dvd_prime_iff_eq hq prime_709, Nat.prime_dvd_prime_iff_eq hq prime_53617, Nat.prime_dvd_prime_iff_eq hq prime_1387527137] at hd
    rcases hd with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · change (3 : ZMod 25852016738884976639443) ^ 12926008369442488319721 ≠ 1
      reduce_mod_char
      decide
    · change (3 : ZMod 25852016738884976639443) ^ 8617338912961658879814 ≠ 1
      reduce_mod_char
      decide
    · change (3 : ZMod 25852016738884976639443) ^ 354137215601164063554 ≠ 1
      reduce_mod_char
      decide
    · change (3 : ZMod 25852016738884976639443) ^ 69308355868324334154 ≠ 1
      reduce_mod_char
      decide
    · change (3 : ZMod 25852016738884976639443) ^ 36462647022404762538 ≠ 1
      reduce_mod_char
      decide
    · change (3 : ZMod 25852016738884976639443) ^ 482160820987466226 ≠ 1
      reduce_mod_char
      decide
    · change (3 : ZMod 25852016738884976639443) ^ 18631719733266 ≠ 1
      reduce_mod_char
      decide

private theorem prime_23 : Nat.Prime 23 := by norm_num

private theorem prime_4349 : Nat.Prime 4349 := by norm_num

private theorem prime_5309 : Nat.Prime 5309 := by norm_num

private theorem prime_6911 : Nat.Prime 6911 := by norm_num

private theorem prime_25303 : Nat.Prime 25303 := by norm_num

private theorem prime_417583 : Nat.Prime 417583 := by
  apply lucas_primality 417583 (11 : ZMod 417583)
  · change (11 : ZMod 417583) ^ 417582 = 1
    reduce_mod_char
  · intro q hq hd
    rw [show 417583-1 = 2 * 3^3 * 11 * 19 * 37 by decide] at hd
    simp only [or_assoc, hq.dvd_mul, hq.prime.dvd_pow_iff_dvd (by decide : (3 : ℕ) ≠ 0), Nat.prime_dvd_prime_iff_eq hq prime_2, Nat.prime_dvd_prime_iff_eq hq prime_3, Nat.prime_dvd_prime_iff_eq hq prime_11, Nat.prime_dvd_prime_iff_eq hq prime_19, Nat.prime_dvd_prime_iff_eq hq prime_37] at hd
    rcases hd with rfl | rfl | rfl | rfl | rfl
    · change (11 : ZMod 417583) ^ 208791 ≠ 1
      reduce_mod_char
      decide
    · change (11 : ZMod 417583) ^ 139194 ≠ 1
      reduce_mod_char
      decide
    · change (11 : ZMod 417583) ^ 37962 ≠ 1
      reduce_mod_char
      decide
    · change (11 : ZMod 417583) ^ 21978 ≠ 1
      reduce_mod_char
      decide
    · change (11 : ZMod 417583) ^ 11286 ≠ 1
      reduce_mod_char
      decide

private theorem prime_620448401733239439359633 : Nat.Prime 620448401733239439359633 := by
  apply lucas_primality 620448401733239439359633 (3 : ZMod 620448401733239439359633)
  · change (3 : ZMod 620448401733239439359633) ^ 620448401733239439359632 = 1
    reduce_mod_char
  · intro q hq hd
    rw [show 620448401733239439359633-1 = 2^4 * 23 * 4349 * 5309 * 6911 * 25303 * 417583 by decide] at hd
    simp only [or_assoc, hq.dvd_mul, hq.prime.dvd_pow_iff_dvd (by decide : (4 : ℕ) ≠ 0), Nat.prime_dvd_prime_iff_eq hq prime_2, Nat.prime_dvd_prime_iff_eq hq prime_23, Nat.prime_dvd_prime_iff_eq hq prime_4349, Nat.prime_dvd_prime_iff_eq hq prime_5309, Nat.prime_dvd_prime_iff_eq hq prime_6911, Nat.prime_dvd_prime_iff_eq hq prime_25303, Nat.prime_dvd_prime_iff_eq hq prime_417583] at hd
    rcases hd with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · change (3 : ZMod 620448401733239439359633) ^ 310224200866619719679816 ≠ 1
      reduce_mod_char
      decide
    · change (3 : ZMod 620448401733239439359633) ^ 26976017466662584319984 ≠ 1
      reduce_mod_char
      decide
    · change (3 : ZMod 620448401733239439359633) ^ 142664612953147721168 ≠ 1
      reduce_mod_char
      decide
    · change (3 : ZMod 620448401733239439359633) ^ 116867282300478327248 ≠ 1
      reduce_mod_char
      decide
    · change (3 : ZMod 620448401733239439359633) ^ 89776935571297849712 ≠ 1
      reduce_mod_char
      decide
    · change (3 : ZMod 620448401733239439359633) ^ 24520744644241372144 ≠ 1
      reduce_mod_char
      decide
    · change (3 : ZMod 620448401733239439359633) ^ 1485808573943957104 ≠ 1
      reduce_mod_char
      decide

private theorem prime_619 : Nat.Prime 619 := by norm_num

private theorem prime_3967 : Nat.Prime 3967 := by norm_num

private theorem prime_181 : Nat.Prime 181 := by norm_num

private theorem prime_1307 : Nat.Prime 1307 := by norm_num

private theorem prime_78179 : Nat.Prime 78179 := by norm_num

private theorem prime_1407223 : Nat.Prime 1407223 := by
  apply lucas_primality 1407223 (3 : ZMod 1407223)
  · change (3 : ZMod 1407223) ^ 1407222 = 1
    reduce_mod_char
  · intro q hq hd
    rw [show 1407223-1 = 2 * 3^2 * 78179 by decide] at hd
    simp only [or_assoc, hq.dvd_mul, hq.prime.dvd_pow_iff_dvd (by decide : (2 : ℕ) ≠ 0), Nat.prime_dvd_prime_iff_eq hq prime_2, Nat.prime_dvd_prime_iff_eq hq prime_3, Nat.prime_dvd_prime_iff_eq hq prime_78179] at hd
    rcases hd with rfl | rfl | rfl
    · change (3 : ZMod 1407223) ^ 703611 ≠ 1
      reduce_mod_char
      decide
    · change (3 : ZMod 1407223) ^ 469074 ≠ 1
      reduce_mod_char
      decide
    · change (3 : ZMod 1407223) ^ 18 ≠ 1
      reduce_mod_char
      decide

private theorem prime_9748051691399363 : Nat.Prime 9748051691399363 := by
  apply lucas_primality 9748051691399363 (2 : ZMod 9748051691399363)
  · change (2 : ZMod 9748051691399363) ^ 9748051691399362 = 1
    reduce_mod_char
  · intro q hq hd
    rw [show 9748051691399363-1 = 2 * 11^4 * 181 * 1307 * 1407223 by decide] at hd
    simp only [or_assoc, hq.dvd_mul, hq.prime.dvd_pow_iff_dvd (by decide : (4 : ℕ) ≠ 0), Nat.prime_dvd_prime_iff_eq hq prime_2, Nat.prime_dvd_prime_iff_eq hq prime_11, Nat.prime_dvd_prime_iff_eq hq prime_181, Nat.prime_dvd_prime_iff_eq hq prime_1307, Nat.prime_dvd_prime_iff_eq hq prime_1407223] at hd
    rcases hd with rfl | rfl | rfl | rfl | rfl
    · change (2 : ZMod 9748051691399363) ^ 4874025845699681 ≠ 1
      reduce_mod_char
      decide
    · change (2 : ZMod 9748051691399363) ^ 886186517399942 ≠ 1
      reduce_mod_char
      decide
    · change (2 : ZMod 9748051691399363) ^ 53856639179002 ≠ 1
      reduce_mod_char
      decide
    · change (2 : ZMod 9748051691399363) ^ 7458341003366 ≠ 1
      reduce_mod_char
      decide
    · change (2 : ZMod 9748051691399363) ^ 6927154894 ≠ 1
      reduce_mod_char
      decide

private theorem prime_15511210043330985983999353 : Nat.Prime 15511210043330985983999353 := by
  apply lucas_primality 15511210043330985983999353 (10 : ZMod 15511210043330985983999353)
  · change (10 : ZMod 15511210043330985983999353) ^ 15511210043330985983999352 = 1
    reduce_mod_char
  · intro q hq hd
    rw [show 15511210043330985983999353-1 = 2^3 * 3^4 * 619 * 3967 * 9748051691399363 by decide] at hd
    simp only [or_assoc, hq.dvd_mul, hq.prime.dvd_pow_iff_dvd (by decide : (3 : ℕ) ≠ 0), hq.prime.dvd_pow_iff_dvd (by decide : (4 : ℕ) ≠ 0), Nat.prime_dvd_prime_iff_eq hq prime_2, Nat.prime_dvd_prime_iff_eq hq prime_3, Nat.prime_dvd_prime_iff_eq hq prime_619, Nat.prime_dvd_prime_iff_eq hq prime_3967, Nat.prime_dvd_prime_iff_eq hq prime_9748051691399363] at hd
    rcases hd with rfl | rfl | rfl | rfl | rfl
    · change (10 : ZMod 15511210043330985983999353) ^ 7755605021665492991999676 ≠ 1
      reduce_mod_char
      decide
    · change (10 : ZMod 15511210043330985983999353) ^ 5170403347776995327999784 ≠ 1
      reduce_mod_char
      decide
    · change (10 : ZMod 15511210043330985983999353) ^ 25058497646738264917608 ≠ 1
      reduce_mod_char
      decide
    · change (10 : ZMod 15511210043330985983999353) ^ 3910060510040581291656 ≠ 1
      reduce_mod_char
      decide
    · change (10 : ZMod 15511210043330985983999353) ^ 1591211304 ≠ 1
      reduce_mod_char
      decide

private theorem prime_96587 : Nat.Prime 96587 := by norm_num

private theorem prime_101416351 : Nat.Prime 101416351 := by
  apply lucas_primality 101416351 (6 : ZMod 101416351)
  · change (6 : ZMod 101416351) ^ 101416350 = 1
    reduce_mod_char
  · intro q hq hd
    rw [show 101416351-1 = 2 * 3 * 5^2 * 7 * 96587 by decide] at hd
    simp only [or_assoc, hq.dvd_mul, hq.prime.dvd_pow_iff_dvd (by decide : (2 : ℕ) ≠ 0), Nat.prime_dvd_prime_iff_eq hq prime_2, Nat.prime_dvd_prime_iff_eq hq prime_3, Nat.prime_dvd_prime_iff_eq hq prime_5, Nat.prime_dvd_prime_iff_eq hq prime_7, Nat.prime_dvd_prime_iff_eq hq prime_96587] at hd
    rcases hd with rfl | rfl | rfl | rfl | rfl
    · change (6 : ZMod 101416351) ^ 50708175 ≠ 1
      reduce_mod_char
      decide
    · change (6 : ZMod 101416351) ^ 33805450 ≠ 1
      reduce_mod_char
      decide
    · change (6 : ZMod 101416351) ^ 20283270 ≠ 1
      reduce_mod_char
      decide
    · change (6 : ZMod 101416351) ^ 14488050 ≠ 1
      reduce_mod_char
      decide
    · change (6 : ZMod 101416351) ^ 1050 ≠ 1
      reduce_mod_char
      decide

private theorem prime_823 : Nat.Prime 823 := by norm_num

private theorem prime_64067 : Nat.Prime 64067 := by norm_num

private theorem prime_569 : Nat.Prime 569 := by norm_num

private theorem prime_154769 : Nat.Prime 154769 := by
  apply lucas_primality 154769 (3 : ZMod 154769)
  · change (3 : ZMod 154769) ^ 154768 = 1
    reduce_mod_char
  · intro q hq hd
    rw [show 154769-1 = 2^4 * 17 * 569 by decide] at hd
    simp only [or_assoc, hq.dvd_mul, hq.prime.dvd_pow_iff_dvd (by decide : (4 : ℕ) ≠ 0), Nat.prime_dvd_prime_iff_eq hq prime_2, Nat.prime_dvd_prime_iff_eq hq prime_17, Nat.prime_dvd_prime_iff_eq hq prime_569] at hd
    rcases hd with rfl | rfl | rfl
    · change (3 : ZMod 154769) ^ 77384 ≠ 1
      reduce_mod_char
      decide
    · change (3 : ZMod 154769) ^ 9104 ≠ 1
      reduce_mod_char
      decide
    · change (3 : ZMod 154769) ^ 272 ≠ 1
      reduce_mod_char
      decide

private theorem prime_440668451813167 : Nat.Prime 440668451813167 := by
  apply lucas_primality 440668451813167 (5 : ZMod 440668451813167)
  · change (5 : ZMod 440668451813167) ^ 440668451813166 = 1
    reduce_mod_char
  · intro q hq hd
    rw [show 440668451813167-1 = 2 * 3^3 * 823 * 64067 * 154769 by decide] at hd
    simp only [or_assoc, hq.dvd_mul, hq.prime.dvd_pow_iff_dvd (by decide : (3 : ℕ) ≠ 0), Nat.prime_dvd_prime_iff_eq hq prime_2, Nat.prime_dvd_prime_iff_eq hq prime_3, Nat.prime_dvd_prime_iff_eq hq prime_823, Nat.prime_dvd_prime_iff_eq hq prime_64067, Nat.prime_dvd_prime_iff_eq hq prime_154769] at hd
    rcases hd with rfl | rfl | rfl | rfl | rfl
    · change (5 : ZMod 440668451813167) ^ 220334225906583 ≠ 1
      reduce_mod_char
      decide
    · change (5 : ZMod 440668451813167) ^ 146889483937722 ≠ 1
      reduce_mod_char
      decide
    · change (5 : ZMod 440668451813167) ^ 535441618242 ≠ 1
      reduce_mod_char
      decide
    · change (5 : ZMod 440668451813167) ^ 6878243898 ≠ 1
      reduce_mod_char
      decide
    · change (5 : ZMod 440668451813167) ^ 2847265614 ≠ 1
      reduce_mod_char
      decide

private theorem prime_403291461126605635583999809 : Nat.Prime 403291461126605635583999809 := by
  apply lucas_primality 403291461126605635583999809 (14 : ZMod 403291461126605635583999809)
  · change (14 : ZMod 403291461126605635583999809) ^ 403291461126605635583999808 = 1
    reduce_mod_char
  · intro q hq hd
    rw [show 403291461126605635583999809-1 = 2^6 * 3 * 47 * 101416351 * 440668451813167 by decide] at hd
    simp only [or_assoc, hq.dvd_mul, hq.prime.dvd_pow_iff_dvd (by decide : (6 : ℕ) ≠ 0), Nat.prime_dvd_prime_iff_eq hq prime_2, Nat.prime_dvd_prime_iff_eq hq prime_3, Nat.prime_dvd_prime_iff_eq hq prime_47, Nat.prime_dvd_prime_iff_eq hq prime_101416351, Nat.prime_dvd_prime_iff_eq hq prime_440668451813167] at hd
    rcases hd with rfl | rfl | rfl | rfl | rfl
    · change (14 : ZMod 403291461126605635583999809) ^ 201645730563302817791999904 ≠ 1
      reduce_mod_char
      decide
    · change (14 : ZMod 403291461126605635583999809) ^ 134430487042201878527999936 ≠ 1
      reduce_mod_char
      decide
    · change (14 : ZMod 403291461126605635583999809) ^ 8580669385672460331574464 ≠ 1
      reduce_mod_char
      decide
    · change (14 : ZMod 403291461126605635583999809) ^ 3976592109162019008 ≠ 1
      reduce_mod_char
      decide
    · change (14 : ZMod 403291461126605635583999809) ^ 915181151424 ≠ 1
      reduce_mod_char
      decide

private theorem prime_10888869450418352160768000001 : Nat.Prime 10888869450418352160768000001 := by
  apply lucas_primality 10888869450418352160768000001 (37 : ZMod 10888869450418352160768000001)
  · change (37 : ZMod 10888869450418352160768000001) ^ 10888869450418352160768000000 = 1
    reduce_mod_char
  · intro q hq hd
    rw [show 10888869450418352160768000001-1 = 2^23 * 3^13 * 5^6 * 7^3 * 11^2 * 13^2 * 17 * 19 * 23 by decide] at hd
    simp only [or_assoc, hq.dvd_mul, hq.prime.dvd_pow_iff_dvd (by decide : (2 : ℕ) ≠ 0), hq.prime.dvd_pow_iff_dvd (by decide : (3 : ℕ) ≠ 0), hq.prime.dvd_pow_iff_dvd (by decide : (6 : ℕ) ≠ 0), hq.prime.dvd_pow_iff_dvd (by decide : (13 : ℕ) ≠ 0), hq.prime.dvd_pow_iff_dvd (by decide : (23 : ℕ) ≠ 0), Nat.prime_dvd_prime_iff_eq hq prime_2, Nat.prime_dvd_prime_iff_eq hq prime_3, Nat.prime_dvd_prime_iff_eq hq prime_5, Nat.prime_dvd_prime_iff_eq hq prime_7, Nat.prime_dvd_prime_iff_eq hq prime_11, Nat.prime_dvd_prime_iff_eq hq prime_13, Nat.prime_dvd_prime_iff_eq hq prime_17, Nat.prime_dvd_prime_iff_eq hq prime_19, Nat.prime_dvd_prime_iff_eq hq prime_23] at hd
    rcases hd with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · change (37 : ZMod 10888869450418352160768000001) ^ 5444434725209176080384000000 ≠ 1
      reduce_mod_char
      decide
    · change (37 : ZMod 10888869450418352160768000001) ^ 3629623150139450720256000000 ≠ 1
      reduce_mod_char
      decide
    · change (37 : ZMod 10888869450418352160768000001) ^ 2177773890083670432153600000 ≠ 1
      reduce_mod_char
      decide
    · change (37 : ZMod 10888869450418352160768000001) ^ 1555552778631193165824000000 ≠ 1
      reduce_mod_char
      decide
    · change (37 : ZMod 10888869450418352160768000001) ^ 989897222765304741888000000 ≠ 1
      reduce_mod_char
      decide
    · change (37 : ZMod 10888869450418352160768000001) ^ 837605342339873243136000000 ≠ 1
      reduce_mod_char
      decide
    · change (37 : ZMod 10888869450418352160768000001) ^ 640521732377550127104000000 ≠ 1
      reduce_mod_char
      decide
    · change (37 : ZMod 10888869450418352160768000001) ^ 573098392127281692672000000 ≠ 1
      reduce_mod_char
      decide
    · change (37 : ZMod 10888869450418352160768000001) ^ 473429106539928354816000000 ≠ 1
      reduce_mod_char
      decide

private theorem prime_36739 : Nat.Prime 36739 := by norm_num

private theorem prime_4409 : Nat.Prime 4409 := by norm_num

private theorem prime_14767 : Nat.Prime 14767 := by norm_num

private theorem prime_40867 : Nat.Prime 40867 := by norm_num

private theorem prime_177526249 : Nat.Prime 177526249 := by
  apply lucas_primality 177526249 (7 : ZMod 177526249)
  · change (7 : ZMod 177526249) ^ 177526248 = 1
    reduce_mod_char
  · intro q hq hd
    rw [show 177526249-1 = 2^3 * 3 * 181 * 40867 by decide] at hd
    simp only [or_assoc, hq.dvd_mul, hq.prime.dvd_pow_iff_dvd (by decide : (3 : ℕ) ≠ 0), Nat.prime_dvd_prime_iff_eq hq prime_2, Nat.prime_dvd_prime_iff_eq hq prime_3, Nat.prime_dvd_prime_iff_eq hq prime_181, Nat.prime_dvd_prime_iff_eq hq prime_40867] at hd
    rcases hd with rfl | rfl | rfl | rfl
    · change (7 : ZMod 177526249) ^ 88763124 ≠ 1
      reduce_mod_char
      decide
    · change (7 : ZMod 177526249) ^ 59175416 ≠ 1
      reduce_mod_char
      decide
    · change (7 : ZMod 177526249) ^ 980808 ≠ 1
      reduce_mod_char
      decide
    · change (7 : ZMod 177526249) ^ 4344 ≠ 1
      reduce_mod_char
      decide

private theorem prime_89132024045423 : Nat.Prime 89132024045423 := by
  apply lucas_primality 89132024045423 (5 : ZMod 89132024045423)
  · change (5 : ZMod 89132024045423) ^ 89132024045422 = 1
    reduce_mod_char
  · intro q hq hd
    rw [show 89132024045423-1 = 2 * 17 * 14767 * 177526249 by decide] at hd
    simp only [or_assoc, hq.dvd_mul, Nat.prime_dvd_prime_iff_eq hq prime_2, Nat.prime_dvd_prime_iff_eq hq prime_17, Nat.prime_dvd_prime_iff_eq hq prime_14767, Nat.prime_dvd_prime_iff_eq hq prime_177526249] at hd
    rcases hd with rfl | rfl | rfl | rfl
    · change (5 : ZMod 89132024045423) ^ 44566012022711 ≠ 1
      reduce_mod_char
      decide
    · change (5 : ZMod 89132024045423) ^ 5243060237966 ≠ 1
      reduce_mod_char
      decide
    · change (5 : ZMod 89132024045423) ^ 6035892466 ≠ 1
      reduce_mod_char
      decide
    · change (5 : ZMod 89132024045423) ^ 502078 ≠ 1
      reduce_mod_char
      decide

private theorem prime_36398094167786928048341 : Nat.Prime 36398094167786928048341 := by
  apply lucas_primality 36398094167786928048341 (2 : ZMod 36398094167786928048341)
  · change (2 : ZMod 36398094167786928048341) ^ 36398094167786928048340 = 1
    reduce_mod_char
  · intro q hq hd
    rw [show 36398094167786928048341-1 = 2^2 * 5 * 11 * 421 * 4409 * 89132024045423 by decide] at hd
    simp only [or_assoc, hq.dvd_mul, hq.prime.dvd_pow_iff_dvd (by decide : (2 : ℕ) ≠ 0), Nat.prime_dvd_prime_iff_eq hq prime_2, Nat.prime_dvd_prime_iff_eq hq prime_5, Nat.prime_dvd_prime_iff_eq hq prime_11, Nat.prime_dvd_prime_iff_eq hq prime_421, Nat.prime_dvd_prime_iff_eq hq prime_4409, Nat.prime_dvd_prime_iff_eq hq prime_89132024045423] at hd
    rcases hd with rfl | rfl | rfl | rfl | rfl | rfl
    · change (2 : ZMod 36398094167786928048341) ^ 18199047083893464024170 ≠ 1
      reduce_mod_char
      decide
    · change (2 : ZMod 36398094167786928048341) ^ 7279618833557385609668 ≠ 1
      reduce_mod_char
      decide
    · change (2 : ZMod 36398094167786928048341) ^ 3308917651616993458940 ≠ 1
      reduce_mod_char
      decide
    · change (2 : ZMod 36398094167786928048341) ^ 86456280683579401540 ≠ 1
      reduce_mod_char
      decide
    · change (2 : ZMod 36398094167786928048341) ^ 8255408067087078260 ≠ 1
      reduce_mod_char
      decide
    · change (2 : ZMod 36398094167786928048341) ^ 408361580 ≠ 1
      reduce_mod_char
      decide

private theorem prime_304888344611713860501503999773 : Nat.Prime 304888344611713860501503999773 := by
  apply lucas_primality 304888344611713860501503999773 (6 : ZMod 304888344611713860501503999773)
  · change (6 : ZMod 304888344611713860501503999773) ^ 304888344611713860501503999772 = 1
    reduce_mod_char
  · intro q hq hd
    rw [show 304888344611713860501503999773-1 = 2^2 * 3 * 19 * 36739 * 36398094167786928048341 by decide] at hd
    simp only [or_assoc, hq.dvd_mul, hq.prime.dvd_pow_iff_dvd (by decide : (2 : ℕ) ≠ 0), Nat.prime_dvd_prime_iff_eq hq prime_2, Nat.prime_dvd_prime_iff_eq hq prime_3, Nat.prime_dvd_prime_iff_eq hq prime_19, Nat.prime_dvd_prime_iff_eq hq prime_36739, Nat.prime_dvd_prime_iff_eq hq prime_36398094167786928048341] at hd
    rcases hd with rfl | rfl | rfl | rfl | rfl
    · change (6 : ZMod 304888344611713860501503999773) ^ 152444172305856930250751999886 ≠ 1
      reduce_mod_char
      decide
    · change (6 : ZMod 304888344611713860501503999773) ^ 101629448203904620167167999924 ≠ 1
      reduce_mod_char
      decide
    · change (6 : ZMod 304888344611713860501503999773) ^ 16046754979563887394815999988 ≠ 1
      reduce_mod_char
      decide
    · change (6 : ZMod 304888344611713860501503999773) ^ 8298765470255419595021748 ≠ 1
      reduce_mod_char
      decide
    · change (6 : ZMod 304888344611713860501503999773) ^ 8376492 ≠ 1
      reduce_mod_char
      decide

private theorem prime_57119 : Nat.Prime 57119 := by norm_num

private theorem prime_31 : Nat.Prime 31 := by norm_num

private theorem prime_81749 : Nat.Prime 81749 := by norm_num

private theorem prime_6132809981 : Nat.Prime 6132809981 := by
  apply lucas_primality 6132809981 (2 : ZMod 6132809981)
  · change (2 : ZMod 6132809981) ^ 6132809980 = 1
    reduce_mod_char
  · intro q hq hd
    rw [show 6132809981-1 = 2^2 * 5 * 11^2 * 31 * 81749 by decide] at hd
    simp only [or_assoc, hq.dvd_mul, hq.prime.dvd_pow_iff_dvd (by decide : (2 : ℕ) ≠ 0), Nat.prime_dvd_prime_iff_eq hq prime_2, Nat.prime_dvd_prime_iff_eq hq prime_5, Nat.prime_dvd_prime_iff_eq hq prime_11, Nat.prime_dvd_prime_iff_eq hq prime_31, Nat.prime_dvd_prime_iff_eq hq prime_81749] at hd
    rcases hd with rfl | rfl | rfl | rfl | rfl
    · change (2 : ZMod 6132809981) ^ 3066404990 ≠ 1
      reduce_mod_char
      decide
    · change (2 : ZMod 6132809981) ^ 1226561996 ≠ 1
      reduce_mod_char
      decide
    · change (2 : ZMod 6132809981) ^ 557528180 ≠ 1
      reduce_mod_char
      decide
    · change (2 : ZMod 6132809981) ^ 197832580 ≠ 1
      reduce_mod_char
      decide
    · change (2 : ZMod 6132809981) ^ 75020 ≠ 1
      reduce_mod_char
      decide

private theorem prime_12265619963 : Nat.Prime 12265619963 := by
  apply lucas_primality 12265619963 (2 : ZMod 12265619963)
  · change (2 : ZMod 12265619963) ^ 12265619962 = 1
    reduce_mod_char
  · intro q hq hd
    rw [show 12265619963-1 = 2 * 6132809981 by decide] at hd
    simp only [hq.dvd_mul, Nat.prime_dvd_prime_iff_eq hq prime_2, Nat.prime_dvd_prime_iff_eq hq prime_6132809981] at hd
    rcases hd with rfl | rfl
    · change (2 : ZMod 12265619963) ^ 6132809981 ≠ 1
      reduce_mod_char
      decide
    · change (2 : ZMod 12265619963) ^ 2 ≠ 1
      reduce_mod_char
      decide

private theorem prime_241 : Nat.Prime 241 := by norm_num

private theorem prime_1619 : Nat.Prime 1619 := by norm_num

private theorem prime_21017 : Nat.Prime 21017 := by norm_num

private theorem prime_41 : Nat.Prime 41 := by norm_num

private theorem prime_192373 : Nat.Prime 192373 := by
  apply lucas_primality 192373 (6 : ZMod 192373)
  · change (6 : ZMod 192373) ^ 192372 = 1
    reduce_mod_char
  · intro q hq hd
    rw [show 192373-1 = 2^2 * 3 * 17 * 23 * 41 by decide] at hd
    simp only [or_assoc, hq.dvd_mul, hq.prime.dvd_pow_iff_dvd (by decide : (2 : ℕ) ≠ 0), Nat.prime_dvd_prime_iff_eq hq prime_2, Nat.prime_dvd_prime_iff_eq hq prime_3, Nat.prime_dvd_prime_iff_eq hq prime_17, Nat.prime_dvd_prime_iff_eq hq prime_23, Nat.prime_dvd_prime_iff_eq hq prime_41] at hd
    rcases hd with rfl | rfl | rfl | rfl | rfl
    · change (6 : ZMod 192373) ^ 96186 ≠ 1
      reduce_mod_char
      decide
    · change (6 : ZMod 192373) ^ 64124 ≠ 1
      reduce_mod_char
      decide
    · change (6 : ZMod 192373) ^ 11316 ≠ 1
      reduce_mod_char
      decide
    · change (6 : ZMod 192373) ^ 8364 ≠ 1
      reduce_mod_char
      decide
    · change (6 : ZMod 192373) ^ 4692 ≠ 1
      reduce_mod_char
      decide

private theorem prime_6310136073952157 : Nat.Prime 6310136073952157 := by
  apply lucas_primality 6310136073952157 (2 : ZMod 6310136073952157)
  · change (2 : ZMod 6310136073952157) ^ 6310136073952156 = 1
    reduce_mod_char
  · intro q hq hd
    rw [show 6310136073952157-1 = 2^2 * 241 * 1619 * 21017 * 192373 by decide] at hd
    simp only [or_assoc, hq.dvd_mul, hq.prime.dvd_pow_iff_dvd (by decide : (2 : ℕ) ≠ 0), Nat.prime_dvd_prime_iff_eq hq prime_2, Nat.prime_dvd_prime_iff_eq hq prime_241, Nat.prime_dvd_prime_iff_eq hq prime_1619, Nat.prime_dvd_prime_iff_eq hq prime_21017, Nat.prime_dvd_prime_iff_eq hq prime_192373] at hd
    rcases hd with rfl | rfl | rfl | rfl | rfl
    · change (2 : ZMod 6310136073952157) ^ 3155068036976078 ≠ 1
      reduce_mod_char
      decide
    · change (2 : ZMod 6310136073952157) ^ 26183137236316 ≠ 1
      reduce_mod_char
      decide
    · change (2 : ZMod 6310136073952157) ^ 3897551620724 ≠ 1
      reduce_mod_char
      decide
    · change (2 : ZMod 6310136073952157) ^ 300239619068 ≠ 1
      reduce_mod_char
      decide
    · change (2 : ZMod 6310136073952157) ^ 32801568172 ≠ 1
      reduce_mod_char
      decide

private theorem prime_8841761993739701954543615999459 : Nat.Prime 8841761993739701954543615999459 := by
  apply lucas_primality 8841761993739701954543615999459 (2 : ZMod 8841761993739701954543615999459)
  · change (2 : ZMod 8841761993739701954543615999459) ^ 8841761993739701954543615999458 = 1
    reduce_mod_char
  · intro q hq hd
    rw [show 8841761993739701954543615999459-1 = 2 * 57119 * 12265619963 * 6310136073952157 by decide] at hd
    simp only [or_assoc, hq.dvd_mul, Nat.prime_dvd_prime_iff_eq hq prime_2, Nat.prime_dvd_prime_iff_eq hq prime_57119, Nat.prime_dvd_prime_iff_eq hq prime_12265619963, Nat.prime_dvd_prime_iff_eq hq prime_6310136073952157] at hd
    rcases hd with rfl | rfl | rfl | rfl
    · change (2 : ZMod 8841761993739701954543615999459) ^ 4420880996869850977271807999729 ≠ 1
      reduce_mod_char
      decide
    · change (2 : ZMod 8841761993739701954543615999459) ^ 154795461995828042412220382 ≠ 1
      reduce_mod_char
      decide
    · change (2 : ZMod 8841761993739701954543615999459) ^ 720857324816146511366 ≠ 1
      reduce_mod_char
      decide
    · change (2 : ZMod 8841761993739701954543615999459) ^ 1401199893333194 ≠ 1
      reduce_mod_char
      decide

private theorem prime_139 : Nat.Prime 139 := by norm_num

private theorem prime_43 : Nat.Prime 43 := by norm_num

private theorem prime_491 : Nat.Prime 491 := by norm_num

private theorem prime_16763 : Nat.Prime 16763 := by norm_num

private theorem prime_3539172191 : Nat.Prime 3539172191 := by
  apply lucas_primality 3539172191 (14 : ZMod 3539172191)
  · change (14 : ZMod 3539172191) ^ 3539172190 = 1
    reduce_mod_char
  · intro q hq hd
    rw [show 3539172191-1 = 2 * 5 * 43 * 491 * 16763 by decide] at hd
    simp only [or_assoc, hq.dvd_mul, Nat.prime_dvd_prime_iff_eq hq prime_2, Nat.prime_dvd_prime_iff_eq hq prime_5, Nat.prime_dvd_prime_iff_eq hq prime_43, Nat.prime_dvd_prime_iff_eq hq prime_491, Nat.prime_dvd_prime_iff_eq hq prime_16763] at hd
    rcases hd with rfl | rfl | rfl | rfl | rfl
    · change (14 : ZMod 3539172191) ^ 1769586095 ≠ 1
      reduce_mod_char
      decide
    · change (14 : ZMod 3539172191) ^ 707834438 ≠ 1
      reduce_mod_char
      decide
    · change (14 : ZMod 3539172191) ^ 82306330 ≠ 1
      reduce_mod_char
      decide
    · change (14 : ZMod 3539172191) ^ 7208090 ≠ 1
      reduce_mod_char
      decide
    · change (14 : ZMod 3539172191) ^ 211130 ≠ 1
      reduce_mod_char
      decide

private theorem prime_2531 : Nat.Prime 2531 := by norm_num

private theorem prime_71 : Nat.Prime 71 := by norm_num

private theorem prime_281 : Nat.Prime 281 := by norm_num

private theorem prime_38393 : Nat.Prime 38393 := by norm_num

private theorem prime_2720756495137 : Nat.Prime 2720756495137 := by
  apply lucas_primality 2720756495137 (5 : ZMod 2720756495137)
  · change (5 : ZMod 2720756495137) ^ 2720756495136 = 1
    reduce_mod_char
  · intro q hq hd
    rw [show 2720756495137-1 = 2^5 * 3 * 37 * 71 * 281 * 38393 by decide] at hd
    simp only [or_assoc, hq.dvd_mul, hq.prime.dvd_pow_iff_dvd (by decide : (5 : ℕ) ≠ 0), Nat.prime_dvd_prime_iff_eq hq prime_2, Nat.prime_dvd_prime_iff_eq hq prime_3, Nat.prime_dvd_prime_iff_eq hq prime_37, Nat.prime_dvd_prime_iff_eq hq prime_71, Nat.prime_dvd_prime_iff_eq hq prime_281, Nat.prime_dvd_prime_iff_eq hq prime_38393] at hd
    rcases hd with rfl | rfl | rfl | rfl | rfl | rfl
    · change (5 : ZMod 2720756495137) ^ 1360378247568 ≠ 1
      reduce_mod_char
      decide
    · change (5 : ZMod 2720756495137) ^ 906918831712 ≠ 1
      reduce_mod_char
      decide
    · change (5 : ZMod 2720756495137) ^ 73533959328 ≠ 1
      reduce_mod_char
      decide
    · change (5 : ZMod 2720756495137) ^ 38320514016 ≠ 1
      reduce_mod_char
      decide
    · change (5 : ZMod 2720756495137) ^ 9682407456 ≠ 1
      reduce_mod_char
      decide
    · change (5 : ZMod 2720756495137) ^ 70865952 ≠ 1
      reduce_mod_char
      decide

private theorem prime_1032935203378762051 : Nat.Prime 1032935203378762051 := by
  apply lucas_primality 1032935203378762051 (7 : ZMod 1032935203378762051)
  · change (7 : ZMod 1032935203378762051) ^ 1032935203378762050 = 1
    reduce_mod_char
  · intro q hq hd
    rw [show 1032935203378762051-1 = 2 * 3 * 5^2 * 2531 * 2720756495137 by decide] at hd
    simp only [or_assoc, hq.dvd_mul, hq.prime.dvd_pow_iff_dvd (by decide : (2 : ℕ) ≠ 0), Nat.prime_dvd_prime_iff_eq hq prime_2, Nat.prime_dvd_prime_iff_eq hq prime_3, Nat.prime_dvd_prime_iff_eq hq prime_5, Nat.prime_dvd_prime_iff_eq hq prime_2531, Nat.prime_dvd_prime_iff_eq hq prime_2720756495137] at hd
    rcases hd with rfl | rfl | rfl | rfl | rfl
    · change (7 : ZMod 1032935203378762051) ^ 516467601689381025 ≠ 1
      reduce_mod_char
      decide
    · change (7 : ZMod 1032935203378762051) ^ 344311734459587350 ≠ 1
      reduce_mod_char
      decide
    · change (7 : ZMod 1032935203378762051) ^ 206587040675752410 ≠ 1
      reduce_mod_char
      decide
    · change (7 : ZMod 1032935203378762051) ^ 408113474270550 ≠ 1
      reduce_mod_char
      decide
    · change (7 : ZMod 1032935203378762051) ^ 379650 ≠ 1
      reduce_mod_char
      decide

private theorem prime_265252859812191058636308479999479 : Nat.Prime 265252859812191058636308479999479 := by
  apply lucas_primality 265252859812191058636308479999479 (3 : ZMod 265252859812191058636308479999479)
  · change (3 : ZMod 265252859812191058636308479999479) ^ 265252859812191058636308479999478 = 1
    reduce_mod_char
  · intro q hq hd
    rw [show 265252859812191058636308479999479-1 = 2 * 3^2 * 29 * 139 * 3539172191 * 1032935203378762051 by decide] at hd
    simp only [or_assoc, hq.dvd_mul, hq.prime.dvd_pow_iff_dvd (by decide : (2 : ℕ) ≠ 0), Nat.prime_dvd_prime_iff_eq hq prime_2, Nat.prime_dvd_prime_iff_eq hq prime_3, Nat.prime_dvd_prime_iff_eq hq prime_29, Nat.prime_dvd_prime_iff_eq hq prime_139, Nat.prime_dvd_prime_iff_eq hq prime_3539172191, Nat.prime_dvd_prime_iff_eq hq prime_1032935203378762051] at hd
    rcases hd with rfl | rfl | rfl | rfl | rfl | rfl
    · change (3 : ZMod 265252859812191058636308479999479) ^ 132626429906095529318154239999739 ≠ 1
      reduce_mod_char
      decide
    · change (3 : ZMod 265252859812191058636308479999479) ^ 88417619937397019545436159999826 ≠ 1
      reduce_mod_char
      decide
    · change (3 : ZMod 265252859812191058636308479999479) ^ 9146650338351415815045119999982 ≠ 1
      reduce_mod_char
      decide
    · change (3 : ZMod 265252859812191058636308479999479) ^ 1908293955483388911052578992802 ≠ 1
      reduce_mod_char
      decide
    · change (3 : ZMod 265252859812191058636308479999479) ^ 74947712486756216896458 ≠ 1
      reduce_mod_char
      decide
    · change (3 : ZMod 265252859812191058636308479999479) ^ 256795255834578 ≠ 1
      reduce_mod_char
      decide

end A090975Finite

open A090975Finite

private theorem factorialWindows : OMA.R_oeis_a090975_R1.H1 := by
  intro n hn hu
  interval_cases n
  · exact ⟨5, prime_5, by decide, by decide, by decide⟩
  · exact ⟨5, prime_5, by decide, by decide, by decide⟩
  · exact ⟨89, prime_89, by decide, by decide, by decide⟩
  · exact ⟨673, prime_673, by decide, by decide, by decide⟩
  · exact ⟨4987, prime_4987, by decide, by decide, by decide⟩
  · exact ⟨40241, prime_40241, by decide, by decide, by decide⟩
  · exact ⟨362801, prime_362801, by decide, by decide, by decide⟩
  · exact ⟨3628697, prime_3628697, by decide, by decide, by decide⟩
  · exact ⟨39916727, prime_39916727, by decide, by decide, by decide⟩
  · exact ⟨479001527, prime_479001527, by decide, by decide, by decide⟩
  · exact ⟨6227020607, prime_6227020607, by decide, by decide, by decide⟩
  · exact ⟨87178291001, prime_87178291001, by decide, by decide, by decide⟩
  · exact ⟨1307674367833, prime_1307674367833, by decide, by decide, by decide⟩
  · exact ⟨20922789887911, prime_20922789887911, by decide, by decide, by decide⟩
  · exact ⟨355687428095693, prime_355687428095693, by decide, by decide, by decide⟩
  · exact ⟨6402373705727689, prime_6402373705727689, by decide, by decide, by decide⟩
  · exact ⟨121645100408831669, prime_121645100408831669, by decide, by decide, by decide⟩
  · exact ⟨2432902008176639731, prime_2432902008176639731, by decide, by decide, by decide⟩
  · exact ⟨51090942171709439921, prime_51090942171709439921, by decide, by decide, by decide⟩
  · exact ⟨1124000727777607679479, prime_1124000727777607679479, by decide, by decide, by decide⟩
  · exact ⟨25852016738884976639443, prime_25852016738884976639443, by decide, by decide, by decide⟩
  · exact ⟨620448401733239439359633, prime_620448401733239439359633, by decide, by decide, by decide⟩
  · exact ⟨15511210043330985983999353, prime_15511210043330985983999353, by decide, by decide, by decide⟩
  · exact ⟨403291461126605635583999809, prime_403291461126605635583999809, by decide, by decide, by decide⟩
  · exact ⟨10888869450418352160768000001, prime_10888869450418352160768000001, by decide, by decide, by decide⟩
  · exact ⟨304888344611713860501503999773, prime_304888344611713860501503999773, by decide, by decide, by decide⟩
  · exact ⟨8841761993739701954543615999459, prime_8841761993739701954543615999459, by decide, by decide, by decide⟩
  · exact ⟨265252859812191058636308479999479, prime_265252859812191058636308479999479, by decide, by decide, by decide⟩

/-- The catalogued factorial-distance conjecture holds at every index through 30. -/
theorem A090975Finite.through_30 (n : ℕ) (hu : n ≤ 30) :
    let d := ((OMA.S_oeis_a090975.a n : ℤ)-1).natAbs
    d = 1 ∨ d.Prime := by
  by_cases hn : 3 ≤ n
  · obtain ⟨p,hp,_,hle,hnear⟩ := factorialWindows n hn hu
    exact OMA.R_oeis_a090975_R1.window hn hp hle hnear
  have hp : (n.factorial+1).Prime := by interval_cases n <;> decide
  have hz : OMA.S_oeis_a090975.a n ≤ 0 :=
    Nat.sInf_le (s := {k : ℕ | (n.factorial+1-k).Prime})
      (show (n.factorial+1-0).Prime by simpa using hp)
  simp [Nat.eq_zero_of_le_zero hz]

theorem OMA.solution : OMA.R_oeis_a090975_R1.H1 := factorialWindows
