import FormalConjectures.OEIS.«109845»
import Mathlib

/-! A bound on the first zero of the alternating quadratic orbit modulo any prime. -/
namespace A109845Orbit
open OeisA109845

private theorem three_le (n : ℕ) : 3 ≤ a (n+1) := by
  induction n with
  | zero => decide
  | succ n ih =>
    change 3 ≤ a (n+2)
    rw [a]
    split
    · have : a (n+1) + 1 + 3 ≤ a (n+1) * a (n+1) := by nlinarith
      omega
    · nlinarith

def step {p : ℕ} (i : ℕ) (x : ZMod p) : ZMod p :=
  if i%2=0 then x*x+x+1 else x*x-x-1

theorem advance (p i : ℕ) (hi : 0 < i) :
    (a (i+1) : ZMod p) = step i (a i) := by
  obtain ⟨j,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hi.ne'
  have hg := three_le j
  have hh : a (j+1)+1 ≤ a (j+1)*a (j+1) := by nlinarith
  by_cases h : j%2=0
  · rw [show a (j+1+1) = a (j+1)*a (j+1)-(a (j+1)+1) by simp [a,h], Nat.cast_sub hh]
    simp [step, show (j+1)%2 ≠ 0 by omega]
    ring
  · rw [show a (j+1+1) = a (j+1)*a (j+1)+a (j+1)+1 by simp [a,h]]
    simp [step, show (j+1)%2=0 by omega]

private def anchor (p j : ℕ) : ZMod p := if j%2=0 then -1 else 1

private theorem keep_anchor {p i : ℕ} (hi : 0 < i)
    (h : (a i : ZMod p) = anchor p i) (k : ℕ) :
    (a (i+k) : ZMod p) = anchor p (i+k) := by
  induction k with
  | zero => simpa
  | succ k ih =>
    rw [show i+(k+1)=i+k+1 by omega,advance p _ (by omega),ih]
    by_cases h : (i+k)%2=0
    · simp [anchor,step,h,show (i+k+1)%2≠0 by omega]
    · simp [anchor,step,h,show (i+k+1)%2=0 by omega]

private theorem after_zero {p i : ℕ} (hi : 0 < i) (h0 : (a i : ZMod p) = 0) (k : ℕ) :
    (a (i+1+k) : ZMod p) = anchor p (i+1+k) := by
  apply keep_anchor (by omega)
  rw [advance p i hi,h0]
  by_cases h : i%2=0
  · simp [step,anchor,h,show (i+1)%2≠0 by omega]
  · simp [step,anchor,h,show (i+1)%2=0 by omega]

private theorem no_prior_zero {p i n : ℕ} [Fact p.Prime] (hi : 0 < i) (hin : i < n)
    (hn : (a n : ZMod p) = 0) : (a i : ZMod p) ≠ 0 := by
  intro hi0
  have h := after_zero hi hi0 (n-i-1)
  rw [show i+1+(n-i-1)=n by omega,hn] at h
  by_cases hpar : n%2=0 <;> simp [anchor,hpar] at h

private theorem translate {p i j : ℕ} (hi : 0 < i) (hj : 0 < j) (hpar : i%2=j%2)
    (heq : (a i : ZMod p) = a j) (k : ℕ) : (a (i+k) : ZMod p) = a (j+k) := by
  induction k with
  | zero => simpa
  | succ k ih =>
    rw [← Nat.add_assoc,← Nat.add_assoc,advance p (i+k) (by omega),advance p (j+k) (by omega),ih]
    simp only [step,show (i+k)%2=(j+k)%2 by omega]

/-- At the even input indices, the next polynomial is x²+x+1, invariant under x ↦ -1-x.
Represent each reflection pair by its smaller residue. -/
private def representative (p : ℕ) (x : ZMod p) := min x.val (p-1-x.val)

private theorem representative_bound {p : ℕ} [NeZero p] (x : ZMod p) :
    representative p x < (p-1)/2+1 := by
  have := ZMod.val_lt x
  dsimp [representative]
  omega

private theorem reflect {p : ℕ} [NeZero p] (x : ZMod p) :
    ((p-1-x.val : ℕ) : ZMod p) = -1-x := by
  have hv := ZMod.val_lt x
  have hx : p-1-x.val + (1+x.val) = p := by omega
  have h := congrArg (fun t : ℕ => (t : ZMod p)) hx
  push_cast at h
  simp at h
  linear_combination h

private theorem step_rep {p : ℕ} [NeZero p] (u : ZMod p) :
    let z := (representative p u : ZMod p); z*z+z+1=u*u+u+1 := by
  dsimp [representative]
  rcases le_total u.val (p-1-u.val) with hu|hu
  · simp [min_eq_left hu]
  · rw [min_eq_right hu, reflect]; ring

private theorem next_rep (p i : ℕ) [NeZero p] :
    let z := (representative p (a (2*i+2)) : ZMod p)
    (a (2*i+3) : ZMod p) = z*z+z+1 := by
  rw [show 2*i+3=2*i+2+1 by omega,advance p (2*i+2) (by omega)]
  simpa only [step,show (2*i+2)%2=0 by omega,if_true] using
    (step_rep (a (2*i+2) : ZMod p)).symm

private theorem rep_ge_two {p n i : ℕ} [Fact p.Prime] (hn : (a n : ZMod p) = 0)
    (hi : 2*i+3 ≤ n) : 2 ≤ representative p (a (2*i+2)) := by
  by_contra! h
  have ht := next_rep p i
  dsimp only at ht
  have h01 : representative p (a (2*i+2)) = 0 ∨ representative p (a (2*i+2)) = 1 := by omega
  rcases h01 with hr | hr
  · rw [hr] at ht
    have ha : (a (2*i+3) : ZMod p) = anchor p (2*i+3) := by
      simpa [anchor,show (2*i+3)%2≠0 by omega] using ht
    have hz := keep_anchor (by omega) ha (n-(2*i+3))
    rw [show 2*i+3+(n-(2*i+3))=n by omega,hn] at hz
    by_cases hpar : n%2=0 <;> simp [anchor,hpar] at hz
  · rw [hr] at ht
    have hs : (a 1 : ZMod p) = a (2*i+3) := by
      rw [a_1,ht]; push_cast; ring
    have ht' := translate (i := 1) (j := 2*i+3) (by decide) (by omega)
      (by omega) hs (n-(2*i+3))
    rw [show 2*i+3+(n-(2*i+3))=n by omega,hn] at ht'
    exact no_prior_zero (p := p) (i := 1+(n-(2*i+3))) (n := n) (by omega) (by omega) hn ht'

/-- Every prime divisor of the zero-based term a(n) is strictly greater than n. -/
theorem index_lt_prime {p n : ℕ} (hp : p.Prime) (hd : p ∣ a n) : n < p := by
  have : Fact p.Prime := ⟨hp⟩
  have hn := (ZMod.natCast_eq_zero_iff (a n) p).mpr hd
  let f (i : Fin ((n-1)/2)) : Fin ((p-1)/2-1) :=
    ⟨representative p (a (2*i.val+2))-2,by
      have := representative_bound (a (2*i.val+2) : ZMod p)
      have hi := i.isLt
      have := rep_ge_two (i := i.val) hn (by omega)
      omega⟩
  have not_lt_eq {i j : Fin ((n-1)/2)} (hij : i.val<j.val) (heq : f i=f j) : False := by
    have hh := congrArg Fin.val heq
    have hi := i.isLt
    have hj := j.isLt
    have hi' := rep_ge_two (i := i.val) hn (by omega)
    have hj' := rep_ge_two (i := j.val) hn (by omega)
    change representative p (a (2*i.val+2))-2 = representative p (a (2*j.val+2))-2 at hh
    have hr : representative p (a (2*i.val+2)) = representative p (a (2*j.val+2)) := by omega
    have hnext : (a (2*i.val+3) : ZMod p) = a (2*j.val+3) := by
      rw [next_rep p i.val,next_rep p j.val,hr]
    have shifted := translate (i := 2*i.val+3) (j := 2*j.val+3) (by omega) (by omega)
      (by omega) hnext (n-(2*j.val+3))
    rw [show 2*j.val+3+(n-(2*j.val+3))=n by omega,hn] at shifted
    exact no_prior_zero (p := p) (i := 2*i.val+3+(n-(2*j.val+3))) (n := n) (by omega) (by omega) hn shifted
  have hinj : Function.Injective f := by
    intro i j h
    apply Fin.ext
    by_contra! hne
    obtain hlt | hgt := lt_or_gt_of_ne hne
    · exact not_lt_eq hlt h
    · exact not_lt_eq hgt h.symm
  have hcard := Fintype.card_le_of_injective f hinj
  simp only [Fintype.card_fin] at hcard
  have := hp.two_le
  by_cases h : p = 2
  · subst p
    have hsmall : n ≤ 2 := by omega
    by_contra! hge
    have heq : n=2 := by omega
    subst n
    rw [a_2] at hd
    exact (by decide : ¬ 2 ∣ 5) hd
  · omega

theorem coprime_factorial (n : ℕ) : (a n).Coprime n.factorial := by
  by_contra h
  obtain ⟨p,hp,ha,hf⟩ := Nat.Prime.not_coprime_iff_dvd.mp h
  exact (index_lt_prime hp ha).not_ge (hp.dvd_factorial.mp hf)

end A109845Orbit
#print axioms A109845Orbit.coprime_factorial


/- Modular certificates showing that numerous terms of A109845 are composite.
For each listed index n, compute only the residues through n modulo its proposed divisor. -/

namespace A109845Composite
open OeisA109845 A109845Orbit

def residue (p : ℕ) : ℕ → ZMod p
  | 0 => 3
  | k+1 => step (k+1) (residue p k)

theorem residue_eq (p k : ℕ) : residue p k = (a (k+1) : ZMod p) := by
  induction k with
  | zero => simp [residue,a_1]
  | succ k ih => rw [residue,ih,advance p (k+1) (by omega)]

private theorem growth (i : ℕ) : a i < a (i+1) ∧ 2 ≤ a i := by
  induction i with
  | zero => decide
  | succ i ih =>
    have h : 3 ≤ a (i+1) := by omega
    constructor
    · change a (i+1) < a (i+2)
      rw [a]
      split
      · have : a (i+1) + (a (i+1) + 1) < a (i+1)*a (i+1) := by nlinarith
        omega
      · nlinarith
    · omega

def valid (v : ℕ × ℕ) : Bool :=
  decide (6 ≤ v.1 ∧ 1 < v.2 ∧ v.2 ≤ 100000000 ∧ residue v.2 (v.1-1) = 0)

theorem composite_of_valid {n p : ℕ} (h : valid (n,p) = true) : ¬ (a n).Prime := by
  obtain ⟨hn,hp,hbound,hzero⟩ := of_decide_eq_true h
  rw [residue_eq,show n-1+1=n by omega] at hzero
  have hd := (ZMod.natCast_eq_zero_iff (a n) p).mp hzero
  have hm : Monotone a := monotone_nat_of_le_succ (fun i => (growth i).1.le)
  have hlo : 100000000 < a 6 := by decide
  have hlt : p < a n := lt_of_le_of_lt hbound (hlo.trans_le (hm hn))
  intro hprime
  rcases (Nat.dvd_prime hprime).mp hd with hh|hh <;> omega

/-- Pairs of zero-based term indices and explicit proper divisors. -/
def certificates : List (ℕ × ℕ) := [
  (6, 59), (7, 67), (8, 431), (9, 97), (10, 14851), (11, 24859),
  (12, 804409), (13, 307), (14, 3929), (15, 619), (16, 30539), (17, 613),
  (18, 2206621), (26, 11591401), (29, 2203), (30, 941), (31, 4993), (32, 9109),
  (33, 12457), (36, 709), (37, 1723), (39, 79777), (40, 401), (42, 142619),
  (43, 1329661), (45, 463), (48, 73079), (49, 26431), (51, 357073), (53, 4951561),
  (54, 2309), (57, 1831), (58, 1622591), (59, 2089), (60, 751), (61, 1237),
  (62, 1459), (63, 55339), (64, 51503119), (65, 6824833), (67, 16879), (69, 675187),
  (70, 3502159), (72, 13539991), (73, 38542531), (74, 1109), (75, 2285869), (78, 29578631),
  (80, 167261), (81, 41546611), (82, 165601), (84, 167341), (85, 3229), (86, 35291),
  (88, 43651), (89, 4357), (91, 564367), (92, 594401), (93, 5678341), (94, 3499),
  (97, 7297), (99, 75165091), (100, 11399), (101, 7596397), (102, 531581), (103, 140227),
  (105, 34369), (106, 3029381), (107, 2230159), (108, 2659), (109, 278671), (110, 51231289),
  (113, 1539193), (114, 65129), (118, 96749), (119, 71713), (121, 1447561), (124, 4919),
  (125, 6990337), (128, 5290039), (129, 15649), (132, 75962561), (133, 20143), (134, 6151),
  (136, 9839), (138, 34932511), (141, 83857), (144, 676009), (152, 12054919), (154, 26327869),
  (155, 7774549), (156, 5906371), (160, 39143441), (165, 5641), (166, 3824651), (168, 5917349),
  (169, 9241), (170, 9635189), (175, 98179), (177, 23671), (178, 26879), (180, 1805059),
  (181, 2415559), (182, 3357439), (185, 2434843), (186, 320839), (189, 48402583), (191, 3510889),
  (194, 72169), (195, 26142901), (198, 10729), (199, 21959851), (203, 38447209), (204, 19069),
  (207, 36277), (208, 246941), (209, 69427), (210, 997319), (215, 58614763), (219, 107449),
  (220, 1684079), (222, 1776419), (225, 9859), (226, 9431), (230, 54049), (231, 122131),
  (233, 316243), (236, 7297421), (237, 111301), (238, 214309), (239, 59585719), (240, 17351219),
  (242, 25433789), (245, 1830733), (246, 24757459), (247, 29347), (249, 29875213), (251, 2166937),
  (253, 27817), (254, 891551), (256, 456991), (257, 499129), (259, 1657987), (261, 398857),
  (263, 66406051), (264, 3575861), (267, 70957), (268, 194861), (270, 3187609), (272, 322951),
  (273, 38293747), (280, 68563151), (281, 514819), (290, 312121), (292, 990559), (295, 130987),
  (296, 28099), (298, 242521), (302, 3500831), (303, 7996957), (304, 392339), (305, 331957),
  (306, 1063441), (307, 110899), (309, 327247), (310, 32731969), (312, 120401), (314, 80831),
  (318, 198811), (321, 670867), (324, 2819981), (327, 30637), (329, 18169), (330, 336239),
  (334, 684799), (335, 7128949), (336, 35051), (338, 951091), (342, 37321), (346, 1056311),
  (359, 5043001), (360, 4389601), (362, 1106689), (363, 58789), (370, 6658871), (376, 30841),
  (377, 49891), (382, 688379), (383, 13413349), (384, 574219), (387, 1335907), (388, 254291),
  (389, 4601977), (390, 89599), (398, 1111169), (400, 295039), (404, 2083531), (406, 21475079),
  (414, 16531211), (423, 539347), (424, 9635371), (426, 230551), (431, 51427477), (432, 2430469),
  (437, 10432753), (439, 23948329), (440, 892421), (441, 1409407), (443, 202201), (445, 29924359),
  (446, 584099), (448, 26474821), (450, 291371), (451, 23398357), (454, 223969), (457, 16855051),
  (458, 386851), (461, 1420717), (462, 709231), (468, 39511781), (469, 250837), (471, 37147351),
  (475, 1109749), (476, 23713951), (478, 189391), (479, 146617), (480, 170101), (482, 152729),
  (484, 1863721), (486, 162751), (487, 3022687), (488, 654931), (490, 25111), (492, 2551729),
  (494, 87362669), (496, 90743039), (498, 2919779), (500, 18547871)]

theorem certificate_count : certificates.length = 238 ∧ (certificates.map Prod.fst).Nodup := by
  decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 6000000 in
theorem certificates_valid : certificates.all valid = true := by decide +kernel

theorem certified_composite {n p : ℕ} (h : (n,p) ∈ certificates) : ¬ (a n).Prime :=
  composite_of_valid (List.all_eq_true.mp certificates_valid _ h)

theorem index_five_composite : ¬ (a 5).Prime := by
  intro hp
  have hd : 157 ∣ a 5 := by decide
  rcases (Nat.dvd_prime hp).mp hd with hh|hh <;> revert hh <;> decide

end A109845Composite
#print axioms A109845Composite.certified_composite
#print axioms A109845Composite.index_five_composite

namespace A109845Orbit
open OeisA109845

/-- All folded even inputs possible immediately after the minus step. -/
def twoStepInputs (p : ℕ) [NeZero p] : Finset ℕ :=
  Finset.univ.image (fun y : ZMod p => representative p (y*y-y-1))

private theorem even_input_mem (p k : ℕ) [NeZero p] :
    representative p (a (2*k+2)) ∈ twoStepInputs p := by
  apply Finset.mem_image.mpr
  refine ⟨(a (2*k+1) : ZMod p), Finset.mem_univ _, ?_⟩
  rw [show 2*k+2=2*k+1+1 by omega,advance p (2*k+1) (by omega)]
  simp [step]

/-- Every folded even input before a zero is distinct and belongs to the two-step image.
The two inputs 0 and 1 lead to the anchor and to the initial state, respectively. -/
theorem twoStep_bound {p n : ℕ} (hp : p.Prime) (hd : p ∣ a n) :
    letI : NeZero p := ⟨hp.ne_zero⟩
    (n-1)/2 ≤ (((twoStepInputs p).erase 0).erase 1).card := by
  let : Fact p.Prime := ⟨hp⟩
  have hn := (ZMod.natCast_eq_zero_iff (a n) p).mpr hd
  let f (i : Fin ((n-1)/2)) : {r // r ∈ ((twoStepInputs p).erase 0).erase 1} :=
    ⟨representative p (a (2*i.val+2)), by
      have hi := i.isLt
      have hh := rep_ge_two (i := i.val) hn (by omega)
      exact Finset.mem_erase.mpr ⟨by omega,Finset.mem_erase.mpr ⟨by omega,even_input_mem p i.val⟩⟩⟩
  have sep {i j : Fin ((n-1)/2)} (hij : i.val < j.val) (eq : f i = f j) : False := by
    have hr := congrArg Subtype.val eq
    change representative p (a (2*i.val+2)) = representative p (a (2*j.val+2)) at hr
    have next : (a (2*i.val+3) : ZMod p) = a (2*j.val+3) := by
      rw [next_rep p i.val,next_rep p j.val,hr]
    have hj := j.isLt
    have shifted := translate (i := 2*i.val+3) (j := 2*j.val+3) (by omega) (by omega)
      (by omega) next (n-(2*j.val+3))
    rw [show 2*j.val+3+(n-(2*j.val+3))=n by omega,hn] at shifted
    exact no_prior_zero (p := p) (i := 2*i.val+3+(n-(2*j.val+3))) (n := n)
      (by omega) (by omega) hn shifted
  have hinj : Function.Injective f := by
    intro i j h
    apply Fin.ext
    by_contra! hne
    obtain hlt | hgt := lt_or_gt_of_ne hne
    · exact sep hlt h
    · exact sep hgt h.symm
  simpa only [Fintype.card_fin,Fintype.card_coe] using Fintype.card_le_of_injective f hinj

end A109845Orbit
#print axioms A109845Orbit.twoStep_bound
