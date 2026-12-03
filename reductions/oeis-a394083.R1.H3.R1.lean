import OMAReductions.R_oeis_a394083_R1

namespace OMA.R_oeis_a394083_R1_H3_R1

open OMA.S_oeis_a394083

private theorem peak {α β : Type*} (p : Equiv.Perm α) (f : β → β) (val : α → β)
    (h : ∀ x, val (p x) = f (val x)) (x : α) (k : ℕ) :
    val ((p ^ k) x) = (f^[k]) (val x) := by
  induction k with
  | zero => rfl
  | succ k ih => rw [pow_succ', Equiv.Perm.mul_apply, h, ih, Function.iterate_succ_apply']

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1200000 in
private theorem seed : ∃ (r : Equiv.Perm (Dart 11)) (g : ℕ), IsRotation r ∧
    (2 : ℤ)-2*(g:ℤ) = 11 - ((11*(11-3)/2 : ℕ):ℤ) + (faces r:ℤ) ∧
    11*(11-3) < 3*faces r + 6 := by
  let step : Fin 11 → Fin 11 → Fin 11 :=
    ![![0, 0, 7, 6, 8, 3, 2, 9, 5, 4, 0], ![0, 0, 0, 7, 9, 8, 10, 4, 3, 6, 5], ![4, 0, 0, 0, 10, 7, 9, 0, 6, 5, 8], ![5, 8, 0, 0, 0, 9, 0, 1, 10, 7, 6], ![9, 7, 6, 0, 0, 0, 8, 10, 0, 1, 2], ![8, 10, 9, 0, 0, 0, 0, 2, 1, 3, 7], ![3, 9, 8, 10, 0, 0, 0, 0, 4, 2, 1], ![2, 3, 5, 9, 1, 10, 0, 0, 0, 0, 4], ![4, 5, 10, 1, 6, 0, 2, 0, 0, 0, 3], ![7, 4, 6, 5, 0, 2, 1, 3, 0, 0, 0], ![0, 6, 4, 8, 7, 1, 3, 5, 2, 0, 0]]
  let back : Fin 11 → Fin 11 → Fin 11 :=
    ![![0, 0, 6, 5, 9, 8, 3, 2, 4, 7, 0], ![0, 0, 0, 8, 7, 10, 9, 3, 5, 4, 6], ![7, 0, 0, 0, 0, 9, 8, 5, 10, 6, 4], ![6, 7, 0, 0, 0, 0, 10, 9, 1, 5, 8], ![8, 9, 10, 0, 0, 0, 2, 1, 6, 0, 7], ![3, 8, 7, 9, 0, 0, 0, 10, 0, 2, 1], ![4, 10, 9, 0, 8, 0, 0, 0, 2, 1, 3], ![9, 4, 0, 1, 10, 2, 0, 0, 0, 3, 5], ![5, 3, 6, 10, 0, 1, 4, 0, 0, 0, 2], ![4, 6, 5, 7, 1, 3, 2, 0, 0, 0, 0], ![0, 5, 8, 6, 2, 7, 1, 4, 3, 0, 0]]
  let label : Fin 11 → Fin 11 → Fin 29 :=
    ![![0, 0, 0, 27, 8, 13, 12, 15, 1, 24, 0], ![0, 0, 0, 17, 9, 21, 26, 22, 18, 4, 10], ![15, 0, 0, 0, 0, 16, 11, 14, 2, 3, 5], ![12, 22, 0, 0, 0, 27, 28, 23, 17, 25, 19], ![1, 4, 5, 0, 0, 0, 0, 9, 7, 8, 6], ![27, 18, 14, 25, 0, 0, 0, 20, 13, 16, 21], ![0, 10, 3, 12, 7, 0, 0, 0, 11, 26, 28], ![24, 9, 15, 22, 6, 14, 0, 0, 0, 23, 20], ![13, 17, 11, 19, 1, 18, 7, 0, 0, 0, 2], ![8, 26, 16, 23, 4, 25, 3, 24, 0, 0, 0], ![0, 21, 2, 28, 5, 20, 10, 6, 19, 0, 0]]
  let vDist : Fin 11 → Fin 11 → ℕ :=
    ![![0, 0, 0, 2, 5, 3, 1, 7, 4, 6, 0], ![0, 0, 0, 0, 6, 2, 4, 7, 1, 5, 3], ![0, 0, 0, 0, 7, 2, 4, 1, 5, 3, 6], ![0, 4, 0, 0, 0, 7, 1, 5, 3, 6, 2], ![0, 6, 3, 0, 0, 0, 2, 5, 1, 7, 4], ![0, 6, 3, 1, 0, 0, 0, 4, 7, 2, 5], ![0, 5, 3, 7, 1, 0, 0, 0, 2, 4, 6], ![0, 3, 7, 2, 4, 6, 0, 0, 0, 1, 5], ![0, 2, 5, 3, 7, 1, 6, 0, 0, 0, 4], ![0, 2, 4, 6, 1, 5, 3, 7, 0, 0, 0], ![0, 0, 4, 6, 3, 1, 7, 2, 5, 0, 0]]
  let fDist : Fin 11 → Fin 11 → ℕ :=
    ![![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], ![1, 0, 0, 0, 3, 0, 0, 0, 0, 0, 0], ![1, 1, 0, 0, 0, 2, 0, 0, 2, 0, 0], ![1, 1, 1, 0, 0, 0, 2, 2, 0, 2, 0], ![1, 1, 1, 1, 0, 0, 0, 0, 2, 2, 2], ![1, 1, 1, 2, 1, 0, 0, 0, 2, 2, 2], ![1, 1, 2, 2, 1, 2, 0, 0, 0, 2, 2], ![1, 1, 1, 1, 2, 2, 2, 0, 0, 0, 2], ![1, 1, 1, 1, 2, 2, 2, 2, 0, 0, 0], ![0, 1, 1, 1, 2, 1, 2, 2, 2, 0, 0]]
  let first : Fin 11 → Fin 11 := ![2, 3, 0, 0, 0, 0, 0, 0, 0, 0, 1]
  let rep0 : Fin 29 → Fin 11 := ![0, 0, 2, 2, 1, 2, 4, 4, 0, 1, 1, 2, 0, 0, 2, 0, 2, 1, 1, 3, 5, 1, 1, 3, 0, 3, 1, 0, 3]
  let rep1 : Fin 29 → Fin 11 := ![2, 8, 8, 9, 9, 10, 10, 8, 4, 4, 10, 6, 6, 5, 7, 7, 5, 3, 8, 10, 7, 5, 7, 7, 9, 9, 6, 3, 6]
  let edge (v w : Fin 11) : Prop :=
    v ≠ w ∧ (v.val+1)%11 ≠ w.val ∧ (w.val+1)%11 ≠ v.val

  have valid : ∀ i j : Fin 11, edge i j →
      edge i (step i j) ∧ edge i (back i j) ∧
      back i (step i j) = j ∧ step i (back i j) = j := by
    dsimp only [edge, step, back]
    decide

  let rot : Equiv.Perm (Dart 11) := {
    toFun d := ⟨(d.val.1, step d.val.1 d.val.2), (valid _ _ d.property).1⟩
    invFun d := ⟨(d.val.1, back d.val.1 d.val.2), (valid _ _ d.property).2.1⟩
    left_inv d := Subtype.ext (Prod.ext rfl (valid _ _ d.property).2.2.1)
    right_inv d := Subtype.ext (Prod.ext rfl (valid _ _ d.property).2.2.2) }

  let turn (p : Fin 11 × Fin 11) := (p.1,step p.1 p.2)
  let nextFace (p : Fin 11 × Fin 11) := (p.2,step p.2 p.1)
  let psi := rot * reversal 11

  have vertexCheck : ∀ i j : Fin 11, edge i j →
      (turn^[vDist i j]) (i,j) = (i,first i) := by
    dsimp only [edge, turn, vDist, first, step]
    decide

  have rotation : IsRotation rot := by
    refine ⟨fun _ => rfl, ?_⟩
    intro d e h
    have aux (x : Dart 11) := (peak rot turn Subtype.val (fun _ => rfl) x
      (vDist x.val.1 x.val.2)).trans (vertexCheck _ _ x.property)
    have heq := Subtype.ext ((aux d).trans (h ▸ (aux e).symm))
    exact (Equiv.Perm.sameCycle_pow_left.mp (Equiv.Perm.sameCycle_pow_right.mp
      (heq.sameCycle rot)))

  have faceCheck : ∀ i j : Fin 11, edge i j →
      (nextFace^[fDist i j]) (i,j) = (rep0 (label i j),rep1 (label i j)) ∧
      label j (step j i) = label i j := by
    dsimp only [edge, nextFace, fDist, rep0, rep1, label, step]
    decide

  have repCheck : ∀ i : Fin 29,
      edge (rep0 i) (rep1 i) ∧ label (rep0 i) (rep1 i) = i := by
    dsimp only [edge, rep0, rep1, label]
    decide

  have countFaces : faces rot = 29 := by
    let L (d : Dart 11) := label d.val.1 d.val.2
    let repr (i : Fin 29) : Dart 11 := ⟨(rep0 i,rep1 i),(repCheck i).1⟩
    have hinv (d : Dart 11) : L (psi d) = L d := (faceCheck _ _ d.property).2
    have hp (k : ℕ) (d : Dart 11) : L ((psi ^ k) d) = L d := by
      induction k with
      | zero => rfl
      | succ k ih => rw [pow_succ', Equiv.Perm.mul_apply, hinv, ih]
    let e : Quotient (Equiv.Perm.SameCycle.setoid psi) ≃ Fin 29 := {
      toFun := Quotient.lift L (by
        intro a b hab
        obtain ⟨k,hk⟩ := Equiv.Perm.SameCycle.exists_nat_pow_eq hab
        rw [← hk, hp])
      invFun := fun i => Quotient.mk _ (repr i)
      left_inv := by
        intro q
        induction q using Quotient.inductionOn with
        | _ d =>
          apply Quotient.sound
          change psi.SameCycle (repr (L d)) d
          have h : (psi ^ (fDist d.val.1 d.val.2)) d = repr (L d) :=
            Subtype.ext ((peak psi nextFace Subtype.val (fun _ => rfl) d _).trans
              (faceCheck _ _ d.property).1)
          rw [← h, Equiv.Perm.sameCycle_pow_left]
      right_inv := fun i => (repCheck i).2 }
    exact (Nat.card_congr e).trans (Nat.card_fin 29)

  exact ⟨rot,3,rotation,by rw [countFaces]; decide,by rw [countFaces]; decide⟩

/-- Seed embeddings for the other eligible orders below 23. -/
def H1 : Prop :=
  ∀ n : ℕ, 13 ≤ n → n ≤ 22 → n % 12 ≠ 9 →
    ∃ (r : Equiv.Perm (Dart n)) (g : ℕ), IsRotation r ∧
      (2 : ℤ) - 2 * (g : ℤ) = (n : ℤ) - ((n*(n-3)/2 : ℕ):ℤ) + (faces r : ℤ) ∧
      n*(n-3) < 3*faces r + 6

/-- Extend a near-triangular rotation by twelve vertices while preserving its face defect. -/
def H2 : Prop :=
  ∀ n : ℕ, 11 ≤ n → n % 12 ≠ 0 → n % 12 ≠ 9 →
    ∀ r : Equiv.Perm (Dart n), IsRotation r → n*(n-3) < 3*faces r + 6 →
      ∃ s : Equiv.Perm (Dart (n+12)), IsRotation s ∧ faces s = faces r + 8*n + 36

theorem main : H1 → H2 → OMA.R_oeis_a394083_R1.H3 := by
  intro small extend n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro hn h0 h9
    by_cases hbase : n < 23
    · by_cases he : n = 11
      · subst n
        exact seed
      · exact small n (by omega) (by omega) h9
    · let m := n-12
      have hn' : n = m+12 := by dsimp [m]; omega
      have hm : 11 ≤ m := by dsimp [m]; omega
      have hres : m%12 = n%12 := by rw [hn', Nat.add_mod_right]
      obtain ⟨r,g,hr,hg,hd⟩ := ih m (by omega) hm (by omega) (by omega)
      obtain ⟨s,hs,hf⟩ := extend m hm (by omega) (by omega) r hr hd
      rw [hn']
      refine ⟨s,g+2*m+3,hs,?_,?_⟩
      all_goals rw [hf]
      all_goals have hx : (m+12)*(m+12-3) = m*(m-3) + 24*m + 108 := by
                  have ht : m-3+3 = m := by omega
                  have ht' : m+12-3 = m+9 := by omega
                  rw [ht']; nlinarith
      · rw [hx]
        have he : (m*(m-3)+24*m+108)/2 = (m*(m-3))/2 + 12*m + 54 := by omega
        rw [he]
        push_cast at *
        linarith
      · rw [hx]; omega

end OMA.R_oeis_a394083_R1_H3_R1
