import OMAReductions.R_oeis_a375580_R1_H2_R1

namespace OMA.CubePartitionCertificate

/-- A positive partition and its product's cube root for each applicable prime. -/
def witness : ℕ → ℕ × ℕ × ℕ × ℕ
  | 179 => (3, 32, 144, 24)
  | 227 => (26, 32, 169, 52)
  | 251 => (1, 125, 125, 25)
  | 347 => (2, 45, 300, 30)
  | 419 => (1, 121, 297, 33)
  | 443 => (5, 150, 288, 60)
  | 467 => (5, 12, 450, 30)
  | 491 => (21, 225, 245, 105)
  | 563 => (3, 200, 360, 60)
  | 587 => (2, 169, 416, 52)
  | 659 => (8, 147, 504, 84)
  | 683 => (20, 325, 338, 130)
  | 827 => (26, 125, 676, 130)
  | 947 => (2, 245, 700, 70)
  | 971 => (2, 361, 608, 76)
  | 1019 => (9, 324, 686, 126)
  | 1091 => (3, 512, 576, 96)
  | 1163 => (6, 32, 1125, 60)
  | 1187 => (1, 500, 686, 70)
  | 1259 => (5, 225, 1029, 105)
  | 1283 => (40, 275, 968, 220)
  | 1307 => (2, 25, 1280, 40)
  | 1427 => (1, 54, 1372, 42)
  | 1451 => (2, 324, 1125, 90)
  | 1499 => (2, 125, 1372, 70)
  | 1523 => (3, 720, 800, 120)
  | 1571 => (5, 725, 841, 145)
  | 1619 => (9, 23, 1587, 69)
  | 1667 => (25, 270, 1372, 210)
  | 1787 => (2, 21, 1764, 42)
  | 1811 => (9, 68, 1734, 102)
  | 1907 => (32, 750, 1125, 300)
  | 1931 => (24, 576, 1331, 264)
  | 1979 => (4, 625, 1350, 150)
  | 2003 => (2, 972, 1029, 126)
  | 2027 => (25, 242, 1760, 220)
  | 2099 => (8, 867, 1224, 204)
  | 2243 => (26, 169, 2048, 208)
  | 2267 => (8, 72, 2187, 108)
  | 2339 => (8, 1000, 1331, 220)
  | 2411 => (4, 841, 1566, 174)
  | 2459 => (3, 512, 1944, 144)
  | 2531 => (16, 800, 1715, 280)
  | 2579 => (3, 1008, 1568, 168)
  | 2699 => (2, 500, 2197, 130)
  | 2819 => (3, 72, 2744, 84)
  | 2843 => (5, 363, 2475, 165)
  | 2939 => (2, 121, 2816, 88)
  | 2963 => (5, 900, 2058, 210)
  | _ => (0, 0, 0, 0)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 800000 in
theorem table : ∀ i : Fin 125, let p := 24 * i.val + 11
    176 < p → p.Prime → let (x, y, z, k) := witness p
    0 < x ∧ x ≤ y ∧ y ≤ z ∧ x + y + z = p ∧ x * y * z = k ^ 3 := by
  decide +kernel

end OMA.CubePartitionCertificate

theorem OMA.solution : OMA.R_oeis_a375580_R1_H2_R1.H1 := by
  intro p hbound hp hlarge hmod _ _
  let i : Fin 125 := ⟨p / 24, by omega⟩
  have heq : 24 * i.val + 11 = p := by dsimp [i]; omega
  have h := CubePartitionCertificate.table i
  dsimp only at h
  rw [heq] at h
  specialize h hlarge hp
  generalize hw : CubePartitionCertificate.witness p = w at h
  rcases w with ⟨x, y, z, k⟩
  exact CubeParts.of_sorted h.1 h.2.1 h.2.2.1 h.2.2.2.1 h.2.2.2.2
