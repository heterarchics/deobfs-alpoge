module

public import Proofs.integer_pair_embedding_dist

@[expose] public section

open Finset

namespace entropy_decomposition_determinant

namespace weierstrass_curve_lattice_embedding

namespace box_encoding_distance

variable {g κ h s : ℕ}

def prod_swap_add_equiv (e : joint_entropy_with_auxiliary g) : ℤ × ℤ :=
  (2 * (e.2.1 : ℕ) + 2 * (e.2.2 : ℕ) + 1,
    if e.1 = 0 then 2 * (e.2.1 : ℕ) - 2 * (e.2.2 : ℕ) - 1
    else 2 * (e.2.2 : ℕ) + 1 - 2 * (e.2.1 : ℕ))

def lift_to_extended_index (e : weighted_family κ) : ℤ × ℤ :=
  ((if e.2.1 then κ else 0 : ℕ) + (e.2.2 : ℕ),
    if e.1 = 0 then (if e.2.1 then κ else 0 : ℕ) - (e.2.2 : ℕ) - 1
    else (e.2.2 : ℕ) - (if e.2.1 then κ else 0 : ℕ))

def tensor_step_sup (κ : ℕ) : Finset (ℤ × ℤ) := Icc (-(2 * κ), -(2 * κ)) (2 * κ, 2 * κ)

theorem constrained_sub_membership_iff {p : ℤ × ℤ} :
    p ∈ tensor_step_sup κ ↔ (-(2 * κ) ≤ p.1 ∧ -(2 * κ) ≤ p.2) ∧ p.1 ≤ 2 * κ ∧ p.2 ≤ 2 * κ :=
  mem_Icc

theorem box_diameter_bound {p q : ℤ × ℤ} (hp : p ∈ tensor_step_sup κ) (hq : q ∈ tensor_step_sup κ) :
    dist (valuation_subring_from_prime_ideal_valuation_galois_descent p) (valuation_subring_from_prime_ideal_valuation_galois_descent q) ≤ 4 * κ := by
  rw [constrained_sub_membership_iff] at hp hq
  exact (dist_embedding_bounded_by_m (m := 4 * κ) (by rw [abs_le]; omega) (by rw [abs_le]; omega)).trans_eq
    (by simp)

theorem encoding_lies_in_box (e : weighted_family κ) : lift_to_extended_index e ∈ tensor_step_sup κ := by
  obtain ⟨i, c, j⟩ := e
  have := j.isLt
  rw [constrained_sub_membership_iff]
  simp only [lift_to_extended_index]
  split_ifs <;> omega

theorem boolean_flip_distance (i : Fin 2) (j : Fin κ) :
    dist (valuation_subring_from_prime_ideal_valuation_galois_descent (lift_to_extended_index (i, true, j))) (valuation_subring_from_prime_ideal_valuation_galois_descent (lift_to_extended_index (i, false, j))) = κ := by
  have := j.isLt
  refine dist_embedding_equal_coords ?_ ?_ <;> simp only [lift_to_extended_index, ↓reduceIte, Bool.false_eq_true] <;>
    (try split_ifs) <;> rw [abs_eq (by positivity)] <;> omega

theorem scaled_box_encoding_in_box (hs : s < h) (e : joint_entropy_with_auxiliary (κ * h)) : box h s (prod_swap_add_equiv e) ∈ tensor_step_sup κ := by
  obtain ⟨i, a, b⟩ := e
  have ha : ((a : ℕ) : ℤ) ≤ κ * h := by exact_mod_cast Nat.lt_succ_iff.1 a.isLt
  have hb : ((b : ℕ) : ℤ) + 1 ≤ κ * h := by exact_mod_cast b.isLt
  have a0 := Int.natCast_nonneg (a : ℕ)
  have index_three := Int.natCast_nonneg (b : ℕ)
  have lo : ∀ t : ℤ, -(4 * (κ * h : ℤ)) ≤ t → -(2 * κ : ℤ) ≤ build_triple h s t := fun t ht =>
    lower_bound_box_encoding_distance (by omega) (by linarith)
  have hi : ∀ t : ℤ, t ≤ 4 * (κ * h : ℤ) → build_triple h s t ≤ 2 * κ := fun t ht =>
    upper_bound_box_encoding_distance hs (by linarith)
  rw [constrained_sub_membership_iff]
  simp only [box, prod_swap_add_equiv]
  split_ifs <;>
    exact ⟨⟨lo _ (by linarith), lo _ (by linarith)⟩, hi _ (by linarith), hi _ (by linarith)⟩

theorem box_index_approximation (hs : s < h) {t m : ℤ} (h₁ : 2 * (m * h) ≤ t) (h₂ : t ≤ 2 * (m * h + h)) :
    |build_triple h s t - m| ≤ 1 := by
  have := lower_bound_box_encoding_distance (s := s) (by omega) h₁
  have := upper_bound_box_encoding_distance hs (t := t) (m := m + 1) (by linarith)
  rw [abs_le]
  constructor <;> linarith

theorem close_encodings_distance_bound (hs : s < h) (e : weighted_family (κ * h)) :
    dist (valuation_subring_from_prime_ideal_valuation_galois_descent (box h s (prod_swap_add_equiv (contract_triple_to_pair e)))) (valuation_subring_from_prime_ideal_valuation_galois_descent (lift_to_extended_index (edge_div_nat_map e))) ≤ 1 := by
  obtain ⟨i, c, j⟩ := e
  have hq : ((j.divNat : ℕ) : ℤ) * h ≤ (j : ℕ) := by
    exact_mod_cast Nat.div_mul_le_self (j : ℕ) h
  have hr : ((j : ℕ) : ℤ) + 1 ≤ (j.divNat : ℕ) * h + h := by
    exact_mod_cast Nat.lt_div_mul_add (a := (j : ℕ)) (by omega : 0 < h)
  refine (dist_embedding_bounded_by_m (m := 1) ?_ ?_).trans_eq Int.cast_one <;> cases c <;>
    simp only [box, prod_swap_add_equiv, contract_triple_to_pair, lift_to_extended_index, edge_div_nat_map, Fin.val_last, Fin.val_zero, ↓reduceIte,
      Bool.false_eq_true] <;> (try split_ifs) <;> apply box_index_approximation hs <;> push_cast <;>
    linarith

end box_encoding_distance

end weierstrass_curve_lattice_embedding

end entropy_decomposition_determinant
