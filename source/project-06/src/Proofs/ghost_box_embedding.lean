module

public import Proofs.box_encoding_distance

@[expose] public section

open Finset

namespace entropy_decomposition_determinant

namespace weierstrass_curve_lattice_embedding

namespace box_encoding_distance

variable {g κ h s : ℕ}

def scaled_gamma_def (e : joint_entropy_with_auxiliary g) : ℤ × ℤ :=
  (2 * (e.2.1 : ℕ) + 2 * (e.2.2 : ℕ) + 1,
    if e.1 = 0 then 2 * (e.2.1 : ℕ) - 2 * (e.2.2 : ℕ) - 1 else 2 * (e.2.2 : ℕ) + 1 - 2 * (e.2.1 : ℕ))

def lift_to_extended_index (e : weighted_family κ) : ℤ × ℤ :=
  ((if e.2.1 then κ else 0 : ℕ) + (e.2.2 : ℕ),
    if e.1 = 0 then (if e.2.1 then κ else 0 : ℕ) - (e.2.2 : ℕ) - 1 else (e.2.2 : ℕ) - (if e.2.1 then κ else 0 : ℕ))

def canonical_chain (κ : ℕ) : Finset (ℤ × ℤ) := Icc (-(2 * κ), -(2 * κ)) (2 * κ, 2 * κ)

theorem ghost_box_membership_iff {p : ℤ × ℤ} :
    p ∈ canonical_chain κ ↔ (-(2 * κ) ≤ p.1 ∧ -(2 * κ) ≤ p.2) ∧ p.1 ≤ 2 * κ ∧ p.2 ≤ 2 * κ := by
  simp only [canonical_chain, mem_Icc, Prod.le_def]

theorem ghost_box_diameter_bound {p q : ℤ × ℤ} (hp : p ∈ canonical_chain κ) (hq : q ∈ canonical_chain κ) :
    dist (eval_sparse_power_series p) (eval_sparse_power_series q) ≤ 4 * κ := by
  rw [ghost_box_membership_iff] at hp hq
  have := distance_bound_by_m (p := p) (q := q) (m := 4 * κ) (abs_le.2 (by omega)) (abs_le.2 (by omega))
  exact_mod_cast this

theorem ghost_pair_in_box (e : weighted_family κ) : lift_to_extended_index e ∈ canonical_chain κ := by
  have := e.2.2.2
  simp only [ghost_box_membership_iff, lift_to_extended_index]
  split_ifs <;> omega

theorem ghost_pair_boolean_flip_distance (i : Fin 2) (j : Fin κ) : dist (eval_sparse_power_series (lift_to_extended_index (i, true, j))) (eval_sparse_power_series (lift_to_extended_index (i, false, j))) = κ := by
  refine distance_equals_m ?_ ?_
  · simp [lift_to_extended_index]
  · simp only [lift_to_extended_index, ite_true, Bool.false_eq_true, ite_false]
    split_ifs
    · rw [abs_of_nonneg] <;> omega
    · rw [abs_of_nonpos] <;> omega

theorem box_element_membership (hs : s < h) (e : joint_entropy_with_auxiliary (κ * h)) : box h s (scaled_gamma_def e) ∈ canonical_chain κ := by
  have hh : 0 < h := by omega
  have ha : ((e.2.1 : ℕ) : ℤ) < κ * h + 1 := by exact_mod_cast e.2.1.2
  have hb : ((e.2.2 : ℕ) : ℤ) < κ * h := by exact_mod_cast e.2.2.2
  have e₁ : (-(2 * κ) : ℤ) * h = -(2 * (κ * h)) := by ring
  have e₂ : (2 * κ : ℤ) * h = 2 * (κ * h) := by ring
  rw [ghost_box_membership_iff]
  refine ⟨⟨box_coordinate_lower_bound hh ?_, box_coordinate_lower_bound hh ?_⟩, box_coordinate_upper_bound hs ?_, box_coordinate_upper_bound hs ?_⟩ <;> simp only [scaled_gamma_def, e₁, e₂]
  · omega
  · split_ifs <;> omega
  · omega
  · split_ifs <;> omega

theorem floor_bound_near_m (hs : s < h) {t m : ℤ} (h₁ : 2 * (m * h) ≤ t) (h₂ : t ≤ 2 * (m * h + h)) :
    |build_triple h s t - m| ≤ 1 := by
  have ideal_restriction_norm_bound : m ≤ build_triple h s t := box_coordinate_lower_bound (by omega) h₁
  have bound_monotone_exponent : build_triple h s t ≤ m + 1 := box_coordinate_upper_bound hs (by rwa [add_one_mul])
  exact abs_le.2 (by omega)

theorem dist_box_vs_direct_le_one (hs : s < h) (e : weighted_family (κ * h)) :
    dist (eval_sparse_power_series (box h s (scaled_gamma_def (contract_triple_to_pair e)))) (eval_sparse_power_series (lift_to_extended_index (edge_div_nat_map e))) ≤ 1 := by
  obtain ⟨i, c, j⟩ := e
  have hh : 0 < h := by omega
  have ideal_restriction_norm_bound : ((j / h : ℕ) : ℤ) * h ≤ (j : ℕ) := by exact_mod_cast Nat.div_mul_le_self j h
  have bound_monotone_exponent : ((j : ℕ) : ℤ) < (j / h : ℕ) * h + h := by exact_mod_cast Nat.lt_div_mul_add hh
  obtain ⟨a, h_int_exists, hbase⟩ : ∃ a : ℤ,
      scaled_gamma_def (contract_triple_to_pair (i, c, j)) = (2 * (a * h) + 2 * (j : ℕ) + 1,
        if i = 0 then 2 * (a * h) - 2 * (j : ℕ) - 1 else 2 * (j : ℕ) + 1 - 2 * (a * h)) ∧
      lift_to_extended_index (edge_div_nat_map (i, c, j)) = (a + (j / h : ℕ), if i = 0 then a - (j / h : ℕ) - 1 else (j / h : ℕ) - a) :=
    ⟨(if c then κ else 0 : ℕ), by cases c <;> simp [scaled_gamma_def, contract_triple_to_pair], rfl⟩
  have := distance_bound_by_m (p := box h s (scaled_gamma_def (contract_triple_to_pair (i, c, j)))) (q := lift_to_extended_index (edge_div_nat_map (i, c, j))) (m := 1)
    (floor_bound_near_m hs ?_ ?_) (floor_bound_near_m hs ?_ ?_)
  · exact_mod_cast this
  all_goals simp only [h_int_exists, hbase]
  · linarith
  · linarith
  · split_ifs <;> linarith
  · split_ifs <;> linarith

end box_encoding_distance

end weierstrass_curve_lattice_embedding

end entropy_decomposition_determinant
