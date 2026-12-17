module

public import Proofs.node_separation_polynomial
public import Proofs.iterative_submodule_telescoping
public import Proofs.submodule_height_error_bound
public import Proofs.block_matrix_kernel
public import Proofs.binomial_matrix_identities

@[expose] public section

noncomputable section

namespace spectral_character_approximation.arithmetic_geometry_heights.iterative_intersection_lifted_coefficients

open entropy_decomposition_determinant entropy_decomposition_determinant.matroid_structure_entropy_decomposition_determinant_3 entropy_decomposition_determinant.matrix_step_filtration_foundations Matrix Polynomial

variable {A : matroid_structure_entropy_decomposition_determinant_3} {k : ℕ} (F : labeled_edge_structure A k)

theorem prime_level_map_bound (ℓ : Nat.Primes) {b : ℕ} (hb : 1 ≤ b) (h_ceil_bound_13 : b ∣ 2 * F.pair_relation_def)
    {B : ℕ → integral_element_structure A.M} (hB : Antitone B) (hfin : ∀ i, (B i).bdd_above_condition) {t : ℕ} (ht : t < 2 * F.pair_relation_def / b) :
    (Z_F_property (A.pl ℓ).T ((A.stab_preserved_under ℓ (F.product_submodule_step_function_and_node_energy b B)).map F.interpolation_matrix) (fun s => eval_shift_matrix F b (s * b)) t).map
        (eval_shift_matrix F b (t * b)) ≤
      F.define_submodule_from_polynomial_map ℓ (B (2 * F.pair_relation_def - t * b)) b (2 * F.pair_relation_def - t * b) := by
  have hm : t * b + b ≤ 2 * F.pair_relation_def := by
    have h1 : t + 1 ≤ 2 * F.pair_relation_def / b := ht
    calc t * b + b = (t + 1) * b := by ring
      _ ≤ 2 * F.pair_relation_def / b * b := Nat.mul_le_mul_right _ h1
      _ ≤ 2 * F.pair_relation_def := Nat.div_mul_le_self _ _
  have h_weighted_sum_eq : indicator_matrix_lattice_bounds.diagonal_high_cutoff F (t * b) = 1 - indicator_matrix_lattice_bounds.diagonal_low_cutoff F (t * b) := by
    unfold indicator_matrix_lattice_bounds.diagonal_high_cutoff indicator_matrix_lattice_bounds.diagonal_low_cutoff
    rw [← Matrix.diagonal_one, Matrix.diagonal_sub]
    congr 1
    funext q
    split_ifs <;> omega
  have h_pow_bound_20 : (A.stab_preserved_under ℓ (F.product_submodule_step_function_and_node_energy b B) ⊓ matroid_structure_entropy_decomposition_determinant_4.Sub.preimage_2 (indicator_matrix_lattice_bounds.diagonal_low_cutoff F (t * b)) ⊥).map
      (indicator_matrix_lattice_bounds.diagonal_high_cutoff F (t * b)) =
      A.stab_preserved_under ℓ (F.product_submodule_step_function_and_node_energy b B) ⊓ matroid_structure_entropy_decomposition_determinant_4.Sub.preimage_2 (indicator_matrix_lattice_bounds.diagonal_low_cutoff F (t * b)) ⊥ := by
    letI : Module ℤ (A.pl ℓ).T.W := (A.pl ℓ).T.mod
    have key : ∀ y ∈ (A.stab_preserved_under ℓ (F.product_submodule_step_function_and_node_energy b B) ⊓ matroid_structure_entropy_decomposition_determinant_4.Sub.preimage_2 (indicator_matrix_lattice_bounds.diagonal_low_cutoff F (t * b)) ⊥).1,
        base_tag_true (A.pl ℓ).T.W (indicator_matrix_lattice_bounds.diagonal_high_cutoff F (t * b)) y = y := by
      intro y hy
      have h0 := matroid_structure_entropy_decomposition_determinant_4.Sub.mem_preimage_iff_x.1 (matroid_structure_entropy_decomposition_determinant_4.Sub.le_iff_forall_b_le.1 inf_le_right hy)
      simp only [matroid_structure_entropy_decomposition_determinant_4.Sub.sub_bot_coe, Submodule.mem_bot] at h0
      rw [h_weighted_sum_eq, matrix_vec_mul_sub, matrix_vec_mul_one, h0, sub_zero]
    ext x
    rw [matroid_structure_entropy_decomposition_determinant_4.Sub.mem_map_iff_exists]
    constructor
    · rintro ⟨y, hy, rfl⟩
      rw [key y hy]; exact hy
    · intro hx
      exact ⟨x, hx, key x hx⟩
  calc _ ≤ ((A.stab_preserved_under ℓ (F.product_submodule_step_function_and_node_energy b B) ⊓ matroid_structure_entropy_decomposition_determinant_4.Sub.preimage_2 (indicator_matrix_lattice_bounds.diagonal_low_cutoff F (t * b)) ⊥).map F.interpolation_matrix).map
          (eval_shift_matrix F b (t * b)) :=
        matroid_structure_entropy_decomposition_determinant_4.Sub.sub_map_mono _ (indicator_matrix_lattice_bounds.lattice_bound_via_antitone F ℓ hb h_ceil_bound_13 hB hfin ht)
    _ = (A.stab_preserved_under ℓ (F.product_submodule_step_function_and_node_energy b B) ⊓ matroid_structure_entropy_decomposition_determinant_4.Sub.preimage_2 (indicator_matrix_lattice_bounds.diagonal_low_cutoff F (t * b)) ⊥).map
          (indicator_matrix_lattice_bounds.polynomial_coefficient_matrix_indicator_matrix_lattice_bounds F b (t * b)) := by
        conv_lhs => rw [← h_pow_bound_20]
        rw [matroid_structure_entropy_decomposition_determinant_4.Sub.sub_map_map_comp, matroid_structure_entropy_decomposition_determinant_4.Sub.sub_map_map_comp,
          indicator_matrix_lattice_bounds.product_identity_for_F F hm]
    _ ≤ _ := indicator_matrix_lattice_bounds.lattice_bound_via_matrix_map F ℓ hb h_ceil_bound_13 hB hfin ht

end spectral_character_approximation.arithmetic_geometry_heights.iterative_intersection_lifted_coefficients
