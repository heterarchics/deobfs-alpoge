module
public import Proofs.galois_lattice_correspondence

namespace entropy_decomposition_determinant.structure_equiv_lift
end entropy_decomposition_determinant.structure_equiv_lift
open entropy_decomposition_determinant.structure_equiv_lift

@[expose] public section

noncomputable section
open scoped BigOperators NumberField Kronecker
namespace additive_combinatorics_sieve.Field
open entropy_decomposition_determinant

section section_block_4
variable {L : Type} [Field L] [Algebra ℚ L] {D : Type} [Fintype D] [DecidableEq D] (b : Module.Basis D ℚ L)

omit [DecidableEq D] in
theorem repr_galois_action_matrix (σ : L ≃ₐ[ℚ] L) (x : L) (a : D) :
    b.repr (σ x) a = ∑ c, galois_action_matrix_field_valuation_galois b σ a c * b.repr x c := by
  conv_lhs => rw [← b.sum_repr x]
  simp only [map_sum, map_smul, Finsupp.coe_finsetSum, Finset.sum_apply, Finsupp.smul_apply, smul_eq_mul]
  exact Finset.sum_congr rfl fun c _ => mul_comm _ _

omit [DecidableEq D] in
theorem repr_product_formula (y z : L) (a : D) : b.repr (y * z) a = ∑ c, b.repr (y * b c) a * b.repr z c := by
  conv_lhs => rw [← b.sum_repr z]
  simp only [Finset.mul_sum, mul_smul_comm, map_sum, map_smul, Finsupp.coe_finsetSum, Finset.sum_apply,
    Finsupp.smul_apply, smul_eq_mul]
  exact Finset.sum_congr rfl fun c _ => mul_comm _ _

omit [Fintype D] in
theorem repr_matrix_identity : galois_action_matrix_field_valuation_galois b (1 : L ≃ₐ[ℚ] L) = 1 := by
  ext a c
  simp [galois_action_matrix_field_valuation_galois, Matrix.one_apply, Finsupp.single_apply, eq_comm]

omit [DecidableEq D] in
theorem repr_matrix_multiplicative (σ τ : L ≃ₐ[ℚ] L) : galois_action_matrix_field_valuation_galois b (σ * τ) = galois_action_matrix_field_valuation_galois b σ * galois_action_matrix_field_valuation_galois b τ := by
  ext a c
  rw [Matrix.mul_apply]
  exact repr_galois_action_matrix b σ (τ (b c)) a

variable {κ κ' : Type} [Fintype κ] [Fintype κ'] [DecidableEq κ] [DecidableEq κ']

omit [Fintype D] [Fintype κ] in
theorem tensor_repr_identity_is_identity : (1 : Matrix κ κ ℚ) ⊗ₖ galois_action_matrix_field_valuation_galois b (1 : L ≃ₐ[ℚ] L) = 1 := by
  rw [repr_matrix_identity, Matrix.one_kronecker_one]

omit [DecidableEq D] in
theorem tensor_galois_action_mul (σ τ : L ≃ₐ[ℚ] L) :
    (1 : Matrix κ κ ℚ) ⊗ₖ galois_action_matrix_field_valuation_galois b (σ * τ) =
      ((1 : Matrix κ κ ℚ) ⊗ₖ galois_action_matrix_field_valuation_galois b σ) * ((1 : Matrix κ κ ℚ) ⊗ₖ galois_action_matrix_field_valuation_galois b τ) := by
  rw [repr_matrix_multiplicative, ← Matrix.mul_kronecker_mul, Matrix.one_mul]

theorem tensor_galois_action_inv_right (σ : L ≃ₐ[ℚ] L) :
    ((1 : Matrix κ κ ℚ) ⊗ₖ galois_action_matrix_field_valuation_galois b σ) * ((1 : Matrix κ κ ℚ) ⊗ₖ galois_action_matrix_field_valuation_galois b σ⁻¹) = 1 := by
  rw [← tensor_galois_action_mul, mul_inv_cancel, tensor_repr_identity_is_identity]

theorem tensor_galois_action_inv_left (σ : L ≃ₐ[ℚ] L) :
    ((1 : Matrix κ κ ℚ) ⊗ₖ galois_action_matrix_field_valuation_galois b σ⁻¹) * ((1 : Matrix κ κ ℚ) ⊗ₖ galois_action_matrix_field_valuation_galois b σ) = 1 := by
  rw [← tensor_galois_action_mul, inv_mul_cancel, tensor_repr_identity_is_identity]

omit [DecidableEq D] in
theorem tensor_galois_action_commute_map (σ : L ≃ₐ[ℚ] L) (t : Matrix κ' κ L) :
    ((1 : Matrix κ' κ' ℚ) ⊗ₖ galois_action_matrix_field_valuation_galois b σ) * at_4 b t = at_4 b (t.map σ) * ((1 : Matrix κ κ ℚ) ⊗ₖ galois_action_matrix_field_valuation_galois b σ) := by
  ext ⟨k, a⟩ ⟨i, c⟩
  rw [Matrix.mul_apply, Matrix.mul_apply, Fintype.sum_prod_type, Fintype.sum_prod_type]
  simp only [Matrix.kroneckerMap_apply, Matrix.one_apply, ite_mul, one_mul, zero_mul, mul_ite, mul_zero,
    Finset.sum_ite_irrel, Finset.sum_const_zero, Finset.sum_ite_eq, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  simp only [at_4, Matrix.map_apply]
  rw [← repr_galois_action_matrix, map_mul, repr_product_formula]
  rfl

omit [Fintype κ] in
theorem scalar_identity_map_galois (σ : L ≃ₐ[ℚ] L) (a : L) :
    (((σ⁻¹ : L ≃ₐ[ℚ] L) a) • (1 : Matrix κ κ L)).map σ = a • (1 : Matrix κ κ L) := by
  ext i j
  by_cases hij : i = j <;> simp [hij]

end section_block_4

section integral_generator_norm
variable {L : Type} [Field L] [Algebra ℚ L] {D : Type} [Fintype D] [DecidableEq D] (b : Module.Basis D ℚ L)
  {κ : Type} [Fintype κ] [DecidableEq κ]

theorem submodule_map_eq_comap_inverse {M : matroid_structure_entropy_decomposition_determinant_4.{0} ℚ} (σ : L ≃ₐ[ℚ] L) (X : M.Sub (κ × D)) :
    X.map ((1 : Matrix κ κ ℚ) ⊗ₖ galois_action_matrix_field_valuation_galois b σ) = X.preimage_2 ((1 : Matrix κ κ ℚ) ⊗ₖ galois_action_matrix_field_valuation_galois b σ⁻¹) :=
  matroid_structure_entropy_decomposition_determinant_4.Sub.sub_map_eq_comap_of_inverse_submodule_lattice_operations_3 (tensor_galois_action_inv_right b σ) (tensor_galois_action_inv_left b σ) X

theorem dimension_invariant_under_galois_map {M : finite_strict_complete_distance.{0} ℚ} (σ : L ≃ₐ[ℚ] L) (X : M.Sub (κ × D)) :
    finite_strict_complete_distance.theta_log_map (X.map ((1 : Matrix κ κ ℚ) ⊗ₖ galois_action_matrix_field_valuation_galois b σ)) = finite_strict_complete_distance.theta_log_map X := by
  have h0 : (⊥ : M.Sub (κ × D)).preimage_2 ((1 : Matrix κ κ ℚ) ⊗ₖ galois_action_matrix_field_valuation_galois b σ) = ⊥ := by
    rw [← matroid_structure_entropy_decomposition_determinant_4.Sub.sub_map_eq_comap_of_inverse_submodule_lattice_operations_3 (tensor_galois_action_inv_left b σ) (tensor_galois_action_inv_right b σ), matroid_structure_entropy_decomposition_determinant_4.Sub.sub_map_bot_submodule_lattice_operations_3]
  rw [finite_strict_complete_distance.rank_map_decomposition ((1 : Matrix κ κ ℚ) ⊗ₖ galois_action_matrix_field_valuation_galois b σ) X, h0, inf_bot_eq, finite_strict_complete_distance.rank_bot_zero, add_zero]

end integral_generator_norm

theorem filter_extension_data.exists_preimage_under_galois_map {L : Type} [Field L] [NumberField L] {D : Type} [Fintype D] [DecidableEq D]
    {b : Module.Basis D ℚ L} {A : matroid_structure_entropy_decomposition_determinant_3} (proj_omega_action : filter_extension_data L b A) (σ : L ≃ₐ[ℚ] L) {κ : Type} [Fintype κ]
    [DecidableEq κ] (S : proj_omega_action.W.M.Sub κ) :
    ∃ S', proj_omega_action.e κ S' = (proj_omega_action.e κ S).map ((1 : Matrix κ κ ℚ) ⊗ₖ galois_action_matrix_field_valuation_galois b σ) := by
  refine proj_omega_action.filter_ext_surj _ ?_
  intro a
  calc ((proj_omega_action.e κ S).map ((1 : Matrix κ κ ℚ) ⊗ₖ galois_action_matrix_field_valuation_galois b σ)).map (at_4 b (a • (1 : Matrix κ κ L)))
      = ((proj_omega_action.e κ S).map (at_4 b (((σ⁻¹ : L ≃ₐ[ℚ] L) a) • (1 : Matrix κ κ L)))).map ((1 : Matrix κ κ ℚ) ⊗ₖ galois_action_matrix_field_valuation_galois b σ) := by
        rw [matroid_structure_entropy_decomposition_determinant_4.Sub.sub_map_map_comp, matroid_structure_entropy_decomposition_determinant_4.Sub.sub_map_map_comp, tensor_galois_action_commute_map, scalar_identity_map_galois]
    _ ≤ (proj_omega_action.e κ S).map ((1 : Matrix κ κ ℚ) ⊗ₖ galois_action_matrix_field_valuation_galois b σ) := matroid_structure_entropy_decomposition_determinant_4.Sub.sub_map_mono _ (proj_omega_action.e_map_scalar_matrix_le S _)

namespace Ext
variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] (h : Ext L) {κ κ' : Type} [Fintype κ]
  [Fintype κ'] [DecidableEq κ]

theorem galois_submodule_action_identity (S : h.W.M.Sub κ) : h.p_adic_main_theorem 1 κ S = S :=
  h.e_inj κ (by rw [h.ext_automorphism_action, tensor_repr_identity_is_identity, matroid_structure_entropy_decomposition_determinant_4.Sub.map_one_eq_self])

theorem galois_submodule_action_mul (σ τ : L ≃ₐ[ℚ] L) (S : h.W.M.Sub κ) : h.p_adic_main_theorem (σ * τ) κ S = h.p_adic_main_theorem σ κ (h.p_adic_main_theorem τ κ S) :=
  h.e_inj κ (by simp only [h.ext_automorphism_action, tensor_galois_action_mul, matroid_structure_entropy_decomposition_determinant_4.Sub.sub_map_map_comp])

theorem galois_submodule_action_sup (σ : L ≃ₐ[ℚ] L) (S S' : h.W.M.Sub κ) : h.p_adic_main_theorem σ κ (S ⊔ S') = h.p_adic_main_theorem σ κ S ⊔ h.p_adic_main_theorem σ κ S' :=
  h.e_inj κ (by simp only [h.ext_automorphism_action, map_sup, matroid_structure_entropy_decomposition_determinant_4.Sub.l_modular_identity])

theorem galois_submodule_action_inf (σ : L ≃ₐ[ℚ] L) (S S' : h.W.M.Sub κ) : h.p_adic_main_theorem σ κ (S ⊓ S') = h.p_adic_main_theorem σ κ S ⊓ h.p_adic_main_theorem σ κ S' :=
  h.e_inj κ (by simp only [h.ext_automorphism_action, map_inf, submodule_map_eq_comap_inverse, matroid_structure_entropy_decomposition_determinant_4.Sub.sub_comap_inf])

theorem galois_submodule_action_monotone (σ : L ≃ₐ[ℚ] L) {S S' : h.W.M.Sub κ} (hS : S ≤ S') : h.p_adic_main_theorem σ κ S ≤ h.p_adic_main_theorem σ κ S' := by
  have hsup := h.galois_submodule_action_sup σ S S'
  rw [sup_eq_right.mpr hS] at hsup
  exact sup_eq_right.mp hsup.symm

theorem galois_submodule_action_dim_preserved (σ : L ≃ₐ[ℚ] L) (S : h.W.M.Sub κ) : finite_strict_complete_distance.theta_log_map (h.p_adic_main_theorem σ κ S) = finite_strict_complete_distance.theta_log_map S := by
  have hD : (Fintype.card h.D : ℝ) ≠ 0 := by
    have := h.b.index_nonempty
    exact_mod_cast Fintype.card_ne_zero
  apply mul_left_cancel₀ hD
  rw [← h.log_cubed_map, ← h.log_cubed_map, h.ext_automorphism_action, dimension_invariant_under_galois_map]

theorem galois_submodule_action_commutes_group_action (σ : L ≃ₐ[ℚ] L) (g : exists_renaming_subgroup pair_index_type_entropy_decomposition_determinant) (S : h.W.M.Sub κ) :
    h.p_adic_main_theorem σ κ ((h.W.act.hom g).app κ S) = (h.W.act.hom g).app κ (h.p_adic_main_theorem σ κ S) :=
  h.e_inj κ (by simp only [h.ext_automorphism_action, h.equiv_invariant_under_linear_map, matroid_structure_entropy_decomposition_determinant_4.Hom.eval_map_commutes_group_action_estimates])

end Ext

end additive_combinatorics_sieve.Field
