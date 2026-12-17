module
public import Proofs.field_height_decomposition
public import Proofs.step_function_bound
public import Proofs.basis_change_sup_decomp
public import Proofs.matrix_map_height
public import Proofs.submodule_map_properties
public import Proofs.height_limit_bound
public import Proofs.lattice_eval_orthogonal

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal ENNReal
namespace additive_combinatorics_sieve.Field.height_step_function
open entropy_decomposition_determinant normed_smul_metric_space katet_metric_space probabilistic_independence_bounds

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] (h : masking_structure L)

namespace submodularity_inequalities

theorem submodular_inequality_on_height_functions (ν : h.geometric_data) (p : place_type_measure_minkowski_constructions L) {S S' : h.W.M.Sub Unit} (hS : h.W.sub_module_closure_inductive S) (hS' : h.W.sub_module_closure_inductive S') :
    (h.pair_equiv_fin_mul p).T.limit_under_at_top_def ((h.pair_equiv_fin_mul p).stab_preserved_under S) (ν.n p).pt.1 + (h.pair_equiv_fin_mul p).T.limit_under_at_top_def ((h.pair_equiv_fin_mul p).stab_preserved_under S') (ν.n p).pt.1 -
        ((h.block_diagonal_matrix_house_bound_infrastructure p).prime_join_defect S S').toReal ≤
      (h.pair_equiv_fin_mul p).T.limit_under_at_top_def ((h.pair_equiv_fin_mul p).stab_preserved_under (S ⊔ S')) (ν.n p).pt.1 +
        (h.pair_equiv_fin_mul p).T.limit_under_at_top_def ((h.pair_equiv_fin_mul p).stab_preserved_under (S ⊓ S')) (ν.n p).pt.1 := by
  have hfin := basis_change_and_sup_decomposition.sub_valuation_finite h S S' hS hS' p
  have third_component_5 : (h.pair_equiv_fin_mul p).stab_preserved_under (S ⊓ S') = (h.pair_equiv_fin_mul p).stab_preserved_under S ⊓ (h.pair_equiv_fin_mul p).stab_preserved_under S' := (h.block_diagonal_matrix_house_bound_infrastructure p).submodule_map_inf S S'
  rw [third_component_5]
  exact ring_like_structure_on_relation.height_submodular_inequality_shift_lift_convexity ((h.block_diagonal_matrix_house_bound_infrastructure p).approx_dual_basis S).1 ((h.block_diagonal_matrix_house_bound_infrastructure p).approx_dual_basis S').1 ((h.block_diagonal_matrix_house_bound_infrastructure p).approx_dual_basis (S ⊔ S')).1
    (sup_le ((h.block_diagonal_matrix_house_bound_infrastructure p).stab_preserved_under.mono le_sup_left) ((h.block_diagonal_matrix_house_bound_infrastructure p).stab_preserved_under.mono le_sup_right)) hfin (ν.n p).pt.2

theorem valuation_submodularity_bound (p : place_type_measure_minkowski_constructions L) {S S' : h.W.M.Sub Unit} (hS : h.W.sub_module_closure_inductive S) (hS' : h.W.sub_module_closure_inductive S') :
    val ((h.res p).red (S ⊔ S')) - val ((h.res p).red S ⊔ (h.res p).red S') ≤
      ((h.block_diagonal_matrix_house_bound_infrastructure p).prime_join_defect S S').toReal := by
  have hA1 : (h.res p).red S ⊔ (h.res p).red S' ≤ (h.res p).red (S ⊔ S') :=
    sup_le ((h.res p).red.mono le_sup_left) ((h.res p).red.mono le_sup_right)
  have hc := (h.res p).matrix_sub_property_2 (tocomputable_with_exp_bound (Matrix.fromCols (1 : Matrix Unit Unit ℤ) 1)) (S.sum_submodule S')
  rw [basis_change_and_sup_decomposition.toF_to_from_cols_one, basis_change_and_sup_decomposition.map_sup_from_cols_one, (h.res p).image_respects_direct_sum_inclusion,
    basis_change_and_sup_decomposition.to_map_ring_hom, basis_change_and_sup_decomposition.map_sup_from_cols_one, ← basis_change_and_sup_decomposition.basis_equiv_sup_via_to] at hc
  have ht := ENNReal.toReal_mono (basis_change_and_sup_decomposition.sub_valuation_finite h S S' hS hS' p) hc
  rw [finite_strict_complete_distance.rel_toReal_eq_rel] at ht
  unfold valued_lattice.rel at ht
  rw [inf_eq_right.2 hA1] at ht
  exact ht

theorem step_function_submodularity_inequality (p : place_type_measure_minkowski_constructions L) (u : (h.A.res p.1.P).M.F) (lo : ℝ) (hlo : u.step lo = ⊤)
    (hhi : ∀ a, lo + 1 < a → u.step a = ⊥) {S S' : h.W.M.Sub Unit} (hS : h.W.sub_module_closure_inductive S) (hS' : h.W.sub_module_closure_inductive S') :
    inner_product_form (step_function_structure_entropy_decomposition_determinant.of_submodule ((h.res p).red S)) u + inner_product_form (step_function_structure_entropy_decomposition_determinant.of_submodule ((h.res p).red S')) u - ((h.block_diagonal_matrix_house_bound_infrastructure p).prime_join_defect S S').toReal ≤
      inner_product_form (step_function_structure_entropy_decomposition_determinant.of_submodule ((h.res p).red (S ⊔ S'))) u + inner_product_form (step_function_structure_entropy_decomposition_determinant.of_submodule ((h.res p).red (S ⊓ S'))) u := by
  have hA1 : (h.res p).red S ⊔ (h.res p).red S' ≤ (h.res p).red (S ⊔ S') :=
    sup_le ((h.res p).red.mono le_sup_left) ((h.res p).red.mono le_sup_right)
  have hA2 : (h.res p).red (S ⊓ S') ≤ (h.res p).red S ⊓ (h.res p).red S' :=
    le_inf ((h.res p).red.mono inf_le_left) ((h.res p).red.mono inf_le_right)
  obtain ⟨one_le_I_one, -⟩ := step_function_val_difference_bound u (lo := lo) (hi := lo + 1) (by linarith) hlo hhi hA1
  obtain ⟨-, three_le_two_pow_I_one⟩ := step_function_val_difference_bound u (lo := lo) (hi := lo + 1) (by linarith) hlo hhi hA2
  have char_coeff_map_range := step_function_structure_entropy_decomposition_determinant.submodular_inequality_dual_step_coupling_integrals u ((h.res p).red S) ((h.res p).red S')
  have m1 := valued_lattice.val_add_modular ((h.res p).red S) ((h.res p).red S')
  have double_poly_map : val ((h.res p).red (S ⊔ S')) + val ((h.res p).red (S ⊓ S')) =
      val ((h.res p).red S) + val ((h.res p).red S') := by
    simp only [finite_strict_complete_distance.val_unfold, (h.res p).preserves_lattice_configuration_box_element]
    exact finite_strict_complete_distance.rank_modular_law_matroid_filtration_valuation S S'
  have hγ := valuation_submodularity_bound h p hS hS'
  have hd : val ((h.res p).red S ⊓ (h.res p).red S') - val ((h.res p).red (S ⊓ S')) =
      val ((h.res p).red (S ⊔ S')) - val ((h.res p).red S ⊔ (h.res p).red S') := by linarith
  rw [hd] at three_le_two_pow_I_one
  have e : (lo + 1) * (val ((h.res p).red (S ⊔ S')) - val ((h.res p).red S ⊔ (h.res p).red S')) =
      lo * (val ((h.res p).red (S ⊔ S')) - val ((h.res p).red S ⊔ (h.res p).red S')) +
        (val ((h.res p).red (S ⊔ S')) - val ((h.res p).red S ⊔ (h.res p).red S')) := by ring
  linarith

end submodularity_inequalities

theorem aggregated_submodularity_inequality (ν : h.geometric_data) (s : Finset (place_type_measure_minkowski_constructions L)) (u : ∀ p : place_type_measure_minkowski_constructions L, (h.A.res p.1.P).M.F)
    (hs : ∀ p ∈ s, ∀ q ∈ ν.supp, p.1.P ≠ q.1.P) (lo : place_type_measure_minkowski_constructions L → ℝ)
    (hlo : ∀ p, (u p).step (lo p) = ⊤) (hhi : ∀ p a, lo p + 1 < a → (u p).step a = ⊥)
    (h_sieve_weight_2 : ∀ p, (u p).step_mean = 0) {S S' : h.W.M.Sub Unit} (hS : h.W.sub_module_closure_inductive S) (hS' : h.W.sub_module_closure_inductive S') :
    Z_F_family h ν s u S + Z_F_family h ν s u S' - 4 ≤ Z_F_family h ν s u (S ⊔ S') + Z_F_family h ν s u (S ⊓ S') := by
  classical
  have hw : ∀ p : place_type_measure_minkowski_constructions L, 0 ≤ h.normalized_log_norm_field_ext_galois_submodule p := fun p => by
    show 0 ≤ Real.log (p.1.P : ℕ) / Fintype.card h.D
    exact div_nonneg (Real.log_nonneg (by exact_mod_cast p.1.P.2.one_lt.le)) (Nat.cast_nonneg _)
  have hdisj : Disjoint ν.supp s := by
    rw [Finset.disjoint_left]
    intro p hp hps
    exact hs p hps p hp rfl
  have total_coeff_degree := masking_structure.height_sublattice_sum_inequality_general h S S' hS hS' (ν.supp ∪ s)
  rw [Finset.sum_union hdisj] at total_coeff_degree
  simp only [Fintype.card_unit, Nat.cast_one, mul_one] at total_coeff_degree
  have h1 : ∑ p ∈ ν.supp, (h.normalized_log_norm_field_ext_galois_submodule p * (h.pair_equiv_fin_mul p).T.limit_under_at_top_def ((h.pair_equiv_fin_mul p).stab_preserved_under S) (ν.n p).pt.1 +
        h.normalized_log_norm_field_ext_galois_submodule p * (h.pair_equiv_fin_mul p).T.limit_under_at_top_def ((h.pair_equiv_fin_mul p).stab_preserved_under S') (ν.n p).pt.1) ≤
      ∑ p ∈ ν.supp, (h.normalized_log_norm_field_ext_galois_submodule p * (h.pair_equiv_fin_mul p).T.limit_under_at_top_def ((h.pair_equiv_fin_mul p).stab_preserved_under (S ⊔ S')) (ν.n p).pt.1 +
        h.normalized_log_norm_field_ext_galois_submodule p * (h.pair_equiv_fin_mul p).T.limit_under_at_top_def ((h.pair_equiv_fin_mul p).stab_preserved_under (S ⊓ S')) (ν.n p).pt.1 +
        h.normalized_log_norm_field_ext_galois_submodule p * ((h.block_diagonal_matrix_house_bound_infrastructure p).prime_join_defect S S').toReal) := by
    refine Finset.sum_le_sum fun p _ => ?_
    have k := mul_le_mul_of_nonneg_left (submodularity_inequalities.submodular_inequality_on_height_functions h ν p hS hS') (hw p)
    simp only [mul_add, mul_sub] at k
    linarith
  have h2 : ∑ p ∈ s, (h.normalized_log_norm_field_ext_galois_submodule p * inner_product_form (step_function_structure_entropy_decomposition_determinant.of_submodule ((h.res p).red S)) (u p) +
        h.normalized_log_norm_field_ext_galois_submodule p * inner_product_form (step_function_structure_entropy_decomposition_determinant.of_submodule ((h.res p).red S')) (u p)) ≤
      ∑ p ∈ s, (h.normalized_log_norm_field_ext_galois_submodule p * inner_product_form (step_function_structure_entropy_decomposition_determinant.of_submodule ((h.res p).red (S ⊔ S'))) (u p) +
        h.normalized_log_norm_field_ext_galois_submodule p * inner_product_form (step_function_structure_entropy_decomposition_determinant.of_submodule ((h.res p).red (S ⊓ S'))) (u p) +
        h.normalized_log_norm_field_ext_galois_submodule p * ((h.block_diagonal_matrix_house_bound_infrastructure p).prime_join_defect S S').toReal) := by
    refine Finset.sum_le_sum fun p _ => ?_
    have k := mul_le_mul_of_nonneg_left (submodularity_inequalities.step_function_submodularity_inequality h p (u p) (lo p) (hlo p) (hhi p) hS hS') (hw p)
    simp only [mul_add, mul_sub] at k
    linarith
  simp only [Finset.sum_add_distrib] at h1 h2
  unfold Z_F_family
  linarith

end additive_combinatorics_sieve.Field.height_step_function
