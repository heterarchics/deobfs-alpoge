module
public import Proofs.field_height_decomposition
import Proofs.matroid_field_bridge
import Proofs.continuous_lub_selection
import Proofs.height_limit_bound
import Proofs.lattice_measure_bounds
import Proofs.step_function_integration
import Proofs.sign_function_integral
import Proofs.step_function_operations

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace additive_combinatorics_sieve.Field.height_step_function
open entropy_decomposition_determinant normed_smul_metric_space katet_metric_space probabilistic_independence_bounds

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] (h : masking_structure L)

theorem integral_step_formula (ν : h.geometric_data) (s : Finset (place_type_measure_minkowski_constructions L)) (u : ∀ p : place_type_measure_minkowski_constructions L, (h.A.res p.1.P).M.F)
    (h_sieve_weight_2 : ∀ p, (u p).step_mean = 0) {y : h.W.M.F} (hy : h.finite_step_range_condition y) :
    ∫ a, Z_F_family h ν s u (y.step a) = -h.corrected_integral_def ν y + ∑ p ∈ s, h.normalized_log_norm_field_ext_galois_submodule p * inner_product_form (h.field_map p y) (u p) := by
  classical
  have hfin := hy.1
  have hb : ∀ p, Integrable fun a =>
      (h.pair_equiv_fin_mul p).T.limit_under_at_top_def ((h.pair_equiv_fin_mul p).stab_preserved_under (y.step a)) (ν.n p).pt.1 := fun p =>
    step_function_structure_entropy_decomposition_determinant.step_function_character_composition_integrable hfin (fun S => (h.pair_equiv_fin_mul p).T.limit_under_at_top_def ((h.pair_equiv_fin_mul p).stab_preserved_under S) (ν.n p).pt.1)
      (by rw [theory_with_continuous_lub.bot_eq_bot]; exact ring_like_structure_on_relation.height_of_bot_is_zero (ν.n p).pt.2)
      (by rw [theory_with_continuous_lub.top_equals_T_o, ring_like_structure_on_relation.pure_filter_structure.equals_on_l_elements (ν.n p).pt.2]; exact ν.lub_value p)
  have reduce_polynomial_identity_to_S : ∀ p a, (h.field_map p y).step a = (h.res p).red (y.step a) := fun p a => by
    simp [masking_structure.field_map, reduction_data_field_valuation_galois.field_map, step_function_structure_entropy_decomposition_determinant.map_step_eq_apply]
  have hip : ∀ p, Integrable fun a => inner_product_form (step_function_structure_entropy_decomposition_determinant.of_submodule ((h.res p).red (y.step a))) (u p) := fun p => by
    simpa [reduce_polynomial_identity_to_S, h_sieve_weight_2] using step_function_structure_entropy_decomposition_determinant.inner_product_step_integrable (h.field_map p y) (u p)
  have h_inner_eq_integral : ∀ p, inner_product_form (h.field_map p y) (u p) = ∫ a, inner_product_form (step_function_structure_entropy_decomposition_determinant.of_submodule ((h.res p).red (y.step a))) (u p) :=
    fun p => by rw [step_function_structure_entropy_decomposition_determinant.pairing_integral_formula_orthogonal_pair_lattice_steps]; simp [reduce_polynomial_identity_to_S, h_sieve_weight_2]
  have rank_composition_eq : ∀ p, (h.pair_equiv_fin_mul p).b y (ν.n p) =
      ∫ a, (h.pair_equiv_fin_mul p).T.limit_under_at_top_def ((h.pair_equiv_fin_mul p).stab_preserved_under (y.step a)) (ν.n p).pt.1 :=
    fun p => (h.pair_equiv_fin_mul p).b_as_integral_over_steps y hfin _ (ν.lub_value p)
  have hd := Ext.valid_implies_integrable_step h.toExt hy
  have hB := integrable_finset_sum ν.supp fun p _ => (hb p).const_mul (h.normalized_log_norm_field_ext_galois_submodule p)
  have hI := integrable_finset_sum s fun p _ => (hip p).const_mul (h.normalized_log_norm_field_ext_galois_submodule p)
  have d_le_b : Integrable fun a => h.normalized_degree (y.step a) +
      ∑ p ∈ ν.supp, h.normalized_log_norm_field_ext_galois_submodule p * (h.pair_equiv_fin_mul p).T.limit_under_at_top_def ((h.pair_equiv_fin_mul p).stab_preserved_under (y.step a)) (ν.n p).pt.1 :=
    hd.add hB
  simp only [Z_F_family]
  rw [integral_add d_le_b hI, integral_add hd hB,
    integral_finset_sum _ fun p _ => (hb p).const_mul (h.normalized_log_norm_field_ext_galois_submodule p),
    integral_finset_sum _ fun p _ => (hip p).const_mul (h.normalized_log_norm_field_ext_galois_submodule p)]
  simp only [integral_const_mul, ← rank_composition_eq, ← h_inner_eq_integral, masking_structure.corrected_integral_def, Ext.rat_integral_def]
  ring

end additive_combinatorics_sieve.Field.height_step_function
