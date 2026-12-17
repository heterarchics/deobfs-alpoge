module
public import Proofs.convex_lift_invariance
import all Proofs.convex_lift_invariance
import Proofs.zmod_reduction_lift
import Proofs.lift_interpolation_bounds

@[expose] public section
open scoped NNReal BigOperators
noncomputable section
namespace entropy_decomposition_determinant.module_map_teichmuller.canonical_submodule_pair
open normed_smul_metric_space katet_metric_space probabilistic_independence_bounds
variable {p : ℕ} [Fact p.Prime] {W : alg_closure_zmod_p_probabilistic_independence_bounds p}

open lift_reduction_interpolation in
theorem exists_b_join [W.IsDense] {D : dense_data_structure W} {η l : ℝ} (h : probabilistic_independence_bounds.valid_params_probabilistic_independence_bounds p η l)
    (T : iterative_sequence_structure D η l) (n : ℕ) :
    ∃ T' : algebraic_cocycle_data D n η l, ∀ j, T'.G j = (T.G j).up n := by
  have hG := T.good
  choose O hG' hq fiber_norm_scaling using fun j => id (T.step j)
  have uniform_exponent_for_power_equality_in_number_fields := fun {j} (hj : j ≤ n) => (hG j).G_up_properties h hj
  refine ⟨⟨fun j => (T.G j).up n, fun j => (lift_one_plus (T.G j)).up n, fun j => (T.q j).up n,
    fun _ => congrFun T.zero _, fun _ hj => (uniform_exponent_for_power_equality_in_number_fields hj).1, fun _ hj _ _ => up_congruence_preservation hj _,
    fun _ hj => (uniform_exponent_for_power_equality_in_number_fields hj).2.2.2.1, fun _ _ => T.monotonicity_of_up_lift h, fun _ hj => (uniform_exponent_for_power_equality_in_number_fields hj).2.2.1,
    fun j hj _ hE => ⟨(uniform_exponent_for_power_equality_in_number_fields hj).2.2.2.2.1 _ hE, (hG j).norm_sq_of_G_eq_j_times_v h (zmod_reduction_preserves_property hj hE)⟩,
    fun _ hj => (uniform_exponent_for_power_equality_in_number_fields hj).2.2.2.2.2, fun j hj _ _ hL => by
      simpa only [one_smul] using lift_invariance_under_E_decomposition h (hG j) hj (hG' j) hL,
    fun j hj => up_preserves_property_lift_interpolation_and_zmod_reduction_3 hj ((hG j).transform_G_has_property h),
    fun j hj => up_preserves_canonical_bound hj ((hG j).transform_G_has_property h).eqv ((hG j).gauss_sum_le_W_bound h),
    fun j hj _ hE => ((hG j).transform_G_norm_and_bilinear_form h (zmod_reduction_preserves_property hj hE)).2, fun _ hj _ _ => up_congruence_preservation hj _,
    fun j hj => monotonicity_of_up_lift hj ((hG j).gauss_sum_le_self h), fun j hj _ _ hL => by
      rw [← up_lift_composition_lemma j.le_succ hj (T.G j)]; exact up_preserves_additive_shift_invariance hj (fun _ _ => (hG j).gauss_sum_shift_by_p h) hL,
    fun j hj => monotonicity_of_up_lift hj ((hG' j).mono h (hG j) ((O j).lift_one_one h (hG j)) le_rfl fun μ _ => by
      by_cases hμ : μ ∈ holds_for_small_eta η l <;> simp [interval_indicator_probabilistic_independence_bounds_3, hμ]),
    fun j hj => up_preserves_property_lift_interpolation_and_zmod_reduction_3 hj (hq j).Z_is_equivalence, fun _ hj _ _ => up_congruence_preservation hj _,
    fun j hj β _ => up_preserves_unit_scaling_invariance_lift_interpolation_and_zmod_reduction_3 hj (fun β _ => (hq j).lift_mul_invariance h (hG j) β) β,
    fun j hj => monotonicity_of_up_lift hj ((hq j).mono h (hG j) (hq j) le_rfl fun _ _ => le_rfl),
    fun j hj => up_preserves_scaled_bound hj (hq j).Z_is_equivalence.eqv (hq j).le,
    fun j hj _ hE => q_norm_bound h (hG j) (hq j) hj.le (zmod_reduction_preserves_property hj hE),
    fun j hj _ _ => lift_invariance_under_E_decomposition h (hG j) hj (hq j),
    fun j hj _ => interpolation_properties h (hG j) hj (hG' j),
    fun j hj _ hα _ hα' _ => interpolation_inner_product h (hG j) hj (hG' j) hα hα',
    fun j hj _ hα _ _ => interpolation_additive_shift h (hG j) hj (hG' j) hα,
    fun j hj _ hα _ _ => lift_pair_integrality h (hG j) hj (hG' j) (hq j) hα,
    fun j hj _ hx _ _ => lifted_element_property h (hG j) hj (hG' j) (hq j) hx,
    fun j hj ρ hρ => scaled_lift_distance_bound h (hG j) hj (hq j) hρ (fiber_norm_scaling j ρ hρ),
    fun j hj _ _ h_kernel_cond _ _ => up_additive_shift_bound h (hG j) hj h_kernel_cond,
    fun j hj _ hα C _ _ s => interpolation_cardinality_bound h (hG j) hj (hG' j) hα C s,
    fun j hj C _ _ s => cardinality_ge_three_construction h (hG j) hj (hq j) C s⟩, fun _ => rfl⟩

end entropy_decomposition_determinant.module_map_teichmuller.canonical_submodule_pair
