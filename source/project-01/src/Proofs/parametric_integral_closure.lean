import Proofs.transcendence_conditions
import Proofs.transcendence_degree_bounds_3

set_option autoImplicit false
namespace transcendence_main_conjectures.submodule_ideal_and_valuation_bounds
open MvPolynomial Set Submodule
theorem pair_shift (pair_eliminate : derivation_frame_existence.primcodable_structure.closure_under_arithmetic) (main_result_assembly_valuation_subring_algebra_extension_invariance : derivation_approximation_framework.limit_system_def) (main_result_6_2 : derivation_approximation_framework.dense_implies_nonempty_extension) (height_function_diameter_properties_from_analyticity : derivation_approximation_framework.height_function_diameter_properties_derivation_approximation_framework) (valuation_derivation_vanishing : transcendence_main_conjectures.bounded_degree_vanishing_implies_membership) (jac : transcendence_main_conjectures.projection_finite_fiber_property) (homogeneous_independent_count_bound : transcendence_main_conjectures.property_with_bound) : transcendence_main_conjectures.extension_rank_statement := by
  obtain ⟨a, mv_poly_add_coeff, ha⟩ := homogeneous_independent_count_bound
  obtain ⟨c', cc, hc⟩ := valuation_derivation_vanishing
  have c1 : Computable fun s : ℕ => 2 * s + 1 := Computable.succ.comp ((pair_eliminate _ id).2 (Computable.const 2) Computable.id).2.1
  have c2 : Computable fun s : ℕ => a s * (2 * s + 1) := ((pair_eliminate _ _).2 mv_poly_add_coeff c1).2.1
  have matrix_divisibility_implies_subspace_preservation : Computable fun s : ℕ => (s * (2 * s + 1)) ^ s := ((pair_eliminate _ id).2 ((pair_eliminate id _).2 Computable.id c1).2.1 Computable.id).2.2.1
  have four_element_fin_vector : Computable fun s : ℕ => c' (s + a s * (2 * s + 1)) := cc.comp ((pair_eliminate id _).2 Computable.id c2).1
  refine ⟨_, ((pair_eliminate _ _).2 matrix_divisibility_implies_subspace_preservation ((pair_eliminate _ _).2 four_element_fin_vector ((pair_eliminate _ _).2 matrix_divisibility_implies_subspace_preservation c2).2.1).1).1, fun s => ?_⟩
  intro k K _ _ _ _ fg σ _ _ z D G_composition ac _ M bounded_integral_matrix x l u x1 top sum_is_type_fn rel algebraic_dependence_scaling_algebraic_dependence_bounds fin_function_fin_equiv_combinatorics m term_mul c cs
  obtain ⟨b, weighted_assignment_eval⟩ := id x1
  have tg := (sum_is_type_fn b).2
  simp only [weighted_assignment_eval, div_one] at tg
  obtain ⟨J, -, -, -, tb⟩ := jac k K fg σ z D G_composition (Fin M) x top ac tg ⊤ (fun _ => ValuationSubring.mem_top _) fun _ => ValuationSubring.mem_top _
  have lt : Fintype.card σ < Fintype.card (Fin M) := Fintype.card_lt_of_injective_of_notMem J tb.1.injective.of_comp (b := b) fun ⟨i, q⟩ =>
    tb.1.transcendental i (by rw [Function.comp_apply, q, weighted_assignment_eval]; exact isAlgebraic_one)
  have valuation_lt_of_unit_mul := lt.trans_eq (Fintype.card_fin M)
  obtain ⟨g, g_at_base, hg⟩ := fin_function_fin_equiv_combinatorics (l - m) (Nat.sub_pos_of_lt term_mul)
  have e0 := mul_ne_zero (pow_ne_zero (2 * s) algebraic_dependence_scaling_algebraic_dependence_bounds.2.1) g_at_base
  have mem : ∀ h ∈ derivation_approximation_framework.pred_intersection D m fun O => derivation_approximation_framework.ht x O ^ c, u ^ (2 * s) * g * h ∈ derivation_approximation_framework.quadratic_fourier_condition D (l * (2 * s + 1)) := fun h q => kernel_span_preserved algebraic_dependence_scaling_algebraic_dependence_bounds.2.2.1 term_mul cs hg (derivation_approximation_framework.pred_intersection_iff.1 q)
  generalize (derivation_approximation_framework.pred_intersection D m fun O => derivation_approximation_framework.ht x O ^ c) = V at mem ⊢
  obtain ⟨_, rk⟩ := carlson_lucks_image_in_E (main_result_assembly_valuation_subring_algebra_extension_invariance k K fg σ z D G_composition _).1 e0 mem
  replace rk := (rk.trans (algebraic_dependence_scaling_algebraic_dependence_bounds.2.2.2 _ (Nat.succ_pos _))).trans (le_of_le_default (valuation_lt_of_unit_mul.le.trans bounded_integral_matrix)).2
  have mu := filtered_ring_pow_closed_submodule_ideal_and_valuation_bounds (derivation_approximation_framework.filtered_submodule_leading_term_transcendence.valuation_log_sup.1 algebraic_dependence_scaling_algebraic_dependence_bounds.2.2.1 none) (2 * s + 1)
  rw [mul_comm (2 * s + 1), Option.elim_none, mul_one] at mu
  have h := ha s k K fg σ z D G_composition (valuation_lt_of_unit_mul.le.trans bounded_integral_matrix) (Fin M) x l u b J algebraic_dependence_scaling_algebraic_dependence_bounds
  simp only [weighted_assignment_eval, div_one] at h
  obtain ⟨U, hU⟩ := finite_span_from_rank_bound rk
  choose p p0 pd option_elim_selector using fun i => h tb.1 _ (Nat.succ_pos _) _ (mem (U i) (hU.le (subset_span (mem_range_self i)))) _ mu
  obtain ⟨D', h_tangent_struct, -⟩ := (main_result_6_2 k K fg σ _ tb).1
  have hy : ∀ i, (x ∘ J) i ∈ span k (range x) := fun i => subset_span (mem_range_self _)
  obtain ⟨d, d0, hd⟩ := hc (s + a s * (2 * s + 1)) M (le_add_right bounded_integral_matrix) _ (Nat.le_add_left _ _) k K fg σ _ D' h_tangent_struct x (range_comp_subset_range J x) top fun θ q =>
    (transcendence_basis_span_relation rel tb hy lt.le q).imp fun P r => ⟨r.1, le_add_right r.2.1, r.2.2⟩
  rw [insert_eq_of_mem x1] at hd
  obtain ⟨U', hU'⟩ := finite_span_from_rank_bound (le_add_right rk)
  refine ⟨(∏ i, aeval (x ∘ J) (p i)) * (d * (u ^ (2 * s) * g / u ^ (2 * s + 1))), mul_ne_zero (Finset.prod_ne_zero_iff.2 fun i _ q => p0 i (tb.1 (q.trans (map_zero _).symm)))
    (mul_ne_zero d0 (div_ne_zero e0 (pow_ne_zero _ algebraic_dependence_scaling_algebraic_dependence_bounds.2.1))), U', hU', fun i => ?_⟩
  have q : U' i ∈ span k (range U) := hU.ge (hU'.le (subset_span (mem_range_self i)))
  generalize U' i = w at q ⊢
  induction q using span_induction with
  | mem w q =>
    obtain ⟨i, rfl⟩ := q
    rw [mul_assoc]
    refine all (i := i) (subset_span x1) (fun i => computable_pred_mem_list (subset_span x1) hy (pd i)) ?_
    rw [mul_assoc, mul_left_comm, div_mul_eq_mul_div]
    exact hd _ fun O o => valuation_transfer_between_ranges (height_function_diameter_properties_from_analyticity k K fg σ _ D' h_tangent_struct O o).1 (range_comp_subset_range J x) valuation_lt_of_unit_mul (option_elim_selector i O o.2)
  | zero => exact (mul_zero (_ : K)).symm ▸ zero_mem _
  | add w w' _ _ q q' => exact (mul_add (_ : K) w w').symm ▸ add_mem q q'
  | smul r w _ q => exact (mul_smul_comm r (_ : K) w).symm ▸ smul_mem _ r q
end transcendence_main_conjectures.submodule_ideal_and_valuation_bounds
