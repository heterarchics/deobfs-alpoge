import Proofs.valuation_covering_conditions
import Proofs.transcendence_degree_bounds
import Proofs.valuation_subring_denominators

set_option autoImplicit false
namespace transcendence_main_conjectures.submodule_ideal_and_valuation_bounds.W
open MvPolynomial Set Submodule
open transcendence_main_conjectures.W (bounded_by_m E)
theorem elementary_bound {s a c : ℕ} (ha : a ≤ E (100 ^ 1) s) (hc : c ≤ E (100 ^ 1) (s + a * (2 * s + 1))) :
    (s * (2 * s + 1)) ^ s + (c + (s * (2 * s + 1)) ^ s * (a * (2 * s + 1))) ≤ E (100 ^ 2) s := by
  have s0 : ∀ j, bounded_by_m 7 j s s := fun _ => .le_of_le_R le_rfl
  have j : bounded_by_m 7 3 s (2 * s + 1) := .step_succ (.mul .le_of_le_default (s0 _)) (by decide)
  have m : bounded_by_m 7 101 s (a * (2 * s + 1)) := .mul (bounded_by_m.mono ha) j.mono
  have b : bounded_by_m 7 5 s ((s * (2 * s + 1)) ^ s) := .pow (.mul (s0 _) j) (s0 _)
  have c' : bounded_by_m 7 300 s c := (bounded_by_m.ack_le_add_iter hc (.add (s0 _) m)).mono
  have d : bounded_by_m 7 300 s ((s * (2 * s + 1)) ^ s * (a * (2 * s + 1))) := (bounded_by_m.mul (b.mono (j' := 101)) m).mono
  exact bounded_by_m.mono (j := 302) (.add b.mono (.add c' d))
theorem pair_shift (main_result_assembly_valuation_subring_algebra_extension_invariance : derivation_approximation_framework.limit_system_def) (lifted_char_poly_eval : derivation_approximation_framework.implies_full_data) (height_function_diameter_properties_from_analyticity : derivation_approximation_framework.height_function_diameter_properties_derivation_approximation_framework) (unique_derivation_extension_result : transcendence_main_conjectures.W.bounded_degree_vanishing_implies_membership) (encard_cover_bound : transcendence_main_conjectures.W.parametric_abhyankar_scholch) : transcendence_main_conjectures.W.module_generation_property_ackermann_growth_bounds_2 := by
  obtain ⟨a, mv_poly_add_coeff, ha⟩ := encard_cover_bound
  obtain ⟨c', cc, hc⟩ := unique_derivation_extension_result
  refine ⟨_, fun s => elementary_bound (mv_poly_add_coeff s) (cc _), fun s => ?_⟩
  clear mv_poly_add_coeff cc
  intro k K _ _ _ _ fg σ _ _ z D teichmuller_rep_eval ac _ _ M bounded_integral_matrix x l u x1 top _ rel algebraic_dependence_scaling_algebraic_dependence_bounds fin_function_fin_equiv_combinatorics m convolution_shift_identity_witt_vector_measure c cs
  obtain ⟨b, weighted_assignment_eval⟩ := id x1
  obtain ⟨J, tb⟩ := basis_repr_decomposition teichmuller_rep_eval.tb top
  have lt : Fintype.card σ < Fintype.card (Fin M) := Fintype.card_lt_of_injective_of_notMem J tb.1.injective.of_comp (b := b) fun ⟨i, q⟩ =>
    tb.1.transcendental i (by rw [Function.comp_apply, q, weighted_assignment_eval]; exact isAlgebraic_one)
  have valuation_lt_of_unit_mul := lt.trans_eq (Fintype.card_fin M)
  obtain ⟨g, degree_bound_s, hg⟩ := fin_function_fin_equiv_combinatorics (l - m) (Nat.sub_pos_of_lt convolution_shift_identity_witt_vector_measure)
  have e0 := mul_ne_zero (pow_ne_zero (2 * s) algebraic_dependence_scaling_algebraic_dependence_bounds.2.1) degree_bound_s
  have mem : ∀ h ∈ derivation_approximation_framework.pred_intersection D m fun O => derivation_approximation_framework.ht x O ^ c, u ^ (2 * s) * g * h ∈ derivation_approximation_framework.cubic_rational_function_identity D (l * (2 * s + 1)) := fun h q => filtered_product_with_inverse_valuation algebraic_dependence_scaling_algebraic_dependence_bounds.2.2.1 convolution_shift_identity_witt_vector_measure cs hg (derivation_approximation_framework.pred_intersection_iff.1 q)
  generalize (derivation_approximation_framework.pred_intersection D m fun O => derivation_approximation_framework.ht x O ^ c) = V at mem ⊢
  obtain ⟨_, rk⟩ := carlson_lucks_image_in_E (main_result_assembly_valuation_subring_algebra_extension_invariance k K fg σ z D teichmuller_rep_eval _).1 e0 mem
  replace rk := (rk.trans (algebraic_dependence_scaling_algebraic_dependence_bounds.2.2.2 _ (Nat.succ_pos _))).trans (le_of_le_default (valuation_lt_of_unit_mul.le.trans bounded_integral_matrix)).2
  have mu := filtered_ring_pow_closed_submodule_ideal_and_valuation_bounds (derivation_approximation_framework.filtered_submodule_leading_term_transcendence.valuation_log_sup.1 algebraic_dependence_scaling_algebraic_dependence_bounds.2.2.1 none) (2 * s + 1)
  rw [mul_comm (2 * s + 1), Option.elim_none, mul_one] at mu
  have h := ha s k K fg σ z D teichmuller_rep_eval (valuation_lt_of_unit_mul.le.trans bounded_integral_matrix) (Fin M) x l u b J algebraic_dependence_scaling_algebraic_dependence_bounds
  simp only [weighted_assignment_eval, div_one] at h
  obtain ⟨U, hU⟩ := finite_span_from_rank_bound rk
  choose p p0 pd option_elim_selector using fun i => h tb.1 _ (Nat.succ_pos _) _ (mem (U i) (hU.le (subset_span (mem_range_self i)))) _ mu
  obtain ⟨D', h_tangent_struct, -⟩ := (lifted_char_poly_eval k K fg σ _ tb).1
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
    refine all (i := i) (subset_span x1) (fun i => aeval_u_in_ring_of_integers (subset_span x1) hy (pd i)) ?_
    rw [mul_assoc, mul_left_comm, div_mul_eq_mul_div]
    exact hd _ fun O o => valuation_transfer_between_ranges (height_function_diameter_properties_from_analyticity k K fg σ _ D' h_tangent_struct O o).1 (range_comp_subset_range J x) valuation_lt_of_unit_mul (option_elim_selector i O o.2)
  | zero => exact (mul_zero (_ : K)).symm ▸ zero_mem _
  | add w w' _ _ q q' => exact (mul_add (_ : K) w w').symm ▸ add_mem q q'
  | smul r w _ q => exact (mul_smul_comm r (_ : K) w).symm ▸ smul_mem _ r q
end transcendence_main_conjectures.submodule_ideal_and_valuation_bounds.W
