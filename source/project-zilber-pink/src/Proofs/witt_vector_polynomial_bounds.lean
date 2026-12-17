import Proofs.probabilistic_sum_witt_bound
import Proofs.witt_frobenius_poly

open MvPolynomial
open scoped ENNReal BigOperators
noncomputable section
namespace bounded_height_framework.E.witt_approximation_core.polynomial_function_family
open bounded_height_framework.E.witt_approximation_core

open valuation_weight_filtration valuation_weight_filtration.finsupp_weight_embedding in
theorem sum_bound_implies_matrix_bound_witt_vector_polynomial_bounds_3 : sum_bound_implies_matrix_bound_power_sum_bounds := by
  classical
  intro n q c m l hm p _ T hT k _ _ B'
  obtain ⟨x, hx0, hx1, hx⟩ := hm p (Fact.out : p.Prime).pos T hT
  obtain ⟨u, hu0, hu⟩ := nonzero_kernel_existence (A := spanning_communicator_condition n m) (C := Option (Fin q) × weight_partition p n m l c T)
    (k := k) (fun a => a.wt (weight_times_exponent p)) (fun cc => tag_of p n m l c T cc.2) hx0 hx1
    (by rw [tsum_decomposition_bound]; simpa [lift_sum_formula] using hx)
    (fun cc a' => of_entries p n m l c T (cc.1.elim 1 B') cc.2 a')
    (fun cc a' h => nonzero_coeff_weight_lower_bound _ cc.2 a' h)
  have hnone : ∀ cc, (u.sum fun a t => t * of_entries p n m l c T (1 : Matrix (Fin n) (Fin n)
      (WittVector p k)) cc a) = 0 := fun cc => hu (none, cc)
  have hsome : ∀ b cc, (u.sum fun a t => t * of_entries p n m l c T (B' b) cc a) = 0 :=
    fun b cc => hu (some b, cc)
  refine ⟨poly_eval_comp u, add_monoid_algebra_nonzero_of_nonzero hu0, add_monoid_algebra_supported_on_bounded_degree u, ?_, fun b i => down_lemma (hsome b) i,
    fun b e i0 i => valuation_transfer_between_evaluations (B' b) e i0 i (transfer_across_rings (hsome b) i),
    fun b e i0 => mixed_weight_vanishing_implies_divisibility (hsome b) e i0⟩
  intro d hd
  obtain ⟨a, rfl⟩ := polynomial_support_degree_bounded (add_monoid_algebra_supported_on_bounded_degree u) hd
  have bound_monotone_exponent : ∀ i, a.wt (weight_value_at p i) ≤ (l + c) * T := fun i => by
    have := down_lemma hnone i (pair_shift a) (by rwa [gl_rep_one, ev_of_teichmuller])
    rwa [weight_preserved_under_embedding] at this
  rw [weight_preserved_under_embedding, wt_sum_decomposition_finsupp_weight_embedding]
  calc ∑ i, a.wt (weight_value_at p i) ≤ ∑ _i : Fin n, (l + c) * T := Finset.sum_le_sum fun i _ => bound_monotone_exponent i
    _ = n * ((l + c) * T) := by simp

open entropy_decomposition_determinant.module_map_teichmuller.graded_ideal_witt_constructions in
theorem specific_matrix_implies_polynomial_witt_vector_polynomial_bounds_3 : specific_matrix_implies_polynomial_power_sum_bounds := by
  intro c m l hm p _ K _ _ _ r T hr hT
  obtain ⟨P, hP⟩ := hm p (T * p ^ m) (Nat.mul_le_mul_right _ hT) K (matrix_witt_frobenius_action.matrix_family_A (WittVector p K))
  obtain ⟨Q, rfl⟩ := matrix_witt_frobenius_action.exists_rename_eq_of_supported hP.supp
  have hq : (0 : ℝ) < (p : ℝ) ^ m := pow_pos (Nat.cast_pos.2 (Fact.out : p.Prime).pos) m
  have valuation_subring_integral : (0 : ℝ) ≤ T * (p : ℝ) ^ m := by positivity
  refine ⟨Q, fun h => hP.ne (by rw [h, map_zero]), membership_two_variable_characterization.2 ⟨fun i => mem_closed_sublevel_iff.2 fun a ha => ?_, ?_⟩⟩
  · have bound_monotone_exponent := hP.up 0 i
    rw [show matrix_witt_frobenius_action.matrix_family_A (WittVector p K) 0 = 1 from rfl, valuation_weight_filtration.gl_rep_one, valuation_weight_filtration.ev_of_teichmuller] at bound_monotone_exponent
    have hinj : Function.Injective fun v : tree_node_tree_pullback_submodule (const_fin_fun 2 (m + 1)) => v.1 := Subtype.val_injective
    have h := bound_monotone_exponent _ (by rw [support_rename_of_injective hinj]; exact Finset.mem_image_of_mem _ ha)
    rw [matrix_witt_frobenius_action.singleton_equals_weight_over_p_pow, div_le_iff₀ hq]
    refine (Nat.cast_le.2 h).trans ?_
    push_cast
    nlinarith
  · intro v e he positive_definite_lattice_reduction_holds
    refine membership_derivative_characterization.2 fun I a ha => ?_
    have h := matrix_witt_frobenius_action.support_bound_with_witt_data hP v (Nat.not_dvd_of_pos_of_lt he (positive_definite_lattice_reduction_holds.trans_lt hr)) I ha
    rw [tsub_le_iff_right, tsub_le_iff_right] at h
    have h' := (Nat.cast_le (α := ℝ)).2 h
    push_cast at h'
    have hce : (0 : ℝ) ≤ T * (p : ℝ) ^ m * (c * (e - 1)) :=
      mul_nonneg valuation_subring_integral (mul_nonneg (Nat.cast_nonneg c) (sub_nonneg.2 (Nat.one_le_cast.2 he)))
    change (_ : ℝ) ≤ _
    rw [matrix_witt_frobenius_action.valuation_of_monomial, le_div_iff₀ hq, sub_mul, mul_assoc _ (_ / _), div_mul_cancel₀ _ hq.ne']
    push_cast
    nlinarith

end bounded_height_framework.E.witt_approximation_core.polynomial_function_family
