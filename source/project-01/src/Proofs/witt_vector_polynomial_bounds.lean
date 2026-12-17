import Proofs.probabilistic_sum_witt_bound
import Proofs.witt_vector_matrix_action

open MvPolynomial
open scoped ENNReal BigOperators
noncomputable section
namespace bounded_height_framework_2.E.step_case.approximation_transfer_3
open bounded_height_framework_2.E.step_case

open valuation_weight_filtration valuation_weight_filtration.finsupp_weight_embedding in
theorem sum_bound_implies_matrix_bound_witt_vector_polynomial_bounds_3 : sum_bound_implies_matrix_bound_power_sum_bounds := by
  classical
  intro n q c m l hm p _ T hT k _ _ B'
  obtain ⟨x, hx0, hx1, hx⟩ := hm p (Fact.out : p.Prime).pos T hT
  obtain ⟨u, hu0, hu⟩ := torsion_fixed_subgroup (A := spanning_communicator_condition n m) (C := Option (Fin q) × weight_partition p n m l c T)
    (k := k) (fun a => a.wt (weight_times_exponent p)) (fun cc => tag_of p n m l c T cc.2) hx0 hx1
    (by rw [tsum_weight_partition_identity]; simpa [top_val] using hx)
    (fun cc a' => matrix_of_D_r_w p n m l c T (cc.1.elim 1 B') cc.2 a')
    (fun cc a' h => case_weight_le_element_weight _ cc.2 a' h)
  have hnone : ∀ cc, (u.sum fun a t => t * matrix_of_D_r_w p n m l c T (1 : Matrix (Fin n) (Fin n)
      (WittVector p k)) cc a) = 0 := fun cc => hu (none, cc)
  have hsome : ∀ b cc, (u.sum fun a t => t * matrix_of_D_r_w p n m l c T (B' b) cc a) = 0 :=
    fun b cc => hu (some b, cc)
  refine ⟨height_aeval_T u, to_add_monoid_algebra_ne_zero hu0, to_add_monoid_algebra_support_bound u, ?_, fun b i => high_weight_vanishing (hsome b) i,
    fun b e i0 i => degree_transfer_between_generators (B' b) e i0 i (low_weight_vanishing (hsome b) i),
    fun b e i0 => mixed_weight_vanishing (hsome b) e i0⟩
  intro d hd
  obtain ⟨a, rfl⟩ := poly_support_bounded_surjective (to_add_monoid_algebra_support_bound u) hd
  have homogeneous_poly_norm_bound_variety_ideal_tools : ∀ i, a.wt (weight_value_at p i) ≤ (l + c) * T := fun i => by
    have := high_weight_vanishing hnone i (pair_shift a) (by rwa [mulVec_one_x, ev_teichmuller_id])
    rwa [finsupp_weight_eq_poly_weight] at this
  rw [finsupp_weight_eq_poly_weight, wt_decomposition_finsupp_weight_embedding]
  calc ∑ i, a.wt (weight_value_at p i) ≤ ∑ _i : Fin n, (l + c) * T := Finset.sum_le_sum fun i _ => homogeneous_poly_norm_bound_variety_ideal_tools i
    _ = n * ((l + c) * T) := by simp

open entropy_decomposition_determinant.module_map_teichmuller.graded_ideal_witt_constructions in
theorem specific_matrix_implies_polynomial_witt_vector_polynomial_bounds_3 : specific_matrix_implies_polynomial_power_sum_bounds := by
  intro c m l hm p _ K _ _ _ r T hr hT
  obtain ⟨P, hP⟩ := hm p (T * p ^ m) (Nat.mul_le_mul_right _ hT) K (matrix_witt_frobenius_action.matrix_family_A (WittVector p K))
  obtain ⟨Q, rfl⟩ := matrix_witt_frobenius_action.renaming_preserves hP.supp
  have hq : (0 : ℝ) < (p : ℝ) ^ m := pow_pos (Nat.cast_pos.2 (Fact.out : p.Prime).pos) m
  have valuation_subring_integral : (0 : ℝ) ≤ T * (p : ℝ) ^ m := by positivity
  refine ⟨Q, fun h => hP.ne (by rw [h, map_zero]), mem_iff_conjunction.2 ⟨fun i => mem_closed_sublevel_iff.2 fun a ha => ?_, ?_⟩⟩
  · have homogeneous_poly_norm_bound_variety_ideal_tools := hP.up 0 i
    rw [show matrix_witt_frobenius_action.matrix_family_A (WittVector p K) 0 = 1 from rfl, valuation_weight_filtration.mulVec_one_x, valuation_weight_filtration.ev_teichmuller_id] at homogeneous_poly_norm_bound_variety_ideal_tools
    have hinj : Function.Injective fun v : tree_node_tree_pullback_submodule (const_fin_fun 2 (m + 1)) => v.1 := Subtype.val_injective
    have h := homogeneous_poly_norm_bound_variety_ideal_tools _ (by rw [support_rename_of_injective hinj]; exact Finset.mem_image_of_mem _ ha)
    rw [matrix_witt_frobenius_action.singleton_weight_formula_matrix_witt_frobenius_action, div_le_iff₀ hq]
    refine (Nat.cast_le.2 h).trans ?_
    push_cast
    nlinarith
  · intro v e he positive_definite_lattice_reduction_holds
    refine mem_derivative_constraint_iff.2 fun I a ha => ?_
    have h := matrix_witt_frobenius_action.support_bound_witt_vector hP v (Nat.not_dvd_of_pos_of_lt he (positive_definite_lattice_reduction_holds.trans_lt hr)) I ha
    rw [tsub_le_iff_right, tsub_le_iff_right] at h
    have h' := (Nat.cast_le (α := ℝ)).2 h
    push_cast at h'
    have hce : (0 : ℝ) ≤ T * (p : ℝ) ^ m * (c * (e - 1)) :=
      mul_nonneg valuation_subring_integral (mul_nonneg (Nat.cast_nonneg c) (sub_nonneg.2 (Nat.one_le_cast.2 he)))
    change (_ : ℝ) ≤ _
    rw [matrix_witt_frobenius_action.valuation_weight_formula, le_div_iff₀ hq, sub_mul, mul_assoc _ (_ / _), div_mul_cancel₀ _ hq.ne']
    push_cast
    nlinarith

end bounded_height_framework_2.E.step_case.approximation_transfer_3
