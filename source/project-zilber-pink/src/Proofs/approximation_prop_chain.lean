import Proofs.sieve_height_bounds
import Proofs.q_power_monotonicity_3

open scoped NNReal BigOperators
noncomputable section
namespace bounded_height_framework.algebraic_number_theory_minkowski.sieve_bilinear_intersection_axioms
open entropy_decomposition_determinant entropy_decomposition_determinant.measure_minkowski_constructions normed_smul_metric_space NumberField height_bound_monomial_system
open bounded_height_framework.E (integer_valued_function good_polynomial_condition_approximation_framework)

namespace base_case_nonnegativity

variable {A : masking_structure} {n : ℕ} (S : algebraic_cocycle_data A n)

theorem nonneg_something : 0 ≤ S.entropy_bound_m := by
  have := S.f_prime_additive.nonneg
  unfold algebraic_cocycle_data.entropy_bound_m
  positivity

theorem base_case_zero_indices {𝒜 σ : Type} [Fintype 𝒜] [DecidableEq 𝒜] [Fintype σ] {P : A.e7_structure}
    (hP : P ∈ S.W) (Z : 𝒜 → integer_valued_function) {w : σ → 𝒜 → A.main_hypotheses_bundle_automorphic_transfer_framework_2} (hw : cone_relation P w) (p : ℝ) :
    S.ratfunc_eval_and_deriv_pair P Z w 0 0 0 p := by
  refine ⟨hw, fun E hE => ?_⟩
  have existence_special_eigenvector : S.scaled_y0 w 0 P E = 0 := by
    have h := (S.cont P hP).derivation_orbit_set.smul E (Matrix.of fun α l => P.2 (w α l)) 0 0 hE.1 hw
    rw [zero_smul, zero_smul'] at h
    exact h
  have h_main_bound_2 : A.field_map P 0 = 0 := by
    have h := A.proj_smul_x P 0 0
    rwa [zero_smul', zero_smul'] at h
  rw [existence_special_eigenvector, h_main_bound_2, dist_self]

end base_case_nonnegativity

open base_case_nonnegativity in
theorem prop_chain_b_holds : prop_chain_b_sieve_bilinear_intersection_axioms := by
  intro h_intro_116 h_symplectic_invariance _ bilinear_axioms A n S 𝒜 σ _ _ _ _ ι _ Z w a y R D e p m hy hR hD cone_satisfaction
  classical
  have hK := h_intro_116 S
  have log_height_bound_2 : ∀ i, 0 ≤ D i + S.entropy_bound_m := fun i =>
    add_nonneg ((A.D_nonneg_witness_weighted_valuation (hy i).1).trans (hy i).2.2) (nonneg_something S)
  have hsub : ∀ s : Finset ι, ∑ i ∈ s, (D i + S.entropy_bound_m) ≤ S.data_structure_height_bounds_and_theta_series_approximation := fun s =>
    (Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ s) fun i _ _ => log_height_bound_2 i).trans hD
  have key : ∀ s : Finset ι, ∃ x, A.equivariant_module (s.card * R) (∑ i ∈ s, (D i + S.entropy_bound_m)) x ∧
      S.weight_exception_sum_bound (m + s.card * S.sieve_constant) fun P => (cone_relation P w ∧ ∀ i, S.ratfunc_eval_and_deriv_pair P Z w (a i) (y i) (e i) p) ∧
        S.ratfunc_eval_and_deriv_pair P Z w (∑ i ∈ s, a i) x (∑ i ∈ s, (e i + S.transpose_2)) p := by
    intro s
    induction s using Finset.induction_on with
    | empty =>
      refine ⟨0, ⟨masking_structure.finite_step_range_condition.integrable_zero_2, by simpa using matrix_step_filtration_foundations.is_step_function_matrix_step_filtration_foundations.integrable_zero_2, by simp [A.D_zero]⟩, ?_⟩
      refine hK.mono cone_satisfaction (by simp) fun P hP hq => ⟨hq, ?_⟩
      simpa using base_case_zero_indices S hP Z hq.1 p
    | @insert j s hj ih =>
      obtain ⟨x, ⟨fx, lx, standard_derivative_on_ratfunc⟩, hx⟩ := ih
      have hcard : s.card * R ≤ S.cubic_rational_function_identity :=
        (Nat.mul_le_mul_right R (Finset.card_le_univ s)).trans hR
      have main_arith_result_2 : S.main_arithmetic_geometry_results x := ⟨fx, lx.mono hcard, standard_derivative_on_ratfunc.trans (hsub s)⟩
      have house_one_le_one_house_function_and_theta_polynomials : R ≤ S.cubic_rational_function_identity :=
        (Nat.le_mul_of_pos_left R (Fintype.card_pos_iff.2 ⟨j⟩)).trans hR
      have h_main_arith : S.main_arithmetic_geometry_results (y j) := ⟨(hy j).1, (hy j).2.1.mono house_one_le_one_house_function_and_theta_polynomials,
        (hy j).2.2.trans ((le_add_of_nonneg_right (nonneg_something S)).trans
          ((Finset.single_le_sum (fun i _ => log_height_bound_2 i) (Finset.mem_univ j)).trans (hsub _)))⟩
      obtain ⟨h_pred_trace_2, -, pred_trace⟩ := h_symplectic_invariance S x (y j) main_arith_result_2 h_main_arith
      refine ⟨x ⊞₂ y j, ⟨fx.box (hy j).1, ?_, ?_⟩, ?_⟩
      · rw [Finset.card_insert_of_notMem hj, Nat.succ_mul]
        exact lx.box (hy j).2.1
      · rw [Finset.sum_insert hj]
        linarith [(hy j).2.2]
      · refine hK.mono (hK.and hx pred_trace) ?_ fun P hP hq => ⟨hq.1.1, ?_⟩
        · rw [Finset.card_insert_of_notMem hj]
          push_cast
          linarith
        have h := (bilinear_axioms S P Z w _ x _ p hP hq.1.2).box (a j) (y j) (e j) S.transpose_2 (hq.1.1.2 j) hq.2.2.1
        rw [Finset.sum_insert hj, Finset.sum_insert hj, add_comm (a j)]
        convert h using 1
        ring
  obtain ⟨x, hx, hrep⟩ := key Finset.univ
  rw [Finset.card_univ] at hx hrep
  exact ⟨x, hx, hK.mono hrep le_rfl fun _ _ hq => hq.2⟩

end bounded_height_framework.algebraic_number_theory_minkowski.sieve_bilinear_intersection_axioms
