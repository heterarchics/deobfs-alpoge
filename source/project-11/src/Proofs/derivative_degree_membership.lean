import Proofs.empty_module_10

open MvPolynomial
noncomputable section
namespace multivariate_polynomial_homogeneous.gaussian_degree_bounds.multivariable_degree_bounds
open bounded_height_framework
open entropy_decomposition_determinant.module_map_teichmuller.graded_ideal_witt_constructions
open entropy_decomposition_determinant.probabilistic_independence_bounds (algebraic_closure_zmod_p_probabilistic_independence_bounds_2)

private theorem membership_monotone_in_bound_multivariable_degree_bounds {p : ℕ} [Fact p.Prime] {K : Type} [Field K] {m : ℕ} {v : Fin 3}
    {e : ℕ} {g g' : ℝ}
    {P : computable_with_exp_bound K (const_fin_fun 2 (m + 1))} (h : P ∈ derivative_constraint_submodule p K m v e g) (hg : g' ≤ g) :
        P ∈ derivative_constraint_submodule p K m v e g' := by
  refine mem_derivative_constraint_iff.2 fun I => ?_
  have hI := mem_derivative_constraint_iff.1 h I
  rw [support_growth_submodule, mem_restrictSupport_iff] at hI ⊢
  intro a ha
  exact (sub_le_sub_right hg _).trans (hI ha)

private theorem derivative_membership_in_target_set {p : ℕ} [Fact p.Prime] {K : Type} [Field K] {r m d i N : ℕ}
    {P : computable_with_exp_bound K (const_fin_fun 2 (m + 1))} (hr : r < p) (hi : 1 ≤ i) (hPN : P ∈ weight_eq_submodule p _ K 1 N)
    (h_coset_prop : ∀ j : Fin 2, P ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p _ K (indicator_function_graded_ideal_witt_constructions {j}) (N - d - i))
    (h_matrix_identity : ∀ (v : Fin 3) (e : ℕ), ¬ p ∣ e → P ∈ derivative_constraint_submodule p K m v e ((e - 1) * d))
    {I : grid_index_type (const_fin_fun 2 (m + 1))} (hI : field_extension_degree p 1 I ≤ 4 * m + 3) :
        D p K I P ∈ constrained_submodule_diophantine_complexity_bounds p K r m d N := by
  have h1 : 0 ≤ field_extension_degree p 1 I := finsupp_nonneg_degree_nonneg (fun _ => zero_le_one) I
  have hi' : (1 : ℝ) ≤ i := by exact_mod_cast hi
  simp only [constrained_submodule_diophantine_complexity_bounds, Submodule.mem_inf, Submodule.mem_iInf]
  refine ⟨⟨?_, fun j => ?_⟩, fun v e he positive_definite_lattice_reduction_holds => ?_⟩
  · have hD := derivative_mem_valuation_set_graded_ideal_witt_constructions_2 I (mem_closed_sublevel_iff.2 fun a ha => (mem_valuation_set_iff_val_eq.1 hPN a ha).le)
    exact mem_closed_sublevel_iff.2 fun a ha => (mem_closed_sublevel_iff.1 hD a ha).trans (by linarith)
  · have hj : 0 ≤ field_extension_degree p (indicator_function_graded_ideal_witt_constructions {j}) I := finsupp_nonneg_degree_nonneg
      (fun l => by unfold indicator_function_graded_ideal_witt_constructions; split_ifs <;> norm_num) I
    have hD := derivative_mem_valuation_set_graded_ideal_witt_constructions_2 I (h_coset_prop j)
    exact mem_closed_sublevel_iff.2 fun a ha => (mem_closed_sublevel_iff.1 hD a ha).trans (by linarith)
  · have hpe : ¬ p ∣ e := fun hd => by have := Nat.le_of_dvd (by omega) hd; omega
    refine membership_monotone_in_bound_multivariable_degree_bounds (mem_derivative_graded_ideal_witt_constructions_2 (h_matrix_identity v e hpe) I) ?_
    have : (0 : ℝ) ≤ e + m + 1 := by positivity
    nlinarith

theorem trivial_placeholder_prop_i : hermitian_matrix_identities := by
  intro aux elim r m d i N T hT hm hi hN sieve_card_bound p _ hr hκ
  obtain ⟨P, hP0, hPN, h_coset_prop, h_matrix_identity⟩ := aux p (algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) m d i N T hT hm hi sieve_card_bound
  obtain ⟨h, δ, height_bound_with_discriminant_height_and_lattice_definitions, hh, hδ, hI⟩ := elim p (algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) 2 m N P N hN hκ hP0 hPN le_rfl
  refine ⟨h, δ, height_bound_with_discriminant_height_and_lattice_definitions, hh, hδ, ?_⟩
  refine Submodule.span_le.2 ?_ (filtration_membership_span_decomposition hPN (algebra_map_homogeneous_degree_bound (fun _ => Nat.succ_pos m) hh) hI)
  rintro _ ⟨I, hIc, A, hA, rfl⟩
  refine Submodule.mul_mem_mul (derivative_membership_in_target_set hr hi hPN h_coset_prop h_matrix_identity ?_) hA
  push_cast at hIc
  linarith

end multivariate_polynomial_homogeneous.gaussian_degree_bounds.multivariable_degree_bounds
