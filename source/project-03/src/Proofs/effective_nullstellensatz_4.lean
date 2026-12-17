module
public import Proofs.nullstellensatz_bound

@[expose] public section

noncomputable section

namespace bounded_height_framework.gaussian_theta_transformations

open entropy_decomposition_determinant entropy_decomposition_determinant.module_map_teichmuller.graded_ideal_witt_constructions MvPolynomial

namespace implicit_function_data_gaussian_theta_transformations

variable {ι : Type} [DecidableEq ι] (V : implicit_function_data_gaussian_theta_transformations ι)

structure elimination_data_elimination_data_jacobi_presentation where
  sub_fin_succ : ι
  sequence_membership : sub_fin_succ ∈ V.dependent
  degree : ℕ
  degree_pos : 0 < degree
  leading : MvPolynomial ι ℤ
  remainder : MvPolynomial ι ℤ
  eqn_decomp : V.eqn ⟨sub_fin_succ, sequence_membership⟩ = leading * X sub_fin_succ ^ degree + remainder
  remainder_degree_lt : remainder.degreeOf sub_fin_succ < degree
  var_not_dependent : ∀ v ∈ (V.eqn ⟨sub_fin_succ, sequence_membership⟩).vars, v ∉ V.dependent ∨ v = sub_fin_succ
  h_vars_indep : ∀ v ∈ leading.vars, v ∉ V.dependent
  denominator : MvPolynomial ι ℤ
  non_dependent_vars : ∀ v ∈ denominator.vars, v ∉ V.dependent
  cramer_vector : ι → MvPolynomial ι ℤ
  cramer_vars_bound : ∀ x ∈ V.dependent, x ≠ sub_fin_succ → ∀ v ∈ (cramer_vector x).vars,
    v ∉ V.dependent ∨ v = sub_fin_succ
  h_elimination : ∀ x : V.dependent, (x : ι) ≠ sub_fin_succ →
    V.eqn x = denominator * X (x : ι) - cramer_vector x
  discriminant : MvPolynomial ι ℤ
  vars_not_dependent : ∀ v ∈ discriminant.vars, v ∉ V.dependent
  bezout_coeff_a_bezout_coefficients_and_padic_valuation : MvPolynomial ι ℤ
  bezout_coeff_b_bezout_coefficients_and_padic_valuation : MvPolynomial ι ℤ
  bezout_identity_for_norm_derivative : bezout_coeff_a_bezout_coefficients_and_padic_valuation * V.eqn ⟨sub_fin_succ, sequence_membership⟩ +
    bezout_coeff_b_bezout_coefficients_and_padic_valuation * pderiv sub_fin_succ (V.eqn ⟨sub_fin_succ, sequence_membership⟩) = discriminant
  leading_dvd_discriminant : leading ∣ V.Δ
  denominator_divides_discriminant : denominator ∣ V.Δ
  disc_dvd_delta : discriminant ∣ V.Δ

def separating_element_data : Prop := Nonempty V.elimination_data_elimination_data_jacobi_presentation

end implicit_function_data_gaussian_theta_transformations

def bound_s_squared (s : ℕ) : ℕ := (s + 2) ^ 2

def bound_8cubed (s : ℕ) : ℕ := 8 * (s + 2) ^ 3

def effective_nullstellensatz_gaussian_theta_transformations_4 (T C : ℕ → ℕ) : Prop :=
  ∀ (ι : Type) [Fintype ι] [DecidableEq ι] (V : implicit_function_data_gaussian_theta_transformations ι) (s : ℕ), V.separating_element_data →
    V.bounded_size_condition s → ∀ (K : Type) [Field K] (f : MvPolynomial ι K),
      (∀ (S : Type) [Field S] [Algebra K S] (x : ι → S), (∀ i, aeval x (V.eqn i) = 0) →
        aeval x V.Δ ≠ 0 → aeval x f = 0) →
      ∃ c : V.dependent → MvPolynomial ι K,
        (∀ i, (c i).totalDegree ≤ C s * (f.totalDegree + 1)) ∧
        map (Int.castRingHom K) V.Δ ^ (T s * (f.totalDegree + 1)) * f =
          ∑ i, c i * map (Int.castRingHom K) (V.eqn i)

def computable_nullstellensatz : Prop :=
  ∃ T C : ℕ → ℕ, Computable T ∧ Computable C ∧ effective_nullstellensatz_gaussian_theta_transformations_4 T C

def bound_2s_fourth (s : ℕ) : ℕ := 2 * (s + 1) ^ 4

def bound_k_times_shifted (s k : ℕ) : ℕ := k * (bound_2s_fourth s + s + 1)

def bound_quadratic_k (s k : ℕ) : ℕ :=
  k + (bound_2s_fourth s + s + 1 + bound_k_times_shifted s k + k) * k + k * s

def bound_T_k (T : ℕ → ℕ) (s k : ℕ) : ℕ := k + T s * (bound_k_times_shifted s k + 1)

def bound_TC_k (T C : ℕ → ℕ) (s k : ℕ) : ℕ :=
  k + bound_quadratic_k s k + s + (bound_k_times_shifted s k + 1) * (s * T s + C s)

def effective_p_adic_elimination (T k₁ p₀ : ℕ → ℕ → ℕ) : Prop :=
  ∀ (ι : Type) [Fintype ι] [DecidableEq ι] (V : implicit_function_data_gaussian_theta_transformations ι) (s k : ℕ), V.separating_element_data →
    V.bounded_size_condition s → ∀ (p : ℕ) [Fact p.Prime], p₀ s k < p →
    ∀ A : computable_with_exp_bound (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) (fun _ : ι => 2), A ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p _ _ 1 k →
      (∀ (S : Type) [Field S] [Algebra (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) S] (x : tree_truncation_data p ι S), V.cone_good_point x →
        ev (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) _ x A = 0) →
      ∃ B : V.dependent → Fin 2 → computable_with_exp_bound (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) (fun _ : ι => 2),
        (∀ i j, B i j ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p _ _ 1 (k₁ s k)) ∧
        V.dependent_discriminant_mod_p p ^ T s k * A = ∑ i, ∑ j, B i j * (V.kernel_eval_hom p i).coeff j

def computable_p_adic_elimination : Prop :=
  ∃ T k₁ p₀ : ℕ → ℕ → ℕ, Computable₂ T ∧ Computable₂ k₁ ∧ Computable₂ p₀ ∧
    effective_p_adic_elimination T k₁ p₀

end bounded_height_framework.gaussian_theta_transformations
