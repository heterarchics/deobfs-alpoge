import Proofs.teichmuller_witt_eval

open scoped BigOperators
noncomputable section
namespace bounded_height_framework.algebraic_number_theory_minkowski.diophantine_approximation_main_4
open entropy_decomposition_determinant entropy_decomposition_determinant.module_map_teichmuller.graded_ideal_witt_constructions MvPolynomial
open bounded_height_framework.E.diophantine_approximation_main_4 (index_type_v1 zero_label sum_lo_sq_times real_weight_function_witt_vector_weight_filtration nat_weight_function specialized_shifted_monomial_map matrix_step_filtration_foundations witt_algebra_map support_exact_submodule constant_degree_element)

namespace weight_exponent_support_bounds

variable {ι : Type} {s n k : ℕ} {p : ℕ} [Fact p.Prime]

theorem weighted_sum_bound_by_prime_power (hn : 0 < n) (τ : ι → ℝ) (E : ℕ) (a : grid_index_type (fun _ : index_type_v1 ι Unit s => n))
    (h : degree_2 p (real_weight_function_witt_vector_weight_filtration n k τ) a ≤ E) : bounded_height_framework.E.diophantine_approximation_main_4.indicator_nonneg_real p n k τ a ≤ p ^ (n - 1) * E := by
  have hom : ∀ t : index_type_v1 ι Unit s, real_weight_function_witt_vector_weight_filtration n k τ t = (nat_weight_function n k τ t : ℝ) := by
    intro t
    rcases t with l | _ | _ <;> simp [real_weight_function_witt_vector_weight_filtration, nat_weight_function]
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  have key : (bounded_height_framework.E.diophantine_approximation_main_4.indicator_nonneg_real p (m + 1) k τ a : ℝ) = (p : ℝ) ^ m * degree_2 p (real_weight_function_witt_vector_weight_filtration (m + 1) k τ) a := by
    simp only [bounded_height_framework.E.diophantine_approximation_main_4.indicator_nonneg_real, degree_2, Finsupp.weight_apply, Finsupp.sum, smul_eq_mul, nsmul_eq_mul, Nat.cast_sum,
      Nat.cast_mul, Nat.cast_pow, Finset.mul_sum]
    refine Finset.sum_congr rfl fun v _ => ?_
    rw [hom, eqn_to_divisor]
    have hp : (p : ℝ) ≠ 0 := by exact_mod_cast (Fact.out : p.Prime).ne_zero
    field_simp
    ring
  have h' : (bounded_height_framework.E.diophantine_approximation_main_4.indicator_nonneg_real p (m + 1) k τ a : ℝ) ≤ ((p ^ m * E : ℕ) : ℝ) := by
    rw [key]
    push_cast
    exact mul_le_mul_of_nonneg_left h (by positivity)
  simpa using (by exact_mod_cast h' : bounded_height_framework.E.diophantine_approximation_main_4.indicator_nonneg_real p (m + 1) k τ a ≤ p ^ m * E)

theorem weighted_degree_range (hn : 0 < n) (τ : ι → ℝ) (N : ℕ) (F : computable_with_exp_bound (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) (fun _ : index_type_v1 ι Unit s => n))
    (hF : ∀ a ∈ F.support, bounded_height_framework.E.diophantine_approximation_main_4.indicator_nonneg_real p n k τ a ≤ N) :
    matrix_step_filtration_foundations p (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) n k hn τ N F ∈ support_exact_submodule p (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) n k τ N := by
  refine Submodule.sum_mem _ fun a ha => ?_
  refine (MvPolynomial.mem_restrictSupport_iff _).2 fun b hb => ?_
  obtain rfl := Finset.mem_singleton.mp (MvPolynomial.support_monomial_subset hb)
  show bounded_height_framework.E.diophantine_approximation_main_4.indicator_nonneg_real p n k τ _ = N
  have h1 : bounded_height_framework.E.diophantine_approximation_main_4.indicator_nonneg_real p n k τ (Finsupp.single (constant_degree_element (ι := ι) (φ := Unit) (s := s) n hn) (N - bounded_height_framework.E.diophantine_approximation_main_4.indicator_nonneg_real p n k τ a)) =
      N - bounded_height_framework.E.diophantine_approximation_main_4.indicator_nonneg_real p n k τ a := by
    show Finsupp.weight (fun v : tree_node_tree_pullback_submodule (fun _ : index_type_v1 ι Unit s => n) => nat_weight_function n k τ v.1.1 * p ^ v.1.2)
      (Finsupp.single _ _) = _
    rw [Finsupp.weight_single, smul_eq_mul]
    show _ * (1 * p ^ 0) = _
    rw [pow_zero, mul_one, mul_one]
  have h2 := hF a ha
  rw [show bounded_height_framework.E.diophantine_approximation_main_4.indicator_nonneg_real p n k τ (a + _) = bounded_height_framework.E.diophantine_approximation_main_4.indicator_nonneg_real p n k τ a + bounded_height_framework.E.diophantine_approximation_main_4.indicator_nonneg_real p n k τ _ from map_add _ _ _, h1]
  omega

end weight_exponent_support_bounds

open weight_exponent_support_bounds in
theorem witt_vector_theorem_hypotheses_conclusion : weight_exponent_support_bounds := by
  intro _ _ h_left_kernel_2 h_intro_56 scaled_bound ι s n k hn τ p _ E P hP m z' h_convolution_2 house_zero_eq_zero_house_function_and_theta_polynomials
  set c : probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p := (z' zero_label).coeff 0 with h_c_def_5
  have unitary_inverse_product : m.coeff 0 * c = 1 := by
    rw [h_c_def_5, ← WittVector.mul_coeff_zero, h_convolution_2, WittVector.one_coeff_zero]
  have hc : c ≠ 0 := by
    rintro h
    rw [h, mul_zero] at unitary_inverse_product
    exact zero_ne_one unitary_inverse_product
  have hcc : WittVector.teichmuller p c * WittVector.teichmuller p c⁻¹ = 1 := by
    rw [← map_mul, mul_inv_cancel₀ hc, map_one]
  set x : index_type_v1 ι Unit s → witt_vector_over_Zp p := fun l => WittVector.teichmuller p (c⁻¹ ^ nat_weight_function n k τ l) * z' l with hx
  have hxt : (x zero_label).coeff 0 = 1 := by
    simp only [hx, WittVector.mul_coeff_zero, WittVector.teichmuller_coeff_zero]
    rw [show nat_weight_function n k τ (zero_label : index_type_v1 ι Unit s) = 1 from rfl, pow_one, ← h_c_def_5, inv_mul_cancel₀ hc]
  have hW := weighted_degree_range (k := k) hn τ (p ^ (n - 1) * E)
    (witt_algebra_map (s := s) (φ := Unit) p (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) n k τ P)
    fun a ha => weighted_sum_bound_by_prime_power hn τ E a (((Finsupp.mem_supported (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) _).mp hP) ha)
  have h1 := h_left_kernel_2 ι s n k τ p _ _ hW z' c⁻¹
  have h0 : ev (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) _ z' (matrix_step_filtration_foundations p (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) n k hn τ (p ^ (n - 1) * E)
      (witt_algebra_map (s := s) (φ := Unit) p (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) n k τ P)) = 0 := house_zero_eq_zero_house_function_and_theta_polynomials
  rw [h0, mul_zero] at h1
  have h2 : ev (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) _ x (witt_algebra_map (s := s) (φ := Unit) p (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) n k τ P) = 0 := by
    rw [← h_intro_56 ι s n k hn τ p E _ x hxt]
    exact h1
  have boolean_component_weight : (WittVector.teichmuller p c * m) * x zero_label = 1 := by
    simp only [hx]
    rw [show nat_weight_function n k τ (zero_label : index_type_v1 ι Unit s) = 1 from rfl, pow_one,
      show WittVector.teichmuller p c * m * (WittVector.teichmuller p c⁻¹ * z' zero_label) =
        (WittVector.teichmuller p c * WittVector.teichmuller p c⁻¹) * (m * z' zero_label) by ring, hcc, h_convolution_2, one_mul]
  rw [scaled_bound ι s n k τ p P x _ hn hxt boolean_component_weight] at h2
  refine Eq.trans ?_ h2
  refine congrArg (fun y => ev (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) _ y P) (funext fun l => ?_)
  simp only [hx]
  rw [show nat_weight_function n k τ (Sum.inl l : index_type_v1 ι Unit s) = sum_lo_sq_times n k τ l from rfl, map_pow,
    show (WittVector.teichmuller p c * m) ^ sum_lo_sq_times n k τ l *
        (WittVector.teichmuller p c⁻¹ ^ sum_lo_sq_times n k τ l * z' (Sum.inl l)) =
      (WittVector.teichmuller p c * WittVector.teichmuller p c⁻¹) ^ sum_lo_sq_times n k τ l *
        (m ^ sum_lo_sq_times n k τ l * z' (Sum.inl l)) by ring, hcc, one_pow, one_mul]

end bounded_height_framework.algebraic_number_theory_minkowski.diophantine_approximation_main_4
