module
public import Proofs.frobenius_weighted_homogeneity

@[expose] public section

noncomputable section
namespace bounded_height_framework.diophantine_approximation_bounds_2.polynomial_data_structure
open entropy_decomposition_determinant entropy_decomposition_determinant.module_map_teichmuller.graded_ideal_witt_constructions MvPolynomial

theorem witt_vector_diophantine_approximation (hB : discriminant_bound_for_good_primes) (hD : two_relatively_prime_linear_forms_exist) (h2 : main_vanishing_existence_weighted_homogeneity_frobenius_approximation) (hS : invariant_under_linear_change) (hE : weighted_homogeneity_bound) (h3 : main_approximation_expansion) : witt_vector_diophantine_approximation_statement := by
  intro a b δ Φ hΦ
  obtain ⟨D, hD0, h_analytic_5, hg⟩ := hB a b δ Φ hΦ
  refine ⟨D, hD0, h_analytic_5, ?_⟩
  intro ν hν p hp h_dvd_discr h_intro_83 x hx
  have p_ge_five : δ + 2 < p := by
    have h1 : δ + ν + 2 ≤ (δ + ν + 2) ^ 5 := Nat.le_self_pow (by norm_num) _
    omega
  have cone_satisfaction_2 : algebraic_integer_discriminant_bounds p a b Φ := hg p hp h_dvd_discr (by omega)
  obtain ⟨l₁, m₁, l₂, m₂, w₁, w₂, -, -, hr₁, hd₁, -, -, -, -, -⟩ := hD p a b δ Φ hΦ cone_satisfaction_2 p_ge_five
  obtain ⟨Q, E, T, hT, h_t_upper, hiso, h_sum_elim_comp, hind, kernel_nonzero⟩ := h2 p a b δ ν l₁ m₁ Φ x hΦ cone_satisfaction_2 hν h_intro_83 hr₁ hd₁ hx
  have hpos : (0 : ℝ) < p := by exact_mod_cast hp.out.pos
  refine ⟨pair_shift p a b Q, (E : ℝ) / p, ?_, hE p a b E Q hiso, kernel_nonzero, ?_⟩
  · rw [div_le_iff₀ hpos]
    linarith [mul_comm (p : ℝ) (Real.sqrt (δ * (a + b)) * (ν + 1 / 2) + 1)]
  · exact h3 p a b δ ν E T Φ Q hΦ cone_satisfaction_2 hν h_intro_83 hT h_t_upper hiso
      (fun l m hr hd => hS p a b δ (p * ν) Φ l₁ m₁ l m Q hΦ cone_satisfaction_2 p_ge_five hr₁ hd₁ hr hd hind)

end bounded_height_framework.diophantine_approximation_bounds_2.polynomial_data_structure
