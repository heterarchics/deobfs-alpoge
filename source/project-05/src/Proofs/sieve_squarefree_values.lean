module
public import Proofs.squarefree_value_density
public import Proofs.squarefree_counting_conjecture

@[expose] public section

noncomputable section
namespace bounded_height_framework.squarefree_value_density_3
open Polynomial

def uniform_sieve_bound_hypothesis : Prop := ∀ q t : ℕ, 3 ≤ q → ∃ A : ℝ, 0 ≤ A ∧ bounded_height_framework.height_bound_framework.height_lower_bound_property_height_bound_framework_4 1 q (1 / ((t : ℝ) + 1)) A

theorem main_result_from_sieve_and_homogenization (hH : homogenized_is_homogeneous_squarefree_value_density_3) (hS : homogenized_squarefree) (hC : bivariate_monomial_embedding)
    (hE : homogenized_evaluation_formula) (hT : ring_integer_ideal_norm) (hR : rational_height_formula) (hQ : ring_of_integers_Q_properties_squarefree_value_density_3_2) (h : uniform_sieve_bound_hypothesis) : uniform_batier_prop := by
  intro n t hn
  obtain ⟨A, hA, hF⟩ := h (n + 1) t (by omega)
  exact ⟨A, hA, squarefree_count_lower_bound hH hS hC hE hT hR hQ (by omega) hF⟩

theorem sieve_bound_specialization (h : uniform_sieve_bound_hypothesis) (r : ℕ) (hr : 1 ≤ r) :
    ∃ A : ℝ, 0 ≤ A ∧ bounded_height_framework.height_bound_framework.height_lower_bound_property_height_bound_framework_4 1 (3 * r + 1) (1 / 4) A := by
  obtain ⟨A, hA, hF⟩ := h (3 * r + 1) 3 (by omega)
  refine ⟨A, hA, ?_⟩
  convert hF using 2
  norm_num

open scoped Classical in
theorem squarefree_counting_asymptotic_squarefree_value_density_3 (hH : homogenized_is_homogeneous_squarefree_value_density_3) (hS : homogenized_squarefree) (hC : bivariate_monomial_embedding)
    (hE : homogenized_evaluation_formula) (hT : ring_integer_ideal_norm) (hR : rational_height_formula) (hQ : ring_of_integers_Q_properties_squarefree_value_density_3_2) (main_implication_6 : root_separation_coprimality)
    (h3 : no_three_term_arithmetic_progression_in_values_squarefree_value_density_3_2) (hW : sub_3) (hM : counting_asymptotic) (trunc_error_bound_2 : separable_counting_conjecture) (h_bilinear_bound_2 : squarefree_iff_x)
    (hK : kfree_count_constant_polynomial) (h : uniform_sieve_bound_hypothesis) :
    ∀ f : ℤ[X], (f.map (Int.castRingHom ℚ)).Separable → ∃ η > (0 : ℝ), ∃ C : ℝ, ∀ X : ℕ, 1 ≤ X →
      |(((Finset.Icc 1 X).filter fun m : ℕ => Squarefree (f.eval (m : ℤ))).card : ℝ) -
          valuation_height_bounds_4.squarefree_value_density.singular_series_univariate f 2 * X| ≤ C * (X : ℝ) ^ (1 - η) := by
  intro f hsep
  have h_factorization_7 : ∀ X : ℕ, ((Finset.Icc 1 X).filter fun m : ℕ => Squarefree (f.eval (m : ℤ))).card = count_kfree_evals f 2 X := by
    intro X
    unfold count_kfree_evals
    congr 1
    ext m
    simp only [Finset.mem_filter]
    exact and_congr_right fun _ => h_bilinear_bound_2 _
  rw [← trunc_error_bound_2 f hsep 2 le_rfl]
  rcases Nat.eq_zero_or_pos f.natDegree with h0 | hr
  · refine ⟨1, one_pos, 0, fun X _ => ?_⟩
    rw [h_factorization_7, hK f hsep h0 2 le_rfl X, sub_self, abs_zero, zero_mul]
  · obtain ⟨A, -, hF⟩ := sieve_bound_specialization h f.natDegree hr
    obtain ⟨C, hC'⟩ := k_free_count_asymptotic hH hS hC hE hT hR hQ main_implication_6 h3 hW hM hsep hr le_rfl hF
    exact ⟨epsilon_bound_squarefree_value_density_3 f.natDegree A / 2, by unfold epsilon_bound_squarefree_value_density_3; positivity, C, fun X _ => by rw [h_factorization_7]; exact hC' X⟩

theorem infinitely_many_prime_squarefree_values_squarefree_value_density_3_3 (hH : homogenized_is_homogeneous_squarefree_value_density_3) (hS : homogenized_squarefree) (hC : bivariate_monomial_embedding)
    (hE : homogenized_evaluation_formula) (hT : ring_integer_ideal_norm) (hR : rational_height_formula) (hQ : ring_of_integers_Q_properties_squarefree_value_density_3_2) (main_implication_6 : root_separation_coprimality)
    (h3 : no_three_term_arithmetic_progression_in_values_squarefree_value_density_3_2) (hW : sub_3) (hP : infinitely_many_squarefree_values_squarefree_value_density_3_3) (hK : squarefree_basic_lemmas) (hL : local_condition_implies)
    (h : uniform_sieve_bound_hypothesis) :
    ∀ f : ℤ[X], (f.map (Int.castRingHom ℚ)).Separable →
      (∀ l : ℕ, l.Prime → ∃ a : ℤ, IsCoprime a l ∧ ¬ ((l : ℤ) ^ 2 ∣ f.eval a)) →
        {p : ℕ | p.Prime ∧ Squarefree (f.eval (p : ℤ))}.Infinite := by
  intro f hsep hloc
  rcases Nat.eq_zero_or_pos f.natDegree with h0 | hr
  · exact hK f hsep h0 hloc
  · obtain ⟨A, -, hF⟩ := sieve_bound_specialization h f.natDegree hr
    exact infinitely_many_squarefree_values_squarefree_value_density_3_2 hH hS hC hE hT hR hQ main_implication_6 h3 hW hP hsep hr (hL f hloc) hF

end bounded_height_framework.squarefree_value_density_3
