module
public import Proofs.homogenized_polynomial_height
public import Proofs.resultant_separability
public import Proofs.squarefree_value_density_2
public import Proofs.resultant_height_bounds_2

@[expose] public section

noncomputable section
namespace bounded_height_framework.squarefree_value_density_3
open Polynomial NumberField

theorem squarefree_count_lower_bound (hH : homogenized_is_homogeneous_squarefree_value_density_3) (hS : homogenized_squarefree) (hC : bivariate_monomial_embedding) (hE : homogenized_evaluation_formula)
    (hT : ring_integer_ideal_norm) (hR : rational_height_formula) (hQ : ring_of_integers_Q_properties_squarefree_value_density_3_2) {n : ℕ} {δ A : ℝ} (hn : 1 ≤ n)
    (hF : bounded_height_framework.height_bound_framework.height_lower_bound_property_height_bound_framework_4 1 (n + 1) δ A) : separable_poly_log_height_bound n δ A := by
  intro g hg hsep B hB a b hab kernel_nonzero h_log_height_bound_3
  have hb : b ≠ 0 := left_ne_zero_of_mul kernel_nonzero
  have key := hF ℚ (Module.finrank_self ℚ) (row_add_scaled g) (hg ▸ hH g) (hS g (hg ▸ hn) hsep) B (hC g B hB)
    (a : 𝓞 ℚ) (b : 𝓞 ℚ) (hQ.2 b hb) (by rw [hE]; exact hQ.2 _ kernel_nonzero)
    (by rw [hQ.1, hR a b hab hb]; exact h_log_height_bound_3)
  rw [hR a b hab hb] at key
  have hc := hT (n + 1) (row_add_scaled g) a b _ hab kernel_nonzero (hE g a b)
  push_cast at key
  linarith

theorem squarefree_count_upper_bound_squarefree_value_density_3 (hS : root_separation_coprimality) (h3 : no_three_term_arithmetic_progression_in_values_squarefree_value_density_3_2) (hW : sub_3) {f : ℤ[X]}
    (hsep : (f.map (Int.castRingHom ℚ)).Separable) (hr : 1 ≤ f.natDegree) {A : ℝ}
    (hL : separable_poly_log_height_bound (3 * f.natDegree) (1 / 4) A) :
    ∃ C : ℝ, ∀ X : ℕ, (count_small_prime_square_divisors f X : ℝ) ≤ C * (X : ℝ) ^ (1 - epsilon_bound_squarefree_value_density_3 f.natDegree A) := by
  obtain ⟨l₀, hl⟩ := hS f hsep
  obtain ⟨M, hM⟩ := h3 f A l₀ hsep hr hL hl
  have hη : 0 < epsilon_bound_squarefree_value_density_3 f.natDegree A := by unfold epsilon_bound_squarefree_value_density_3; positivity
  have h_lift_solution : epsilon_bound_squarefree_value_density_3 f.natDegree A ≤ 1 / 2 := (h_density_bound hr).trans (by norm_num)
  obtain ⟨C, hC⟩ := hW (small_prime_square_divisor f) _ l₀ M hη h_lift_solution hM
  exact ⟨C, fun X => hC X⟩
where
  h_density_bound {r : ℕ} {A : ℝ} (hr : 1 ≤ r) : epsilon_bound_squarefree_value_density_3 r A ≤ 1 / 8 := by
    have h1 : (1 : ℝ) ≤ r := by exact_mod_cast hr
    have z_sub_x_ne_zero : (8 : ℝ) ≤ 8 * r * (|A| + 1) := by nlinarith [abs_nonneg A]
    unfold epsilon_bound_squarefree_value_density_3
    rw [div_le_div_iff₀ (by linarith) (by norm_num)]
    linarith

theorem squarefree_count_power_saving (hH : homogenized_is_homogeneous_squarefree_value_density_3) (hS : homogenized_squarefree) (hC : bivariate_monomial_embedding) (hE : homogenized_evaluation_formula)
    (hT : ring_integer_ideal_norm) (hR : rational_height_formula) (hQ : ring_of_integers_Q_properties_squarefree_value_density_3_2) (main_implication_6 : root_separation_coprimality) (h3 : no_three_term_arithmetic_progression_in_values_squarefree_value_density_3_2) (hW : sub_3)
    {f : ℤ[X]} (hsep : (f.map (Int.castRingHom ℚ)).Separable) (hr : 1 ≤ f.natDegree) {A : ℝ}
    (hF : bounded_height_framework.height_bound_framework.height_lower_bound_property_height_bound_framework_4 1 (3 * f.natDegree + 1) (1 / 4) A) :
    ∃ C : ℝ, ∀ X : ℕ, (count_small_prime_square_divisors f X : ℝ) ≤ C * (X : ℝ) ^ (1 - epsilon_bound_squarefree_value_density_3 f.natDegree A) :=
  squarefree_count_upper_bound_squarefree_value_density_3 main_implication_6 h3 hW hsep hr (squarefree_count_lower_bound hH hS hC hE hT hR hQ (by omega) hF)

theorem k_free_count_asymptotic (hH : homogenized_is_homogeneous_squarefree_value_density_3) (hS : homogenized_squarefree) (hC : bivariate_monomial_embedding) (hE : homogenized_evaluation_formula)
    (hT : ring_integer_ideal_norm) (hR : rational_height_formula) (hQ : ring_of_integers_Q_properties_squarefree_value_density_3_2) (main_implication_6 : root_separation_coprimality) (h3 : no_three_term_arithmetic_progression_in_values_squarefree_value_density_3_2) (hW : sub_3)
    (hM : counting_asymptotic) {f : ℤ[X]} (hsep : (f.map (Int.castRingHom ℚ)).Separable) (hr : 1 ≤ f.natDegree) {k : ℕ}
    (hk : 2 ≤ k) {A : ℝ} (hF : bounded_height_framework.height_bound_framework.height_lower_bound_property_height_bound_framework_4 1 (3 * f.natDegree + 1) (1 / 4) A) :
    ∃ C : ℝ, ∀ X : ℕ, |(count_kfree_evals f k X : ℝ) - dirichlet_series_root_count f k * X| ≤ C * (X : ℝ) ^ (1 - epsilon_bound_squarefree_value_density_3 f.natDegree A / 2) :=
  hM f k _ hsep hr hk (by unfold epsilon_bound_squarefree_value_density_3; positivity) (squarefree_count_upper_bound_squarefree_value_density_3.h_density_bound hr)
    (squarefree_count_power_saving hH hS hC hE hT hR hQ main_implication_6 h3 hW hsep hr hF)

theorem infinitely_many_squarefree_values_squarefree_value_density_3_2 (hH : homogenized_is_homogeneous_squarefree_value_density_3) (hS : homogenized_squarefree) (hC : bivariate_monomial_embedding)
    (hE : homogenized_evaluation_formula) (hT : ring_integer_ideal_norm) (hR : rational_height_formula) (hQ : ring_of_integers_Q_properties_squarefree_value_density_3_2) (main_implication_6 : root_separation_coprimality) (h3 : no_three_term_arithmetic_progression_in_values_squarefree_value_density_3_2)
    (hW : sub_3) (hP : infinitely_many_squarefree_values_squarefree_value_density_3_3) {f : ℤ[X]} (hsep : (f.map (Int.castRingHom ℚ)).Separable)
    (hr : 1 ≤ f.natDegree) (hl : locally_squarefree_mod_primes f) {A : ℝ}
    (hF : bounded_height_framework.height_bound_framework.height_lower_bound_property_height_bound_framework_4 1 (3 * f.natDegree + 1) (1 / 4) A) :
    {p : ℕ | p.Prime ∧ Squarefree (f.eval (p : ℤ))}.Infinite :=
  hP f _ hsep hr hl (by unfold epsilon_bound_squarefree_value_density_3; positivity) (squarefree_count_upper_bound_squarefree_value_density_3.h_density_bound hr)
    (squarefree_count_power_saving hH hS hC hE hT hR hQ main_implication_6 h3 hW hsep hr hF)

theorem sieve_estimate_multivariate (hH : homogeneous_resultant_degree_squarefree_value_density_3_2) (hS : homogenize_degree_bounds) (hC : multivariate_polynomial_homogenization)
    (hE : resultant_homogenization_identity) (hT : resultant_valuation_height_one) (hB : algebraic_integer_norm_height_nonneg) {d n : ℕ} {δ A : ℝ} (hn : 2 ≤ n) (hδ : δ ≤ 1)
    (hA : 0 ≤ A) (hF : bounded_height_framework.height_bound_framework.height_lower_bound_property_height_bound_framework_4 d (n + 1) δ A) : separable_root_height_bound_property d n δ A := by
  intro F _ _ hd g hg hsep B h_l1_norm_height x hx
  obtain ⟨hz, hD, hrep⟩ := hB F
  obtain ⟨a, b, hb, rfl⟩ := hrep x
  have hB0 : 0 ≤ B := le_trans (Real.log_nonneg (le_max_left _ _)) (h_l1_norm_height 0)
  have hn' : (0 : ℝ) ≤ (n : ℝ) - 1 - δ := by
    have : (2 : ℝ) ≤ n := by exact_mod_cast hn
    linarith
  by_cases h_log_height_bound_3 : A * (bounded_height_framework.height_bound_monomial_system.discr_log_bound_height_bound_monomial_system F + B) ≤ diophantine_approximation_height_bounds.ht ((a : F) / b)
  · have complex_sign_to_zmod2 : bounded_height_framework.height_bound_framework.eval_two_var_poly (homogenize_polynomial_squarefree_value_density_3 g) a b ≠ 0 := by
      intro h0
      have h1 := hE F g a b hb
      rw [h0] at h1
      have hb' : (b : F) ≠ 0 := by exact_mod_cast hb
      have h2 : (b : F) ^ (g.natDegree + 1) * aeval ((a : F) / b) g ≠ 0 := mul_ne_zero (pow_ne_zero _ hb') hx
      exact h2 (by rw [← h1]; rfl)
    have key := hF F hd (homogenize_polynomial_squarefree_value_density_3 g) (hg ▸ hH F g) (hS F g (by omega) hsep) B (hC F g B h_l1_norm_height) a b hb complex_sign_to_zmod2 h_log_height_bound_3
    have ht := hT F g a b hb hx
    rw [hg] at ht
    push_cast at key
    have : 0 ≤ ((n : ℝ) - 1 - δ) * A * (bounded_height_framework.height_bound_monomial_system.discr_log_bound_height_bound_monomial_system F + B) := by positivity
    linarith
  · have h2 : ((n : ℝ) - 1 - δ) * diophantine_approximation_height_bounds.ht ((a : F) / b) ≤ ((n : ℝ) - 1 - δ) * (A * (bounded_height_framework.height_bound_monomial_system.discr_log_bound_height_bound_monomial_system F + B)) :=
      mul_le_mul_of_nonneg_left (le_of_lt (not_le.mp h_log_height_bound_3)) hn'
    have := hz g ((a : F) / b)
    linarith

theorem squarefree_density_limit (hH : homogenized_is_homogeneous_squarefree_value_density_3) (hS : homogenized_squarefree) (hC : bivariate_monomial_embedding)
    (hE : homogenized_evaluation_formula) (hT : ring_integer_ideal_norm) (hR : rational_height_formula) (hQ : ring_of_integers_Q_properties_squarefree_value_density_3_2) (main_implication_6 : root_separation_coprimality) (h3 : no_three_term_arithmetic_progression_in_values_squarefree_value_density_3_2)
    (hW : sub_3) (hD : squarefree_density_convergence) (hA : primorial_totient_bound) (f_var : dirichlet_arithmetic_progression) {f : ℤ[X]}
    (hsep : (f.map (Int.castRingHom ℚ)).Separable) (hr : 1 ≤ f.natDegree) {A : ℝ}
    (hF : bounded_height_framework.height_bound_framework.height_lower_bound_property_height_bound_framework_4 1 (3 * f.natDegree + 1) (1 / 4) A) :
    ∃ c : ℝ, (locally_squarefree_mod_primes f → 0 < c) ∧ Filter.Tendsto (local_density_ratio f) Filter.atTop (nhds c) ∧
      Filter.Tendsto (fun X : ℕ => (squarefree_value_prime_count f X : ℝ) * Real.log X / X) Filter.atTop (nhds c) := by
  obtain ⟨c, h1, h2⟩ := hD f_var f _ hsep hr (by unfold epsilon_bound_squarefree_value_density_3; positivity) (squarefree_count_upper_bound_squarefree_value_density_3.h_density_bound hr)
    (squarefree_count_power_saving hH hS hC hE hT hR hQ main_implication_6 h3 hW hsep hr hF)
  refine ⟨c, fun hl => ?_, h1, h2⟩
  obtain ⟨c₀, hc₀, hle⟩ := hA f hsep hr hl
  have hpos : ∀ z, 0 < ((primorial_squared z).totient : ℝ) := fun z => by
    have : 0 < primorial_squared z := pow_pos (primorial_pos z) 2
    exact_mod_cast Nat.totient_pos.mpr this
  have independent_on_Z : ∀ z, c₀ ≤ local_density_ratio f z := fun z => by
    unfold local_density_ratio
    rw [le_div_iff₀ (hpos z)]
    exact hle z
  exact lt_of_lt_of_le hc₀ (ge_of_tendsto' h1 independent_on_Z)

end bounded_height_framework.squarefree_value_density_3
