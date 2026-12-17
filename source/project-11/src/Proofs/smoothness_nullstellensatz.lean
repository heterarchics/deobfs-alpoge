import Proofs.adic_nullstellensatz_height
import Proofs.vanishing_height_closure
section

noncomputable section
namespace multivariate_polynomial_homogeneous.polynomial_system_degree_bounds
open bounded_height_framework bounded_height_framework.diophantine_approximation_bounds_2 bounded_height_framework.diophantine_approximation_bounds_2.height_and_lattice_definitions
open entropy_decomposition_determinant entropy_decomposition_determinant.module_map_teichmuller.graded_ideal_witt_constructions MvPolynomial _root_.NumberField bounded_height_framework

theorem main_result_proof_3 : k_squared_reduction_height_and_lattice_definitions_2 := by
  intro d ι κ _ _ n s k J₀ Q hk h F _ _ hd J z ρ u g τ γ M left_kernel_of_one_minus_eps hD hz hρ hu hM h_main_2
  have ceiling_quotient_formula : (1 : ℝ) ≤ k := Nat.one_le_cast.2 hk
  have transition_matrix_existence : (k : ℝ) ≠ 0 := by positivity
  have hc : (0 : ℝ) < 5 * k := by positivity
  have eisenstein_lambert_series : 0 ≤ J := (Nat.cast_nonneg J₀).trans left_kernel_of_one_minus_eps
  have degree_le_x : k ≤ 5 * k ^ 2 := by nlinarith
  have h_period_domain_exists : J ≤ 5 * k * J := by nlinarith
  obtain ⟨p, hp, σ, h_mem_filter_snd, hkp, hσ, hG⟩ := h F hd (5 * k * J) z ρ u g (fun l => τ l / (5 * k))
    (fun j => γ j / (5 * k)) M (left_kernel_of_one_minus_eps.trans h_period_domain_exists) (hD.trans h_period_domain_exists)
    (fun l => ⟨(hz l).1.trans_eq (by field_simp), by rw [div_le_iff₀ hc]; linarith [(hz l).2]⟩)
    (fun i => ⟨(hρ i).1.trans degree_le_x, fun a => ((hρ i).2.1 a).trans h_period_domain_exists, (hρ i).2.2⟩)
    (fun j hj => by
      obtain ⟨h₁, h₂, h₃, h₄⟩ := hu j hj
      refine ⟨h₁.trans degree_le_x, by linarith, div_nonneg h₃ hc.le, ?_⟩
      have e₁ : γ j / (5 * k) + 1 / ((5 * k ^ 2 : ℕ) : ℝ) = (γ j + 1 / k) / (5 * k) := by
        push_cast
        field_simp
      have e₂ : (g j : ℝ) * (bounded_height_framework.negation_vector (Algebra.norm ℤ (z (u j))) / (5 * k * J)) =
          (g j : ℝ) * (bounded_height_framework.negation_vector (Algebra.norm ℤ (z (u j))) / J) / (5 * k) := by
        rw [mul_comm (5 * (k : ℝ)) J, ← div_div, mul_div_assoc]
      rw [e₁, e₂]
      exact div_le_div_of_nonneg_right h₄ hc.le)
    hM (h_main_2.trans (mul_le_mul (Nat.cast_le.2 degree_le_x) h_period_domain_exists eisenstein_lambert_series (Nat.cast_nonneg _)))
  exact ⟨p, hp, σ, h_mem_filter_snd, degree_le_x.trans_lt hkp, hσ, fun G hG' =>
    hG G (number_field_height_closure.null_bound_monotone_in_k p _ n degree_le_x hc _ (fun q : ι × Fin d => τ q.1) γ _ s hG')⟩

end multivariate_polynomial_homogeneous.polynomial_system_degree_bounds
