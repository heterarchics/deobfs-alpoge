module
public import Proofs.number_field_p_adic
public import Proofs.diophantine_core_condition

@[expose] public section

noncomputable section
namespace bounded_height_framework.V.number_field_p_adic_transfer
open entropy_decomposition_determinant entropy_decomposition_determinant.module_map_teichmuller.graded_ideal_witt_constructions MvPolynomial NumberField Module
open bounded_height_framework.height_bound_monomial_system (log_house discr_log_bound_height_bound_monomial_system)

theorem main_theorem_part_one_instance : main_theorem_part_one_number_field_p_adic_transfer := by
  intro h_intro_var_16 h_nondeg_jacobian_lift d ι κ _ _ n s k hn hk
  obtain ⟨c, h_c_def⟩ : ∃ c : ℕ, c = 5 * k * (d + 1) := ⟨_, rfl⟩
  have hc : 0 < c := by rw [h_c_def]; positivity
  have degree_le_x : k ≤ c * k := Nat.le_mul_of_pos_left k hc
  obtain ⟨J₀, Q, hC⟩ := h_nondeg_jacobian_lift d ι κ n s (c * k) hn (Nat.mul_pos hc hk)
  have hQ : (0 : ℝ) < (Q : ℝ) + J₀ + 1 := by positivity
  refine ⟨1 / ((Q : ℝ) + J₀ + 1), by positivity, ?_⟩
  intro F _ _ hd J z r u g τ γ M h_log_d_le_e hz hr hg hM h_main_2
  obtain ⟨hD1, analyticity_hyp⟩ := h_intro_var_16 F
  have scale : ∀ x : ℝ, x ≤ 1 / ((Q : ℝ) + J₀ + 1) * J → ((Q : ℝ) + J₀ + 1) * x ≤ J := fun x hx => by
    have := mul_le_mul_of_nonneg_left hx hQ.le
    rwa [← mul_assoc, mul_one_div_cancel hQ.ne', one_mul] at this
  have scaled_result := scale _ h_log_d_le_e
  have hJ1 : (Q : ℝ) + J₀ + 1 ≤ J := by nlinarith
  have j_squared_eq_neg_one : 0 < J := by linarith [(Nat.cast_nonneg Q : (0 : ℝ) ≤ Q), (Nat.cast_nonneg J₀ : (0 : ℝ) ≤ J₀)]
  have from_membership : (1 : ℝ) ≤ k := Nat.one_le_cast.2 hk
  have hcR : (c : ℝ) = 5 * k * (d + 1) := by rw [h_c_def]; push_cast; ring
  have hc1 : (1 : ℝ) ≤ c := Nat.one_le_cast.2 hc
  have hcpos : (0 : ℝ) < c := by linarith
  have moller_character_formula : (0 : ℝ) ≤ d := Nat.cast_nonneg d
  have h_period_domain_exists : J ≤ c * J := by nlinarith
  have h_cast_mul_eq : ((c * k : ℕ) : ℝ) = c * k := by push_cast; ring
  obtain ⟨p, hp, σ, h_mem_filter_snd, hkp, hnorm, hG⟩ := hC F hd (c * J) z r u g (fun l => τ l / c) (fun j => γ j / c) M
    (by nlinarith [(Nat.cast_nonneg Q : (0 : ℝ) ≤ Q)])
    (by
      have : (Q : ℝ) * discr_log_bound_height_bound_monomial_system F ≤ ((Q : ℝ) + J₀ + 1) * discr_log_bound_height_bound_monomial_system F := by
        apply mul_le_mul_of_nonneg_right _ (by linarith)
        linarith [(Nat.cast_nonneg J₀ : (0 : ℝ) ≤ J₀)]
      have e : discr_log_bound_height_bound_monomial_system F = 1 + Real.log |(discr F : ℝ)| := rfl
      rw [← e]
      linarith)
    (fun l => by
      refine ⟨?_, ?_⟩
      · have h1 : log_house (z l) ≤ τ l * J := (hz l).1
        have e : τ l / c * (c * J) = τ l * J := by field_simp
        rw [e]
        exact h1
      · rw [div_le_iff₀ hcpos, hcR]
        nlinarith [(hz l).2])
    (fun i => by
      refine ⟨((hr i).1).trans degree_le_x, fun a => ?_, (hr i).2.2⟩
      have h1 := scale _ ((hr i).2.1 a)
      have h0 : 0 ≤ log_house ((r i).coeff a) := (analyticity_hyp ((r i).coeff a) 1).2.2.2.1
      have h2 : (Q : ℝ) * log_house ((r i).coeff a) ≤ J := by
        nlinarith [(Nat.cast_nonneg J₀ : (0 : ℝ) ≤ J₀)]
      exact h2.trans h_period_domain_exists)
    (fun j hj => by
      obtain ⟨hg1, h_diag_bound, hγ⟩ := hg j hj
      have hn1 : negation_vector (Algebra.norm ℤ (z (u j))) ≤ d * log_house (z (u j)) := by
        have := (analyticity_hyp (z (u j)) 1).2.2.2.2.2.2.1
        rwa [hd] at this
      have coordinate_satisfies_H : log_house (z (u j)) ≤ k * J := by
        nlinarith [(hz (u j)).1, (hz (u j)).2]
      refine ⟨hg1.trans degree_le_x, ?_, div_nonneg h_diag_bound hcpos.le, ?_⟩
      · rw [hcR]
        nlinarith [mul_le_mul_of_nonneg_left coordinate_satisfies_H moller_character_formula]
      · have e₁ : γ j / c + 1 / ((c * k : ℕ) : ℝ) = (γ j + 1 / k) / c := by
          rw [h_cast_mul_eq]
          field_simp
        have e₂ : (g j : ℝ) * (negation_vector (Algebra.norm ℤ (z (u j))) / (c * J)) =
            (g j * (negation_vector (Algebra.norm ℤ (z (u j))) / J)) / c := by
          field_simp
        rw [e₁, e₂]
        exact div_le_div_of_nonneg_right hγ hcpos.le)
    hM
    (by
      rw [h_cast_mul_eq]
      have transition_matrix_existence : (0 : ℝ) ≤ k := by linarith
      have : (k : ℝ) * J ≤ (c * k) * (c * J) := mul_le_mul (by nlinarith) h_period_domain_exists j_squared_eq_neg_one.le (by positivity)
      linarith)
  exact ⟨p, hp, σ, h_mem_filter_snd, lt_of_le_of_lt degree_le_x hkp, hnorm, fun G hG' =>
    hG G (bounded_height_framework.height_bound_implications.Core.null_monotone_in_parameters_core_diophantine_approximation p _ n degree_le_x hcpos _ _ γ _ s hG')⟩

end bounded_height_framework.V.number_field_p_adic_transfer
