module
public import Proofs.witt_vector_teichmuller_transfer
public import Proofs.diophantine_core_condition

@[expose] public section

noncomputable section
namespace bounded_height_framework.V.algebraic_independence_bounding.matrix_word_data
open entropy_decomposition_determinant entropy_decomposition_determinant.module_map_teichmuller.graded_ideal_witt_constructions MvPolynomial NumberField Module
open bounded_height_framework.height_bound_monomial_system (log_house discr_log_bound_height_bound_monomial_system)
open Fintype (card)

private theorem discriminant_log_bound_at_least_one_height_bound_monomial_system (F : Type) [Field F] [NumberField F] : 1 ≤ discr_log_bound_height_bound_monomial_system F := by
  have h : (1 : ℝ) ≤ |(discr F : ℝ)| := by exact_mod_cast Int.one_le_abs (discr_ne_zero F)
  have := Real.log_nonneg h
  simp only [discr_log_bound_height_bound_monomial_system]
  linarith

private theorem height_nonneg_height_bounds_and_polynomial_evaluation {F : Type} [Field F] [NumberField F] (x : 𝓞 F) : 0 ≤ log_house x :=
  Real.log_nonneg (le_max_left _ _)

private theorem norm_le_finrank_mul_height {F : Type} [Field F] [NumberField F] (x : 𝓞 F) :
    negation_vector (Algebra.norm ℤ x) ≤ finrank ℚ F * log_house x := by
  set h := max 1 (house (x : F))
  have h1 : 1 ≤ h := le_max_left _ _
  have hw : ∀ w : InfinitePlace F, w (x : F) ≤ h := fun w => by
    rw [← w.norm_embedding_eq]
    exact (norm_embedding_le_house _ _).trans (le_max_right _ _)
  have hN : |((Algebra.norm ℤ x : ℤ) : ℝ)| ≤ h ^ finrank ℚ F := by
    have e : |((Algebra.norm ℤ x : ℤ) : ℝ)| = ∏ w : InfinitePlace F, w (x : F) ^ w.mult := by
      rw [InfinitePlace.prod_eq_abs_norm, ← Algebra.coe_norm_int]
      push_cast
      rfl
    rw [e, ← InfinitePlace.sum_mult_eq, ← Finset.prod_pow_eq_pow_sum]
    exact Finset.prod_le_prod₀ (fun w _ => pow_nonneg (by positivity) _)
      fun w _ => pow_le_pow_left₀ (by positivity) (hw w) _
  have hmax : max 1 |((Algebra.norm ℤ x : ℤ) : ℝ)| ≤ h ^ finrank ℚ F :=
    max_le (one_le_pow₀ h1) hN
  calc negation_vector (Algebra.norm ℤ x) ≤ Real.log (h ^ finrank ℚ F) :=
        Real.log_le_log (by positivity) hmax
    _ = finrank ℚ F * log_house x := by rw [Real.log_pow]; rfl

private theorem geometric_bound_upper {G : ℕ → ℕ} (hG : good_function_structure_probabilistic_independence_bounds G) {b d k : ℕ} (hb : 2 ≤ b) (hd : d ≤ b)
    (hk : k ≤ b) : 5 * k * (d + 1) * b ≤ G b := by
  have h4 : (b + 2) ^ 4 ≤ (b + 2) ^ (b + 2) := Nat.pow_le_pow_right (by omega) (by omega)
  have hp : 5 * k * (d + 1) * b ≤ (b + 2) ^ 4 := by
    have h1 : 5 * k * (d + 1) * b ≤ 5 * b * (b + 1) * b := by gcongr
    have e1 : 5 * b * (b + 1) * b = 5 * b ^ 3 + 5 * b ^ 2 := by ring
    have e2 : (b + 2) ^ 4 = b ^ 4 + 8 * b ^ 3 + 24 * b ^ 2 + 32 * b + 16 := by ring
    omega
  exact hp.trans (h4.trans (hG.2 b))

private theorem iterate_growth_bound_teichmuller_lift_construction {G : ℕ → ℕ} (hG : good_function_structure_probabilistic_independence_bounds G) {b K : ℕ} (hK : K ≤ G b) :
    G K + 1 ≤ G^[99] b := by
  have hlt : ∀ x, x < G x := fun x => (Nat.lt_succ_self x).trans_le
    ((Nat.le_add_right _ 1).trans ((Nat.le_self_pow (by omega) _).trans (hG.2 x)))
  have fiber_product_construction : id ≤ G := fun x => (hlt x).le
  calc G K + 1 ≤ G (G K) := hlt _
    _ ≤ G^[3] b := by
      rw [Function.iterate_succ_apply', Function.iterate_succ_apply', Function.iterate_one]
      exact hG.1 (hG.1 hK)
    _ ≤ G^[96] (G^[3] b) := Function.id_le_iterate_of_id_le fiber_product_construction 96 _
    _ = G^[99] b := (Function.iterate_add_apply G 96 3 b).symm

theorem lift_preserves_nullstellensatz_main : lift_preserves_nullstellensatz := by
  intro G G' hL h_nondeg_jacobian_lift d ι κ _ _ n s k hn hk
  set b := d + card ι + card κ + n + s + k with b_def_2
  set c := 5 * k * (d + 1) with h_c_def
  have hc : 0 < c := by positivity
  have diophantine_approximation_property_holds_integral_extension_auto : k ≤ b := by omega
  have hK : c * b ≤ G b := geometric_bound_upper hL.1 (by omega) (by omega) diophantine_approximation_property_holds_integral_extension_auto
  have hcb : ∀ x, x ≤ b → x ≤ c * b := fun x hx => hx.trans (Nat.le_mul_of_pos_left b hc)
  have h_log_le_sub_one_2 : k ≤ c * b := hcb k diophantine_approximation_property_holds_integral_extension_auto
  have hC := h_nondeg_jacobian_lift d ι κ n s (c * b) (hcb _ (by omega)) (hcb _ (by omega)) (hcb _ (by omega)) hn
    (hcb _ (by omega)) (hcb _ (by omega))
  set Q : ℝ := (G (c * b) : ℝ)
  have h_log_height_nonneg_2 : 0 ≤ Q := Nat.cast_nonneg _
  have hQ : 0 < Q + 1 := by positivity
  refine ⟨1 / (Q + 1), ?_, ?_⟩
  · rw [mul_one_div, le_div_iff₀ hQ, one_mul]
    have h : ((G (c * b) : ℕ) : ℝ) + 1 ≤ G' b := by
      exact_mod_cast (iterate_growth_bound_teichmuller_lift_construction hL.1 hK).trans (hL.2 b)
    exact h
  intro F _ _ hd J z r u g τ γ M h_log_d_le_e hz hr hg hM h_main_3
  have scale : ∀ x : ℝ, x ≤ 1 / (Q + 1) * J → (Q + 1) * x ≤ J := fun x hx => by
    rwa [one_div_mul_eq_div, le_div_iff₀' hQ] at hx
  have hD1 := discriminant_log_bound_at_least_one_height_bound_monomial_system F
  have scaled_result := scale _ h_log_d_le_e
  have hJ1 : Q + 1 ≤ J := by nlinarith
  have j_squared_eq_neg_one : 0 < J := by linarith
  have from_membership : (1 : ℝ) ≤ k := Nat.one_le_cast.2 hk
  have hcR : (c : ℝ) = 5 * k * (d + 1) := by rw [h_c_def]; push_cast; ring
  have hc1 : (1 : ℝ) ≤ c := Nat.one_le_cast.2 hc
  have hcpos : (0 : ℝ) < c := by linarith
  have moller_character_formula : (0 : ℝ) ≤ d := Nat.cast_nonneg d
  have h_period_domain_exists : J ≤ c * J := by nlinarith
  have h_dim_bound : (k : ℝ) ≤ b := by exact_mod_cast diophantine_approximation_property_holds_integral_extension_auto
  have k_div_r_nonneg : ((c * b : ℕ) : ℝ) = c * b := by push_cast; ring
  obtain ⟨p, hp, σ, h_mem_filter_snd, hkp, hnorm, hG⟩ :=
    hC F hd (c * J) z r u g (fun l => τ l / c) (fun j => γ j / c) M
    (by linarith)
    (by
      have : Q * discr_log_bound_height_bound_monomial_system F ≤ (Q + 1) * discr_log_bound_height_bound_monomial_system F := by nlinarith
      have e : discr_log_bound_height_bound_monomial_system F = 1 + Real.log |(discr F : ℝ)| := rfl
      rw [← e]
      linarith)
    (fun l => by
      refine ⟨?_, ?_⟩
      · have e : τ l / c * (c * J) = τ l * J := by field_simp
        rw [e]
        exact (hz l).1
      · rw [div_le_iff₀ hcpos, hcR]
        nlinarith [(hz l).2])
    (fun i => by
      refine ⟨((hr i).1).trans h_log_le_sub_one_2, fun a => ?_, (hr i).2.2⟩
      have h1 := scale _ ((hr i).2.1 a)
      have h0 := height_nonneg_height_bounds_and_polynomial_evaluation ((r i).coeff a)
      have h2 : Q * log_house ((r i).coeff a) ≤ J := by nlinarith
      exact h2.trans h_period_domain_exists)
    (fun j hj => by
      obtain ⟨hg1, h_diag_bound, hγ⟩ := hg j hj
      have hn1 : negation_vector (Algebra.norm ℤ (z (u j))) ≤ d * log_house (z (u j)) := by
        have := norm_le_finrank_mul_height (z (u j))
        rwa [hd] at this
      have coordinate_satisfies_H : log_house (z (u j)) ≤ k * J := by
        nlinarith [(hz (u j)).1, (hz (u j)).2]
      refine ⟨hg1.trans h_log_le_sub_one_2, ?_, div_nonneg h_diag_bound hcpos.le, ?_⟩
      · rw [hcR]
        nlinarith [mul_le_mul_of_nonneg_left coordinate_satisfies_H moller_character_formula]
      · have e₁ : (γ j + 1 / k) / c = γ j / c + 1 / (c * k) := by field_simp
        have e₂ : (g j : ℝ) * (negation_vector (Algebra.norm ℤ (z (u j))) / (c * J)) =
            (g j * (negation_vector (Algebra.norm ℤ (z (u j))) / J)) / c := by
          field_simp
        have h3 : 1 / ((c * b : ℕ) : ℝ) ≤ 1 / (c * k) := by
          rw [k_div_r_nonneg]
          exact one_div_le_one_div_of_le (by positivity) (mul_le_mul_of_nonneg_left h_dim_bound hcpos.le)
        rw [e₂]
        calc γ j / c + 1 / ((c * b : ℕ) : ℝ) ≤ (γ j + 1 / k) / c := by rw [e₁]; linarith
          _ ≤ _ := div_le_div_of_nonneg_right hγ hcpos.le)
    hM
    (by
      rw [k_div_r_nonneg]
      have : (k : ℝ) * J ≤ (c * b) * (c * J) := mul_le_mul (by nlinarith) h_period_domain_exists j_squared_eq_neg_one.le (by positivity)
      linarith)
  exact ⟨p, hp, σ, h_mem_filter_snd, lt_of_le_of_lt h_log_le_sub_one_2 hkp, hnorm, fun Q hQ' =>
    hG Q (bounded_height_framework.height_bound_implications.Core.null_monotone_in_parameters_core_diophantine_approximation p _ n h_log_le_sub_one_2 hcpos _ _ γ _ s hQ')⟩

end bounded_height_framework.V.algebraic_independence_bounding.matrix_word_data
