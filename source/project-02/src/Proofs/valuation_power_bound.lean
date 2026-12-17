import Proofs.main_approximation_frame
import Proofs.valuation_log_equiv

noncomputable section

namespace bounded_height_framework.scheme_height_bounds.main_approximation_theorem

open Module reduced_basis_valuation NumberField special_subvariety_dynamical_conjectures Polynomial Val
open scoped NNReal Classical

namespace valuation_power_bound

theorem low {K : Type} [Field K] {μ : Valuation K ℝ≥0} {θ φ : K} {ρ : ℝ} {w : ℕ} (h_siegel_exists : θ ≠ 0) (hρ : 0 < ρ)
    (h1 : (μ θ : ℝ) * ρ ≤ 1) (h2 : μ (φ / θ ^ w) ≤ 1) : (μ φ : ℝ) * ρ ^ w ≤ 1 := by
  have e : μ φ = μ (φ / θ ^ w) * μ θ ^ w := by
    rw [← map_pow, ← map_mul, div_mul_cancel₀ _ (pow_ne_zero w h_siegel_exists)]
  rw [e, NNReal.coe_mul, NNReal.coe_pow, mul_assoc, ← mul_pow]
  exact mul_le_one₀ (by exact_mod_cast h2) (pow_nonneg (mul_nonneg (NNReal.coe_nonneg _) hρ.le) _)
    (pow_le_one₀ (mul_nonneg (NNReal.coe_nonneg _) hρ.le) h1)

end valuation_power_bound

theorem main_result_128 : valuation_power_bound := by
  intro hPL h_norm_bound_4 h_finrank_le_s h_bound_65 hW hO F K _ _ _ _ _ _ n C X s N g ν b l W hP hgen hg inv_decomp_hypotheses h_mem_cast hC
  obtain ⟨G, T, h1, h2⟩ := hC
  obtain ⟨P⟩ := hPL.prime_count_in_range F
  have total_coeff_degree : degree_2 X ≤ N := by have := hP.le; omega
  refine ⟨G, fun w hw j => (h1 w (inv_decomp_hypotheses w hw)).2 j, fun v β hA frame_derivative_formula => ?_⟩
  have h_beta_bound : ∀ x, v x = (β x : ℝ) := fun x => congrFun frame_derivative_formula x
  have h_weight_cond_2 : v (N.factorial : dual_algebraic_closure_Q) = 1 := hA.val_eq_one_of_val_eq_one h_mem_cast
  have h_mem_norm : β (N.factorial : dual_algebraic_closure_Q) = 1 := by
    have := h_weight_cond_2; rw [h_beta_bound] at this; exact_mod_cast this
  have hvp : v (P.p l : dual_algebraic_closure_Q) < 1 := hA.val_lt_one_of_val_lt_one (P.lt l)
  have h_integral_point : β (P.p l : dual_algebraic_closure_Q) < 1 := by
    have := hvp; rw [h_beta_bound] at this; exact_mod_cast this
  have hp0 : P.p l ≠ 0 := (P.prime l).ne_zero
  obtain ⟨hCA, hCB⟩ := h2 v (fun a => hA.entry_le_one a)
  have affine_ratio_map : ∀ c, ∀ ρ > 0, ∀ μ, local_data_structure_discriminant_height_main β X.x c ρ μ → ∃ θ : K, θ ≠ 0 ∧ (μ θ : ℝ) * ρ ≤ 1 ∧
      (∀ w ≥ 2, ∀ j, μ (G w j / θ ^ w) ≤ 1) ∧ ({φ ∈ μ.valuationSubring | C.is_fixed F φ} ∉ T →
        (∀ w ≥ 2, ∀ j, ∃ a, μ (G w j / θ ^ w - algebraMap dual_algebraic_closure_Q K a) < 1) ∧
        ∀ j : Fin (dim g 2), ν ≤ j → (μ (G 2 j) : ℝ) * ρ ^ 2 < 1) := by
    intro c ρ hρ μ hD
    obtain ⟨hL, -, hS⟩ := h_finrank_le_s K X s b hP.branch v β N frame_derivative_formula total_coeff_degree c ρ hρ μ hD
    obtain ⟨θ, h_siegel_exists, coeff_mul_hull, h_cb_witness, h_eventually_4⟩ := hCB _ hL
    have hE := μ.isEquiv_valuation_valuationSubring
    refine ⟨θ, h_siegel_exists, ?_, fun w hw j => h_cb_witness w hw j, fun hT => ?_⟩
    · have := (hS 1 θ).1 coeff_mul_hull
      rwa [h_weight_cond_2, one_pow, one_mul, pow_one] at this
    · obtain ⟨h3, h4⟩ := h_eventually_4 hT
      refine ⟨fun w hw j => ?_, fun j hj => ?_⟩
      · obtain ⟨a, ha⟩ := h3 w hw j
        exact ⟨a, hE.lt_one_iff_lt_one.2 ((ValuationSubring.mem_nonunits_iff _).1 ha)⟩
      · have := (hS 2 (G 2 j)).2 (h4 j hj)
        rwa [h_weight_cond_2, one_pow, one_mul] at this
  refine ⟨fun w hw => ?_, fun w hw j c ρ hρ μ hD => ?_, fun i => ?_⟩
  · have exists_lift_with_decomposition := inv_decomp_hypotheses w hw
    rw [← frame_derivative_formula]
    refine hO K X s b hP.branch v β N w _ (P.p l) (G w) frame_derivative_formula total_coeff_degree h_weight_cond_2 hp0 hvp (by omega)
      (((h_norm_bound_4 K X).1 g w hgen hg exists_lift_with_decomposition).2 _ (h1 w exists_lift_with_decomposition).1) (h1 w exists_lift_with_decomposition).1 (fun j c ρ hρ μ hD => ?_) (hCA w exists_lift_with_decomposition)
    obtain ⟨θ, h_siegel_exists, h_theta_le_bound, h_cb_witness, -⟩ := affine_ratio_map c ρ hρ μ hD
    exact valuation_power_bound.low h_siegel_exists hρ h_theta_le_bound (h_cb_witness w exists_lift_with_decomposition j)
  · obtain ⟨θ, h_siegel_exists, h_theta_le_bound, h_cb_witness, -⟩ := affine_ratio_map c ρ hρ μ hD
    exact valuation_power_bound.low h_siegel_exists hρ h_theta_le_bound (h_cb_witness w (inv_decomp_hypotheses w hw) j)
  · have hR := h_bound_65 F K n C X s N b β (P.p l) T i hP hp0 h_integral_point
    refine ⟨hR.toFinset, fun ρ hρ rho_negative μ hD => ?_⟩
    have hT : {φ ∈ μ.valuationSubring | C.is_fixed F φ} ∉ T := fun h => rho_negative (hR.mem_toFinset.2 ⟨hρ, μ, hD, h⟩)
    obtain ⟨θ, h_siegel_exists, h_theta_le_bound, h_cb_witness, h_eventually_4⟩ := affine_ratio_map (b i) ρ hρ μ hD
    obtain ⟨h3, h4⟩ := h_eventually_4 hT
    refine ⟨fun w hw j j' => ?_, h4⟩
    have exists_lift_with_decomposition := inv_decomp_hypotheses w hw
    obtain ⟨a, ha⟩ := h3 w exists_lift_with_decomposition j
    obtain ⟨a', ha'⟩ := h3 w exists_lift_with_decomposition j'
    exact hW K X s b hP.branch β N w total_coeff_degree h_mem_norm (b i) ρ hρ μ hD θ (G w j) (G w j') a a' h_siegel_exists h_theta_le_bound
      (h_cb_witness w exists_lift_with_decomposition j) (h_cb_witness w exists_lift_with_decomposition j') ha ha'

end bounded_height_framework.scheme_height_bounds.main_approximation_theorem
