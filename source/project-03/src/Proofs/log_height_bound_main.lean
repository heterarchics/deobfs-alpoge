module
public import Proofs.cone_lift_height

@[expose] public section

noncomputable section
namespace bounded_height_framework.gaussian_theta_transformations.single_map_equivalence_data.main_log_height_bound
open MvPolynomial bounded_height_framework.V.algebraic_independence_bounding NumberField Height Module Fintype Matrix

def main_prop_with_aux_data : Prop := ∀ G : ℕ → ℕ, good_function_structure_probabilistic_independence_bounds G → combined_conclusion_height_bound_roth_theorem G → ∀ (s e g : ℕ) (𝒞 : Cone) (𝓗 : cone_polynomial_data 𝒞 g) (E : alg_indep_data_algebraic_independence_bounding)
  [DecidableEq E.τ] (F : Type) [Field F] [CharZero F] (w : 𝒞.θ ⊕ 𝒞.η → E.K) (a₀ : 𝒞.θ) (T : E.τ → 𝒞.θ)
  (shift_deriv : E.τ → Derivation ℚ E.K E.K) (x : 𝒞.θ ⊕ 𝒞.η → F) (v : E.τ → 𝒞.θ ⊕ 𝒞.η → F) (E₀ : Fin g → 𝓗.E) (f₀ : 𝒞.Φ),
  𝓗.conditions s → s ≤ e → good_hypothesis e E w (.inl a₀) (.inl ∘ T) shift_deriv x v → 𝓗.is_open_point x → aeval x (𝓗.D E₀) ≠ 0 →
  aeval x (𝒞.W f₀) ≠ 0 → has_small_degree_annihilator (G^[9] e) (x ∘ .inl ∘ T) ∨
    (𝓗.is_open_point w ∧ aeval w (𝓗.D E₀) ≠ 0 ∧ aeval w (𝒞.W f₀) ≠ 0 ∧
      ∀ t, cone_polynomial_data.busemann_retraction_structure 𝒞 x (v t) ∧ v t (.inl a₀) = 0 ∧ ∀ t', v t (.inl (T t')) = if t = t' then 1 else 0)

def main_prop_without_aux_data : Prop := ∀ G : ℕ → ℕ, good_function_structure_probabilistic_independence_bounds G → combined_conclusion_height_bound_roth_theorem G → ∀ (s e g : ℕ) (𝒞 : Cone) (𝓗 : cone_polynomial_data 𝒞 g) (E : alg_indep_data_algebraic_independence_bounding)
  [DecidableEq E.τ] (F : Type) [Field F] [CharZero F] (w : 𝒞.θ ⊕ 𝒞.η → E.K) (a₀ : 𝒞.θ) (T : E.τ → 𝒞.θ)
  (shift_deriv : E.τ → Derivation ℚ E.K E.K) (x : 𝒞.θ ⊕ 𝒞.η → F) (v : E.τ → 𝒞.θ ⊕ 𝒞.η → F),
  𝓗.conditions s → s ≤ e → good_hypothesis e E w (.inl a₀) (.inl ∘ T) shift_deriv x v → has_small_degree_annihilator (G^[9] e) (x ∘ .inl ∘ T) ∨
    ∃ (k : ℕ) (col : Fin k → E.τ × 𝓗.E), maximal_nonvanishing_column (fun c q => 𝓗.swap_properties w a₀ (fun l => shift_deriv q.1 (w l)) c q.2) col ∧
      maximal_nonvanishing_column (fun c q => 𝓗.swap_properties x a₀ (v q.1) c q.2) col

def root_height_tower_bound : Prop := ∀ G : ℕ → ℕ, good_function_structure_probabilistic_independence_bounds G → combined_conclusion_height_bound_roth_theorem G → ∀ (e : ℕ) (E : alg_indep_data_algebraic_independence_bounding) (ι F : Type) [Fintype ι]
  [Field F] [NumberField F] (w : ι → E.K) (x : ι → F), IsEmpty E.τ → E.good_tuple_structure_truncated_gauge_approximation e w → val_in_adjoin w x →
    logHeight x ≤ G^[9] e * finrank ℚ F

def auxiliary_real_inequality_main_log_height_bound : Prop := ∀ (s extend_scalars_submodule_theta_series_lie_algebra g n k k₁ : ℕ) (m c e d' X schmidt_subspace_conditions h_witness_59 hπ hG hD hW : ℝ),
  k ≤ g → g ≤ s → n ≤ s → 8 * (s + 1) ^ 3 ≤ extend_scalars_submodule_theta_series_lie_algebra → 0 ≤ c → 1 ≤ e → d' ≤ s → 0 ≤ X → 0 ≤ schmidt_subspace_conditions →
  2 * hπ + (k * (m - 1) - 1 / (aux_bound_g_n g n + 1 : ℝ)) * (e * X) ≤ k * hG + c * d' →
  hD + (g - k) * hW ≤ hπ + (g - k) * (k₁ + 1) * (e * X) + (hπ + e * X + h_witness_59) / (extend_scalars_submodule_theta_series_lie_algebra + 1) + c →
  hG / e ≤ (m + 1 + 1 / (extend_scalars_submodule_theta_series_lie_algebra + 1 : ℝ)) * X + schmidt_subspace_conditions + c →
  (g + 2 - 1 / (aux_bound_g_n g n + 1 : ℝ)) * (e * X) ≤ hD + s * d' →
  (k₁ - 1 / (aux_bound_g_n g n + 1 : ℝ)) * (e * X) ≤ hW + s * d' →
  h_witness_59 ≤ s * (schmidt_subspace_conditions + X + 1) →
    2 * X ≤ ((g : ℝ) / 2 + 1 / (n + 1 : ℝ)) * schmidt_subspace_conditions + 10 * (s + 1) ^ 3 * (c + 1)

end bounded_height_framework.gaussian_theta_transformations.single_map_equivalence_data.main_log_height_bound
