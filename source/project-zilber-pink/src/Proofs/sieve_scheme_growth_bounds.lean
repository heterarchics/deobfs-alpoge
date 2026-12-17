module
public import Proofs.field_sieve_construction
public import Proofs.lipschitz_approximation_predicate
public import Proofs.power_inverse_bounds

namespace entropy_decomposition_determinant.structure_equiv_lift
end entropy_decomposition_determinant.structure_equiv_lift
open entropy_decomposition_determinant.structure_equiv_lift

@[expose] public section

noncomputable section
open scoped NNReal BigOperators NumberField
namespace additive_combinatorics_sieve.Field.field_galois_approximation.sieve_field_complexity
open entropy_decomposition_determinant normed_smul_metric_space entropy_decomposition_determinant.probabilistic_independence_bounds additive_combinatorics_sieve.Field additive_combinatorics_sieve.power_and_inverse_bounds

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

theorem existence_of_J_with_given_Y (w : main_construction_data_additive_combinatorics_sieve L) (sc : sieve_parameter_context) {β : L ≃ₐ[ℚ] L} {q : ℕ} [NeZero q]
    {a : ℕ → ℝ → ℝ≥0} {R B e τ ε : ℝ} (ζ : w.approximation_structure_field_sieve_construction sc.ω β q sc.n a R B e τ ε) (hR : R ≤ sc.G) (hB : B ≤ sc.G)
    (he : e ≤ sc.e) (hτ : sc.τ ≤ τ) (hε : ε ≤ sc.e) (opaque_X_property_from_group_data : w.monotone_predicate_le sc.ω) (hs : decreasing_truncated_sequence_prop sc.n a)
    (hl : ∀ m μ, a m μ ≤ 1) (hsupp : ∀ m μ, a m μ ≠ 0 → 1 < μ ∧ μ < sc.lo)
    (apply_extension : 10 * (Fintype.card w.D : ℝ) * sc.Y ^ sc.n ≤ sc.τ * q) (nonvanishing_log_representation : (Fintype.card w.D : ℝ) * Real.log q ≤ sc.T) :
    ∃ J : w.field_sieve_data sc β q a, J.Y = ζ.Y := by
  obtain ⟨ζ', h⟩ := ζ.mono w hR hB he hτ hε
  exact ⟨⟨ζ', opaque_X_property_from_group_data, hs, hl, hsupp, apply_extension, nonvanishing_log_representation⟩, h⟩

theorem power_inequality_Y_B {d Y B : ℝ} {k : ℕ} (hd : 1 ≤ d) (hY : 0 ≤ Y) (hB : 1 ≤ B) :
    Y * B ^ k ≤ d * Y * B ^ (k + 2) := by
  have h1 : B ^ k ≤ B ^ (k + 2) := pow_le_pow_right₀ hB (by omega)
  have h2 : 0 ≤ Y * B ^ (k + 2) := mul_nonneg hY (pow_nonneg (by linarith) _)
  calc Y * B ^ k ≤ Y * B ^ (k + 2) := mul_le_mul_of_nonneg_left h1 hY
    _ ≤ d * (Y * B ^ (k + 2)) := le_mul_of_one_le_left h2 hd
    _ = d * Y * B ^ (k + 2) := by ring

def modified_scheme_construction_one (sc : sieve_parameter_context) (g : Parameters) (cS ch : ℕ) (hβ : 1 ≤ g.β)
    (hΛ : ((g.β * sc.T) ^ (2 * ch + 3 * cS + 40) / (sc.T ^ (3 * cS + 3))⁻¹) ^ 20 ≤ sc.ω.Λ) : sieve_parameter_context where
  ω := sc.ω
  n := sc.n
  T := sc.T ^ 3
  e := (sc.T ^ (3 * cS + 3))⁻¹
  τ := (sc.T ^ (4 * (3 * cS + 30) + 4))⁻¹
  G := (g.β * sc.T) ^ (2 * ch + 3 * cS + 40)
  lo := sc.lo
  Y := sc.Y
  scaled_component_has := sc.scaled_component_has
  n_at_least_one := sc.n_at_least_one
  log_bound_13 := sc.log_bound_13.trans (m_le_m_cubed sc.sc_T_lower_bound)
  sc_T_lower_bound := (sc.sc_T_lower_bound).trans (m_le_m_cubed sc.sc_T_lower_bound)
  t_upper_bound := by
    have := (two_T_and_T_cubed_le_beta_T_pow sc.sc_T_lower_bound hβ (2 * ch + 3 * cS + 37)).2
    rwa [show 2 * ch + 3 * cS + 37 + 3 = 2 * ch + 3 * cS + 40 by ring] at this
  chain_edge_lengths_positive := inv_pos.2 (pow_pos (by linarith [sc.sc_T_lower_bound]) _)
  degree_bound_under_map_over_morphism := inverse_T_pow_le_inv_T_cubed sc.sc_T_lower_bound cS
  tau_positive := inv_pos.2 (pow_pos (by linarith [sc.sc_T_lower_bound]) _)
  tau_le_bound_2 := inverse_higher_power_bound sc.sc_T_lower_bound cS
  scale_bound := hΛ

def modified_scheme_construction_two (sc : sieve_parameter_context) (g : Parameters) (cS ch : ℕ) (hβ : 1 ≤ g.β)
    (hΛ : (max sc.G ((g.β * sc.T) ^ (2 * ch + 3 * cS + 40)) / (sc.T ^ 30)⁻¹) ^ 20 ≤ sc.ω.Λ) : sieve_parameter_context where
  ω := sc.ω
  n := sc.n
  T := 2 * sc.T
  e := (sc.T ^ 30)⁻¹
  τ := min sc.τ (sc.T ^ (12 * cS + 130))⁻¹
  G := max sc.G ((g.β * sc.T) ^ (2 * ch + 3 * cS + 40))
  lo := sc.lo
  Y := sc.Y
  scaled_component_has := sc.scaled_component_has
  n_at_least_one := sc.n_at_least_one
  log_bound_13 := sc.log_bound_13.trans (by linarith [sc.sc_T_lower_bound])
  sc_T_lower_bound := by linarith [sc.sc_T_lower_bound]
  t_upper_bound := by
    have := (two_T_and_T_cubed_le_beta_T_pow sc.sc_T_lower_bound hβ (2 * ch + 3 * cS + 37)).1
    rw [show 2 * ch + 3 * cS + 37 + 3 = 2 * ch + 3 * cS + 40 by ring] at this
    exact this.trans (le_max_right _ _)
  chain_edge_lengths_positive := inv_pos.2 (pow_pos (by linarith [sc.sc_T_lower_bound]) _)
  degree_bound_under_map_over_morphism := (inverse_T30_and_higher_power_bounds sc.sc_T_lower_bound cS).1
  tau_positive := lt_min sc.tau_positive (inv_pos.2 (pow_pos (by linarith [sc.sc_T_lower_bound]) _))
  tau_le_bound_2 := (min_le_right _ _).trans (inverse_T30_and_higher_power_bounds sc.sc_T_lower_bound cS).2
  scale_bound := hΛ

end additive_combinatorics_sieve.Field.field_galois_approximation.sieve_field_complexity
