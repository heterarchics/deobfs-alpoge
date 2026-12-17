module
public import Proofs.measurable_derivative_independence
public import Proofs.galois_approximation_props
public import Proofs.scaling_parameter_bounds

namespace entropy_decomposition_determinant.structure_equiv_lift
end entropy_decomposition_determinant.structure_equiv_lift
open entropy_decomposition_determinant.structure_equiv_lift

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators NumberField
noncomputable section
namespace additive_combinatorics_sieve.Field.field_galois_approximation
open entropy_decomposition_determinant entropy_decomposition_determinant.probabilistic_independence_bounds normed_smul_metric_space additive_combinatorics_sieve.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] {w : main_construction_data_additive_combinatorics_sieve L} {c c₁ k : ℕ} {κ : Type} [Fintype κ]
  [DecidableEq κ] {rho_image_in_adjoin : κ → ℕ} [∀ α, NeZero (rho_image_in_adjoin α)] {rho_image_in_ball : ℕ} [NeZero rho_image_in_ball]

namespace field_section_construction

variable (D : large_construction_data w c c₁ k κ rho_image_in_adjoin rho_image_in_ball)

theorem m0_ne_zero (h_data : large_construction_data w c c₁ k κ rho_image_in_adjoin rho_image_in_ball) : NeZero w.m0 := ⟨Nat.pos_iff_ne_zero.mp w.entropy_admissible.h_m0_pos_2⟩

instance n0_ne_zero : NeZero D.N₀ :=
  ⟨Finset.prod_ne_zero_iff.mpr fun Q _ => Q.2.ne_zero⟩

instance m_alpha_ne_zero (α : κ) : NeZero (D.M α) := by
  have h := NeZero.ne (rho_image_in_adjoin α)
  rw [D.bounding_formula α] at h
  exact ⟨mul_ne_zero (NeZero.ne D.N₀) (right_ne_zero_of_mul (left_ne_zero_of_mul h))⟩

instance v1_ne_zero : NeZero D.v₁ := by
  refine ⟨fun h => ?_⟩
  have h1 := D.t_pow_c_le_v1
  rw [h, Nat.cast_zero] at h1
  have h2 : 0 < D.sc.T ^ c := pow_pos (by linarith [D.sc.sc_T_lower_bound]) c
  linarith

instance v_prime_alpha_ne_zero (α : κ) : NeZero (D.v' α) := by
  have h := NeZero.ne rho_image_in_ball
  rw [D.rho_image_in_ball_2 α] at h
  exact ⟨right_ne_zero_of_mul h⟩

def reindex_X_x (X : κ × Fin D.N → saturation_set → uniform_ball w.D rho_image_in_ball) (i : κ × Fin D.N) : saturation_set → uniform_ball w.D (D.M i.1) :=
  fun o => middle_component_mod_M w.m0 (D.M i.1) (X i o)

def is_good_section_field_section_construction (a : ℕ) (s : sieve_parameter_context) : Prop :=
  s.ω = D.scale_params_2.ω ∧ s.n = D.scale_params_2.n ∧ s.lo = D.scale_params_2.lo ∧ s.Y = D.scale_params_2.Y ∧ s.T = D.scale_params_2.T ∧ s.τ = D.scale_params_2.τ ∧
    s.G = D.scale_params_2.G ∧ s.e = (D.scale_params_2.T ^ a)⁻¹ ∧ w.full_approximation_property_field_sieve_construction a s D.g

def is_trivial_section (s s₁ : sieve_parameter_context) : Prop :=
  s₁.n = 1 ∧ s₁.ω = s.ω ∧ s₁.T = s.T ∧ s₁.e = s.e ∧ s₁.τ = s.τ ∧ s₁.G = s.G ∧ s₁.lo = s.lo ∧ s₁.Y = s.Y

def is_enlarged_section (w : main_construction_data_additive_combinatorics_sieve L) (s sU : sieve_parameter_context) : Prop :=
  sU.ω = s.ω ∧ sU.n = s.n ∧ sU.lo = s.lo ∧ sU.Y = s.Y ∧ sU.T = s.T ∧ sU.τ = s.τ ∧
    sU.e = s.T ^ 2 * s.e ∧ sU.G = 50 * w.supported_by_K_only * ((Fintype.card w.D : ℝ) + 2) ^ 2 * s.T * s.G ∧
    60 * (Fintype.card w.D : ℝ) * s.e ≤ sU.e ∧ (Fintype.card w.D : ℝ) * s.e + sU.e / 2 ≤ 1 / 10 ∧
    Real.log (s.G / s.e) ≤ sU.T

theorem exists_good_trivial_enlarged (a : ℕ) (ha : 20 ≤ a) (hc₁ : 4 * a + 4 ≤ c₁) (hk : 20 * c₁ + 2 ≤ k) :
    ∃ s s₁ sU : sieve_parameter_context, is_good_section_field_section_construction D a s ∧ is_trivial_section s s₁ ∧ is_enlarged_section w s sU := by
  obtain ⟨-, -, -, -, -, -, term_kzinvj, hτ, he, -, -, -, sieve_card_bound⟩ := D.scaled_config_compat
  set sc := D.scale_params_2 with eval2_homogeneous_scaling_compatible_embedding_lifting
  have hT : (100 : ℝ) ≤ sc.T := sc.sc_T_lower_bound
  have valuation_subring_integral : 0 < sc.T := by linarith
  have analytic_approx_3 : (1 : ℝ) ≤ sc.T := by linarith
  have hac : a ≤ c₁ := by omega
  have last_component_6 : 0 < sc.T ^ a := pow_pos valuation_subring_integral a
  have hG : sc.T ≤ sc.G := sc.t_upper_bound
  have h_min_spec : 0 ≤ sc.G := by linarith
  have supported_by_k_3 : (100 : ℝ) ≤ w.supported_by_K_only := w.entropy_admissible.hundred
  have hd : (Fintype.card w.D : ℝ) ≤ w.supported_by_K_only := w.entropy_admissible.norm_le_total_norm
  have moller_character_formula : (0 : ℝ) ≤ Fintype.card w.D := Nat.cast_nonneg _
  have c_lt_length : w.supported_by_K_only ^ 10 ≤ sc.T := sieve_card_bound.2.2.2
  have applied : w.scaled_approximation_condition_field_sieve_construction a sc D.g sc.T := main_construction_data_additive_combinatorics_sieve.scaled_approximation_condition_field_sieve_construction.property_downward_in_c w sieve_card_bound.2 analytic_approx_3 hac
  have hsplit : sc.T ^ a = sc.T ^ (a - 2) * sc.T ^ 2 := by rw [← pow_add]; congr 1; omega
  have h_analytic_at_8 : sc.T ^ 2 * (sc.T ^ a)⁻¹ = (sc.T ^ (a - 2))⁻¹ := by
    rw [hsplit]; field_simp
  have hUle : sc.T ^ 2 * (sc.T ^ a)⁻¹ ≤ 1 / sc.T := by
    rw [h_analytic_at_8, one_div]
    exact inv_anti₀ valuation_subring_integral (le_self_pow₀ analytic_approx_3 (by omega))
  have h_remainder_9 : (sc.T ^ a)⁻¹ ≤ sc.T ^ 2 * (sc.T ^ a)⁻¹ :=
    le_mul_of_one_le_left (inv_nonneg.mpr last_component_6.le) (one_le_pow₀ analytic_approx_3)
  have comm_cond : sc.τ ≤ ((sc.T ^ a)⁻¹ / sc.T) ^ 4 := by
    have h1 : ((sc.T ^ a)⁻¹ / sc.T) ^ 4 = (sc.T ^ (4 * a + 4))⁻¹ := by
      field_simp; ring
    rw [h1]
    exact hτ.trans (inv_anti₀ (pow_pos valuation_subring_integral _) (pow_le_pow_right₀ analytic_approx_3 hc₁))
  have valued_unique_under_divisibility : sc.e ≤ (sc.T ^ a)⁻¹ := by
    rw [he]; exact inv_anti₀ last_component_6 (pow_le_pow_right₀ analytic_approx_3 hac)
  have h_analytic_at_5 : (sc.G / (sc.T ^ a)⁻¹) ^ 20 ≤ sc.ω.Λ := by
    refine le_trans ?_ sc.scale_bound
    have h2 : sc.G / (sc.T ^ a)⁻¹ ≤ sc.G / sc.e := div_le_div_of_nonneg_left h_min_spec sc.chain_edge_lengths_positive valued_unique_under_divisibility
    exact pow_le_pow_left₀ (div_nonneg h_min_spec (inv_nonneg.mpr last_component_6.le)) h2 20
  have hK1 : (1 : ℝ) ≤ 50 * w.supported_by_K_only * ((Fintype.card w.D : ℝ) + 2) ^ 2 := by nlinarith
  have opaque_proposition_trivial_proof_2 : 50 * w.supported_by_K_only * ((Fintype.card w.D : ℝ) + 2) ^ 2 ≤ sc.T := by
    have h1 : ((Fintype.card w.D : ℝ) + 2) ^ 2 ≤ (2 * w.supported_by_K_only) ^ 2 :=
      pow_le_pow_left₀ (by linarith) (by linarith) 2
    have h2 : 50 * w.supported_by_K_only * ((Fintype.card w.D : ℝ) + 2) ^ 2 ≤ 200 * w.supported_by_K_only ^ 3 := by nlinarith
    have h3 : 200 * w.supported_by_K_only ^ 3 ≤ w.supported_by_K_only ^ 5 := by
      have : (200 : ℝ) ≤ w.supported_by_K_only ^ 2 := by nlinarith
      have h4 : 0 ≤ w.supported_by_K_only ^ 3 := pow_nonneg (by linarith) 3
      nlinarith
    have h5 : w.supported_by_K_only ^ 5 ≤ w.supported_by_K_only ^ 10 := pow_le_pow_right₀ (by linarith) (by norm_num)
    linarith
  let s : sieve_parameter_context :=
    { ω := sc.ω, n := sc.n, T := sc.T, e := (sc.T ^ a)⁻¹, τ := sc.τ, G := sc.G, lo := sc.lo, Y := sc.Y
      scaled_component_has := sc.scaled_component_has, n_at_least_one := sc.n_at_least_one, log_bound_13 := sc.log_bound_13, sc_T_lower_bound := sc.sc_T_lower_bound, t_upper_bound := sc.t_upper_bound
      chain_edge_lengths_positive := inv_pos.mpr last_component_6, degree_bound_under_map_over_morphism := h_remainder_9.trans hUle, tau_positive := sc.tau_positive, tau_le_bound_2 := comm_cond, scale_bound := h_analytic_at_5 }
  let s₁ : sieve_parameter_context :=
    { s with n := 1, n_at_least_one := le_rfl
             log_bound_13 := by rw [Nat.cast_one, one_mul]; exact sc.log_Y_leq_T }
  have hK0 : (0 : ℝ) ≤ 50 * w.supported_by_K_only * ((Fintype.card w.D : ℝ) + 2) ^ 2 := by linarith
  have u_pos_at_places : 0 < sc.T ^ 2 * (sc.T ^ a)⁻¹ := mul_pos (pow_pos valuation_subring_integral 2) (inv_pos.mpr last_component_6)
  have subordinate_pair : 0 ≤ sc.T * sc.G * (sc.T ^ a)⁻¹ := mul_nonneg (mul_nonneg valuation_subring_integral.le h_min_spec) (inv_nonneg.mpr last_component_6.le)
  have intro_hypothesis_7 : (50 * w.supported_by_K_only * ((Fintype.card w.D : ℝ) + 2) ^ 2 * sc.T * sc.G / (sc.T ^ 2 * (sc.T ^ a)⁻¹)) ^ 20
      ≤ sc.ω.Λ := by
    refine le_trans ?_ h_analytic_at_5
    refine pow_le_pow_left₀ (div_nonneg (mul_nonneg (mul_nonneg hK0 valuation_subring_integral.le) h_min_spec) u_pos_at_places.le) ?_ 20
    rw [div_le_div_iff₀ u_pos_at_places (inv_pos.mpr last_component_6)]
    nlinarith [mul_le_mul_of_nonneg_left opaque_proposition_trivial_proof_2 subordinate_pair]
  let sU : sieve_parameter_context :=
    { s with e := sc.T ^ 2 * (sc.T ^ a)⁻¹, G := 50 * w.supported_by_K_only * ((Fintype.card w.D : ℝ) + 2) ^ 2 * sc.T * sc.G
             chain_edge_lengths_positive := u_pos_at_places, degree_bound_under_map_over_morphism := hUle
             t_upper_bound := by
               have : sc.T ≤ sc.T * sc.G := le_mul_of_one_le_right valuation_subring_integral.le (by linarith)
               nlinarith
             tau_le_bound_2 := by
               refine comm_cond.trans (pow_le_pow_left₀ (div_nonneg (inv_nonneg.mpr last_component_6.le) valuation_subring_integral.le) ?_ 4)
               exact div_le_div_of_nonneg_right h_remainder_9 valuation_subring_integral.le
             scale_bound := intro_hypothesis_7 }
  have h_moller_2 : (Fintype.card w.D : ℝ) ≤ sc.T := by
    have : w.supported_by_K_only ≤ w.supported_by_K_only ^ 10 := le_self_pow₀ (by linarith) (by norm_num)
    linarith
  have he0 : 0 ≤ (sc.T ^ a)⁻¹ := inv_nonneg.mpr last_component_6.le
  have h_div_le_self : 60 * sc.T ≤ sc.T ^ 2 := by
    rw [sq]; exact mul_le_mul_of_nonneg_right (by linarith) valuation_subring_integral.le
  refine ⟨s, s₁, sU, ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, ⟨⟨⟨le_rfl, term_kzinvj⟩, applied.1⟩, applied⟩⟩,
    ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩,
    ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, ?_, ?_, s.log_ratio_le_T⟩⟩
  · show 60 * (Fintype.card w.D : ℝ) * (sc.T ^ a)⁻¹ ≤ sc.T ^ 2 * (sc.T ^ a)⁻¹
    have : 60 * (Fintype.card w.D : ℝ) ≤ sc.T ^ 2 := by linarith
    exact mul_le_mul_of_nonneg_right this he0
  · show (Fintype.card w.D : ℝ) * (sc.T ^ a)⁻¹ + sc.T ^ 2 * (sc.T ^ a)⁻¹ / 2 ≤ 1 / 10
    have h1 : (Fintype.card w.D : ℝ) * (sc.T ^ a)⁻¹ ≤ sc.T ^ 2 * (sc.T ^ a)⁻¹ := by
      have : (Fintype.card w.D : ℝ) ≤ sc.T ^ 2 := by linarith
      exact mul_le_mul_of_nonneg_right this he0
    have h2 : 1 / sc.T ≤ 1 / 100 := one_div_le_one_div_of_le (by norm_num) hT
    linarith

end field_section_construction
end additive_combinatorics_sieve.Field.field_galois_approximation
