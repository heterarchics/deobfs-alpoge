module
public import Proofs.teichmuller_matrix_separation
public import Proofs.eisenstein_series_identities
public import Proofs.modular_forms_sl2z
public import Proofs.qexpansion_algebra
public import Proofs.power_series_multidiff
public import Proofs.eisenstein_power_series
public import Proofs.qparam_discriminant_cusp
public import Proofs.modular_form_vanishing_identity
public import Proofs.cyclotomic_primitive_roots
public import Proofs.power_series_map_commutes

@[expose] public section

namespace valuation_height_bounds_3.iterate_bound_arithmetic

open UpperHalfPlane Complex Real
open scoped MatrixGroups Manifold

private noncomputable def modular_form_coefficient_formula (k : Fin 3) (e₄ e₆ d : PowerSeries ℤ) (Z : PowerSeries ℂ) :
    PowerSeries ℂ :=
  match k with
  | 0 => -(PowerSeries.map (Int.castRingHom ℂ) d * PowerSeries.map (Int.castRingHom ℂ) e₄ *
      PowerSeries.map (Int.castRingHom ℂ) e₆ * Z)
  | 1 => PowerSeries.map (Int.castRingHom ℂ) d * PowerSeries.map (Int.castRingHom ℂ) e₄ ^ 2 * Z ^ 2
  | 2 => -(PowerSeries.map (Int.castRingHom ℂ) d * PowerSeries.map (Int.castRingHom ℂ) e₆ * Z ^ 3)

private noncomputable def scaled_power_series_valuation_height_bounds_5 (p : ℕ) [Fact (1 < p)] (v : Fin 2 → ZMod p) :
    PowerSeries ℂ :=
  PowerSeries.C (12 * (p : ℂ)) * power_series_from_ZMod_vec p v

private theorem congruence_congruent_function {p A : ℕ} {f g : ℍ → ℂ} {φ : PowerSeries ℂ}
    (h : has_sum_qparam_condition p A f φ) (hfg : ∀ τ, f τ = g τ) : has_sum_qparam_condition p A g φ := fun τ => by
  rw [← hfg τ]
  exact h τ

private theorem congruence_negation_valuation_height_bounds_5 {p A : ℕ} {f : ℍ → ℂ} {φ : PowerSeries ℂ}
    (h : has_sum_qparam_condition p A f φ) : has_sum_qparam_condition p A (fun τ => -f τ) (-φ) := by
  refine congruence_congruent_function ?_ fun τ => neg_one_mul (f τ)
  have h1 := h.qexpansion_smul (-1)
  rwa [map_neg, map_one, neg_one_mul] at h1

private theorem eisenstein_series_congruence (p : ℕ) [Fact (1 < p)] (v : Fin 2 → ZMod p) (boolean_component_weight : v ≠ 0) :
    has_sum_qparam_condition p 0 (fun τ => 12 * (p : ℂ) * (-(4 * (π : ℂ) ^ 2))⁻¹ * weierstrass_p_at_lattice_point p v τ)
      (scaled_power_series_valuation_height_bounds_5 p v) := by
  have hπ : -(4 * (π : ℂ) ^ 2) ≠ 0 := by simp [pi_ne_zero]
  have h := (power_series_identity_mod_p p v boolean_component_weight).qexpansion_smul (12 * (p : ℂ) * (-(4 * (π : ℂ) ^ 2))⁻¹)
  convert h using 1
  rw [scaled_power_series_valuation_height_bounds_5, ← mul_assoc, ← map_mul, inv_mul_cancel_right₀ hπ]

private theorem modular_form_congruence_fin3 (k : Fin 3) (p : ℕ) [Fact (1 < p)] (v : Fin 2 → ZMod p)
    (boolean_component_weight : v ≠ 0) (e₄ e₆ d : PowerSeries ℤ)
    (h₄ : has_sum_qparam_condition p 0 (fun τ => ModularForm.E₄ τ) (PowerSeries.map (Int.castRingHom ℂ) e₄))
    (h₆ : has_sum_qparam_condition p 0 (fun τ => ModularForm.E₆ τ) (PowerSeries.map (Int.castRingHom ℂ) e₆))
    (hd : has_sum_qparam_condition p p (fun τ => (ModularForm.discriminant τ)⁻¹)
      (PowerSeries.map (Int.castRingHom ℂ) d)) :
    has_sum_qparam_condition p p (fun τ => (power_of_twelve_p k p : ℂ) * scaled_weierstrass_triple k p v τ)
      (modular_form_coefficient_formula k e₄ e₆ d (scaled_power_series_valuation_height_bounds_5 p v)) := by
  have hp : 0 < p := (prime_gt_one_props_instance p).pos
  have morphism_evaluation_at_points := eisenstein_series_congruence p v boolean_component_weight
  have hπ : (π : ℂ) ≠ 0 := ofReal_ne_zero.2 pi_ne_zero
  match k with
  | 0 =>
    refine congruence_congruent_function (congruence_negation_valuation_height_bounds_5 (((hd.mul hp h₄).mul hp h₆).mul hp morphism_evaluation_at_points)) fun τ => ?_
    have hΔ := ModularForm.discriminant_ne_zero τ
    simp only [power_of_twelve_p, scaled_weierstrass_triple, equals_pi4_E4, equals_pi6_E6, equals_pi12_discriminant]
    push_cast
    norm_num
    field_simp
    ring
  | 1 =>
    refine congruence_congruent_function ((hd.mul hp (h₄.pow hp 2)).mul hp (morphism_evaluation_at_points.pow hp 2)) fun τ => ?_
    have hΔ := ModularForm.discriminant_ne_zero τ
    simp only [power_of_twelve_p, scaled_weierstrass_triple, equals_pi4_E4, equals_pi12_discriminant]
    push_cast
    norm_num
    field_simp
    ring
  | 2 =>
    refine congruence_congruent_function (congruence_negation_valuation_height_bounds_5 ((hd.mul hp h₆).mul hp (morphism_evaluation_at_points.pow hp 3))) fun τ => ?_
    have hΔ := ModularForm.discriminant_ne_zero τ
    simp only [power_of_twelve_p, scaled_weierstrass_triple, equals_pi6_E6, equals_pi12_discriminant]
    push_cast
    norm_num
    field_simp
    ring

private theorem coeff_range_subring_iff {S : Subring ℂ} {φ : PowerSeries ℂ} :
    φ ∈ (PowerSeries.map S.subtype).range ↔ ∀ n, PowerSeries.coeff n φ ∈ S := by
  constructor
  · rintro ⟨ψ, rfl⟩ n
    rw [PowerSeries.coeff_map]
    exact (PowerSeries.coeff n ψ).2
  · intro h
    exact ⟨PowerSeries.mk fun n => ⟨_, h n⟩, by ext n; simp [PowerSeries.coeff_map]⟩

private theorem coeff_preserved_in_subring (k : Fin 3) (p : ℕ) [Fact (1 < p)] (e₄ e₆ d : PowerSeries ℤ)
    (Z : PowerSeries ℂ) (morphism_evaluation_at_points : ∀ n, PowerSeries.coeff n Z ∈ teichmuller_ring p) (n : ℕ) :
    PowerSeries.coeff n (modular_form_coefficient_formula k e₄ e₆ d Z) ∈ teichmuller_ring p := by
  have hi : ∀ e : PowerSeries ℤ, PowerSeries.map (Int.castRingHom ℂ) e ∈
      (PowerSeries.map (teichmuller_ring p).subtype).range := fun e =>
    coeff_range_subring_iff.2 fun m => by
      rw [PowerSeries.coeff_map, eq_intCast]
      exact intCast_mem _ _
  have hZ' := coeff_range_subring_iff.2 morphism_evaluation_at_points
  revert n
  rw [← coeff_range_subring_iff]
  match k with
  | 0 => exact neg_mem (mul_mem (mul_mem (mul_mem (hi d) (hi e₄)) (hi e₆)) hZ')
  | 1 => exact mul_mem (mul_mem (hi d) (pow_mem (hi e₄) 2)) (pow_mem hZ' 2)
  | 2 => exact neg_mem (mul_mem (mul_mem (hi d) (hi e₆)) (pow_mem hZ' 3))

private theorem commutes_with_ring_equiv (σ : ℂ ≃+* ℂ) (k : Fin 3) (e₄ e₆ d : PowerSeries ℤ)
    (Z : PowerSeries ℂ) :
    PowerSeries.map (σ : ℂ →+* ℂ) (modular_form_coefficient_formula k e₄ e₆ d Z) =
      modular_form_coefficient_formula k e₄ e₆ d (PowerSeries.map (σ : ℂ →+* ℂ) Z) := by
  have hi : ∀ e : PowerSeries ℤ, PowerSeries.map (σ : ℂ →+* ℂ)
      (PowerSeries.map (Int.castRingHom ℂ) e) = PowerSeries.map (Int.castRingHom ℂ) e :=
    fun e => by ext n; simp [PowerSeries.coeff_map]
  match k with
  | 0 => simp only [modular_form_coefficient_formula, map_neg, map_mul, hi]
  | 1 => simp only [modular_form_coefficient_formula, map_mul, map_pow, hi]
  | 2 => simp only [modular_form_coefficient_formula, map_neg, map_mul, map_pow, hi]

private theorem galois_action_on_power_series (p : ℕ) [Fact (1 < p)] (v : Fin 2 → ZMod p) (s : ZMod p)
    (σ : ℂ ≃+* ℂ) (hσ : σ (std_add_char_zmod p) = std_add_char_zmod p ^ s.val) :
    PowerSeries.map (σ : ℂ →+* ℂ) (scaled_power_series_valuation_height_bounds_5 p v) = scaled_power_series_valuation_height_bounds_5 p ![s * v 0, v 1] := by
  have hζ : std_add_char_zmod p ^ p = 1 := by
    rw [std_add_char_zmod, ← AddChar.map_nsmul_eq_pow, nsmul_eq_mul, mul_one, ZMod.natCast_self,
      AddChar.map_zero_eq_one]
  have hw : σ ((std_add_char_zmod p ^ (v 0).val)⁻¹) = (std_add_char_zmod p ^ (s * v 0).val)⁻¹ := by
    rw [map_inv₀, map_pow, hσ, ← pow_mul, ZMod.val_mul, ← pow_eq_pow_mod _ hζ]
  rw [scaled_power_series_valuation_height_bounds_5, scaled_power_series_valuation_height_bounds_5, map_mul, PowerSeries.map_C, power_series_from_ZMod_vec, power_series_from_ZMod_vec,
    power_series_map_commutes, hw]
  simp only [map_mul, map_natCast, map_ofNat, Matrix.cons_val_zero, Matrix.cons_val_one]

theorem main_result_74 : existence_of_beta_sequence_valuation_height_bounds_5 := by
  intro k p _ v boolean_component_weight
  have hp : 0 < p := (prime_gt_one_props_instance p).pos
  obtain ⟨e₄, h₄⟩ := e4_has_integer_power_series p hp
  obtain ⟨e₆, h₆⟩ := e6_has_integer_power_series p hp
  obtain ⟨d, -, hd⟩ := exists_integral_power_series_for_discriminant_inverse p hp
  have h := modular_form_congruence_fin3 k p v boolean_component_weight e₄ e₆ d h₄ h₆ hd
  refine ⟨fun n => PowerSeries.coeff n (modular_form_coefficient_formula k e₄ e₆ d (scaled_power_series_valuation_height_bounds_5 p v)),
    coeff_preserved_in_subring k p e₄ e₆ d _ (fun n => ?_), h.mdiff_from hp, fun τ => h τ⟩
  rw [scaled_power_series_valuation_height_bounds_5, PowerSeries.coeff_C_mul]
  exact twelve_p_times_coeff_in_ring p v boolean_component_weight n

theorem secondary_result : galois_compatibility_of_beta_valuation_height_bounds_5 := by
  intro k p _ v s σ β β' boolean_component_weight hs hσ hβ hβ' n
  have hp : 0 < p := (prime_gt_one_props_instance p).pos
  obtain ⟨e₄, h₄⟩ := e4_has_integer_power_series p hp
  obtain ⟨e₆, h₆⟩ := e6_has_integer_power_series p hp
  obtain ⟨d, -, hd⟩ := exists_integral_power_series_for_discriminant_inverse p hp
  have hv' : ![s * v 0, v 1] ≠ 0 := by
    intro h
    have h0 : s * v 0 = 0 := by simpa using congrFun h 0
    have h1 : v 1 = 0 := by simpa using congrFun h 1
    have k_nonneg : v 0 = 0 := by
      simpa using (hs.mul_right_eq_zero).1 h0
    exact boolean_component_weight (funext fun i => by fin_cases i <;> simp [k_nonneg, h1])
  have toQ : ∀ (f : ℍ → ℂ) (γ : ℕ → ℂ), qparam_expansion_property p p f γ →
      has_sum_qparam_condition p p f (PowerSeries.mk γ) := fun f γ h τ => by
    simpa only [PowerSeries.coeff_mk] using h.2 τ
  have e₁ := has_sum_qparam_condition.unique_2 hp (toQ _ _ hβ) (modular_form_congruence_fin3 k p v boolean_component_weight e₄ e₆ d h₄ h₆ hd)
  have e₂ := has_sum_qparam_condition.unique_2 hp (toQ _ _ hβ') (modular_form_congruence_fin3 k p _ hv' e₄ e₆ d h₄ h₆ hd)
  have c₁ := congrArg (PowerSeries.coeff n) e₁
  have c₂ := congrArg (PowerSeries.coeff n) e₂
  rw [PowerSeries.coeff_mk] at c₁ c₂
  rw [c₁, c₂, ← galois_action_on_power_series p v s σ hσ, ← commutes_with_ring_equiv, PowerSeries.coeff_map]
  rfl

end valuation_height_bounds_3.iterate_bound_arithmetic
