module
public import Proofs.valuation_approximation_mono
public import Proofs.bivariate_valuation_bounds
public import Proofs.elliptic_invariants_lattice
public import Proofs.q_expansion_conjecture_2
public import Proofs.integrality_condition
public import Proofs.periodic_matrix_sum
public import Proofs.modular_symbol_sign
public import Proofs.valuation_power_series
public import Proofs.weierstrass_height_pair

@[expose] public section

namespace valuation_height_bounds_4

open diophantine_approximation_height_bounds IsDedekindDomain NumberField Real Module UpperHalfPlane Matrix
open scoped MatrixGroups Classical

private lemma sl2z_det_mod_p {p : ℕ} (g : SL(2, ℤ)) : (g.1.map ((↑) : ℤ → ZMod p)).det = 1 := by
  have h := (Int.castRingHom (ZMod p)).map_det g.1
  rw [g.2, map_one] at h
  exact h.symm

private lemma inverse_of_scaled_det_one_matrix {p : ℕ} {ε : ZMod p} (hε : ε = 1 ∨ ε = -1)
    {M : Matrix (Fin 2) (Fin 2) (ZMod p)} (hM : M.det = 1) : (ε • M)⁻¹ = ε • M⁻¹ := by
  have hu : IsUnit M.det := by rw [hM]; exact isUnit_one
  have h_eps_sq_eq_one : ε * ε = 1 := by rcases hε with rfl | rfl <;> ring
  refine Matrix.inv_eq_left_inv ?_
  rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul, h_eps_sq_eq_one, one_smul, Matrix.nonsing_inv_mul _ hu]

variable {F L : Type} [Field F] [NumberField F] [Field L] [NumberField L] [Algebra F L]
  [FiniteDimensional F L] [IsGalois F L]

theorem main_theorem_height_one_spectrum
    (det_bound : theta_modular_covariance) (h_w_le_lift : existence_of_beta_sequence_valuation_height_bounds_5) (power_ineq_hy1 : galois_compatibility_of_beta_valuation_height_bounds_5) (noetherian_implies_local_constancy : theta_cubic_identities)
    (h_tau : distinct_vectors_ratio_approximation) (h_intro_var_14 : sl2_action_polynomial_identity) (h_jacobian_comp : matrix_factorization_finite_set) (h_gen_membership : j_invariant_surjective_equiv)
    (h_all_in_o : j_invariant_ramification_order_valuation_height_bounds_5_2) (left_kernel_of_one_minus_eps : j_equals_analytic_j_valuation_height_bounds_5) (h_vars_subset : valuation_root_bound_valuation_height_bounds_5) (h_q_plus_one_bound : single_function_q_expansion_conjecture_valuation_height_bounds_5_3)
    (h_q_lt_two_pow : vector_q_expansion_conjecture_valuation_height_bounds_5_3) (card_lower_bound_2 : two_variable_q_expansion_conjecture_valuation_height_bounds_5_3)
    {W₁ W₂ : WeierstrassCurve F} (hΔ₁ : W₁.Δ ≠ 0) (delta_ne_zero : W₂.Δ ≠ 0) {p : ℕ} [Fact p.Prime]
    (hp : 1000 ≤ p) {ι : L →+* ℂ} {ζ : L} (hζ : IsPrimitiveRoot ζ p) (P₁ : Weierstrass_cyclotomic_data F L W₁ p ι ζ)
    (P₂ : Weierstrass_cyclotomic_data F L W₂ p ι ζ) {t : ZMod p} {N A r : ℕ} {b : Fin r → ℍ → ℂ}
    {β : Fin r → ℕ → cyclotomic_subring p} {n : ℕ}
    {m : Matrix (Fin 2) (Fin 2) (ZMod p) → Fin r → Fin r → cyclotomic_subring p}
    {R : Matrix (Fin 2) (Fin 2) (ZMod p) → ℍ → ℍ → ℂ} (hR : pseudodifferential_structure t N A r b β n m R)
    (ψ : Matrix (Fin 2) (Fin 2) (ZMod p)) (hψ : ψ.det = t) (ρ : L) (hρ : ι ρ = R ψ P₁.τ P₂.τ)
    {w : HeightOneSpectrum (𝓞 L)} {v : HeightOneSpectrum (𝓞 F)} (hwv : lies_over_height_one w v)
    (le_self_pow_six : valuation_log_at v (6 * p : F) = 0)
    (h₁ : 0 < -valuation_log_at v (j_invariant_variant W₁) ∧ -valuation_log_at v (j_invariant_variant W₁) < p)
    (h₂ : 0 < -valuation_log_at v (j_invariant_variant W₂) ∧ -valuation_log_at v (j_invariant_variant W₂) < p)
    {Ω : Type} [Field Ω] [IsAlgClosed Ω] [Algebra L Ω] (ν : AddValuation Ω (WithTop ℝ))
    (hν : ∀ y : L, y ≠ 0 → ν (algebraMap L Ω y) = ((valuation_log_at w y : ℝ) : WithTop ℝ))
    (κ : cyclotomic_subring p →+* L) (hκ : ∀ z, ι (κ z) = z) (Λ : ℝ) :
    ∃ Λ' : ℝ, ∀ (x₁ x₂ : Ω) (g₁ g₂ : SL(2, ℤ)),
      ν x₁ = (((ramification_index_of_height_one (F := F) w : ℝ) * (-valuation_log_at v (j_invariant_variant W₁) : ℤ) / p : ℝ) :
        WithTop ℝ) →
      ν x₂ = (((ramification_index_of_height_one (F := F) w : ℝ) * (-valuation_log_at v (j_invariant_variant W₂) : ℤ) / p : ℝ) :
        WithTop ℝ) →
      valuation_approximation_condition_valuation_height_bounds_5_3 P₁.e ν κ x₁ g₁ Λ' → valuation_approximation_condition_valuation_height_bounds_5_3 P₂.e ν κ x₂ g₂ Λ' →
      ∃ D₀ : ℕ, ∀ D, D₀ ≤ D → ((Λ : ℝ) : WithTop ℝ) ≤
        ν (algebraMap L Ω ((n : L) * ρ) * x₁ ^ A * x₂ ^ A -
          truncated_bilinear_form_valuation_height_bounds_5 ((algebraMap L Ω).comp κ) (fun a b' => ∑ i, ∑ i',
            m (g₂.1.map ((↑) : ℤ → ZMod p) * ψ * (g₁.1.map ((↑) : ℤ → ZMod p))⁻¹) i i' *
              β i a * β i' b') x₁ x₂ D) := by
  obtain ⟨c, -, hc⟩ := integrality_condition_holds
  obtain ⟨sign_witness, hB₁⟩ := modular_symbol_sign_determination h_w_le_lift h_jacobian_comp hΔ₁ hp P₁ le_self_pow_six h₁.1 ν hν
    κ ((ramification_index_of_height_one (F := F) w : ℝ) * (-valuation_log_at v (j_invariant_variant W₁) : ℤ) / p)
  obtain ⟨h_modular_sign, hB₂⟩ := modular_symbol_sign_determination h_w_le_lift h_jacobian_comp delta_ne_zero hp P₂ le_self_pow_six h₂.1 ν hν
    κ ((ramification_index_of_height_one (F := F) w : ℝ) * (-valuation_log_at v (j_invariant_variant W₂) : ℤ) / p)
  obtain ⟨h_pairing_bound, hJt⟩ := weierstrass_height_pair_bound det_bound h_w_le_lift left_kernel_of_one_minus_eps card_lower_bound_2 hΔ₁ delta_ne_zero hp P₁ P₂ hR ψ hψ ρ hρ hwv
    le_self_pow_six h₁ h₂ ν hν κ hκ hc (max Λ (max sign_witness h_modular_sign))
  obtain ⟨Λ₁, hJ₁⟩ := weierstrass_valuation_bound h_w_le_lift noetherian_implies_local_constancy h_tau left_kernel_of_one_minus_eps hΔ₁ hp P₁ hwv le_self_pow_six h₁ ν hν κ hc h_pairing_bound
  obtain ⟨Λ₂, h_compat_3⟩ := weierstrass_valuation_bound h_w_le_lift noetherian_implies_local_constancy h_tau left_kernel_of_one_minus_eps delta_ne_zero hp P₂ hwv le_self_pow_six h₂ ν hν κ hc h_pairing_bound
  refine ⟨max (max Λ₁ Λ₂) (max sign_witness h_modular_sign), fun x₁ x₂ g₁ g₂ hx₁ hx₂ hm₁ hm₂ => ?_⟩
  obtain ⟨k₁, k₂, hk₁, hk₂, D₀, hD⟩ := hJt x₁ x₂ hx₁ hx₂
    (hJ₁ x₁ g₁ hx₁ (hm₁.mono (le_trans (le_max_left _ _) (le_max_left _ _))))
    (h_compat_3 x₂ g₂ hx₂ (hm₂.mono (le_trans (le_max_right _ _) (le_max_left _ _))))
  obtain ⟨ε₁, hε₁, he₁⟩ := hB₁ x₁ g₁ k₁ hx₁
    (hm₁.mono (le_trans (le_max_left _ _) (le_max_right _ _)))
    (hk₁.mono (le_trans (le_max_left _ _) (le_max_right _ _)))
  obtain ⟨ε₂, hε₂, he₂⟩ := hB₂ x₂ g₂ k₂ hx₂
    (hm₂.mono (le_trans (le_max_right _ _) (le_max_right _ _)))
    (hk₂.mono (le_trans (le_max_right _ _) (le_max_right _ _)))
  set G₁ := g₁.1.map ((↑) : ℤ → ZMod p) with hG₁
  set G₂ := g₂.1.map ((↑) : ℤ → ZMod p) with hG₂
  have hψ' : (G₂ * ψ * G₁⁻¹).det = t := by
    rw [Matrix.det_mul, Matrix.det_mul, Matrix.det_nonsing_inv, hG₁, hG₂, sl2z_det_mod_p,
      sl2z_det_mod_p, Ring.inverse_one, hψ, one_mul, mul_one]
  have h_matrix_def_2 : k₂.1.map ((↑) : ℤ → ZMod p) * ψ * (k₁.1.map ((↑) : ℤ → ZMod p))⁻¹ =
      G₂ * ψ * G₁⁻¹ ∨
      k₂.1.map ((↑) : ℤ → ZMod p) * ψ * (k₁.1.map ((↑) : ℤ → ZMod p))⁻¹ = -(G₂ * ψ * G₁⁻¹) := by
    rw [he₁, he₂, inverse_of_scaled_det_one_matrix (M := G₁) hε₁ (sl2z_det_mod_p g₁)]
    rcases hε₁ with rfl | rfl <;> rcases hε₂ with rfl | rfl
    · left
      simp
    · right
      simp
    · right
      simp
    · left
      simp
  refine ⟨D₀, fun D h_eventually_2 => le_trans (WithTop.coe_le_coe.2 (le_max_left Λ (max sign_witness h_modular_sign))) ?_⟩
  have hΛ := hD D h_eventually_2
  rcases h_matrix_def_2 with h_matrix_def_2 | h_matrix_def_2
  · rwa [h_matrix_def_2] at hΛ
  · rw [h_matrix_def_2] at hΛ
    simpa only [hR.matrix_sum_invariant_under_negation hψ'] using hΛ

end valuation_height_bounds_4
