module
public import Proofs.prime_height_bound_curve

@[expose] public section

namespace valuation_height_bounds_4

open diophantine_approximation_height_bounds IsDedekindDomain NumberField Real Module UpperHalfPlane Matrix
open scoped MatrixGroups ModularForm Classical

def has_split_eigenvalues {p : ℕ} (J : Matrix (Fin 2) (Fin 2) (ZMod p)) : Prop :=
  J.trace = 0 ∧ J.det ≠ 0 ∧ ∃ a : ZMod p, a ^ 2 + J.det = 0

noncomputable def prime_as_positive_real (p : ℕ) [Fact p.Prime] : {x : ℝ // 0 < x} :=
  ⟨p, Nat.cast_pos.mpr (Fact.out : p.Prime).pos⟩

noncomputable def inverse_prime_as_positive_real (p : ℕ) [Fact p.Prime] : {x : ℝ // 0 < x} :=
  ⟨(p : ℝ)⁻¹, inv_pos.mpr (Nat.cast_pos.mpr (Fact.out : p.Prime).pos)⟩

noncomputable def discriminant_ratio_valuation_height_bounds_5 {p : ℕ} [Fact p.Prime] (τ : ℍ) (a : Fin 2 → ZMod p) : ℂ :=
  if a 0 = 0 then
    ModularForm.discriminant τ / ((p : ℂ) ^ 12 * ModularForm.discriminant (prime_as_positive_real p • τ))
  else
    ModularForm.discriminant τ /
      ModularForm.discriminant (inverse_prime_as_positive_real p • ((((a 1 / a 0).val : ℕ) : ℝ) +ᵥ τ))

def independent_p_torsion_pair {F : Type} [Field F] [NumberField F] (W : WeierstrassCurve F) (p : ℕ)
    (T : Fin 2 → weierstrass_points_algebraic_closure W) : Prop :=
  (∀ i, addOrderOf (T i) = p) ∧ T 1 ∉ AddSubgroup.zmultiples (T 0) ∧
    ∀ σ i, ∃ j, galois_action_on_weierstrass_points W σ (T i) ∈ AddSubgroup.zmultiples (T j)

def x_y_from_torsion_pair {F : Type} [Field F] [NumberField F] (W : WeierstrassCurve F) (p : ℕ)
    (T : Fin 2 → weierstrass_points_algebraic_closure W) (x y : F) : Prop :=
  algebraMap F (AlgebraicClosure F) x = division_polynomial_product _ p (T 0) + division_polynomial_product _ p (T 1) ∧
    algebraMap F (AlgebraicClosure F) y = division_polynomial_product _ p (T 0) * division_polynomial_product _ p (T 1)

def torsion_x_coords_rational : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] (W : WeierstrassCurve F) (p : ℕ)
    (T : Fin 2 → weierstrass_points_algebraic_closure W), W.Δ ≠ 0 → p.Prime → 5 ≤ p → independent_p_torsion_pair W p T →
      ∃ x y : F, x_y_from_torsion_pair W p T x y

def main_modular_construction : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] (W : WeierstrassCurve F) (p n s k : ℕ) [Fact p.Prime]
    (κ : (Fin 3 → ℤ) → ℤ) (ρ : SL(2, ZMod p) →* Matrix (ZMod p) (ZMod p) ℂ)
    (ι : AlgebraicClosure F →+* ℂ) (τ : ℍ) (μ : ℂ), W.Δ ≠ 0 → 20 ≤ p → is_admissible_triple_valuation_height_bounds_5 p n s k →
    is_valid_theta_kernel n κ → is_valid_weil_representation ρ → is_scaled_eisenstein_pair (ι (algebraMap F _ W.c₄)) (ι (algebraMap F _ W.c₆)) τ μ →
      ∃ (e : (Fin 2 → ZMod p) →+ weierstrass_points_algebraic_closure W) (f : (Fin 3 → ZMod p) → AlgebraicClosure F)
        (ζ : AlgebraicClosure F), full_p_torsion_embedding W p e ∧ (∀ x, ι (f x) = μ ^ k * eta_power_theta_series κ s τ x) ∧
        ι ζ = ZMod.stdAddChar (1 : ZMod p) ∧ (∀ σ, ∃ (t : ZMod p) (g : SL(2, ZMod p)),
          σ ζ = ζ ^ t.val ∧ (∀ a, galois_action_on_weierstrass_points W σ (e a) = e (![a 0, t * a 1] ᵥ* g.1)) ∧
          ∀ x, ι (σ (f x)) = weil_tensor_action ρ g (fun y => ι (f y)) x) ∧
        ∀ a, a ≠ 0 → ι (division_polynomial_product _ p (e a)) = discriminant_ratio_valuation_height_bounds_5 τ a

def main_theorem_implication_a_valuation_height_bounds_5_3 : Prop :=
  galois_equiv_modular_forms → eisstein_series_galois_action → theta_series_modular_transformation_valuation_height_bounds_5 → weierstrass_parametrization_surjective → p_torsion_product_number_field_valuation_height_bounds_5_3 → lattice_index_discriminant_relation →
    main_modular_construction

def torsion_eigenvalue_dichotomy : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] (W : WeierstrassCurve F) (p n s k : ℕ) [Fact p.Prime]
    (κ : (Fin 3 → ℤ) → ℤ) (ρ : SL(2, ZMod p) →* Matrix (ZMod p) (ZMod p) ℂ)
    (T : Fin 2 → weierstrass_points_algebraic_closure W), W.Δ ≠ 0 → security_parameter_bound ≤ p → is_admissible_triple_valuation_height_bounds_5 p n s k →
    is_valid_theta_kernel n κ → is_valid_weil_representation ρ → independent_p_torsion_pair W p T →
      cyclotomic_height_condition W p k ∨ ∀ (ι : AlgebraicClosure F →+* ℂ) (τ : ℍ) (μ : ℂ),
        is_scaled_eisenstein_pair (ι (algebraMap F _ W.c₄)) (ι (algebraMap F _ W.c₆)) τ μ →
        ∃ (J : Matrix (Fin 2) (Fin 2) (ZMod p)) (a b : Fin 2 → ZMod p) (c : ZMod p),
          c ≠ 0 ∧ a ≠ 0 ∧ b ≠ 0 ∧ a ᵥ* J = c • a ∧ b ᵥ* J = -c • b ∧
          ι (division_polynomial_product _ p (T 0)) = discriminant_ratio_valuation_height_bounds_5 τ a ∧ ι (division_polynomial_product _ p (T 1)) = discriminant_ratio_valuation_height_bounds_5 τ b ∧
          orbit_sum_weil_action ρ J (theta_series_mod_p κ τ) = 0

def main_theorem_implication_b_valuation_height_bounds_5_3 : Prop :=
  theta_series_modular_transformation_valuation_height_bounds_5 → nonarchimedean_valuation_bound_valuation_height_bounds_5_3 → galois_equiv_modular_forms → elliptic_curve_height_bound_valuation_height_bounds_5_4 → main_modular_construction → torsion_eigenvalue_dichotomy

def nonvanishing_character_sum_valuation_height_bounds_5_4 : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (K : Type) [Field K] (ψ : AddChar (ZMod p) K)
    (J : Matrix (Fin 2) (Fin 2) (ZMod p)) (s : Finset SL(2, ZMod p)) (V Z : Finset (Fin 3 → ZMod p))
    (ν : ZMod p) (c : SL(2, ZMod p) → (Fin 3 → ZMod p) → K), ψ ≠ 1 → security_parameter_bound ≤ p →
    has_split_eigenvalues J → J 1 0 ≠ 0 → s ⊆ stabilizer_orbit_set J → s.Nonempty →
    (∀ g ∈ s, g 1 0 ≠ 0 ∧ -g ∉ s) → V.Nonempty → V.card ≤ 36 → ν ≠ 0 → (∀ v ∈ V, v ⬝ᵥ v = ν) →
    Z.card ≤ 200 → (∀ g ∈ s, ∀ v ∈ V, c g v ≠ 0) → ∃ x ∉ Z,
      ∑ g ∈ s, ∑ v ∈ V, c g v * ψ ((g 0 0 * (x ⬝ᵥ x) - 2 * (x ⬝ᵥ v)) / g 1 0) ≠ 0

def main_theorem_implication_c : Prop := additive_character_sums_zmod → nonvanishing_character_sum_valuation_height_bounds_5_4

def valuation_nonvanishing_criterion_2 : Prop :=
  ∀ (p n s k : ℕ) [Fact p.Prime] (κ : (Fin 3 → ℤ) → ℤ) (ρ : SL(2, ZMod p) →* Matrix (ZMod p) (ZMod p) ℂ)
    (J : Matrix (Fin 2) (Fin 2) (ZMod p)) (a b : Fin 2 → ZMod p) (c : ZMod p) (F : Type) [Field F]
    [NumberField F] (W : WeierstrassCurve F) (φ : F →+* ℂ) (τ : ℍ) (μ : ℂ) (x y : F)
    (w : HeightOneSpectrum (𝓞 F)), security_parameter_bound ≤ p → is_admissible_triple_valuation_height_bounds_5 p n s k → is_valid_theta_kernel n κ →
    is_valid_weil_representation ρ → W.Δ ≠ 0 → c ≠ 0 → a ≠ 0 → b ≠ 0 → a ᵥ* J = c • a → b ᵥ* J = -c • b →
    is_scaled_eisenstein_pair (φ W.c₄) (φ W.c₆) τ μ → φ x = discriminant_ratio_valuation_height_bounds_5 τ a + discriminant_ratio_valuation_height_bounds_5 τ b →
    φ y = discriminant_ratio_valuation_height_bounds_5 τ a * discriminant_ratio_valuation_height_bounds_5 τ b → 1 < w.valuation F (j_invariant_variant W) → w.valuation F (p : F) = 1 →
    w.valuation F x < 1 → w.valuation F y < 1 → orbit_sum_weil_action ρ J (theta_series_mod_p κ τ) ≠ 0

def main_hypotheses_chain_1 : Prop :=
  nonvanishing_character_sum_valuation_height_bounds_5_4 → theta_series_modular_transformation_valuation_height_bounds_5 → nonarchimedean_valuation_bound_valuation_height_bounds_5_3 → weierstrass_parametrization_surjective → lattice_index_discriminant_relation → torsion_local_height_bound →
    valuation_nonvanishing_criterion_2

def valuation_bound_or_nonintegral : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] (W : WeierstrassCurve F) (p : ℕ) (T : Fin 2 → weierstrass_points_algebraic_closure W)
    (x y : F) (w : HeightOneSpectrum (𝓞 F)), W.Δ ≠ 0 → p.Prime → 20 ≤ p → 2 * finrank ℚ F + 1 < p →
    independent_p_torsion_pair W p T → x_y_from_torsion_pair W p T x y → 1 < w.valuation F (j_invariant_variant W) →
    w.valuation F (p : F) < 1 → -((p : ℤ) ^ 2 - 1) * local_deficiency w (j_invariant_variant W) ≤ 12 * local_deficiency w (p : F) ∨
      ¬ (w.valuation F x < 1 ∧ w.valuation F y < 1)

def quadratic_form_counting_bound_valuation_height_bounds_5_4 : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (Q : QuadraticForm (ZMod p) (Fin 2 → ZMod p)) (A B : ℕ) (s : ℤˣ),
    (∀ v, (∀ u, QuadraticMap.polar Q v u = 0) → v = 0) → Q ![0, 1] ≠ 0 → 1 ≤ A → A ≤ B →
    4 * B < p →
      (((((Finset.Icc (-A : ℤ) A ×ˢ Finset.Icc (-B : ℤ) B) ×ˢ (Finset.Icc (-A : ℤ) A ×ˢ
        Finset.Icc (-B : ℤ) B)).filter fun z => Q ![z.1.1, z.1.2] = (s : ℤ) * Q ![z.2.1, z.2.2]).card : ℕ) : ℝ)
        ≤ 10 ^ 5 * (1 + A * B / p) * (A * B) * (1 + log A) ^ 2

def modular_form_nonvanishing_valuation_height_bounds_5_4 : Prop :=
  ∀ (p n : ℕ) [Fact p.Prime] (κ : (Fin 3 → ℤ) → ℤ) (ρ : SL(2, ZMod p) →* Matrix (ZMod p) (ZMod p) ℂ)
    (J : Matrix (Fin 2) (Fin 2) (ZMod p)) (a b : Fin 2 → ZMod p) (c : ZMod p) (τ : ℍ),
    security_parameter_bound ≤ p → n = 1 ∨ n = 7 ∨ n = 13 ∨ n = 19 → is_valid_theta_kernel n κ → is_valid_weil_representation ρ →
    ρ (-1) * ρ (-1) = 1 → weil_tensor_action ρ (-1) (theta_series_mod_p κ τ) = theta_series_mod_p κ τ → c ≠ 0 → a ≠ 0 →
    b ≠ 0 → a ᵥ* J = c • a → b ᵥ* J = -c • b → a 0 ≠ 0 → b 0 ≠ 0 → τ ∈ ModularGroup.fd →
    log p ^ 20 ≤ τ.im → orbit_sum_weil_action ρ J (theta_series_mod_p κ τ) ≠ 0

def hypotheses_bundle_2 : Prop :=
  quadratic_form_counting_bound_valuation_height_bounds_5_4 → spectral_norm_inequality → theta_sum_and_bilinear_bound → modular_form_nonvanishing_valuation_height_bounds_5_4

def j_invariant_log_lower_bound_valuation_height_bounds_5_3 : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (τ : ℍ) (c₄ c₆ μ : ℂ), 5 ≤ p → τ ∈ ModularGroup.fd → is_scaled_eisenstein_pair c₄ c₆ τ μ →
    c₄ ^ 3 ≠ c₆ ^ 2 → ((p : ℝ) - 1) * (log (max 1 ‖1728 * c₄ ^ 3 / (c₄ ^ 3 - c₆ ^ 2)‖) - 10) ≤
      log ‖discriminant_ratio_valuation_height_bounds_5 τ (![0, 1] : Fin 2 → ZMod p)‖ + 20 * log p

def j_invariant_log_upper_bound_valuation_height_bounds_5_3 : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (τ : ℍ) (c₄ c₆ μ : ℂ) (a : Fin 2 → ZMod p), 5 ≤ p →
    τ ∈ ModularGroup.fd → is_scaled_eisenstein_pair c₄ c₆ τ μ → c₄ ^ 3 ≠ c₆ ^ 2 → a ≠ 0 →
      -log (max 1 ‖1728 * c₄ ^ 3 / (c₄ ^ 3 - c₆ ^ 2)‖) - 24 * log p - 1000 ≤ log ‖discriminant_ratio_valuation_height_bounds_5 τ a‖

def height_bound_main_valuation_height_bounds_5 : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] (W : WeierstrassCurve F) (p : ℕ) (T : Fin 2 → weierstrass_points_algebraic_closure W)
    (x y : F), W.Δ ≠ 0 → p.Prime → security_parameter_bound ≤ p → independent_p_torsion_pair W p T →
    x_y_from_torsion_pair W p T x y →
    (∀ w : HeightOneSpectrum (𝓞 F), 1 < w.valuation F (j_invariant_variant W) → w.valuation F (p : F) = 1 →
      ¬ (w.valuation F x < 1 ∧ w.valuation F y < 1)) →
    (∀ w : HeightOneSpectrum (𝓞 F), 1 < w.valuation F (j_invariant_variant W) → w.valuation F (p : F) < 1 →
      -((p : ℤ) ^ 2 - 1) * local_deficiency w (j_invariant_variant W) ≤ 12 * local_deficiency w (p : F) ∨
        ¬ (w.valuation F x < 1 ∧ w.valuation F y < 1)) →
    (∀ (φ : F →+* ℂ) (r : ℂ), r ^ 2 - φ x * r + φ y = 0 →
      -log (max 1 ‖φ (j_invariant_variant W)‖) - 24 * log p - 1000 ≤ log ‖r‖) →
    (∀ φ : F →+* ℂ, log (max 1 ‖φ (j_invariant_variant W)‖) ≤ 8 * log p ^ 20 ∨ ∃ r : ℂ, r ^ 2 - φ x * r + φ y = 0 ∧
      ((p : ℝ) - 1) * (log (max 1 ‖φ (j_invariant_variant W)‖) - 10) ≤ log ‖r‖ + 20 * log p) →
      ht (j_invariant_variant W) ≤ log p ^ 21

def hypotheses_bundle_3 : Prop := global_torsion_height_bound_valuation_height_bounds_5_3 → height_bound_main_valuation_height_bounds_5

def full_hypotheses_bundle_for_main_theorem : Prop :=
  modular_character_sum → rep_mod_p_satisfies_condition → theta_series_modular_transformation_valuation_height_bounds_5 → elliptic_curve_height_bound_valuation_height_bounds_5_4 → torsion_x_coords_rational → torsion_eigenvalue_dichotomy →
    valuation_nonvanishing_criterion_2 → valuation_bound_or_nonintegral → modular_form_nonvanishing_valuation_height_bounds_5_4 → j_invariant_log_lower_bound_valuation_height_bounds_5_3 →
    j_invariant_log_upper_bound_valuation_height_bounds_5_3 → height_bound_main_valuation_height_bounds_5 → two_torsion_galois_height_bound

end valuation_height_bounds_4
