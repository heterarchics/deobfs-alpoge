module
public import Proofs.galois_degree_discriminant_bound
public import Proofs.discriminant_log_bound_2

@[expose] public section

noncomputable section

namespace bounded_height_framework.gaussian_theta_transformations.height_discriminant_degree_bounds

open NumberField IsDedekindDomain Module AlgebraicGeometry Height

def two_log_factorial (D : ℕ) : ℝ :=
  2 * Real.log D.factorial

def discriminant_bound_property_height_discriminant_degree_bounds_3 (C : ℕ → ℕ → ℝ) : Prop :=
  ∀ D d : ℕ, ∀ (K L : IntermediateField ℚ (AlgebraicClosure ℚ)) [NumberField K]
    [NumberField L], K ≤ L → finrank ℚ K ≤ d → finrank ℚ L ≤ D →
    ∀ S : Finset (HeightOneSpectrum (𝓞 K)),
      (∀ w ∉ S, ((D.factorial : ℕ) : 𝓞 K) ∉ w.asIdeal → torsion_action_triviality w L) →
      Real.log |(discr L : ℝ)| / finrank ℚ L ≤ height_one_spectrum_log_sum_gaussian_theta_transformations K S + C D d

def field_extension_existence_property (D : ℕ → ℕ → ℕ → ℕ) : Prop :=
  ∀ (g M : ℕ), 0 < M → 8 ∣ M → ∀ d : ℕ,
    ∀ (K : IntermediateField ℚ (AlgebraicClosure ℚ)) [NumberField K]
      (X : geometrically_integral_proper_over_spec K) (S : Finset (HeightOneSpectrum (𝓞 K))) (σ : K →+* ℂ)
      (U : X.toOver.left.Opens) (t : Fin X.dim → Γ(X.toOver.left, U))
      (u : (Fin X.dim → ℂ) →+ X.morphism_group σ),
      finrank ℚ K ≤ d → X.dim = g → (∀ w ∉ S, X.galois_triviality_on_torsion w) →
        geometrically_integral_proper_over_spec.holomorphic_frame_condition t u →
      ∃ (L : IntermediateField ℚ (AlgebraicClosure ℚ)) (_ : NumberField L) (i : L →+* ℂ)
        (τ : Matrix (Fin (8 * g)) (Fin (8 * g)) ℂ) (y : derivation_rank_kernel_structure (8 * g) M → L)
        (N : Matrix (Fin (8 * g)) (Fin X.dim) ℂ) (R : Matrix (Fin X.dim) (Fin (8 * g)) ℂ),
        K ≤ L ∧ symmetric_positive_definite_imag τ ∧ proportional_to_embedding i (theta_series_zero_linear_term M τ) y ∧ finrank ℚ L ≤ D g M d ∧
          lattice_quotient_compatibility u τ N R ∧
          ∀ w ∉ S, (((D g M d).factorial : ℕ) : 𝓞 K) ∉ w.asIdeal → torsion_action_triviality w L

def log_height_bound_property_height_discriminant_degree_bounds (M₀ : ℕ → ℕ → ℕ) (D : ℕ → ℕ → ℕ → ℕ) (C : ℕ → ℕ → ℕ → ℕ → ℝ) : Prop :=
  ∀ g n : ℕ, 0 < M₀ g n ∧ 8 ∣ M₀ g n ∧ ∀ M : ℕ, 0 < M → M₀ g n ∣ M → ∀ d : ℕ,
    ∀ (K : IntermediateField ℚ (AlgebraicClosure ℚ)) [NumberField K]
      (X : geometrically_integral_proper_over_spec K) (S : Finset (HeightOneSpectrum (𝓞 K))) (σ : K →+* ℂ)
      (U : X.toOver.left.Opens) (t : Fin X.dim → Γ(X.toOver.left, U))
      (u : (Fin X.dim → ℂ) →+ X.morphism_group σ),
      finrank ℚ K ≤ d → X.dim = g → (∀ w ∉ S, X.galois_triviality_on_torsion w) →
        geometrically_integral_proper_over_spec.holomorphic_frame_condition t u →
      ∃ (L : Type) (_ : Field L) (_ : NumberField L) (i : L →+* ℂ)
        (τ : Matrix (Fin (8 * g)) (Fin (8 * g)) ℂ) (y : derivation_rank_kernel_structure (8 * g) M → L)
        (N : Matrix (Fin (8 * g)) (Fin X.dim) ℂ) (R : Matrix (Fin X.dim) (Fin (8 * g)) ℂ),
        symmetric_positive_definite_imag τ ∧ proportional_to_embedding i (theta_series_zero_linear_term M τ) y ∧ finrank ℚ L ≤ D g M d ∧
          lattice_quotient_compatibility u τ N R ∧
          2 * logHeight y / finrank ℚ L ≤ (8 * g + 1 / (n + 1 : ℝ)) * height_one_spectrum_log_sum_gaussian_theta_transformations K S + C g n M d

def explicit_height_bound_formula_height_discriminant_degree_bounds (C₁ : ℕ → ℕ → ℕ → ℕ → ℕ) (D : ℕ → ℕ → ℕ → ℕ) (analytic_stratification_jets : ℕ → ℕ → ℝ)
    (g n M d : ℕ) : ℝ :=
  (8 * g + 1 / (n + 1 : ℝ)) * analytic_stratification_jets (D g M d) d +
    ∑ k ∈ Finset.range (D g M d + 1), (C₁ (8 * g) n M k : ℝ)

def log_factorial_discriminant_bound : Prop :=
  discriminant_bound_property_height_discriminant_degree_bounds_3 fun D _ => two_log_factorial D

def height_bound_implication_height_discriminant_degree_bounds : Prop :=
  ∀ (M₁ : ℕ → ℕ → ℕ) (C₁ : ℕ → ℕ → ℕ → ℕ → ℕ) (D : ℕ → ℕ → ℕ → ℕ) (analytic_stratification_jets : ℕ → ℕ → ℝ),
    height_bound_with_constants M₁ C₁ → field_extension_existence_property D → discriminant_bound_property_height_discriminant_degree_bounds_3 analytic_stratification_jets →
      log_height_bound_property_height_discriminant_degree_bounds (fun g n => 8 * M₁ (8 * g) n) D (explicit_height_bound_formula_height_discriminant_degree_bounds C₁ D analytic_stratification_jets)

theorem height_bound_main_from_log_height {M₀ : ℕ → ℕ → ℕ} {D : ℕ → ℕ → ℕ → ℕ} {C : ℕ → ℕ → ℕ → ℕ → ℝ}
    (h : log_height_bound_property_height_discriminant_degree_bounds M₀ D C) : height_bound_main_statement_gaussian_theta_transformations := by
  intro g ε hε
  obtain ⟨n, hn⟩ := exists_nat_one_div_lt hε
  obtain ⟨hpos, z_sub_x_ne_zero, h'⟩ := h g n
  refine ⟨M₀ g n, hpos, z_sub_x_ne_zero, fun M hM hdvd d => ⟨D g M d, C g n M d, ?_⟩⟩
  intro K _ X S σ U t u hK hX cone_satisfaction_2 exp_nilpotent_intertiner
  obtain ⟨L, _, _, i, τ, y, N, R, hτ, hy, log_ratio_nonneg, hfac, hb⟩ :=
    h' M hM hdvd d K X S σ U t u hK hX cone_satisfaction_2 exp_nilpotent_intertiner
  refine ⟨L, inferInstance, inferInstance, i, τ, y, N, R, hτ, hy, log_ratio_nonneg, hfac, hb.trans ?_⟩
  have hw : 0 ≤ height_one_spectrum_log_sum_gaussian_theta_transformations K S := by
    unfold height_one_spectrum_log_sum_gaussian_theta_transformations
    refine div_nonneg (add_nonneg (Finset.sum_nonneg fun _ _ => Real.log_natCast_nonneg _) ?_)
      (Nat.cast_nonneg _)
    exact log_discriminant_nonneg_height_bound_system K
  have : (8 * g + 1 / (n + 1 : ℝ)) ≤ 8 * g + ε := by linarith
  nlinarith

theorem discriminant_bound_property_implies_log_bound {C : ℕ → ℕ → ℝ} (h : discriminant_bound_property_height_discriminant_degree_bounds_3 C) :
    discriminant_log_bound_statement :=
  fun D d => ⟨C D d, fun K L _ _ hKL hK hL S hS => h D d K L hKL hK hL S hS⟩

theorem field_extension_existence_implies_height_bound {D : ℕ → ℕ → ℕ → ℕ} (h : field_extension_existence_property D) :
    height_bound_with_extension_statement :=
  fun g M hM z_sub_x_ne_zero d => ⟨D g M d, fun K _ X S σ U t u hK hX cone_satisfaction_2 exp_nilpotent_intertiner =>
    h g M hM z_sub_x_ne_zero d K X S σ U t u hK hX cone_satisfaction_2 exp_nilpotent_intertiner⟩

theorem main_height_bound_theorem_height_discriminant_degree_bounds_3 (hS : height_bound_implication_height_discriminant_degree_bounds)
    (hR : log_factorial_discriminant_bound) {M₁ : ℕ → ℕ → ℕ} {C₁ : ℕ → ℕ → ℕ → ℕ → ℕ}
    {D : ℕ → ℕ → ℕ → ℕ} (hθ : height_bound_with_constants M₁ C₁) (hA : field_extension_existence_property D) :
    log_height_bound_property_height_discriminant_degree_bounds (fun g n => 8 * M₁ (8 * g) n) D
      (explicit_height_bound_formula_height_discriminant_degree_bounds C₁ D fun D _ => two_log_factorial D) :=
  hS M₁ C₁ D _ hθ hA hR

end bounded_height_framework.gaussian_theta_transformations.height_discriminant_degree_bounds
