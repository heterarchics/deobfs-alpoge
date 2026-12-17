module
public import Proofs.transcendence_weight_valuation

@[expose] public section

noncomputable section

namespace bounded_height_framework_2.gaussian_theta_transformations

open NumberField Height Module

def height_bound_with_constants (M₀ : ℕ → ℕ → ℕ) (C : ℕ → ℕ → ℕ → ℕ → ℕ) : Prop :=
  ∀ g n : ℕ, 0 < M₀ g n ∧ ∀ M : ℕ, 0 < M → M₀ g n ∣ M → ∀ d : ℕ,
    ∀ τ : Matrix (Fin g) (Fin g) ℂ, symmetric_positive_definite_complex_matrix τ →
    ∀ (L : Type) [Field L] [NumberField L] (i : L →+* ℂ) (y : derivation_rank_kernel_structure g M → L),
      finrank ℚ L = d → proportional_to_embedding i (theta_series_zero_linear_term M τ) y →
        2 * logHeight y ≤ (g + 1 / (n + 1 : ℝ)) * Real.log |(discr L : ℝ)| + C g n M d

def effective_height_bound_exists_gaussian_theta_transformations : Prop :=
  ∃ (M₀ : ℕ → ℕ → ℕ) (C : ℕ → ℕ → ℕ → ℕ → ℕ),
    Computable₂ M₀ ∧ Computable (fun x : ℕ × ℕ × ℕ × ℕ => C x.1 x.2.1 x.2.2.1 x.2.2.2) ∧
      height_bound_with_constants M₀ C

def height_bound_with_primitive_root_gaussian_theta_transformations_3 (M₀ : ℕ → ℕ → ℕ) (C : ℕ → ℕ → ℕ → ℕ → ℕ) : Prop :=
  ∀ g n : ℕ, 0 < M₀ g n ∧ ∀ M : ℕ, ∀ hM : 0 < M, M₀ g n ∣ M → ∀ d : ℕ,
    ∀ τ : Matrix (Fin g) (Fin g) ℂ, symmetric_positive_definite_complex_matrix τ →
    ∀ (L : Type) [Field L] [NumberField L] (i : L →+* ℂ) (y : derivation_rank_kernel_structure g M → L),
      finrank ℚ L = d → proportional_to_embedding i (theta_series_zero_linear_term M τ) y →
      (∃ ζ : L, IsPrimitiveRoot ζ (M ^ 2)) → ideal_base_change_property L i τ M →
      ∀ (F : Type) [Field F] [Algebra L F] (ρ : MvPolynomial (derivation_rank_kernel_structure g M) L →ₐ[L] F),
        kernel_equals_evaluation_ideal L i τ M F ρ → ∀ m : transcendence_basis_data_gaussian_theta_transformations L (intermediate_field_from_ratio hM ρ) g, m.analytic_extension_into_cone →
          m.adjusted_height ≤
            (((g + 1 / (n + 1 : ℝ)) * Real.log |(discr L : ℝ)| + C g n M d : ℝ) : EReal)

def effective_height_bound_primitive_root_exists : Prop :=
  ∃ (M₀ : ℕ → ℕ → ℕ) (C : ℕ → ℕ → ℕ → ℕ → ℕ),
    Computable₂ M₀ ∧ Computable (fun x : ℕ × ℕ × ℕ × ℕ => C x.1 x.2.1 x.2.2.1 x.2.2.2) ∧
      height_bound_with_primitive_root_gaussian_theta_transformations_3 M₀ C

def uniform_height_bound_gte2 (M₀ : ℕ → ℕ → ℕ) (C : ℕ → ℕ → ℕ → ℕ → ℕ) : Prop :=
  ∀ g : ℕ, 2 ≤ g → ∀ n : ℕ, 0 < M₀ g n ∧ ∀ M : ℕ, 0 < M → M₀ g n ∣ M →
    relative_height_bound_gaussian_theta_transformations g M ((dimension_formula_g g : ℝ) - 1 / (n + 1 : ℝ)) (fun d => (C g n M d : ℝ))

def uniform_height_bound_fixed_g (M₀ : ℕ → ℕ) (C : ℕ → ℕ → ℕ → ℕ → ℕ) : Prop :=
  ∀ g : ℕ, 2 ≤ g → 0 < M₀ g ∧ ∀ M : ℕ, 0 < M → M₀ g ∣ M → ∀ n : ℕ,
    frame_height_bound_property g M (1 / (n + 1 : ℝ)) (fun d => (C g n M d : ℝ))

theorem height_bound_implies {M₀ : ℕ → ℕ → ℕ} {C : ℕ → ℕ → ℕ → ℕ → ℕ} (h : height_bound_with_constants M₀ C) :
    height_bound_conjecture_gaussian_theta_transformations_3 := by
  intro g ε hε
  obtain ⟨n, hn⟩ := exists_nat_one_div_lt hε
  obtain ⟨hpos, h'⟩ := h g n
  refine ⟨M₀ g n, hpos, fun M hM hdvd d => ⟨C g n M d, fun τ hτ L _ _ i y hd hy => ?_⟩⟩
  have key := h' M hM hdvd d τ hτ L i y hd hy
  have hD : 0 ≤ Real.log |(discr L : ℝ)| := discriminant_log_nonneg_valuation_height_bounds_5 L
  have : (g + 1 / (n + 1 : ℝ)) * Real.log |(discr L : ℝ)| ≤ (g + ε) * Real.log |(discr L : ℝ)| :=
    mul_le_mul_of_nonneg_right (by linarith) hD
  linarith

theorem effective_height_bound_implies_height_conjecture (h : effective_height_bound_exists_gaussian_theta_transformations) : height_bound_conjecture_gaussian_theta_transformations_3 := by
  obtain ⟨M₀, C, -, -, hC⟩ := h
  exact height_bound_implies hC

end bounded_height_framework_2.gaussian_theta_transformations
