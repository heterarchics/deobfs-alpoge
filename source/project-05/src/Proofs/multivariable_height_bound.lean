module
public import Proofs.auxiliary_height_bounds

@[expose] public section

noncomputable section
namespace bounded_height_framework.V.height_bound_framework_2
open diophantine_approximation_height_bounds NumberField Height MvPolynomial Module bounded_height_framework.V.algebraic_independence_bounding

def height_bound_multivariable (e C : ℕ → ℕ) : Prop :=
  ∀ (g : ℕ) (σ ν : Type) [Fintype σ] [DecidableEq σ] [Fintype ν] [DecidableEq ν] (ρ : ν → MvPolynomial (σ ⊕ ν) ℤ),
    Fintype.card (σ ⊕ ν) ≤ g → (∀ i, bounded_height_number_field_structure g (ρ i)) → ∀ (F : Type) [Field F] [NumberField F], finrank ℚ F ≤ g →
    ∀ (x : σ ⊕ ν → F) (v : σ → σ ⊕ ν → F), trivial_square_zero_spec ρ x v →
      bounded_algebraic_dependence (e g) (x ∘ .inl) ∨ ∀ (a : InfinitePlace F → σ → σ ⊕ ν) (b : FinitePlace F → σ → σ ⊕ ν),
        (∀ w, cauchy_determinant x v (a w) ≠ 0) → (∀ w, cauchy_determinant x v (b w) ≠ 0) →
        height_sum_diophantine_approximation_framework_2_2 (cauchy_determinant x v) (fun I s => x (I s)) a b ≤
          (1 / (g + 1) : ℝ) * ∑ l, logHeight₁ (x l) + Real.log |(discr F : ℝ)| + C g

def height_bound_simplex (e C : ℕ → ℕ) : Prop :=
  ∀ g n : ℕ, n ≤ g → ∀ (F : Type) [Field F] [NumberField F], finrank ℚ F ≤ g → ∀ x : Fin n → F, bounded_algebraic_dependence (e g) x ∨
    logHeight (Fin.cons 1 x : Fin (n + 1) → F) ≤ (1 + 1 / (g + 1) : ℝ) *
      ((∑ᶠ (w : FinitePlace F) (_ : w (1 + ∑ i, x i) ≠ 1 ∨ ∃ i, w (x i) ≠ 1), chart_data_matrix_quadratic_forms.place_weight_place_norm_weight_bound w) +
        Real.log |(discr F : ℝ)|) + C g

def height_bound_mL_over_d_variant (e C : ℕ → ℕ) : Prop :=
  ∀ (g : ℕ) (P : Pair) (T : Fin P.n → Fin (P.M + 1)) (m k N : ℕ) (f : Fin N → P.K) (𝒞 : chart_data_matrix_quadratic_forms.abelian_data P m k f)
    (p : Fin N → MvPolynomial (Fin (P.M + 1)) ℤ) (q : P.K), pair_good_condition g P T → construction_good_condition g 𝒞 →
    (∀ i, bounded_height_number_field_structure g (p i)) → (∀ i, q * f i = aeval P.x (p i)) →
    ∀ (F : Type) [Field F] [NumberField F], finrank ℚ F ≤ g → ∀ y : Fin (P.M + 1) → F, structure_equivalence_under_substitution P.x y →
      bounded_algebraic_dependence (e g) (y ∘ T) ∨ logHeight (fun i => aeval y (p i)) / finrank ℚ F ≤
        m * (P.defect_sum y + Real.log |(discr F : ℝ)| / finrank ℚ F) +
          (k + 1 / (g + 1) : ℝ) * (logHeight y / finrank ℚ F) + C g

end bounded_height_framework.V.height_bound_framework_2
