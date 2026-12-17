module
public import Proofs.fast_growing_dependence_bounds
public import Proofs.elimination_height_bounds_2
public import Proofs.specialization_height_bound_2

@[expose] public section

noncomputable section
namespace bounded_height_framework.V.algebraic_independence_bounding
open diophantine_approximation_height_bounds NumberField Height MvPolynomial Module

def trivial_square_zero_spec {σ ν F : Type} [Fintype σ] [DecidableEq σ] [Fintype ν] [DecidableEq ν] [Field F]
    (ρ : ν → MvPolynomial (σ ⊕ ν) ℤ) (x : σ ⊕ ν → F) (v : σ → σ ⊕ ν → F) : Prop :=
  (∀ i, aeval x (ρ i) = 0) ∧ (Matrix.of fun i j => aeval x (pderiv (.inr j) (ρ i))).det ≠ 0 ∧
    (∀ s t, v s (.inl t) = if s = t then 1 else 0) ∧ ∀ s i, ∑ l, v s l * aeval x (pderiv l (ρ i)) = 0

def cauchy_determinant {σ ι F : Type} [Fintype σ] [DecidableEq σ] [Field F] (x : ι → F) (v : σ → ι → F) (I : σ → ι) : F :=
  (Matrix.of fun s t => v s (I t) / x (I t)).det

def auxiliary_height_bound_multivariable (e : ℕ → ℕ) (C : ℕ → ℕ → ℕ) : Prop :=
  ∀ (g : ℕ) (σ ν : Type) [Fintype σ] [DecidableEq σ] [Fintype ν] [DecidableEq ν] (ρ : ν → MvPolynomial (σ ⊕ ν) ℤ),
    Fintype.card (σ ⊕ ν) ≤ g → (∀ i, bounded_height_number_field_structure g (ρ i)) →
    ∀ (F : Type) [Field F] [NumberField F] (x : σ ⊕ ν → F) (v : σ → σ ⊕ ν → F), trivial_square_zero_spec ρ x v →
      bounded_algebraic_dependence (e g) (x ∘ .inl) ∨ ∀ (a : InfinitePlace F → σ → σ ⊕ ν) (b : FinitePlace F → σ → σ ⊕ ν),
        (∀ w, cauchy_determinant x v (a w) ≠ 0) → (∀ w, cauchy_determinant x v (b w) ≠ 0) →
        height_sum_diophantine_approximation_framework_2_2 (cauchy_determinant x v) (fun I s => x (I s)) a b ≤
          (1 / (g + 1) : ℝ) * ∑ l, logHeight₁ (x l) + C g (finrank ℚ F) * (1 + Real.log |(discr F : ℝ)|)

def auxiliary_height_bound_single (e : ℕ → ℕ) (C : ℕ → ℕ → ℕ) : Prop :=
  ∀ g n : ℕ, n ≤ g → ∀ (F : Type) [Field F] [NumberField F] (x : Fin n → F), bounded_algebraic_dependence (e g) x ∨
    logHeight (Fin.cons 1 x : Fin (n + 1) → F) ≤ (1 + 1 / (g + 1) : ℝ) *
      (∑ᶠ (w : FinitePlace F) (_ : w (1 + ∑ i, x i) ≠ 1 ∨ ∃ i, w (x i) ≠ 1), chart_data_matrix_quadratic_forms.place_weight_place_norm_weight_bound w) +
      C g (finrank ℚ F) * (1 + Real.log |(discr F : ℝ)|)

def auxiliary_integer_sum_zero_bound (e K : ℕ → ℕ) : Prop :=
  ∀ g n : ℕ, n ≤ g → ∀ a : Fin (n + 1) → ℤ, ∑ i, a i = 0 → Finset.univ.gcd a = 1 →
    (∃ (H : MvPolynomial (Fin n) ℤ) (k : ℕ), H ≠ 0 ∧ H.IsHomogeneous k ∧ bounded_height_number_field_structure (e g) H ∧ eval (Fin.init a) H = 0) ∨
      ∀ i, |(a i : ℝ)| ≤ K g * (radical_diophantine_approximation_height_bounds (∏ j, a j).natAbs : ℝ) ^ (1 + 1 / (g + 1) : ℝ)

def auxiliary_singularity_bound (e : ℕ → ℕ) (C : ℕ → ℕ → ℕ) : Prop :=
  ∀ (g n N : ℕ) (Φ : MvPolynomial (Option (Fin n)) ℤ), n + 1 < N → Φ.IsHomogeneous N → bounded_height_number_field_structure g Φ →
    (∀ x : Option (Fin n) → AlgebraicClosure ℚ, (∀ i, aeval x (pderiv i Φ) = 0) → x = 0) →
    ∀ (F : Type) [Field F] [NumberField F] (x : Option (Fin n) → F), aeval x Φ = 0 → aeval x (pderiv none Φ) ≠ 0 →
      (∃ (H : MvPolynomial (Fin n) ℤ) (k : ℕ), H ≠ 0 ∧ H.IsHomogeneous k ∧ bounded_height_number_field_structure (e g) H ∧ aeval (x ∘ some) H = 0) ∨
        logHeight x ≤ C g (finrank ℚ F) * (1 + Real.log |(discr F : ℝ)|)

def pair_good_condition (g : ℕ) (P : Pair) (T : Fin P.n → Fin (P.M + 1)) : Prop :=
  P.M + P.r ≤ g ∧ AlgebraicIndependent ℚ (P.x ∘ T) ∧ (∀ b, bounded_dependence_with_constant g (P.x ∘ T) (P.x b)) ∧ ∀ j, bounded_height_number_field_structure g (P.g j)

def construction_good_condition (g : ℕ) {P : Pair} {m k N : ℕ} {f : Fin N → P.K} (𝒞 : chart_data_matrix_quadratic_forms.abelian_data P m k f) : Prop :=
  m + k + N + 𝒞.finsupp_from_box + 𝒞.pseudo_rank_sum + 𝒞.den ≤ g ∧ (∀ t, bounded_height_number_field_structure g (𝒞.s t) ∧ bounded_height_number_field_structure g (𝒞.r t)) ∧
    (∀ t i a, bounded_height_number_field_structure g (𝒞.c t i a)) ∧ ∀ t a l i, bounded_rational_expression g P.x (𝒞.u t a l i)

def main_auxiliary_statement (e : ℕ → ℕ) (C : ℕ → ℕ → ℕ) : Prop :=
  ∀ (g : ℕ) (P : Pair) (T : Fin P.n → Fin (P.M + 1)) (m k N : ℕ) (f : Fin N → P.K) (𝒞 : chart_data_matrix_quadratic_forms.abelian_data P m k f)
    (p : Fin N → MvPolynomial (Fin (P.M + 1)) ℤ) (q : P.K), pair_good_condition g P T → construction_good_condition g 𝒞 →
    (∀ i, bounded_height_number_field_structure g (p i)) → (∀ i, q * f i = aeval P.x (p i)) →
    ∀ (F : Type) [Field F] [NumberField F] (y : Fin (P.M + 1) → F), structure_equivalence_under_substitution P.x y → bounded_algebraic_dependence (e g) (y ∘ T) ∨
      logHeight (fun i => aeval y (p i)) / finrank ℚ F ≤ m * P.defect_sum y +
        (k + 1 / (g + 1) : ℝ) * (logHeight y / finrank ℚ F) + C g (finrank ℚ F) * (1 + Real.log |(discr F : ℝ)|)

end bounded_height_framework.V.algebraic_independence_bounding
