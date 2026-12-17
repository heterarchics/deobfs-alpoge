import Proofs.strong_growth_ackermann_bound

noncomputable section

namespace bounded_height_framework.height_conjecture_bundle

open diophantine_approximation_height_bounds NumberField Height MvPolynomial Module Matrix bounded_height_framework.V bounded_height_framework.V.algebraic_independence_bounding
open Fintype (card)

section

variable {ι F : Type} [Fintype ι] [Field F]

def one_point_from_gamma (x u : ι → F) (p : MvPolynomial ι ℤ) : F := ∑ l, u l * aeval x (pderiv l p)

def tangent_direction_condition (g : ℕ) (x u : ι → F) : Prop := ∀ p, bounded_height_number_field_structure g p → aeval x p = 0 → one_point_from_gamma x u p = 0

def basis_decomposition_data (g e : ℕ) {τ : Type} (x : ι → F) (u : τ → ι → F) : Prop :=
  ∀ n ≤ g, ∀ T : Fin n → ι, bounded_algebraic_dependence e (x ∘ T) ∨ LinearIndependent F fun t a => u a (T t)

def galois_compatibility {τ : Type} (x : ι → F) (u : τ → ι → F) : Prop :=
  ∀ (φ : F →+* F) l l', φ (x l) = x l' → ∀ a, φ (u a l) = u a l'

def log_height_one {κ : Type} (w : AbsoluteValue F ℝ) (y v : ι → F) (b : ι) (p : κ → MvPolynomial ι ℤ) (e : κ → ℕ) : ℝ :=
  max (⨆ a, w ((v a * y b - y a * v b) / y b ^ 2)) (⨆ j, w (one_point_from_gamma y v (p j) / aeval y (p j) - e j * v b / y b))

def has_bounded_lift (w : AbsoluteValue F ℝ) (x t : ι → F) : Prop := ∀ l, w (t l / x l) ≤ 1

def multilinear_vanishing_on_repeated (k : ℕ) {N : ℕ} {V : Type} [AddCommGroup V] [Module F V] (Ψ : MultilinearMap F (fun _ : Fin N => V) F) :
    Prop := ∀ (t : Fin N → V) (S : Finset (Fin N)) (t₀ : V), k < S.card → (∀ i ∈ S, t i = t₀) → Ψ t = 0

variable [NumberField F]

def is_integral_over_adjoin (w : FinitePlace F) (x t : ι → F) : Prop :=
  ∀ l, w (t l / x l) ≤ Ideal.absNorm w.maximalIdeal.asIdeal ∧ (w (x l) = 1 → w (t l / x l) ≤ 1)

def MainHypothesis (Λ : ℝ) {τ : Type} (x : ι → F) (u : τ → ι → F) : Prop :=
  (∀ (v : InfinitePlace F) a l, v (u a l / x l) ≤ Real.exp Λ) ∧ ∀ q : Nat.Primes, ∃ ρ : τ → ℚ,
    (∀ a, padicNorm q (ρ a) ≤ (q : ℕ)) ∧ ∀ w : FinitePlace F, w ((q : ℕ) : F) < 1 → ∀ l, ∃ c : F, w c ≤ 1 ∧
      (w (x l) = 1 → w c < 1) ∧ ∀ a, w (u a l / x l - c * ρ a) ≤ 1

def auxiliary_system_exists_height_conjecture_bundle (g e : ℕ) (Λ : ℝ) (x : ι → F) : Prop := ∃ s ≤ e, ∃ u : Fin s → ι → F,
  (∀ a, tangent_direction_condition g x (u a)) ∧ basis_decomposition_data g e x u ∧ galois_compatibility x u ∧ MainHypothesis Λ x u

end

variable (G : ℕ → ℕ)

def main_height_conjecture : Prop := ∀ (g : ℕ) (ι F : Type) [Fintype ι] [Field F] [NumberField F] (x : ι → F), card ι ≤ g →
  finrank ℚ F ≤ g → (∀ l, x l ≠ 0) → auxiliary_system_exists_height_conjecture_bundle g (G g) ((∑ l, ht (x l)) / (g + 1)) x

def auxiliary_vector_height_bound : Prop := ∀ (g : ℕ) (ι F : Type) [Fintype ι] [Field F] [NumberField F] (x : ι → F), card ι ≤ g →
  finrank ℚ F ≤ g → (∀ l, x l ≠ 0) → ∃ v : ι → F, tangent_direction_condition g x v ∧ (∀ l, v l ≠ 0 ∨ ht (x l) ≤ G g) ∧
    ∀ a b, height_sum_diophantine_approximation_framework_2_2 (fun l => v l / x l) (fun l (_ : Unit) => x l) a b ≤
      Real.log |(discr F : ℝ)| + (∑ l, logHeight₁ (x l)) / (g + 1) + G g

def generalized_height_inequality : Prop := ∀ (g : ℕ) (ι κ μ ν : Type) [Fintype ι] [Fintype κ] [Fintype μ] [Fintype ν]
  (p : κ → μ → MvPolynomial ι ℤ) (e : κ → ℕ) (f : ν → MvPolynomial ι ℤ × MvPolynomial ι ℤ) (n : ν → ℕ),
  card ι + card κ + card μ + card ν ≤ g → (∀ j k, (p j k).IsHomogeneous (e j) ∧ bounded_height_number_field_structure g (p j k)) →
  (∀ i, (f i).1.IsHomogeneous (n i) ∧ (f i).2.IsHomogeneous (n i) ∧ bounded_height_number_field_structure g (f i).1 ∧ bounded_height_number_field_structure g (f i).2) →
  ∀ (F : Type) [Field F] [NumberField F] (y : ι → F), finrank ℚ F ≤ g → y ≠ 0 → (∀ j, ∃ k, aeval y (p j k) ≠ 0) →
    ∃ v : ι → F, (∀ (r : MvPolynomial ι ℤ) m, r.IsHomogeneous m → bounded_height_number_field_structure g r → aeval y r = 0 → one_point_from_gamma y v r = 0) ∧
      ((∃ a b, v a * y b ≠ y a * v b) ∨ logHeight y ≤ G g) ∧
      (∀ i, aeval y (f i).2 ≠ 0 → one_point_from_gamma y v (f i).1 * aeval y (f i).2 ≠ aeval y (f i).1 * one_point_from_gamma y v (f i).2 ∨
        ht (aeval y (f i).1 / aeval y (f i).2) ≤ G g) ∧
      ∀ (b : AbsoluteValue F ℝ → ι) (k : AbsoluteValue F ℝ → κ → μ),
        (∀ (w : AbsoluteValue F ℝ) a, w (y a) ≤ w (y (b w))) →
        (∀ (w : AbsoluteValue F ℝ) j k', w (aeval y (p j k')) ≤ w (aeval y (p j (k w j)))) →
        let size := fun w : AbsoluteValue F ℝ => Real.log (log_height_one w y v (b w) (fun j => p j (k w j)) e)
        (Function.support fun w : FinitePlace F => size w.1).Finite ∧
          ∑ w : InfinitePlace F, w.mult * size w.1 + ∑ᶠ w : FinitePlace F, size w.1 ≤
            (∑ᶠ (w : FinitePlace F) (_ : ∃ j, ∀ k, ∃ a, w (aeval y (p j k)) < w (y a) ^ e j), chart_data_matrix_quadratic_forms.cone_height w) +
              Real.log |(discr F : ℝ)| + logHeight y / (g + 1) + G g

def multilinear_height_inequality : Prop :=
  ∀ (g : ℕ) (σ ν : Type) [Fintype σ] [DecidableEq σ] [Fintype ν] [DecidableEq ν] (ρ : ν → MvPolynomial (σ ⊕ ν) ℤ),
    card (σ ⊕ ν) ≤ g → (∀ i, bounded_height_number_field_structure g (ρ i)) → ∀ (F : Type) [Field F] [NumberField F], finrank ℚ F ≤ g →
    ∀ (x : σ ⊕ ν → F) (v : σ → σ ⊕ ν → F), trivial_square_zero_spec ρ x v → (∀ l, x l ≠ 0) → bounded_algebraic_dependence (G g) (x ∘ .inl) ∨
      ∀ (N k : ℕ) (Ψ : MultilinearMap F (fun _ : Fin N => σ → F) F) (A : InfinitePlace F → ℝ) (B : FinitePlace F → ℝ),
        Ψ ≠ 0 → multilinear_vanishing_on_repeated k Ψ → (Function.support B).Finite →
        (∀ (w : InfinitePlace F) t, (∀ i, has_bounded_lift w.1 x (t i ᵥ* Matrix.of v)) → w (Ψ t) ≤ Real.exp (-A w)) →
        (∀ (w : FinitePlace F) t t₀, is_integral_over_adjoin w x (t₀ ᵥ* Matrix.of v) →
          (∀ i, t i = t₀ ∨ has_bounded_lift w.1 x (t i ᵥ* Matrix.of v)) → w (Ψ t) ≤ Real.exp (-B w)) →
        ∑ w : InfinitePlace F, w.mult * A w + ∑ᶠ w, B w ≤
          k * Real.log |(discr F : ℝ)| + N * ((∑ l, logHeight₁ (x l)) / (g + 1) + finrank ℚ F)

def const : ℕ → ℕ := iterated_99_composition^[4] height_bound_framework_2.iterated_ackermann_composition

def equal_sums_powers_main : Prop :=
  Computable const ∧ main_height_conjecture const ∧ auxiliary_vector_height_bound const ∧ generalized_height_inequality const ∧ multilinear_height_inequality const

end bounded_height_framework.height_conjecture_bundle
