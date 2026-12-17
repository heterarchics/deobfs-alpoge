import Proofs.uniform_height_bound_property
import Proofs.iterated_ackermann_bound_2

noncomputable section

open NumberField Module
open scoped LaurentSeries

namespace bounded_height_framework.height_bound_conjectures_2

variable {F E : Type} [Field F] [Field E] [Algebra F E] {n : ℕ} {A : Subalgebra F F⸨X⸩}

def adic_polynomial_approximation_property (g : ℕ) (χ : Fin n → A →ₐ[F] E) (v : AbsoluteValue E ℝ) (ι : A →ₐ[F] E⸨X⸩) (μ : E) : Prop := μ ≠ 0 ∧
  (∀ f : A, (ι f).order = f.1.order ∧ (ι f).leadingCoeff = μ ^ f.1.order * algebraMap F E f.1.leadingCoeff) ∧
  ∀ k ∈ Set.Icc (2 * g) (4 * g), ∃ (c : A →₀ E) (f : E⸨X⸩), f = (c.sum fun a e => e • ι a) ∧ f.order = -(k : ℤ) ∧
    f.leadingCoeff = 1 ∧ (∀ m, v (f.coeff m) ≤ 1) ∧ ∀ i, v (c.sum fun a e => e * χ i a) ≤ 1

def smooth_formally_unramified_subalgebra (g : ℕ) (I : Ideal A) (w : AbsoluteValue F ℝ) : Prop :=
  ∃ (ι : A →ₐ[F] F⸨X⸩) (μ : F) (O : Subring F) (B : Subalgebra O A), local_chart_compatibility g w ι μ ∧ (∀ a, a ∈ O ↔ w a ≤ 1) ∧
    (∀ f, f ∈ B ↔ ∀ m, w ((ι f).coeff m) ≤ 1) ∧ Submodule.span F (B : Set A) = ⊤ ∧ Algebra.Smooth O B ∧
    Module.Finite O (B ⧸ I.comap B.val) ∧ Algebra.FormallyUnramified O (B ⧸ I.comap B.val)

def exists_height_bound_with_embeddings (g : ℕ) (I : Ideal A) (h : ℝ) : Prop := ∃ (E : Type) (_ : Field E) (_ : NumberField E)
  (_ : Algebra F E) (χ : Fin (finrank F (A ⧸ I)) → A →ₐ[F] E) (μ : InfinitePlace E → E) (ν : FinitePlace E → E),
    Function.Injective χ ∧ (∀ i, ∀ f ∈ I, χ i f = 0) ∧
    (∀ v, ∃ ι : A →ₐ[F] E⸨X⸩, adic_polynomial_approximation_property g χ v.1 ι (μ v)) ∧ (∀ v, ∃ ι : A →ₐ[F] E⸨X⸩, adic_polynomial_approximation_property g χ v.1 ι (ν v)) ∧
    {v : FinitePlace E | v (ν v) ≠ 1}.Finite ∧
    -(∑ v : InfinitePlace E, v.mult * Real.log (v (μ v)) + ∑ᶠ v : FinitePlace E, Real.log (v (ν v))) ≤ finrank F E * h

def height_bound_for_radical_ideals (g n r : ℕ) (ε B : ℝ) : Prop := ∀ (F : Type) [Field F] [NumberField F], finrank ℚ F ≤ r →
  ∀ (A : Subalgebra F F⸨X⸩) (I : Ideal A) (S : Finset (FinitePlace F)), smooth_subalgebra_with_pole_count g A → I ≠ ⊥ → I.IsRadical →
    finrank F (A ⧸ I) = n → (∀ w ∉ S, smooth_formally_unramified_subalgebra g I w.1) →
      exists_height_bound_with_embeddings g I ((1 + ε) * (sum_log_abs_norm_places (S : Set (FinitePlace F)) + Real.log |(NumberField.discr F : ℝ)|) + B)

def height_bound_exists_height_bound_conjectures_3 : Prop := ∀ g n r : ℕ, 0 < g → ∀ ε > (0 : ℝ), ∃ B : ℝ, height_bound_for_radical_ideals g n r ε B

def bounded_growth_bound (G : ℕ → ℕ) : Prop := ∀ s g n : ℕ, 0 < g → g + n ≤ s →
  uniform_height_bound_statement_height_bound_conjectures_3_3 g n s (1 / (s + 1)) (G s) ∧ height_bound_for_radical_ideals g n s (1 / (s + 1)) (G s)

def bounded_growth_with_ackermann : Prop := bounded_growth_bound fun s => ack 19 (s + 5)

def bounded_growth_computable : Prop := Computable (iterated_ackermann_composite_height_bound_conjectures_3 23) ∧ bounded_growth_bound (iterated_ackermann_composite_height_bound_conjectures_3 23)

end bounded_height_framework.height_bound_conjectures_2
