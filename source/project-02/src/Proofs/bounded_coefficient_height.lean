import Proofs.derivative_height_conjecture
import Proofs.uniform_height_bound_property

noncomputable section

open NumberField Module
open scoped LaurentSeries

namespace bounded_height_framework.height_bound_conjectures_2

variable {F E : Type} [Field F] [Field E] [Algebra F E] {n : ℕ} {A : Subalgebra F F⸨X⸩}

def bounded_coefficient_condition_height_bound_conjectures_3 (m : ℕ) (χ : Fin n → A →ₐ[F] F) (η : F⸨X⸩) : Prop := (∀ k < 0, η.coeff k = 0) ∧ ∃ N : ℕ, ∀ c : A,
  (∀ i, χ i c = 0) →
    c.1 ^ N * η ∈ Submodule.span A (Set.range fun a : Fin m → A => ∏ i, LaurentSeries.derivative F (a i).1)

def height_bound_condition_height_bound_conjectures_3 [NumberField F] (m : ℕ) (χ : Fin n → A →ₐ[F] F) (h : ℝ) : Prop :=
  ∀ (η : InfinitePlace F → F⸨X⸩) (θ : FinitePlace F → F⸨X⸩),
    (∀ v, bounded_coefficient_condition_height_bound_conjectures_3 m χ (η v) ∧ (η v).coeff 0 ≠ 0 ∧ ∀ σ, InfinitePlace.mk σ = v → complex_integral_derivative_condition m A (η v) σ) →
    (∀ v, bounded_coefficient_condition_height_bound_conjectures_3 m χ (θ v) ∧ (θ v).coeff 0 ≠ 0 ∧ integer_valued_on_kernel m A (θ v) v.1) →
    {v : FinitePlace F | v ((θ v).coeff 0) ≠ 1}.Finite →
      ∑ v : InfinitePlace F, v.mult * Real.log (v ((η v).coeff 0)) +
        ∑ᶠ v : FinitePlace F, Real.log (v ((θ v).coeff 0)) ≤ h

def compatible_algebra_homomorphisms (χ : Fin n → A →ₐ[F] F) (χ' : Fin n → cast_succ_2 A E →ₐ[E] E) : Prop :=
  ∀ i (a : A) (a' : cast_succ_2 A E), a'.1 = a.1.map (algebraMap F E) → χ' i a' = algebraMap F E (χ i a)

def main_quantitative_condition (g n r : ℕ) (ε B : ℝ) : Prop := ∀ (F E : Type) [Field F] [NumberField F] [Field E] [NumberField E]
  [Algebra F E], finrank ℚ F ≤ r → ∀ (A : Subalgebra F F⸨X⸩) (χ : Fin n → A →ₐ[F] F) (S : Finset (FinitePlace F)),
  smooth_subalgebra_with_pole_count g A → Function.Injective χ → (∀ w ∉ S, good_reduction_property g χ w.1) →
    ∃ χ' : Fin n → cast_succ_2 A E →ₐ[E] E, compatible_algebra_homomorphisms χ χ' ∧ ∀ m : ℕ, 0 < m → height_bound_condition_height_bound_conjectures_3 m χ' (m * finrank F E *
      ((1 + ε) * (sum_log_abs_norm_places (S : Set (FinitePlace F)) + Real.log |(NumberField.discr F : ℝ)|) + B))

end bounded_height_framework.height_bound_conjectures_2
