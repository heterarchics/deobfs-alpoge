import Proofs.base_change_admissible
import Proofs.hensel_lift_criterion

noncomputable section

open NumberField Filter
open scoped LaurentSeries

namespace bounded_height_framework.height_bound_conjectures_2

def finiteness_of_bad_places_conjecture : Prop := ∀ (F : Type) [Field F] [NumberField F] (g : ℕ) (A : Subalgebra F F⸨X⸩), 0 < g →
  smooth_subalgebra_with_pole_count g A → (∀ (n : ℕ) (χ : Fin n → A →ₐ[F] F), Function.Injective χ →
    {w : FinitePlace F | ¬ good_reduction_property g χ w.1}.Finite) ∧
      ∀ I : Ideal A, I ≠ ⊥ → I.IsRadical → {w : FinitePlace F | ¬ smooth_formally_unramified_subalgebra g I w.1}.Finite

namespace resolution_approximation_system.generic_valuation_property
open divisor_data

def eventual_approximation_property : Prop := ∀ (F : Type) [Field F] [NumberField F] (g : ℕ) (A : Subalgebra F F⸨X⸩), 0 < g →
  smooth_subalgebra_with_pole_count g A → ∃ T : Finset A, Algebra.adjoin F (T : Set A) = ⊤ ∧ ∀ᶠ w : FinitePlace F in cofinite,
    ∃ (ι : A →ₐ[F] F⸨X⸩) (O : Subring F), is_admissible_data_valuation_base_change g w.1 ι 1 (Algebra.adjoin O (T : Set A))

def eventual_valuative_property : Prop := ∀ (F R : Type) [Field F] [NumberField F] [CommRing R] [Algebra F R] (T : Finset R) (n : ℕ)
  (χ : Fin n → R →ₐ[F] F), Algebra.adjoin F (T : Set R) = ⊤ → Function.Injective χ →
    ∀ᶠ w : FinitePlace F in cofinite, ∀ O : Subring F, (∀ a, a ∈ O ↔ w a ≤ 1) →
      is_separated_by_valuation χ (Algebra.adjoin O (T : Set R)) w

def eventual_formally_unramified_property : Prop := ∀ (F R : Type) [Field F] [NumberField F] [CommRing R] [Algebra F R] (T : Finset R)
  (I : Ideal R), I.IsRadical → Module.Finite F (R ⧸ I) → ∀ᶠ w : FinitePlace F in cofinite, ∀ (O : Subring F)
    (B : Subalgebra O R), (∀ a, a ∈ O ↔ w a ≤ 1) → B = Algebra.adjoin O (T : Set R) →
      Module.Finite O (B ⧸ I.comap B.val) ∧ Algebra.FormallyUnramified O (B ⧸ I.comap B.val)

def main_conjecture_implication_eventual_arithmetic_properties : Prop := integral_covering_and_lifting.coefficient_bundle.pair_with_step_bound → diophantine_approximation_main.hahn_series_splitting → eventual_approximation_property

theorem conjecture_from_four_properties (valuation_scaling_existence_valuation_ring_core : eventual_approximation_property) (points : eventual_valuative_property) (divisor : eventual_formally_unramified_property) (finrank_quotient_I_eq_a : quotient_finite_over_base) :
    finiteness_of_bad_places_conjecture := by
  intro F _ _ g A pos hA
  obtain ⟨T, hT, h⟩ := valuation_scaling_existence_valuation_ring_core F g A pos hA
  refine ⟨fun n χ hχ => eventually_cofinite.1 ?_, fun I h₀ hI => eventually_cofinite.1 ?_⟩
  · filter_upwards [h, points F A T n χ hT hχ] with w ⟨ι, O, a, b, c, d, e⟩ h'
    exact ⟨ι, 1, O, _, a, b, c, d, e, h' O b⟩
  · filter_upwards [h, divisor F A T I hI (finrank_quotient_I_eq_a F g A I hA h₀)] with w ⟨ι, O, a, b, c, d, e⟩ h'
    exact ⟨ι, 1, O, _, a, b, c, d, e, h' O _ b rfl⟩

end resolution_approximation_system.generic_valuation_property
end bounded_height_framework.height_bound_conjectures_2
