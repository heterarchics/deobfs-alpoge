module
public import Proofs.field_pair_relation
public import Proofs.entropy_independent_bound
public import Proofs.valuation_finite_sum_estimate
public import Proofs.galois_covering_bound
public import Proofs.weighted_entropy_sections

namespace entropy_decomposition_determinant.structure_equiv_lift
end entropy_decomposition_determinant.structure_equiv_lift
open entropy_decomposition_determinant.structure_equiv_lift

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace additive_combinatorics_sieve.Field.field_galois_approximation
open entropy_decomposition_determinant entropy_decomposition_determinant.probabilistic_independence_bounds normed_smul_metric_space additive_combinatorics_sieve.Field

namespace main_construction_data_additive_combinatorics_sieve
variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] (w : main_construction_data_additive_combinatorics_sieve L)

theorem field_bilinear_form_bound (p : transcendental_witness L) {Γ₁ : Type} {W₁ : saturation_set → Γ₁} (hW₁ : Loc W₁) {κ : Type} [Fintype κ] [DecidableEq κ]
    {Θ : κ → Type} [∀ α, Fintype (Θ α)] {V : ∀ α, saturation_set → Θ α} (hV : proper_analytic_action_data fun o α => V α o)
    (hVW : Indep (fun o α => V α o) W₁) {Λ : w.W.M.F} (hΛ : is_nonpositive_on_special_set Λ) (h_period_pair : probabilistic_independence_bounds.stabilizer_of_coloring W₁ Λ)
    {Γ : κ → Type} {E : ∀ α, saturation_set → Γ α} (hE : ∀ α, measurable_wrt (E α) W₁) (h_eisenstein_data : mutually_independent E) (s : κ → ℝ≥0) :
    (w.valuation_subring_from_prime_ideal_valuation_galois_descent p).b (Λ ⊞₂ gamma_condition w.W fun o α => V α o)
        ((w.valuation_subring_from_prime_ideal_valuation_galois_descent p).nonunit_iff_valuation_lt_one (additive_combinatorics_sieve.convex_combination_probabilistic_independence_bounds_3 w.W (fun α => pair_height_add (E α) (V α)) s)) ≤
      (w.valuation_subring_from_prime_ideal_valuation_galois_descent p).b Λ ((w.valuation_subring_from_prime_ideal_valuation_galois_descent p).nonunit_iff_valuation_lt_one (additive_combinatorics_sieve.convex_combination_probabilistic_independence_bounds_3 w.W E s)) +
        ∑ α, (s α : ℝ) * Real.log (Fintype.card (Θ α)) := by
  have h1 := entropy_independence_bounds.entropy_bound_for_independent_family w p hW₁ hV hVW hΛ h_period_pair hE h_eisenstein_data s
  have h2 := entropy_independence_bounds.auxiliary_field_estimate_bound w p hW₁ hV hVW hΛ h_period_pair hE h_eisenstein_data s
  linarith

end main_construction_data_additive_combinatorics_sieve

end additive_combinatorics_sieve.Field.field_galois_approximation
