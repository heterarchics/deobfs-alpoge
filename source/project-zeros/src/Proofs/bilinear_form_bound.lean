module
public import Proofs.field_pair_relation_properties
public import Proofs.entropy_independent_bound
public import Proofs.valuation_finite_sum
public import Proofs.rational_approx_covering
public import Proofs.weighted_entropy_defs

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace additive_combinatorics_sieve.Field.field_galois_approximation
open entropy_decomposition_determinant entropy_decomposition_determinant.probabilistic_independence_bounds normed_smul_metric_space additive_combinatorics_sieve.Field

namespace main_construction_data_additive_combinatorics_sieve
variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] (w : main_construction_data_additive_combinatorics_sieve L)

theorem field_bilinear_form_bound (p : place_type_measure_minkowski_constructions L) {Γ₁ : Type} {W₁ : product_finite_type → Γ₁} (hW₁ : Loc W₁) {κ : Type} [Fintype κ] [DecidableEq κ]
    {Θ : κ → Type} [∀ α, Fintype (Θ α)] {V : ∀ α, product_finite_type → Θ α} (hV : uniform_random_variable fun o α => V α o)
    (hVW : Indep (fun o α => V α o) W₁) {Λ : w.W.M.F} (hΛ : is_nonpositive_on_special_set Λ) (h_period_pair : probabilistic_independence_bounds.stabilizer_of_coloring W₁ Λ)
    {Γ : κ → Type} {E : ∀ α, product_finite_type → Γ α} (hE : ∀ α, measurable_wrt (E α) W₁) (h_eisenstein_data : mutually_independent E) (s : κ → ℝ≥0) :
    (w.pair_equiv_fin_mul p).b (Λ ⊞₂ kernel_quotient_path_construction w.W fun o α => V α o)
        ((w.pair_equiv_fin_mul p).base_point (additive_combinatorics_sieve.matrix_patch w.W (fun α => shifted_pair (E α) (V α)) s)) ≤
      (w.pair_equiv_fin_mul p).b Λ ((w.pair_equiv_fin_mul p).base_point (additive_combinatorics_sieve.matrix_patch w.W E s)) +
        ∑ α, (s α : ℝ) * Real.log (Fintype.card (Θ α)) := by
  have h1 := entropy_independence_bounds.entropy_bound_for_independent_family w p hW₁ hV hVW hΛ h_period_pair hE h_eisenstein_data s
  have h2 := entropy_independence_bounds.auxiliary_field_estimate_bound w p hW₁ hV hVW hΛ h_period_pair hE h_eisenstein_data s
  linarith

end main_construction_data_additive_combinatorics_sieve

end additive_combinatorics_sieve.Field.field_galois_approximation
