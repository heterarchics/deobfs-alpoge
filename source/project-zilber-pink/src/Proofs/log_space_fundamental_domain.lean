import Mathlib
import Proofs.hecke_character_lseries
import Proofs.poisson_summation_zeta

namespace invariant_function_structure

namespace mellin_transform_zeta

open NumberField NumberField.InfinitePlace NumberField.Units NumberField.Units.dirichletUnitTheorem
  Complex MeasureTheory

open scoped nonZeroDivisors

variable {K : Type*} [Field K] [NumberField K]

open scoped Classical in
noncomputable def log_space_weight (y : logSpace K) (v : InfinitePlace K) : ℝ :=
  if h : v = w₀ then -(2 / (w₀ : InfinitePlace K).mult) * ∑ w, y w else 2 * y ⟨v, h⟩ / v.mult

noncomputable def log_space_weight_exp (y : logSpace K) (v : InfinitePlace K) : ℝ :=
  Real.exp (log_space_weight y v)

variable (K) in
open scoped Classical in
noncomputable def fundamental_domain_log_space : Set (logSpace K) :=
  ZSpan.fundamentalDomain ((basisUnitLattice K).ofZLatticeBasis ℝ _)

open scoped Classical in
noncomputable def weighted_integral_over_fundamental_domain (S : Set K) (w : K → ℂ) (A : Finset {v : InfinitePlace K // v.IsReal})
    (t : ℝ) : ℂ :=
  ∫ y in fundamental_domain_log_space K, ((∏ v ∈ A, Real.exp (log_space_weight y v.1 / 2) : ℝ) : ℂ) *
    scaled_length S w A (fun v ↦ t * log_space_weight_exp y v)

variable (K) in
open scoped Classical in
noncomputable def trivial_case_value (w : K → ℂ) (A : Finset {v : InfinitePlace K // v.IsReal}) : ℂ :=
  if A = ∅ then w 0 * ((volume (fundamental_domain_log_space K)).toReal : ℂ) else 0

variable (K) in
noncomputable def shifted_exponent_real_places (A : Finset {v : InfinitePlace K // v.IsReal}) (s : ℂ) : ℂ :=
  (Module.finrank ℚ K : ℂ) * s / 2 + (A.card : ℂ) / 2

variable (K) in
noncomputable def half_rank_plus_card (A : Finset {v : InfinitePlace K // v.IsReal}) : ℝ :=
  (Module.finrank ℚ K : ℝ) / 2 + A.card

open scoped Classical in
noncomputable def gaussian_exponential_form (A : Finset {v : InfinitePlace K // v.IsReal}) (s : ℂ) (a : K)
    (x : InfinitePlace K → ℝ) : ℂ :=
  ((∏ v ∈ A, embedding_of_isReal v.2 a : ℝ) : ℂ) *
    ((Real.exp (-(Real.pi * ∑ v, (v.mult : ℝ) * Real.exp (x v) * v a ^ 2)) : ℝ) : ℂ) *
    exp (∑ v, ((v.mult : ℂ) * s / 2 + (if ∃ h : v.IsReal, (⟨v, h⟩ : {v : InfinitePlace K // v.IsReal}) ∈ A then 1 / 2 else 0)) * (x v : ℂ))

end mellin_transform_zeta

end invariant_function_structure
