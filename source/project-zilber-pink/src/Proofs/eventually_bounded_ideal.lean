module
public import Proofs.weighted_depth_bounds
public import Proofs.log_asymptotic_convergence

@[expose] public section

open Filter Topology Asymptotics MeasureTheory
open scoped NNReal BigOperators

namespace entropy_decomposition_determinant.measure_minkowski_constructions.log_asymptotics
open ultrafilter_growth_data
variable {R : ultrafilter_growth_data} {a b c : ℕ → ℕ}

variable {r : ℕ} {𝔭 𝔮 : transcendental_witness} {u v w : ℕ → ℕ}

theorem eventually_bounded_by_u (h_intro_var_8 : 𝔭.base_change_data R) : ∀ᶠ i in (R.U : Filter ℕ), (𝔭.summand_weight i : ℝ) ≤ 𝔭.u i := by
  refine h_intro_var_8.1.mono fun i h2 => ?_
  rcases 𝔭 with u | u
  · simp [transcendental_witness.summand_weight, transcendental_witness.u, ring_hom_agreement_on_vanishing_elements]
  · have : (2 : ℝ) ≤ u i := by exact_mod_cast h2
    simp only [transcendental_witness.summand_weight, transcendental_witness.u, Pi.one_apply, Int.cast_one]
    linarith

variable (W : main_structure_measure_minkowski_constructions R a b c)

end entropy_decomposition_determinant.measure_minkowski_constructions.log_asymptotics
