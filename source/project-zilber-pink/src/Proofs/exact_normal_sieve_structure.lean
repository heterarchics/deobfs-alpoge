module

public import Proofs.bounded_vector_construction
public import Proofs.separation_quotient_norm

@[expose] public section

open Filter Topology Asymptotics MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace entropy_decomposition_determinant.module_map_teichmuller
open measure_minkowski_constructions

structure exact_normal_structure (X : root_system_parameters) (R : ultrafilter_growth_data) extends mirror_pair_structure R where
  exact : ∀ᶠ p in R.density_zero_filter_primes, X p.2 (A.res p.2) R.n (ζ p) (iterate_f_bound p.1)
  normal : ∀ᶠ p in R.density_zero_filter_primes, ∀ {σ : Type} [Fintype σ] [DecidableEq σ] (E : σ → saturation_set → ZMod ((p.2 : ℕ) ^ R.n)) a,
    proper_analytic_action_data (fun ω α => E α ω) →
      (ζ p E a).measure_m_equals_opaque_constant = ProbabilityTheory.gaussianReal 0 (normed_smul_metric_space.p_adic_norm_formula (ζ p E a) ^ 2).toNNReal

end entropy_decomposition_determinant.module_map_teichmuller
