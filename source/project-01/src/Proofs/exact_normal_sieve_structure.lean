module

public import Proofs.bounded_vector_construction
public import Proofs.separation_quotient_norm

@[expose] public section

open Filter Topology Asymptotics MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace entropy_decomposition_determinant.module_map_teichmuller
open measure_minkowski_constructions

structure exact_normal_structure (X : bounded_poly_property) (R : ultrafilter_growth_data) extends mirror_pair_structure R where
  exact : ∀ᶠ p in R.density_zero_filter_primes, X p.2 (A.res p.2) R.n (ζ p) (scalar_mul_filtration_step p.1)
  normal : ∀ᶠ p in R.density_zero_filter_primes, ∀ {σ : Type} [Fintype σ] [DecidableEq σ] (E : σ → product_finite_type → ZMod ((p.2 : ℕ) ^ R.n)) a,
    proper_analytic_action_data (fun ω α => E α ω) →
      (ζ p E a).ad_equiv_t_scalar_action = ProbabilityTheory.gaussianReal 0 (normed_smul_metric_space.hermitian_norm (ζ p E a) ^ 2).toNNReal

end entropy_decomposition_determinant.module_map_teichmuller
