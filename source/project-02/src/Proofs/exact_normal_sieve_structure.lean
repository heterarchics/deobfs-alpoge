module

public import Proofs.bounded_vector_construction
public import Proofs.separation_quotient_norm

@[expose] public section

open Filter Topology Asymptotics MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace entropy_decomposition_determinant.module_map_teichmuller
open measure_minkowski_constructions

structure exact_normal_structure (X : search_witness) (R : ultrafilter_growth_data) extends ramification_data_hahn_series_order_ramification R where
  exact : ∀ᶠ p in R.density_zero_filter_primes, X p.2 (A.res p.2) R.n (ζ p) (derivation_value_valuation_bound p.1)
  normal : ∀ᶠ p in R.density_zero_filter_primes, ∀ {σ : Type} [Fintype σ] [DecidableEq σ] (E : σ → product_finite_type → ZMod ((p.2 : ℕ) ^ R.n)) a,
    uniform_random_variable (fun ω α => E α ω) →
      (ζ p E a).C_measure_equals = ProbabilityTheory.gaussianReal 0 (normed_smul_metric_space.norm_from_origin (ζ p E a) ^ 2).toNNReal

end entropy_decomposition_determinant.module_map_teichmuller
