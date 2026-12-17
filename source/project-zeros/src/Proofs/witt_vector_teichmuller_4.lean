module

public import Proofs.witt_vector_frobenius
public import Proofs.normed_lattice_inner_product
public import Proofs.cotorsion_add_identities
public import Proofs.zeta_measure_existence
public import Proofs.asymptotic_relation_properties

@[expose] public section

noncomputable section
namespace spectral_character_approximation.witt_vector_p_adic_framework.witt_vector_fundamentals
open entropy_decomposition_determinant entropy_decomposition_determinant.measure_minkowski_constructions normed_smul_metric_space entropy_decomposition_determinant.module_map_teichmuller
open entropy_decomposition_determinant.probabilistic_independence_bounds (algebraic_closure_zmod_p_probabilistic_independence_bounds_3)

def witt_vector_teichmuller_approximation : Prop := ∀ (p : ℕ) [Fact p.Prime] (n : ℕ) (x : witt_vector_over_Zp p), ∃ t : ℕ → algebraic_closure_zmod_p_probabilistic_independence_bounds_3 p,
  (p : witt_vector_over_Zp p) ^ n ∣ x - ∑ c ∈ Finset.range n, (p : witt_vector_over_Zp p) ^ c * WittVector.teichmuller p (t c)

end spectral_character_approximation.witt_vector_p_adic_framework.witt_vector_fundamentals
