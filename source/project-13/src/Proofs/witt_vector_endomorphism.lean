import Proofs.scaled_monomial_transform

section

open scoped BigOperators
noncomputable section
namespace bounded_height_framework
open entropy_decomposition_determinant entropy_decomposition_determinant.module_map_teichmuller.graded_ideal_witt_constructions MvPolynomial NumberField

def witt_vector_endomorphism_from_matrix (p : ℕ) [Fact p.Prime] (K : Type) [CommRing K] (ι : Type) (d n : ℕ)
    (c : Fin d → Fin d → WittVector p K) :
    computable_with_exp_bound K (fun _ : ι × Fin d => n) →ₐ[K] computable_with_exp_bound K (fun _ : ι × Fin d => n) :=
  ev K (fun _ : ι × Fin d => n) (fun q => ∑ a : Fin d,
    WittVector.map (C : K →+* computable_with_exp_bound K (fun _ : ι × Fin d => n)) (c q.2 a) * teichm_ller_lift p
        (fun _ : ι × Fin d => n) K (q.1, a))

end bounded_height_framework
