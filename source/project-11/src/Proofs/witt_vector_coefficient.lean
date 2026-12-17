import Proofs.root_height_homogenization_2

noncomputable section
namespace multivariate_polynomial_homogeneous.heights_valuations_kahler
open Polynomial entropy_decomposition_determinant.module_map_teichmuller.graded_ideal_witt_constructions

def fin3_to_fin5_embedding : Fin 3 → Fin 5 := ![0, 1, 2]

def pair_index_construction_root_height_bound_homogenization (l : Fin 5) (j : Fin 2) : tree_node_tree_pullback_submodule constant_two_weight := ⟨(l, (j : ℕ)), j.isLt⟩

def mv_rename_algebra_map (K : Type) [CommRing K] : mv_poly_fin3_fin2_root_height_bound_homogenization K →ₐ[K] computable_with_exp_bound K constant_two_weight :=
  MvPolynomial.rename fun v => pair_index_construction_root_height_bound_homogenization (fin3_to_fin5_embedding v.1) v.2

def witt_vector_coeff_extraction_root_height_bound_homogenization {p : ℕ} {K : Type} (ζ : Fin 5 → WittVector p K) : Fin 3 × Fin 2 → K :=
  fun v => (ζ (fin3_to_fin5_embedding v.1)).coeff v.2

def witt_eval2_map (p : ℕ) [Fact p.Prime] (K : Type) [CommRing K]
    (G : (MvPolynomial (Fin 2) (WittVector p K))[X]) (m0 : WittVector p K) :
    Fin 2 → WittVector p (computable_with_exp_bound K constant_two_weight) :=
  fun q => MvPolynomial.eval₂ (WittVector.map MvPolynomial.C) (teichm_ller_lift p constant_two_weight K)
    (pair_of_polynomials G m0 q)

def witt_coefficient_extraction_root_height_bound_homogenization (p : ℕ) [Fact p.Prime] (K : Type) [CommRing K]
    (G : (MvPolynomial (Fin 2) (WittVector p K))[X]) (i : ℕ) : mv_poly_fin3_fin2_root_height_bound_homogenization K :=
  (MvPolynomial.eval₂ (WittVector.map MvPolynomial.C) (witt_vector_generator_root_height_bound_homogenization p K)
    (eval_G_at_X1 G)).coeff i

end multivariate_polynomial_homogeneous.heights_valuations_kahler
