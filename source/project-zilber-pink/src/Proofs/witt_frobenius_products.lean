import Proofs.derivation_lift_existence

noncomputable section
namespace bounded_height_framework.algebraic_number_theory_minkowski.evaluation_continuity_factorization.witt_vector_frobenius_product
open entropy_decomposition_determinant.module_map_teichmuller.graded_ideal_witt_constructions MvPolynomial

variable {p : ℕ} [Fact p.Prime] {ι : Type} [Fintype ι]

variable (p) in
def frobenius_iterate {S : Type} [CommRing S] (i : ℕ) (ξ : WittVector p S) : WittVector p S :=
  (⇑(WittVector.frobenius (p := p) (R := S)))^[i] ξ

variable (dep : ι → ℕ) (c : ℕ → ℕ) (K : Type) [CommRing K] in
def witt_product_over_depth (y : triplet_structure p ι K) : main_hypotheses_bundle_automorphic_transfer_framework_2 K dep :=
  ∏ β : tree_node_tree_pullback_submodule dep, witt_vector_product_expression c (dep β.1.1)
    (WittVector.map (C : K →+* main_hypotheses_bundle_automorphic_transfer_framework_2 K dep) (frobenius_iterate p (dep β.1.1 - 1 - β.1.2) (y β.1.1))) (X β)

variable {dep : ι → ℕ} (c : ℕ → ℕ) {K A : Type} [CommRing K] [CommRing A] [Algebra K A] in
def witt_product_range (D : ℕ) (n : tree_node_tree_pullback_submodule dep → ℕ → A) (β : tree_node_tree_pullback_submodule dep) (ξ : WittVector p K) : A :=
  ∏ i ∈ Finset.range D, witt_vector_product_expression c (β.1.2 + 1) (WittVector.map (algebraMap K A) (-frobenius_iterate p i ξ)) (n β i)

end bounded_height_framework.algebraic_number_theory_minkowski.evaluation_continuity_factorization.witt_vector_frobenius_product
