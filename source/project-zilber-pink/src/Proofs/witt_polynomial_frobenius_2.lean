import Proofs.witt_vector_frobenius_product

noncomputable section
namespace bounded_height_framework.algebraic_number_theory_minkowski.evaluation_continuity_factorization.witt_vector_frobenius_product
open entropy_decomposition_determinant.module_map_teichmuller.graded_ideal_witt_constructions entropy_decomposition_determinant.module_map_teichmuller.graded_ideal_witt_constructions.teichmuller_coefficient_annihilator MvPolynomial

private theorem verschiebung_commutes_with_map {p : ℕ} [Fact p.Prime] {S S' : Type} [CommRing S] [CommRing S'] [CharP S p]
    [CharP S' p] (f : S →+* S') (i : ℕ) (ξ : WittVector p S) :
    WittVector.map f (frobenius_iterate p i ξ) = frobenius_iterate p i (WittVector.map f ξ) := by
  ext k
  rw [WittVector.map_coeff, frobenius_iterate, frobenius_iterate, frobenius_iterate_coeff_teichmuller_coefficient_annihilator, frobenius_iterate_coeff_teichmuller_coefficient_annihilator, map_pow,
    WittVector.map_coeff]

theorem frobenius_lift_commute_implies_witt_product_formula (h : eval_commutes_with_frobenius_lift_witt_vector_frobenius_product_2) : gen_eval_product_formula := by
  intro p _ ι _ _ dep c K _ _ A _ _ ν M hc hν hM y
  rcases subsingleton_or_nontrivial A with _ | _
  · exact Subsingleton.elim _ _
  have : CharP A p := charP_of_injective_algebraMap (algebraMap K A).injective p
  have hp : (p : A) = 0 := CharP.cast_eq_zero A p
  simp only [map_prod, h p dep c A hp]
  rw [← reindex_double_product (fun l i => witt_vector_product_expression c (dep l) (frobenius_iterate p i (triplet_structure.map (algebraMap K A) y l)) (ν l i))
    (fun l i hi => by rw [hν l i hi, coeff_zero_of_witt_vector hc]) hM, witt_product_over_depth, map_prod]
  refine Finset.prod_congr rfl fun β _ => (witt_vector_operation_commutes_with_ring_hom c _ (gen dep K ν : main_hypotheses_bundle_automorphic_transfer_framework_2 K dep →+* A) _ _).trans ?_
  have hC : ((gen dep K ν : main_hypotheses_bundle_automorphic_transfer_framework_2 K dep →+* A).comp (C : K →+* main_hypotheses_bundle_automorphic_transfer_framework_2 K dep)) = algebraMap K A :=
    RingHom.ext fun a => aeval_C _ a
  have hm : ∀ ξ : WittVector p K, WittVector.map (gen dep K ν : main_hypotheses_bundle_automorphic_transfer_framework_2 K dep →+* A) (WittVector.map C ξ) =
      WittVector.map (algebraMap K A) ξ := fun ξ => by
    ext k
    rw [WittVector.map_coeff, WittVector.map_coeff, WittVector.map_coeff, ← hC, RingHom.comp_apply]
  rw [hm, verschiebung_commutes_with_map, RingHom.coe_coe, gen_on_X_eq_coeff]
  rfl

end bounded_height_framework.algebraic_number_theory_minkowski.evaluation_continuity_factorization.witt_vector_frobenius_product
