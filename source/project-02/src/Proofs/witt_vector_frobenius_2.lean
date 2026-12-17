import Proofs.witt_vector_frobenius_product
import Proofs.witt_vector_filtration_3
import Proofs.frobenius_witt_coefficients_2

noncomputable section
namespace bounded_height_framework.algebraic_number_theory_minkowski.hypothesis_bundle_cocycle_weight_difference.witt_vector_frobenius_product
open entropy_decomposition_determinant.module_map_teichmuller.graded_ideal_witt_constructions entropy_decomposition_determinant.module_map_teichmuller.graded_ideal_witt_constructions.witt_vector_filtration_construction MvPolynomial

namespace witt_frobenius_map_truncation

private theorem verschiebung_commutes_with_map {p : ℕ} [Fact p.Prime] {S S' : Type} [CommRing S] [CommRing S'] (f : S →+* S')
    (hS : (p : S) = 0) (hS' : (p : S') = 0) (i : ℕ) (ξ : WittVector p S) :
    WittVector.map f (frobenius_iterate p i ξ) = frobenius_iterate p i (WittVector.map f ξ) := by
  ext k
  rw [WittVector.map_coeff, frobenius_iterate, frobenius_iterate, graded_submonoid_weight_frobenius.iterated_frobenius_coeff hS,
    graded_submonoid_weight_frobenius.iterated_frobenius_coeff hS', map_pow, WittVector.map_coeff]

private theorem witt_vector_frobenius_truncation {p : ℕ} [Fact p.Prime] {K : Type} [Field K] [CharP K p] [PerfectRing K p]
    {a b e : ℕ} {ξ η : WittVector p K} (h : frobenius_iterate p (a + e) ξ = frobenius_iterate p (b + e) η) :
    frobenius_iterate p a ξ = frobenius_iterate p b η := by
  refine ((WittVector.frobenius_bijective p K).injective.iterate e) ?_
  simpa only [frobenius_iterate, ← Function.iterate_add_apply, add_comm e] using h

end witt_frobenius_map_truncation

open witt_frobenius_map_truncation in
theorem witt_vector_main_theorem_witt_vector_frobenius_product (h : eval_commutes_with_frobenius_lift_witt_vector_frobenius_product_2) : witt_frobenius_map_truncation := by
  intro p _ ι _ _ dep c K _ _ _ A _ _ F D n hB hc y x hxy
  rw [main_product_construction, map_prod, grid_pairs, Finset.prod_sigma]
  refine Finset.prod_congr rfl fun β _ => ?_
  rw [← Finset.prod_range_reflect]
  refine Finset.prod_congr rfl fun k hk => ?_
  rw [Finset.mem_range] at hk
  have hj : β.1.2 < dep β.1.1 := β.2
  have e : β.1.2 - (β.1.2 + 1 - 1 - k) = k := by omega
  rw [h p dep c A (proj_zero_on_disjoint K), e, ghost_stabilizes_for_nilpotent hc.zero β.2 _ (hB.nil β _), tree_truncation_data.map,
    ← verschiebung_commutes_with_map _ (CharP.cast_eq_zero K p) (proj_zero_on_disjoint K)]
  congr 2
  refine witt_vector_frobenius_truncation (e := β.1.2 - k) ?_
  rw [show dep β.1.1 - 1 - (β.1.2 + 1 - 1 - k) + (β.1.2 - k) = dep β.1.1 - 1 by omega,
    show D + k + (β.1.2 - k) = D + β.1.2 by omega]
  exact (hxy β).symm

end bounded_height_framework.algebraic_number_theory_minkowski.hypothesis_bundle_cocycle_weight_difference.witt_vector_frobenius_product
