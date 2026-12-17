import Proofs.witt_vector_frobenius_product

noncomputable section
namespace bounded_height_framework.algebraic_number_theory_minkowski.hypothesis_bundle_cocycle_weight_difference.witt_vector_frobenius_product
open entropy_decomposition_determinant.module_map_teichmuller.graded_ideal_witt_constructions entropy_decomposition_determinant.module_map_teichmuller.graded_ideal_witt_constructions.teichmuller_coefficient_annihilator
  entropy_decomposition_determinant.module_map_teichmuller.graded_ideal_witt_constructions.witt_vector_filtration_construction MvPolynomial

namespace frobenius_verschiebung_commute

theorem frobenius_commutes_with_map_frobenius_verschiebung_commute {p : ℕ} [Fact p.Prime] {S S' : Type} [CommRing S] [CommRing S'] (g : S →+* S')
    (ξ : WittVector p S) : WittVector.map g (WittVector.frobenius ξ) = WittVector.frobenius (WittVector.map g ξ) := by
  ext n
  simp only [WittVector.map_coeff, WittVector.coeff_frobenius, MvPolynomial.aeval_eq_eval₂Hom]
  rw [← RingHom.comp_apply, MvPolynomial.comp_eval₂Hom, RingHom.ext_int (g.comp (algebraMap ℤ S)) (algebraMap ℤ S')]
  rfl

theorem verschiebung_commutes_with_map {p : ℕ} [Fact p.Prime] {S S' : Type} [CommRing S] [CommRing S'] (g : S →+* S') (i : ℕ)
    (ξ : WittVector p S) : WittVector.map g (frobenius_iterate p i ξ) = frobenius_iterate p i (WittVector.map g ξ) := by
  induction i generalizing ξ with
  | zero => rfl
  | succ i ih =>
    simp only [frobenius_iterate, Function.iterate_succ_apply] at ih ⊢
    rw [ih, frobenius_commutes_with_map_frobenius_verschiebung_commute]

end frobenius_verschiebung_commute

theorem witt_vector_theory_bundle (h : eval_commutes_with_frobenius_lift_witt_vector_frobenius_product_2) : frobenius_verschiebung_commute := by
  intro p _ ι _ _ dep c K _ _ _ A E _ _ _ _ D t ht f T hc h_k_g_snd hf hT hcoeff complex_sign_to_zmod2
  obtain ⟨M, hM⟩ := Finite.exists_le fun β : tree_node_tree_pullback_submodule dep => D + β.1.2 + 1
  obtain ⟨n, h1, h2, h3⟩ := hT.divisor_equiv_exists hc K M fun I β hI => hf (by
    rw [hcoeff, map_zero, h_k_g_snd I β ((Nat.pow_le_pow_right (Fact.out : p.Prime).pos (hM β)).trans hI)])
  refine ⟨n, M, ⟨fun β i => ?_, h2, fun β x hx => hf ?_⟩, hM, fun x => ?_⟩
  · refine (Submodule.span_le.2 ?_ : divided_power_coefficient_submodule p K T _ ≤ _) (h1 β i)
    rintro _ ⟨I, hI, rfl⟩
    exact (comap_submodule_filter_membership ht).2 (Submodule.subset_span ⟨I, hI, hcoeff I⟩)
  · have hb : chart_scheme p K t (fun w => p ^ (D + β.1.2 + 1) ≤ w β) ≤ ⊥ := by
      refine Submodule.span_le.2 ?_
      rintro _ ⟨I, hI, rfl⟩
      exact h_k_g_snd I β hI
    rw [map_zero]
    exact hb ((comap_submodule_filter_membership ht).1 hx)
  · rw [← complex_sign_to_zmod2 x, h3, map_prod (ev A _ _)]
    refine congrArg f (Finset.prod_congr rfl fun β _ => ?_)
    rw [map_prod]
    refine Finset.prod_congr rfl fun i _ => ?_
    rw [h p (shifted_j dep) c A (proj_zero_on_disjoint K) (tree_truncation_data.map (algebraMap K A) x) β i (n β i), frobenius_verschiebung_commute.verschiebung_commutes_with_map]
    rfl

end bounded_height_framework.algebraic_number_theory_minkowski.hypothesis_bundle_cocycle_weight_difference.witt_vector_frobenius_product
