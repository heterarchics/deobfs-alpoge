import Proofs.bivariate_poly_evaluation
import Proofs.valuation_ring_axiom_levels

noncomputable section
namespace bounded_height_framework.filter_structure_shift_lift_convexity
open bivariate_polynomial_evaluation valuation_derivation_degree.V IsLocalRing Polynomial IntermediateField Module
open scoped Classical Polynomial.Bivariate

namespace transcendental_extension_isomorphism

theorem chart_morphism_existence {k M N : Type} [Field k] [Field M] [Field N] [Algebra k M] [Algebra k N] {x y : M} {x' y' : N}
    {G : k[X][Y]} (tr : Transcendental k x) (r_component : Transcendental k x') (top : k⟮x, y⟯ = ⊤) (m : G.Monic)
    (hd : G.natDegree = finrank k⟮x⟯ M) (hG : aevalAeval x y G = 0) (hG' : aevalAeval x' y' G = 0) :
    ∃ φ : M →+* N, (∀ a, φ (algebraMap k M a) = algebraMap k N a) ∧ φ x = x' ∧ φ y = y' := by
  obtain ⟨_, _, _, _, e⟩ := transcendental_fraction_ring_extension tr
  have e' : ∀ p, algebraMap k[X] k⟮x⟯ p = toscaled_adjugate_properties x p := fun p => (algebraMap k⟮x⟯ M).injective (by
    rw [adjoinSimple_eval_hom_algebraMap, ← IsScalarTower.algebraMap_apply, e])
  let j : k⟮x⟯ →+* N := IsFractionRing.lift (A := k[X]) (g := (aeval x').toRingHom)
    (transcendental_iff_injective.1 r_component)
  have hj : ∀ p, j (toscaled_adjugate_properties x p) = aeval x' p := fun p => e' p ▸ IsFractionRing.lift_algebraMap _ p
  let _ := j.toAlgebra
  have r : aeval y (G.map (toscaled_adjugate_properties x)) = 0 := by rw [aeval_map_eq_aevalAeval, hG]
  have i : IsIntegral k⟮x⟯ y := ⟨_, m.map _, r⟩
  have mp : G.map (toscaled_adjugate_properties x) = minpoly k⟮x⟯ y :=
    eq_of_monic_of_dvd_of_natDegree_le (minpoly.monic i) (m.map _) (minpoly.dvd _ _ r) (by
      rw [m.natDegree_map, hd, ← finrank_top', ← tower_top_of_pair_top top, adjoin.finrank i])
  have r' : aeval y' (minpoly k⟮x⟯ (adjoin.powerBasis i).gen) = 0 := by
    rw [adjoin.powerBasis_gen, minpoly_gen, ← mp, ← hG', aeval_aeval_eq_eval_map_bivariate_polynomial_evaluation, aeval_def, eval₂_map, eval_map]
    congr 1
    exact RingHom.ext hj
  let φ : M →ₐ[k⟮x⟯] N := ((adjoin.powerBasis i).lift y' r').comp
    ((equivOfEq (tower_top_of_pair_top top)).trans topEquiv).symm.toAlgHom
  have hφ : ∀ p : k[X], φ (aeval x p) = aeval x' p := fun p => by
    rw [← adjoinSimple_eval_hom_algebraMap, φ.commutes]; exact hj p
  exact ⟨φ, fun a => by simpa using hφ (C a), by simpa using hφ X, (adjoin.powerBasis i).lift_gen y' r'⟩

end transcendental_extension_isomorphism
open transcendental_extension_isomorphism

theorem condition_level_six_implies_galois_action_invariant (h : condition_level_6_valuation_ring_axioms) : galois_action_invariant := by
  intro K L _ _ _ _ _ _ W hW k M _ _ _ _ _ ψ x y G x' y' surjectivity_alpha tr m top hG r_component top' hd hG'
  obtain ⟨_, _, hb, -⟩ := h.basic K L W hW
  obtain ⟨fin, ⟨V, hV⟩, -⟩ := h.closure K L W hW x tr
  obtain ⟨_, -, mv, -⟩ := hb V
  have := IsLocalHom.of_surjective ψ surjectivity_alpha
  let e : ResidueField W ≃+* k := RingEquiv.ofBijective (ResidueField.lift ψ) ⟨RingHom.injective _, fun a => by
    obtain ⟨a, rfl⟩ := surjectivity_alpha a
    exact ⟨residue W a, rfl⟩⟩
  have he : ∀ a, e (residue W a) = ψ a := fun _ => rfl
  have m' := (m.map (mapRingHom W.subtype)).map (aeval x : K[X] →ₐ[K] L).toRingHom
  have construction_exists : y ∈ V.V := w_condition_polynomial_root V.V m'.ne_zero (fun i => by
    simpa using (aevalAeval_residue_commutes V hV.1 hV.1 (C (G.coeff i))).1) (by rw [m'.leadingCoeff, inv_one]; exact one_mem _)
    ((aeval_aeval_eq_eval_map_bivariate_polynomial_evaluation x y _).symm.trans hG)
  have t := (mv x).1 hV
  obtain ⟨φ, c, ex, eval_mv_poly_map⟩ : ∃ φ : M →+* V.residue_field_of_lift, (∀ a, φ (algebraMap k M a) = algebraMap _ _ (e.symm a)) ∧ φ x' = V.subgroup_map x ∧
      φ y' = V.subgroup_map y := by
    let _ := ((algebraMap (ResidueField W) V.residue_field_of_lift).comp e.symm.toRingHom).toAlgebra
    refine chart_morphism_existence r_component (transcendental_iff_not_in_range.2 fun ⟨a, ha⟩ => transcendental_iff_not_in_range.1 t ⟨_, ha⟩) top' (m.map _)
      ((m.natDegree_map _).trans hd) hG' ?_
    have := (aevalAeval_residue_commutes V hV.1 construction_exists G).2
    rw [hG, V.extend_valuation_zero, aeval_aeval_map_ring_hom] at this
    rw [aeval_aeval_map_ring_hom, this]
    congr 2
    exact RingHom.ext fun a => congrArg (algebraMap (ResidueField W) V.residue_field_of_lift) (e.symm_apply_eq.2 (he a).symm)
  let μ : field_extension_with_base_equiv k M (ResidueField W) V.residue_field_of_lift := ⟨φ, e.symm, c⟩
  have rk : finrank (ResidueField W)⟮V.subgroup_map x⟯ V.residue_field_of_lift = G.natDegree * μ.degree_2 := by
    have := finrank_map_subfield μ k⟮x'⟯.toSubfield
    rw [← map_subfield_adjoin] at this
    rw [hd, ← ex]
    exact this
  have le := finrank_bound_by_natDegree top tr (m.map _).ne_zero hG
  rw [m.natDegree_map] at le
  have sum := (h.frame K L W hW x tr).1
  rw [finsum_mem_eq_finite_toFinset_sum _ fin, ← Finset.add_sum_erase _ _ (fin.mem_toFinset.2 hV), rk] at sum
  have pos : 0 < G.natDegree := by
    have := transcendental_finite_dimensional_valuation_derivation_degree r_component
    rw [hd]; exact finrank_pos
  have d1 : μ.degree_2 = 1 := le_antisymm (Nat.le_of_mul_le_mul_left (by omega) pos) μ.finrank_ge_one
  rw [d1, mul_one] at sum
  have one : relevant_valuations_set W x = {V} := Set.eq_singleton_iff_unique_mem.2 ⟨hV, fun V' hV' => by
    by_contra n
    obtain ⟨_, -, mv, -⟩ := hb V'
    have := transcendental_finite_dimensional_valuation_derivation_degree ((mv x).1 hV')
    exact finrank_pos.ne' (Finset.sum_eq_zero_iff.1 (show ∑ V' ∈ fin.toFinset.erase V,
      finrank (ResidueField W)⟮V'.subgroup_map x⟯ V'.residue_field_of_lift = 0 by omega) V' (Finset.mem_erase.2 ⟨n, fin.mem_toFinset.2 hV'⟩))⟩
  let e' := (RingEquiv.ofBijective φ ⟨φ.injective, μ.ramification_index_eq_one_iff_surjective.1 d1⟩).symm
  refine ⟨?_, V, e, e', one, construction_exists, (RingEquiv.symm_apply_eq _).2 ex.symm, (RingEquiv.symm_apply_eq _).2 eval_mv_poly_map.symm, he,
    fun a => (RingEquiv.symm_apply_eq _).2 ((c _).trans (by rw [e.symm_apply_apply])).symm, by omega⟩
  obtain ⟨-, ⟨c, -⟩, hc⟩ := h.sections K L W hW x tr
  obtain ⟨c, -, hD, hE⟩ := hc c c (-1)
  have := h.base_degree_dominates_2 K L W hW x tr c ∅ (by simp)
  rw [(field_extension_with_base_equiv.equivalence_instance d1).2.2.1]
  simpa [one, hD, hE, lifted_valuation.g] using this

end bounded_height_framework.filter_structure_shift_lift_convexity
