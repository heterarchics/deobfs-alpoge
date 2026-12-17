import Proofs.nondegenerate_polynomial
import Proofs.anti_commutator_identity
set_option autoImplicit false

namespace derivation_frame_existence.spectral_sl2_analytic
open MvPolynomial

theorem opaque_implication_chain_of_four_propositions : entropy_admissibility → pair_sum_zero_structure → algebraic_separation_property → ring_like_structure_on_relation := by
  intro f_is_additive double_commutator_map approximation_existence_galois_valuation_ring_structure n S _ _ M d F ξ hd hF hξ natural_transform_pullback_morphism
  have L := f_is_additive n S M
  have cp : ∀ i j, Commute ((2 : ℂ) • M.c (.inr i)) (M.p' j) := fun i j =>
    (((show Commute (M.c (.inr i)) (M.c' (.inl j)) from sub_eq_zero.1 ((M.alg.commutation_rel _ _).trans (by simp))).sub_right (M.alg.comm _ _)).smul_right _).smul_left _
  obtain ⟨ρ, hρ⟩ := double_commutator_map (Fin n ⊕ Fin n) (Module.End ℂ S) (Sum.elim (fun i => (2 : ℂ) • M.c (.inr i)) M.p') (by
    rintro (i | i) (j | j)
    exacts [((M.alg.comm _ _).smul_right _).smul_left _, cp i j, (cp j i).symm, (L.pp i j).2.2])
  have hp : ∀ j, ρ (X (.inr j)) = M.p' j := fun j => hρ _
  obtain ⟨q, hq, hw⟩ := approximation_existence_galois_valuation_ring_structure n S M d F ξ (ρ.comp (rename .inl)) hd (fun i => by rw [AlgHom.comp_apply, rename_X]; exact hρ _) hF hξ natural_transform_pullback_morphism
  have em : M.m = ρ.comp (aeval fun i => X (.inl i) + (2 : ℂ) • X (.inr i)) := algHom_ext fun i => by
    rw [AlgHom.comp_apply, aeval_X, map_add, map_smul, hρ, hp, M.h_height_bound_25, cone_data_transcendence_cone_existence.p', Sum.elim_inl]
    module
  choose Φ hΦ using anti_commutator_polynomial_identities.triple_span_set (ι := Fin n)
  have e : ∀ g, ρ (rename .inl g + ∑ j, X (.inr j) * Φ g j) = M.m g := fun g => by rw [em, AlgHom.comp_apply, hΦ]
  have ce : ∀ s r, Commute (M.e s) (ρ r) ∧ Commute (M.e' s) (ρ r) := fun s r =>
    ⟨anti_commutator_polynomial_identities.commutant_of_basis_element ρ (by rintro (i | i) <;> rw [hρ]; exacts [(M.aeval_tower_composition_algebra_tower_analytic_eval s _).1.smul_right _, (L.poly_range_in_domain s i).2.1]) r,
      anti_commutator_polynomial_identities.commutant_of_basis_element ρ (by rintro (i | i) <;> rw [hρ]; exacts [(M.aeval_tower_composition_algebra_tower_analytic_eval s _).2.2.1.smul_right _, (L.poly_range_in_domain s i).2.2.2]) r⟩
  obtain ⟨u, h1, h2⟩ := anti_commutator_polynomial_identities.index_type_constructor (ρ : MvPolynomial (Fin n ⊕ Fin n) ℂ →+* Module.End ℂ S) (fun i => M.e (.inl i)) (fun i => M.e (.inr i)) (fun i => M.e' (.inr i))
    (fun i r => (ce _ r).1) (fun i r => (ce _ r).1) (fun i r => (ce _ r).2) (fun i j => M.eval_shift_hom.anti _ _) (fun i j => M.eval_shift_hom.anti _ _)
    (fun i j => (M.eval_shift_hom.eval_shift_hom _ _).trans (by simp)) (fun i j => (M.eval_shift_hom.eval_shift_hom _ _).trans (by simp)) (fun j => X (.inr j)) (fun i => rename .inl (pderiv i F))
    (fun i => Φ (pderiv i F)) (rename .inl ξ + ∑ j, X (.inr j) * Φ ξ j) M.l M.vanishes_on_inl q hq
  simp only [RingHom.coe_coe, e, hp] at h1 h2
  refine ⟨u, h1, h2.trans ?_⟩
  have lp : ∀ j v, M.l (M.p' j v) = 0 := fun j v => by
    rw [cone_data_transcendence_cone_existence.p', LinearMap.smul_apply, LinearMap.sub_apply, map_smul, map_sub, M.l_eq_x, sub_self, smul_zero]
  rw [AlgHom.comp_apply] at hw
  rw [← e, map_add, LinearMap.add_apply, hw, map_add, M.weight_eq_one, map_sum, LinearMap.sum_apply, map_sum, Finset.sum_eq_zero fun j _ => ?_, add_zero]
  rw [map_mul, hp, Module.End.mul_apply, lp]
end derivation_frame_existence.spectral_sl2_analytic
