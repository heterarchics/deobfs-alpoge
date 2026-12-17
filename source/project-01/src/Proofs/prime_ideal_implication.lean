import Proofs.diophantine_implication_chains
import Proofs.graded_ideal_specialization
import Proofs.valuation_ring_homogeneous_ideals

set_option autoImplicit false
open MvPolynomial IsLocalRing
namespace ideal_saturation_main_theorems.D
theorem implication_chain_to_main_implication_chain_4 : base_hypotheses_bundle → homogeneous_span_and_approximation → prime_ideal_approximation_property_main_implication_chain_4 := by
  intro o coeff_map_sum N n d a b K _ _ O I m s
  have h_proj_onto_lie : saturation_2 I = I := by
    have e : I = saturation_2 (Ideal.span {g | g ∈ I ∧ g.IsHomogeneous d}) := Ideal.ext m.cut
    exact ((congrArg saturation_2 e).trans (o.sat N K _).2.1).trans e.symm
  obtain ⟨P, p, e, -⟩ := m.integral K (RingHom.id K)
  rw [show map (RingHom.id K) = RingHom.id (exponential_map_posdef N K) from RingHom.ext map_id, Ideal.map_id] at e
  obtain ⟨P', p', e', l⟩ := s.integral _ (residue O)
  obtain rfl : P' = saturation_2 ((I.comap (map O.subtype)).map (map (residue O))) := Ideal.ext e'
  have hc : ∀ h ∈ (I.comap (map O.subtype)).map (map (residue O)), ∀ k, ∃ g ∈ I.comap (map O.subtype), g.IsHomogeneous k ∧ map (residue O) g = homogeneousComponent k h := fun h q k => by
    obtain ⟨g, r, rfl⟩ := (Ideal.mem_map_iff_of_surjective _ (map_surjective _ residue_surjective)).1 q
    refine ⟨_, ?_, homogeneousComponent_isHomogeneous k g, (W.polynomial_growth_bound.graded_map_preserves_homogeneous_components _ k g).symm⟩
    rw [Ideal.mem_comap, ← W.polynomial_growth_bound.graded_map_preserves_homogeneous_components]
    exact ((o.f_is_additive N n K I).1 d a b m).2.1 _ r _
  obtain ⟨e₀, h⟩ := index_type_main.cubic_growth_dominance fun h q k => (hc h q k).elim fun g r => r.2.2 ▸ Ideal.mem_map_of_mem _ r.1
  refine ⟨((Ideal.ext e : P = saturation_2 I).trans h_proj_onto_lie).subst p, p'.comap _, fun i q => X_ne_zero i ((map_X _ i).symm.trans (l _ q ((isHomogeneous_X _ i).map _))), e₀, fun f k q r t => ?_⟩
  obtain ⟨c, f₀, u, v, w⟩ := (coeff_map_sum N k K O I).2 f r t
  refine ⟨c, f₀, u, fun z => ?_, v⟩
  obtain ⟨g, g1, g2, eta2_over_eta3_cubed⟩ := hc _ (h k q _ z (u.map _)) k
  exact w g g1 g2 (eta2_over_eta3_cubed.trans (homogeneousComponent_eq_self (u.map _)))
end ideal_saturation_main_theorems.D
