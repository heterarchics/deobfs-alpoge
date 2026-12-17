import Proofs.effective_nullstellensatz_induction
import Proofs.homogeneous_ideal_transfer
set_option autoImplicit false

namespace ideal_saturation_main_theorems.F
open MvPolynomial derivation_frame_existence ideal_saturation_main_theorems.good_ideal_structure_2

theorem f_implies_chain : base_hypotheses_structure → preconnected_nonvanishing_set → transcendence_height_bounds → maximal_prime_divisibility → poly_ring_map_commutes := by
  intro o cn tr max_valuation N n d K _ _ S I sum_is_type_fn cut go v ratio_le_sum_cross
  suffices h : ∀ O : ValuationSubring K, IsDiscreteValuationRing O → (∃ g, effective_ideal_finiteness.smooth_homogeneous n ((move g I).comap (map O.subtype))) → good_ideal_up_to_gal n O I from
    h _ inferInstance (go v ratio_le_sum_cross)
  rintro O adjugate_times_eval ⟨g₀, s₀⟩
  obtain ⟨π, ir⟩ := IsDiscreteValuationRing.exists_irreducible O
  have e : I = saturation_2 (Ideal.span {g | g ∈ I ∧ g.IsHomogeneous d}) := Ideal.ext cut
  have a : ∀ g, good_ideal_structure n (move g I) ∧ saturation_2 (move g I) = move g I ∧ Hom (move g I) := fun g => ⟨((o.f_is_additive N n K I).2 sum_is_type_fn).1 g,
    (o.move N K I g).2.2.2.1.trans (congrArg _ ((congrArg saturation_2 e).trans ((o.sat N K _).2.1.trans e.symm))), homogeneous_comap_ideal.homogeneous_component_preserved_under_move o.subst o.move (W.trivial_type_class.hom cut) g⟩
  obtain ⟨a1, a2, a3⟩ := a g₀
  have p₀ := cn N n K O π _ adjugate_times_eval ir a1 a2 a3 s₀ _ (IsLocalRing.residue O)
  obtain ⟨g, proper_subgroup_existence, sp⟩ := max_valuation N n K O π _ adjugate_times_eval ir a1 a2 a3 s₀ (by rw [← homogeneous_comap_ideal.subgroup_map ir.maximalIdeal_eq]; exact Ideal.comap_isPrime _ _)
  have s₁ := tr N n K O π _ adjugate_times_eval ir a1 a2 a3 s₀ g proper_subgroup_existence
  rw [(o.move N K I g₀).2.2.1] at sp s₁
  obtain ⟨box_power, box_scalar_multiple, card_le_two_pow_threshold⟩ := a (g₀ * g)
  refine ⟨g₀ * g, fun k _ φ => ⟨_, cn N n K O π _ adjugate_times_eval ir box_power box_scalar_multiple card_le_two_pow_threshold s₁ k φ, fun _ => Iff.rfl, fun f hf h1 => ?_⟩, s₁⟩
  by_cases z : φ π = 0
  · exact homogeneous_comap_ideal.linear_map_preserves_reduction ir.maximalIdeal_eq _ o.field sp φ z f hf h1
  have inj : Function.Injective φ := (injective_iff_map_eq_zero φ).2 fun x h => by_contra fun x0 => by
    obtain ⟨m, u, rfl⟩ := IsDiscreteValuationRing.eq_unit_mul_pow_irreducible x0 ir
    rw [map_mul, map_pow] at h
    exact mul_ne_zero (u.isUnit.map φ).ne_zero (pow_ne_zero m z) h
  have q : φ = (IsFractionRing.lift inj : K →+* k).comp O.subtype := RingHom.ext fun x => (IsFractionRing.lift_algebraMap inj x).symm
  generalize (IsFractionRing.lift inj : K →+* k) = ψ at q
  rw [q, ← W.trivial_type_class.mul_mem_pow_subgroup, (o.closure N K K O O (RingHom.id _) _ fun _ => rfl).1] at hf
  obtain ⟨P, -, h2, h3⟩ := box_power.integral k ψ
  exact h3 f ((h2 f).2 hf) h1

end ideal_saturation_main_theorems.F
