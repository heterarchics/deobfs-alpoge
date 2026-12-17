import Proofs.valuation_axiom_hierarchy
import Proofs.ultrafilter_valuation_subring
import Proofs.nullstellensatz_degree_reduction

noncomputable section
namespace bounded_height_framework.filter_structure_shift_lift_convexity
open ultrafilter_valuation_nullstellensatz

theorem prop_extends_two_implies_valuation_ring_extension (_h : prop_extends_two) : valuation_ring_extension_and_finite_cover := by
  intro K _
  refine ⟨fun R Ω _ _ ψ => ?_, finite_witness_valuation_subring⟩
  let Γ : Subring (K × Ω) := (RingHom.prod R.subtype ψ).range
  have hΓ : faithful_second_component Γ := by
    rintro b ⟨r, hr⟩
    have h1 : (r : K) = 0 := congrArg Prod.fst hr
    have h2 : ψ r = b := congrArg Prod.snd hr
    rw [← h2, show r = 0 from Subtype.ext h1, map_zero]
  obtain ⟨M, h_mem_zorn, hM, hmax⟩ := maximal_faithful_subring_exists Γ hΓ
  have hE := maximal_subring_has_dependence_property hM hmax
  let W : ValuationSubring K :=
    { image_subring M with
      mem_or_inv_mem' := fun x => by
        rcases eq_or_ne x 0 with rfl | x0
        · exact .inl (image_subring M).zero_mem
        · exact val hE x0 }
  have h_intro_var_34 : R ≤ W.toSubring := fun a ha => transition_map_image_in_target (h_mem_zorn ⟨⟨a, ha⟩, rfl⟩)
  let ψ' : W →+* Ω :=
    { toFun := fun a => snd_via_image hM ⟨a.1, a.2⟩
      map_one' := (snd_via_image hM).map_one
      map_mul' := fun a b => (snd_via_image hM).map_mul ⟨a.1, a.2⟩ ⟨b.1, b.2⟩
      map_zero' := (snd_via_image hM).map_zero
      map_add' := fun a b => (snd_via_image hM).map_add ⟨a.1, a.2⟩ ⟨b.1, b.2⟩ }
  refine ⟨W, h_intro_var_34, ψ', fun a => second_component_projection_identity hM (h_mem_zorn ⟨a, rfl⟩), fun a => ⟨fun h => ?_, fun h => ?_⟩⟩
  · by_contra c
    have v1 : W.valuation (a : K) = 1 := le_antisymm (W.valuation_le_one a) (not_lt.1 c)
    have u := ((W.valuation_eq_one_iff a).2 v1).map ψ'
    rw [h, isUnit_zero_iff] at u
    exact zero_ne_one u
  · by_contra c
    have m := ultrafilter_valuation_nullstellensatz.center_subring hE (s := ⟨a.1, a.2⟩) c
    have u : IsUnit a := IsUnit.of_mul_eq_one (b := ⟨_, m⟩) (Subtype.ext (mul_inv_cancel₀ (nonzero_image_implies_nonzero c)))
    rw [W.valuation_eq_one_iff] at u
    exact (ne_of_lt h) u

end bounded_height_framework.filter_structure_shift_lift_convexity
