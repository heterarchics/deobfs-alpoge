import Proofs.valuation_axiom_hierarchy

noncomputable section
namespace bounded_height_framework.filter_structure_shift_lift_convexity.ultrafilter_valuation_nullstellensatz
open Polynomial

variable {K Ω : Type} [Field K] [Field Ω]

def faithful_second_component (G : Subring (K × Ω)) : Prop := ∀ b : Ω, ((0 : K), b) ∈ G → b = 0

theorem maximal_faithful_subring_exists (Γ : Subring (K × Ω)) (hΓ : faithful_second_component Γ) :
    ∃ M, Γ ≤ M ∧ faithful_second_component M ∧ ∀ G, M ≤ G → faithful_second_component G → G = M := by
  obtain ⟨M, h_mem_zorn, hM⟩ := zorn_le_nonempty₀ {G : Subring (K × Ω) | faithful_second_component G}
    (fun c hc ch y hy => ⟨sSup c, fun b hb => by
      obtain ⟨G, hG, h⟩ := (Subring.mem_sSup_of_directedOn ⟨y, hy⟩ ch.directedOn).1 hb
      exact hc hG b h, fun G hG => le_sSup hG⟩) Γ hΓ
  exact ⟨M, h_mem_zorn, hM.prop, fun G h hG => (hM.eq_of_le hG h).symm⟩

def probability_x (M : Subring (K × Ω)) : M →+* K := (RingHom.fst K Ω).comp M.subtype

theorem fst_hom_injective {M : Subring (K × Ω)} (hM : faithful_second_component M) : Function.Injective (probability_x M) := by
  rw [injective_iff_map_eq_zero]
  intro a ha
  have h1 : a.1.1 = 0 := ha
  have m : ((0 : K), a.1.2) ∈ M := by
    have := a.2
    rwa [show a.1 = (0, a.1.2) from Prod.ext h1 rfl] at this
  exact Subtype.ext (Prod.ext h1 (hM _ m))

def image_subring (M : Subring (K × Ω)) : Subring K := (probability_x M).range

def box_eqv {M : Subring (K × Ω)} (hM : faithful_second_component M) : M ≃+* image_subring M :=
  RingEquiv.ofBijective (probability_x M).rangeRestrict ⟨fun _ _ h => fst_hom_injective hM (congrArg Subtype.val h),
    (probability_x M).rangeRestrict_surjective⟩

def snd_via_image {M : Subring (K × Ω)} (hM : faithful_second_component M) : image_subring M →+* Ω :=
  ((RingHom.snd K Ω).comp M.subtype).comp (box_eqv hM).symm.toRingHom

theorem transition_map_image_in_target {M : Subring (K × Ω)} {m : K × Ω} (hm : m ∈ M) : m.1 ∈ image_subring M := ⟨⟨m, hm⟩, rfl⟩

theorem second_component_projection_identity {M : Subring (K × Ω)} (hM : faithful_second_component M) {m : K × Ω} (hm : m ∈ M) :
    snd_via_image hM ⟨m.1, transition_map_image_in_target hm⟩ = m.2 := by
  have : (⟨m.1, transition_map_image_in_target hm⟩ : image_subring M) = box_eqv hM ⟨m, hm⟩ := rfl
  simp only [snd_via_image, this, RingEquiv.toRingHom_eq_coe, RingHom.coe_comp, RingHom.coe_coe, Function.comp_apply,
    RingEquiv.symm_apply_apply]
  rfl

def algebraic_dependence_on_subring (B : Subring K) (g : B →+* Ω) : Prop :=
  ∀ (y : K) (ω : Ω), (∀ p : B[X], eval₂ B.subtype y p = 0 → eval₂ g ω p = 0) → y ∈ B

theorem maximal_subring_has_dependence_property {M : Subring (K × Ω)} (hM : faithful_second_component M) (hmax : ∀ G, M ≤ G → faithful_second_component G → G = M) :
    algebraic_dependence_on_subring (image_subring M) (snd_via_image hM) := fun y ω h => by
  let Φ : (image_subring M)[X] →+* K × Ω := RingHom.prod (eval₂RingHom (image_subring M).subtype y) (eval₂RingHom (snd_via_image hM) ω)
  have hle : M ≤ Φ.range := fun m hm => ⟨C ⟨m.1, transition_map_image_in_target hm⟩, by
    simp only [Φ, RingHom.prod_apply, coe_eval₂RingHom, eval₂_C, second_component_projection_identity hM hm]; rfl⟩
  have hf : faithful_second_component Φ.range := by
    rintro b ⟨p, hp⟩
    have h1 : eval₂ (image_subring M).subtype y p = 0 := congrArg Prod.fst hp
    have h2 : eval₂ (snd_via_image hM) ω p = b := congrArg Prod.snd hp
    rw [← h2]
    exact h p h1
  have e := hmax _ hle hf
  have hX : (y, ω) ∈ M := e ▸ ⟨X, by simp [Φ]⟩
  exact transition_map_image_in_target hX

end bounded_height_framework.filter_structure_shift_lift_convexity.ultrafilter_valuation_nullstellensatz
