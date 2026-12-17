module
public import Proofs.height_one_spectrum_cover
public import Proofs.number_field_compositability

@[expose] public section

noncomputable section
namespace bounded_height_framework_2.gaussian_theta_transformations.smooth_frame_approximation_height_bounds.height_one_spectrum_transfer
open NumberField IsDedekindDomain

private theorem base_change_transfer_intro {L K : Type} [Field L] [NumberField L] [Field K] [Algebra L K]
    {P : ∀ (L' K' : Type) [Field L'] [NumberField L'] [Field K'] [Algebra L' K'] [Algebra K K'], Prop}
    (h : ∀ (L' K' : Type) [Field L'] [NumberField L'] [Field K'] [Algebra L' K'] [Algebra K K'], P L' K') :
    base_change_transfer L K P :=
  ⟨L, inferInstance, inferInstance, RingHom.id L, fun L' K' _ _ _ _ _ _ _ => h L' K'⟩

private theorem finset_and {L K : Type} [Field L] [NumberField L] [Field K] [Algebra L K]
    {ι : Type} (S : Finset ι)
    (Q : ι → ∀ (L' K' : Type) [Field L'] [NumberField L'] [Field K'] [Algebra L' K'] [Algebra K K'], Prop)
    (h : ∀ i ∈ S, base_change_transfer L K (Q i)) :
    base_change_transfer L K fun L' K' _ _ _ _ _ => ∀ i ∈ S, Q i L' K' := by
  classical
  induction S using Finset.induction_on with
  | empty => exact base_change_transfer_intro fun _ _ _ _ _ _ _ i hi => by simp at hi
  | @insert i S _ ih =>
    obtain ⟨L₁, _, _, a, hL⟩ :=
      (h i (Finset.mem_insert_self i S)).holds_for_and (ih fun k hk => h k (Finset.mem_insert_of_mem hk))
    refine ⟨L₁, inferInstance, inferInstance, a, fun L' K' _ _ _ _ _ b hb k hk => ?_⟩
    obtain ⟨h₁, h₂⟩ := hL L' K' b hb
    rcases Finset.mem_insert.1 hk with rfl | hk
    · exact h₁
    · exact h₂ k hk

public theorem covering_lemma_main_result : covering_lemma := by
  intro L K _ _ _ _ P S h₀ hS
  obtain ⟨L₁, _, _, a, hL⟩ := h₀.holds_for_and (finset_and S
    (fun w L' K' _ _ _ _ _ => ∀ j : L →+* L',
      (algebraMap L' K').comp j = (algebraMap K K').comp (algebraMap L K) →
      ∀ w' : HeightOneSpectrum (𝓞 L'), @compatible_valuations L L' _ _ _ _ j.toAlgebra w w' → P L' K' j w') hS)
  refine ⟨L₁, inferInstance, inferInstance, a, fun L' K' _ _ _ _ _ b hb j hj w' => ?_⟩
  obtain ⟨h₁, h₂⟩ := hL L' K' b hb
  by_cases hw : ∃ w ∈ S, @compatible_valuations L L' _ _ _ _ j.toAlgebra w w'
  · obtain ⟨w, w_in_s, hww'⟩ := hw
    exact h₂ w w_in_s j hj w' hww'
  · exact h₁ j hj w' fun w w_in_s hww' => hw ⟨w, w_in_s, hww'⟩

end bounded_height_framework_2.gaussian_theta_transformations.smooth_frame_approximation_height_bounds.height_one_spectrum_transfer
