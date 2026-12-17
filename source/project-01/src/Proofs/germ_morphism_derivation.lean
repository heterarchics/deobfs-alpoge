import Proofs.germ_extension_height_bounds_2

noncomputable section
namespace bounded_height_framework_2.V.height_bound_roth_theorem.germ_extension_height_bounds.germ_extension_and_height_bounds
theorem main_result_germ_extension_property : germ_extension_property := by
  intro field_ext_intro F₀ F _ _ _ _ 𝒢 𝒢' ε X L hsurj hX
  have h_indep_pair_7 : 𝒢'.independent_pair_structure X L 𝒢'.D := ((field_ext_intro F 𝒢' 0 X L).2.1 hX).1
  have hinj : Function.Injective (Sum.elim (Fin.elim0 : Fin 0 → Fin 𝒢'.s) ε.e) := by
    rintro (a | a) (b | b) h
    · exact a.elim0
    · exact a.elim0
    · exact b.elim0
    · exact congrArg Sum.inr (ε.e.injective h)
  have h_sum_elim_eq : (Sum.elim (Fin.elim0 : Fin 0 → Derivation ℚ 𝒢'.K 𝒢'.K) (𝒢'.D ∘ ε.e)) =
      𝒢'.D ∘ Sum.elim (Fin.elim0 : Fin 0 → Fin 𝒢'.s) ε.e := by
    funext a
    rcases a with a | a
    · exact a.elim0
    · rfl
  refine ⟨⟨?_, ?_⟩, ?_⟩
  · rw [h_sum_elim_eq]
    exact h_indep_pair_7.1.comp _ hinj
  · rintro (a | a) i
    · exact a.elim0
    · exact h_indep_pair_7.2 (ε.e a) i
  · have h := Fintype.card_of_bijective (⟨ε.e.injective, hsurj⟩ : Function.Bijective ε.e)
    simpa using h

end bounded_height_framework_2.V.height_bound_roth_theorem.germ_extension_height_bounds.germ_extension_and_height_bounds
