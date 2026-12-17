import Mathlib
import Proofs.theta_series_transcendence

set_option autoImplicit false

namespace theta_series_lie_algebra.K

open Topology Filter

theorem finite_type_embedding_into_complex : theta_series_lie_algebra.existence_of_descent_subspace := by
  intro κ _ D 𝓕 d_def_2 hdc_2 h𝓕 hA
  classical
  let W : ((κ → ℂ) → ℂ) → Set (κ → ℂ) := fun f =>
    if ∀ w ∈ D, f w = 0 then Set.univ else (D ∩ f ⁻¹' {0}ᶜ) ∪ (closure D)ᶜ
  have h_is_open_w : ∀ f ∈ 𝓕, IsOpen (W f) := by
    intro f hf
    by_cases h : ∀ w ∈ D, f w = 0
    · simp only [W, if_pos h]
      exact isOpen_univ
    · simp only [W, if_neg h]
      exact ((hA f hf).continuousOn.isOpen_inter_preimage d_def_2 isOpen_compl_singleton).union
        isClosed_closure.isOpen_compl
  have zero_le_w_mul_d : ∀ f ∈ 𝓕, Dense (W f) := by
    intro f hf
    by_cases h : ∀ w ∈ D, f w = 0
    · simp only [W, if_pos h]
      exact dense_univ
    · simp only [W, if_neg h]
      rw [dense_iff_inter_open]
      intro V hVo h_cover_6
      by_cases hV : (V ∩ (closure D)ᶜ).Nonempty
      · obtain ⟨v, hv1, global_presentation_existence_conjecture_trivial⟩ := hV
        exact ⟨v, hv1, Or.inr global_presentation_existence_conjecture_trivial⟩
      · obtain ⟨v, boolean_component_weight⟩ := h_cover_6
        have hvc : v ∈ closure D := by
          by_contra hc
          exact hV ⟨v, boolean_component_weight, hc⟩
        obtain ⟨z, hzV, h_fixed_point⟩ := (mem_closure_iff.mp hvc) V hVo boolean_component_weight
        by_contra hno
        have h_valuation_le : ∀ x ∈ V, x ∉ (D ∩ f ⁻¹' {0}ᶜ) ∪ (closure D)ᶜ := fun x hx hx' => hno ⟨x, hx, hx'⟩
        have house_zero_eq_zero_house_function_and_theta_polynomials : f =ᶠ[𝓝 z] 0 := by
          filter_upwards [(hVo.inter d_def_2).mem_nhds ⟨hzV, h_fixed_point⟩] with w hw
          by_contra hfw
          exact h_valuation_le w hw.1 (Or.inl ⟨hw.2, hfw⟩)
        exact h fun w hw => (hA f hf).eqOn_zero_of_preconnected_of_eventuallyEq_zero hdc_2.isPreconnected h_fixed_point house_zero_eq_zero_house_function_and_theta_polynomials hw
  have hS : (W '' 𝓕).Countable := h𝓕.image _
  have hden := dense_sInter_of_isOpen (S := W '' 𝓕) (by rintro _ ⟨f, hf, rfl⟩; exact h_is_open_w f hf) hS
    (by rintro _ ⟨f, hf, rfl⟩; exact zero_le_w_mul_d f hf)
  obtain ⟨w, h_witness_67, w_in_s⟩ := hden.inter_open_nonempty D d_def_2 hdc_2.nonempty
  refine ⟨w, h_witness_67, fun f hf hfw w' hw' => ?_⟩
  have hz_2 : w ∈ W f := Set.mem_sInter.mp w_in_s _ ⟨f, hf, rfl⟩
  by_contra kernel_nonzero
  have h : ¬ ∀ w ∈ D, f w = 0 := fun h => kernel_nonzero (h w' hw')
  simp only [W, if_neg h] at hz_2
  rcases hz_2 with ⟨_, hfne⟩ | hc
  · exact hfne hfw
  · exact hc (subset_closure h_witness_67)

end theta_series_lie_algebra.K
