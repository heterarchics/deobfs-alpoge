import Proofs.nonarch_valuation_classes

noncomputable section

namespace bounded_height_framework.scheme_height_bounds.binary_tree

namespace valuation_finite_set_construction

open Filter reduced_basis_valuation IntermediateField
open scoped NNReal Pointwise Classical

variable {K L Ω : Type} [Field K] [Field L] [Field Ω] [Algebra L Ω] {t : Ω}

theorem val_one_eq (i : K →+* Ω) (b : ring_hom_data L t) (a : K) :
    (⟨Ω, i, valuation_to_absolute_value_valuation_norm_height_bounds b.1⟩ : valuation_data_valuation_norm_height_bounds K).v ((⟨Ω, i, valuation_to_absolute_value_valuation_norm_height_bounds b.1⟩ : valuation_data_valuation_norm_height_bounds K).φ a) = (b.1 (i a) : ℝ) := rfl

theorem valuation_agrees_on_finset (i : K →+* Ω) (S : Finset K) (b b' : ring_hom_data L t)
    (h : ∀ a ∈ S, b.1 (i a) = b'.1 (i a)) :
    valuation_data_valuation_norm_height_bounds.sup_2 ⟨Ω, i, valuation_to_absolute_value_valuation_norm_height_bounds b.1⟩ S = valuation_data_valuation_norm_height_bounds.sup_2 ⟨Ω, i, valuation_to_absolute_value_valuation_norm_height_bounds b'.1⟩ S := by
  show (⨆ a : S, (⟨Ω, i, valuation_to_absolute_value_valuation_norm_height_bounds b.1⟩ : valuation_data_valuation_norm_height_bounds K).v ((⟨Ω, i, valuation_to_absolute_value_valuation_norm_height_bounds b.1⟩ : valuation_data_valuation_norm_height_bounds K).φ a)) =
    ⨆ a : S, (⟨Ω, i, valuation_to_absolute_value_valuation_norm_height_bounds b'.1⟩ : valuation_data_valuation_norm_height_bounds K).v ((⟨Ω, i, valuation_to_absolute_value_valuation_norm_height_bounds b'.1⟩ : valuation_data_valuation_norm_height_bounds K).φ a)
  congr 1
  funext a
  rw [val_one_eq, val_one_eq, h a a.2]

theorem support_indicator_bound (hM : integral_valuation_structure L t) (i : K →+* Ω) (S : Finset K) :
    generic_valuation_property fun b : ring_hom_data L t => ∀ a ∈ S, a ≠ 0 → b.1 (i a) = 1 := by
  refine Finset.induction_on S ?_ ?_
  · exact ⟨1, one_ne_zero, fun b _ a ha _ => by simp at ha⟩
  · intro c S _ ih
    by_cases hc0 : c = 0
    · obtain ⟨w, hw, hw'⟩ := ih
      refine ⟨w, hw, fun b hb a ha ha0 => ?_⟩
      rcases Finset.mem_insert.mp ha with h | h
      · exact absurd (h.trans hc0) ha0
      · exact hw' b hb a h ha0
    · have hc : generic_valuation_property fun b : ring_hom_data L t => b.1 (i c) = 1 :=
        ⟨i c, (map_ne_zero i).mpr hc0, fun b hb => hb⟩
      obtain ⟨w, hw, hw'⟩ := hM.both _ _ hc ih
      refine ⟨w, hw, fun b hb a ha ha0 => ?_⟩
      rcases Finset.mem_insert.mp ha with h | h
      · rw [h]
        exact (hw' b hb).1
      · exact (hw' b hb).2 a h ha0

theorem log_sup_integrable (hM : integral_valuation_structure L t) (hU : finite_set_valuation_properties_valuation_norm_height_bounds_3) (i : K →+* Ω) (S : Finset K)
    (hS : ∃ s ∈ S, s ≠ 0) : finite_dg_structure fun b : ring_hom_data L t => Real.log (valuation_data_valuation_norm_height_bounds.sup_2 ⟨Ω, i, valuation_to_absolute_value_valuation_norm_height_bounds b.1⟩ S) := by
  obtain ⟨N, -, hN, -⟩ := hM.level ⟨⊥, inferInstance⟩ (S.image i)
  refine ⟨⟨N, fun b b' h => ?_⟩, ?_⟩
  · show Real.log (valuation_data_valuation_norm_height_bounds.sup_2 ⟨Ω, i, valuation_to_absolute_value_valuation_norm_height_bounds b.1⟩ S) = Real.log (valuation_data_valuation_norm_height_bounds.sup_2 ⟨Ω, i, valuation_to_absolute_value_valuation_norm_height_bounds b'.1⟩ S)
    rw [valuation_agrees_on_finset i S b b' fun a ha => h _ (hN _ (Finset.mem_image_of_mem _ ha))]
  · obtain ⟨w, hw, hw'⟩ := support_indicator_bound hM i S
    refine ⟨w, hw, fun b hb => ?_⟩
    have h1 := hw' b hb
    obtain ⟨s, hs, hs0⟩ := hS
    have extension_defect := (hU K S S).1 ⟨Ω, i, valuation_to_absolute_value_valuation_norm_height_bounds b.1⟩
    obtain ⟨a, ha, he⟩ := extension_defect.2.2.2.2 ⟨s, hs⟩
    have hle := extension_defect.2.2.1 s hs
    rw [val_one_eq, h1 s hs hs0, he, val_one_eq] at hle
    have hsup : valuation_data_valuation_norm_height_bounds.sup_2 ⟨Ω, i, valuation_to_absolute_value_valuation_norm_height_bounds b.1⟩ S = 1 := by
      rw [he, val_one_eq]
      by_cases ha0 : a = 0
      · rw [ha0, map_zero, map_zero] at hle
        norm_num at hle
      · rw [h1 a ha ha0]
        simp
    show Real.log (valuation_data_valuation_norm_height_bounds.sup_2 ⟨Ω, i, valuation_to_absolute_value_valuation_norm_height_bounds b.1⟩ S) = 0
    rw [hsup, Real.log_one]

theorem valuation_s_positive (i : K →+* Ω) (b : ring_hom_data L t) {a : K} (ha : a ≠ 0) : 0 < (b.1 (i a) : ℝ) :=
  NNReal.coe_pos.mpr (pos_iff_ne_zero.mpr ((Valuation.ne_zero_iff _).mpr ((map_ne_zero i).mpr ha)))

theorem log_valuation_product_identity (hU : finite_set_valuation_properties_valuation_norm_height_bounds_3) (i : K →+* Ω) (b : ring_hom_data L t) (S : Finset K) {s : K} (hs : s ∈ S)
    (hs0 : s ≠ 0) :
    Real.log (definable_field_height_frame.size (fun a => b.1 (i a)) (({s⁻¹} : Finset K) * S)) =
      Real.log (valuation_data_valuation_norm_height_bounds.sup_2 ⟨Ω, i, valuation_to_absolute_value_valuation_norm_height_bounds b.1⟩ S) - neg_log (b.1 (i s⁻¹)) := by
  have h1 : (1 : K) ∈ (({s⁻¹} : Finset K) * S) :=
    Finset.mem_mul.mpr ⟨s⁻¹, Finset.mem_singleton_self _, s, hs, inv_mul_cancel₀ hs0⟩
  have kernel_nonzero : (({s⁻¹} : Finset K) * S).Nonempty := ⟨1, h1⟩
  have hg1 : (1 : ℝ≥0) ≤ (({s⁻¹} : Finset K) * S).sup fun a => b.1 (i a) := by
    have := Finset.le_sup (f := fun a => b.1 (i a)) h1
    simpa using this
  have hsize : definable_field_height_frame.size (fun a => b.1 (i a)) (({s⁻¹} : Finset K) * S) =
      (({s⁻¹} : Finset K) * S).sup fun a => b.1 (i a) := by
    unfold definable_field_height_frame.size
    exact sup_eq_right.mpr hg1
  have hU' := (hU K (({s⁻¹} : Finset K) * S) (({s⁻¹} : Finset K) * S)).1 ⟨Ω, i, valuation_to_absolute_value_valuation_norm_height_bounds b.1⟩
  have hcoe : ((((({s⁻¹} : Finset K) * S).sup fun a => b.1 (i a)) : ℝ≥0) : ℝ) =
      valuation_data_valuation_norm_height_bounds.sup_2 ⟨Ω, i, valuation_to_absolute_value_valuation_norm_height_bounds b.1⟩ (({s⁻¹} : Finset K) * S) := by
    apply le_antisymm
    · obtain ⟨a, ha, he⟩ := Finset.exists_mem_eq_sup _ kernel_nonzero fun a => b.1 (i a)
      rw [he]
      exact hU'.2.2.1 a ha
    · obtain ⟨a, ha, he⟩ := hU'.2.2.2.2 kernel_nonzero
      rw [he, val_one_eq]
      exact_mod_cast Finset.le_sup (f := fun a => b.1 (i a)) ha
  have hmul := (at_commutes_with_ring_hom i (hU K ({s⁻¹} : Finset K) S).2 (valuation_to_absolute_value_valuation_norm_height_bounds b.1)).1
  have house_one_le_one_house_function_and_theta_polynomials := ((hU K ({s⁻¹} : Finset K) S).1 ⟨Ω, i, valuation_to_absolute_value_valuation_norm_height_bounds b.1⟩).2.2.2.1 s⁻¹
  rw [val_one_eq] at house_one_le_one_house_function_and_theta_polynomials
  have hpos : 0 < valuation_data_valuation_norm_height_bounds.sup_2 ⟨Ω, i, valuation_to_absolute_value_valuation_norm_height_bounds b.1⟩ S := by
    have := ((hU K S S).1 ⟨Ω, i, valuation_to_absolute_value_valuation_norm_height_bounds b.1⟩).2.2.1 s hs
    rw [val_one_eq] at this
    exact lt_of_lt_of_le (valuation_s_positive i b hs0) this
  rw [hsize, hcoe, hmul, house_one_le_one_house_function_and_theta_polynomials, Real.log_mul (valuation_s_positive i b (inv_ne_zero hs0)).ne' hpos.ne']
  unfold neg_log
  ring

theorem local_existence_main (hA : combined_axioms_bundle) (hU : finite_set_valuation_properties_valuation_norm_height_bounds_3) : local_existence_statement := by
  intro K L Ω _ _ _ _ t ht i
  have hM := hA.mean L Ω t ht
  refine ⟨fun A f hf => ?_, fun S s hs hs0 => ⟨log_sup_integrable hM hU i S ⟨s, hs, hs0⟩, ?_⟩⟩
  · obtain ⟨S, T, -, -, hS, hT, homogeneous_form_eval_diophantine_approximation_main_2⟩ := hf
    have he : (fun b : ring_hom_data L t => f ⟨Ω, i, valuation_to_absolute_value_valuation_norm_height_bounds b.1⟩) = fun b =>
        Real.log (valuation_data_valuation_norm_height_bounds.sup_2 ⟨Ω, i, valuation_to_absolute_value_valuation_norm_height_bounds b.1⟩ S) - Real.log (valuation_data_valuation_norm_height_bounds.sup_2 ⟨Ω, i, valuation_to_absolute_value_valuation_norm_height_bounds b.1⟩ T) :=
      funext fun b => at_commutes_with_ring_hom i homogeneous_form_eval_diophantine_approximation_main_2 (valuation_to_absolute_value_valuation_norm_height_bounds b.1)
    rw [he]
    exact hM.map₂ (fun x y => x - y) _ _ (sub_self 0) (log_sup_integrable hM hU i S hS)
      (log_sup_integrable hM hU i T hT)
  · have hs' : i s⁻¹ ≠ 0 := (map_ne_zero i).mpr (inv_ne_zero hs0)
    obtain ⟨hψ, psi_zero_eq⟩ := hM.product _ hs'
    have hφ : finite_dg_structure fun b : ring_hom_data L t =>
        Real.log (valuation_data_valuation_norm_height_bounds.sup_2 ⟨Ω, i, valuation_to_absolute_value_valuation_norm_height_bounds b.1⟩ S) - neg_log (b.1 (i s⁻¹)) :=
      hM.map₂ (fun x y => x - y) _ _ (sub_self 0) (log_sup_integrable hM hU i S ⟨s, hs, hs0⟩) hψ
    have hsum : (fun b : ring_hom_data L t => Real.log (valuation_data_valuation_norm_height_bounds.sup_2 ⟨Ω, i, valuation_to_absolute_value_valuation_norm_height_bounds b.1⟩ S)) =
        (fun b : ring_hom_data L t => Real.log (valuation_data_valuation_norm_height_bounds.sup_2 ⟨Ω, i, valuation_to_absolute_value_valuation_norm_height_bounds b.1⟩ S) - neg_log (b.1 (i s⁻¹))) +
          fun b => neg_log (b.1 (i s⁻¹)) := by
      funext b
      simp
    rw [hsum, hM.integral_axioms_2.add _ _ hφ hψ, psi_zero_eq, add_zero]
    unfold definable_field_height_frame.ht
    congr 1
    funext b
    exact (log_valuation_product_identity hU i b S hs hs0).symm

end valuation_finite_set_construction

theorem prop_implication_pair_instance : implication_pair := fun hA hU => valuation_finite_set_construction.local_existence_main hA hU

end bounded_height_framework.scheme_height_bounds.binary_tree
