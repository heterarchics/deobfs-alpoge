import Proofs.valuation_finitary_sum_properties

noncomputable section

namespace bounded_height_framework.reduced_basis_valuation.counting_bound_axioms

open Module Polynomial IntermediateField
open scoped NNReal Classical

theorem integral_implies_opaque_property2_instance : splitting_field_implication := by
  intro hC orbit_separation hCe finite_prod_swap hNO bound_result_2 h_eval_factor h_last_hypothesis_4
  intro L Ω F _ _ _ _ _ _ b S V hb hV f hN
  have hf := hN.full
  have hCK : V.good_element_axioms b f := orbit_separation L Ω F b S V hb hV f hf
  obtain ⟨l, hN'⟩ := h_eval_factor L Ω F b S V hb hV f hN
  obtain ⟨hf', h_valuation_subring_closure, -⟩ := finite_prod_swap L Ω F b S V hb hV f l hf
  obtain ⟨u, hu⟩ : ∃ u : Ω, u = algebraMap L Ω l := ⟨_, rfl⟩
  have hcst : card_le_pow_self Ω l = algebraMap Ω F u := by rw [hu]
  set g : F := (f - card_le_pow_self Ω l)⁻¹ with hg
  have h_good_axioms : V.good_element_axioms b g := orbit_separation L Ω F b S V hb hV g hf'
  have hbu : b u ≤ 1 := by
    rw [hu]
    exact hb.sum_log_terms_bounded l
  have rational_in_zmultiples_implies_zero : f ≠ 0 := fun h => hCK.frame_element_membership 0 (by simp [h])
  have f_minus_c_ne_zero : f - algebraMap Ω F u ≠ 0 := fun h => hCK.frame_element_membership u (sub_eq_zero.1 h)
  have g_mul_f_eq_one : g * (f - algebraMap Ω F u) = 1 := by rw [hg, hcst, inv_mul_cancel₀ f_minus_c_ne_zero]
  have h_dominates_fix : ∀ β, β ∉ S.count_in_N → S.H_dominates_image β = β := by
    intro β hβ
    by_contra h
    apply hβ
    unfold galois_frame_structure.count_in_N
    rw [Set.Finite.mem_toFinset]
    exact h
  have h_triangle_ineq : ∀ {h : F}, V.counting_bound_axioms b h → ∀ β, V.is_wth_power_form h β → V.affine_line_cover_data Ω h β (S.H_dominates_image β) := by
    intro h h_nonneg_mul_2 β hr
    by_cases hβ : β ∈ S.count_in_N
    · exact h_nonneg_mul_2.glue β hβ
    · rw [h_dominates_fix β hβ]
      exact germ_reflexive V hr
  have hr1 : ∀ x : valuation_subring_data_reduced_basis_valuation Ω F, x.upper_tail_sup 0 f → b (x.val f) ≤ 1 → x.upper_tail_sup 0 g → 1 ≤ b (x.val g) := by
    intro x hx1 hx2 hx3
    have hfr : x.upper_tail_sup 0 (f - algebraMap Ω F u) :=
      x.val_sub_valuation_algebraic_properties_3 hC.valuation_log_index_multiplicative_height_valuation_decompositio hC.multiplicative_to_additive_valuation hx1 (x.zero_algebraMap hC.trivial_on_base u)
    have hv1 : x.val (f - algebraMap Ω F u) = x.val f - u := by
      apply x.val_one_eq hC.valuation_log_index_multiplicative_height_valuation_decompositio hC.multiplicative_to_additive_valuation hC.trivial_on_base hC.val_residue_approx
      have e : f - algebraMap Ω F u - algebraMap Ω F (x.val f - u) = f - algebraMap Ω F (x.val f) := by
        rw [map_sub]
        ring
      rw [e]
      exact x.val_residue_exists hC.val_residue_approx hx1
    have global_presentation_existence_conjecture_trivial : x.val g * (x.val f - u) = 1 := by
      rw [← hv1, ← x.valuation_val_mul hC.valuation_log_index_multiplicative_height_valuation_decompositio hC.multiplicative_to_additive_valuation hC.trivial_on_base hC.val_residue_approx hx3 hfr, g_mul_f_eq_one,
        ← map_one (algebraMap Ω F), x.val_algebraMap_eq_id hC.valuation_log_index_multiplicative_height_valuation_decompositio hC.multiplicative_to_additive_valuation hC.trivial_on_base hC.val_residue_approx]
    have h_projection_2 : b (x.val g) * b (x.val f - u) = 1 := by rw [← map_mul, global_presentation_existence_conjecture_trivial, map_one]
    have h_four_le_v : b (x.val f - u) ≤ 1 := b.map_sub_le hx2 hbu
    by_contra h
    rw [not_le] at h
    have h5 : b (x.val g) * b (x.val f - u) < 1 :=
      lt_of_le_of_lt (mul_le_mul_of_nonneg_left h_four_le_v (by positivity)) (by rwa [mul_one])
    rw [h_projection_2] at h5
    exact lt_irrefl _ h5
  have norm_inv_two_real_le_one : ∀ x : valuation_subring_data_reduced_basis_valuation Ω F, ¬(x.upper_tail_sup 0 f ∧ b (x.val f) ≤ 1) → x.upper_tail_sup 0 g ∧ b (x.val g) < 1 := by
    intro x hx
    by_cases hx1 : x.upper_tail_sup 0 f
    · have hx2 : 1 < b (x.val f) := not_le.1 (fun h => hx ⟨hx1, h⟩)
      have hvu : b (x.val f - u) = b (x.val f) := b.map_sub_eq_of_lt_left (lt_of_le_of_lt hbu hx2)
      have hv1 : x.val (f - algebraMap Ω F u) = x.val f - u := by
        apply x.val_one_eq hC.valuation_log_index_multiplicative_height_valuation_decompositio hC.multiplicative_to_additive_valuation hC.trivial_on_base hC.val_residue_approx
        have e : f - algebraMap Ω F u - algebraMap Ω F (x.val f - u) = f - algebraMap Ω F (x.val f) := by
          rw [map_sub]
          ring
        rw [e]
        exact x.val_residue_exists hC.val_residue_approx hx1
      have h_v_eq_one_2 : x.val f - u ≠ 0 := by
        intro h
        rw [h, map_zero] at hvu
        rw [← hvu] at hx2
        exact absurd hx2 (not_lt.2 zero_le_one)
      have hfr : x.upper_tail_sup 0 (f - algebraMap Ω F u) :=
        x.val_sub_valuation_algebraic_properties_3 hC.valuation_log_index_multiplicative_height_valuation_decompositio hC.multiplicative_to_additive_valuation hx1 (x.zero_algebraMap hC.trivial_on_base u)
      have add_order_eq_n : x.to_fin_conversion (f - algebraMap Ω F u) = 0 := by
        rcases hfr with h | h
        · exact absurd h f_minus_c_ne_zero
        · by_contra kernel_nonzero
          have h1 : x.upper_tail_sup 1 (f - algebraMap Ω F u - algebraMap Ω F 0) := by
            rw [map_zero, sub_zero]
            right
            omega
          exact h_v_eq_one_2 (hv1 ▸ x.val_one_eq hC.valuation_log_index_multiplicative_height_valuation_decompositio hC.multiplicative_to_additive_valuation hC.trivial_on_base hC.val_residue_approx h1)
      have hgr : x.upper_tail_sup 0 g := by
        right
        rw [hg, hcst, x.valuation_inv_negates hC.valuation_log_index_multiplicative_height_valuation_decompositio f_minus_c_ne_zero, add_order_eq_n]
        omega
      refine ⟨hgr, ?_⟩
      have global_presentation_existence_conjecture_trivial : x.val g * (x.val f - u) = 1 := by
        rw [← hv1, ← x.valuation_val_mul hC.valuation_log_index_multiplicative_height_valuation_decompositio hC.multiplicative_to_additive_valuation hC.trivial_on_base hC.val_residue_approx hgr hfr, g_mul_f_eq_one,
          ← map_one (algebraMap Ω F), x.val_algebraMap_eq_id hC.valuation_log_index_multiplicative_height_valuation_decompositio hC.multiplicative_to_additive_valuation hC.trivial_on_base hC.val_residue_approx]
      have h_projection_2 : b (x.val g) * b (x.val f) = 1 := by rw [← hvu, ← map_mul, global_presentation_existence_conjecture_trivial, map_one]
      by_contra h
      rw [not_lt] at h
      have h5 : b (x.val f) ≤ b (x.val g) * b (x.val f) := le_mul_of_one_le_left (by positivity) h
      rw [h_projection_2] at h5
      exact absurd hx2 (not_lt.2 h5)
    · have j_inv_variant_div := not_or.1 hx1
      have hneg : x.to_fin_conversion f < 0 := by
        have h := j_inv_variant_div.2
        omega
      have add_order_eq_n : x.to_fin_conversion (f - algebraMap Ω F u) = x.to_fin_conversion f := by
        have h1 : x.upper_tail_sup (x.to_fin_conversion f) (f - algebraMap Ω F u) :=
          x.val_sub_valuation_algebraic_properties_3 hC.valuation_log_index_multiplicative_height_valuation_decompositio hC.multiplicative_to_additive_valuation (Or.inr le_rfl) (x.val_mono_valuation_algebraic_properties_3 hneg.le (x.zero_algebraMap hC.trivial_on_base u))
        rcases h1 with h | h
        · exact absurd h f_minus_c_ne_zero
        · refine le_antisymm ?_ h
          by_contra hlt
          rw [not_le] at hlt
          have h2 : x.upper_tail_sup (x.to_fin_conversion f + 1) ((f - algebraMap Ω F u) + algebraMap Ω F u) :=
            hC.multiplicative_to_additive_valuation Ω F x _ _ _ (Or.inr (by omega)) (x.val_mono_valuation_algebraic_properties_3 (by omega) (x.zero_algebraMap hC.trivial_on_base u))
          rw [sub_add_cancel] at h2
          rcases h2 with h2 | h2
          · exact rational_in_zmultiples_implies_zero h2
          · omega
      have hgp : 1 ≤ x.to_fin_conversion g := by
        rw [hg, hcst, x.valuation_inv_negates hC.valuation_log_index_multiplicative_height_valuation_decompositio f_minus_c_ne_zero, add_order_eq_n]
        omega
      refine ⟨Or.inr (by omega), ?_⟩
      have frame_derivative_formula : x.val g = 0 := x.val_one_eq hC.valuation_log_index_multiplicative_height_valuation_decompositio hC.multiplicative_to_additive_valuation hC.trivial_on_base hC.val_residue_approx
        (by rw [map_zero, sub_zero]; exact Or.inr hgp)
      rw [frame_derivative_formula, map_zero]
      exact zero_lt_one
  haveI : Nonempty S.dependent_pair_type := by
    obtain ⟨i⟩ := S.pos
    haveI := hC.infinitely_many_valuations_2 L (S.K i)
    obtain ⟨P⟩ := (inferInstance : Nonempty (valuation_subring_data_reduced_basis_valuation L (S.K i)))
    exact ⟨⟨i, P⟩⟩
  obtain ⟨sp, h_sp_def⟩ : ∃ sp : valuation_subring_data_reduced_basis_valuation Ω F → S.dependent_pair_type, ∀ x, sp x = if x.upper_tail_sup 0 f ∧ b (x.val f) ≤ 1 then
      Classical.epsilon (fun β => V.height_function_structure_valuation_module_main_theorems b f β x) else Classical.epsilon (fun β => V.height_function_structure_valuation_module_main_theorems b g β x) :=
    ⟨_, fun _ => rfl⟩
  have h_center_eq_comap := hCe L Ω F b S V hb hV f hf
  have center_comap_eq_3 := hCe L Ω F b S V hb hV g hf'
  have compatible_subring : ∀ x, x.upper_tail_sup 0 f → b (x.val f) ≤ 1 → V.height_function_structure_valuation_module_main_theorems b f (sp x) x := by
    intro x h1 h2
    rw [h_sp_def, if_pos ⟨h1, h2⟩]
    exact Classical.epsilon_spec (h_center_eq_comap.1 x h1 h2)
  have opens_base : ∀ x, ¬(x.upper_tail_sup 0 f ∧ b (x.val f) ≤ 1) → V.height_function_structure_valuation_module_main_theorems b g (sp x) x := by
    intro x h
    rw [h_sp_def, if_neg h]
    obtain ⟨h1, h2⟩ := norm_inv_two_real_le_one x h
    exact Classical.epsilon_spec (center_comap_eq_3.1 x h1 h2.le)
  have f_eval_zero : ∀ γ x, ¬(x.upper_tail_sup 0 f ∧ b (x.val f) ≤ 1) → V.height_function_structure_valuation_module_main_theorems b g γ x → V.ev γ g = 0 := by
    intro γ x hx hc
    have h1 := hc.2.2 g h_good_axioms.self
    have h2 : b (x.val g - algebraMap L Ω 0) < 1 := by
      rw [map_zero, sub_zero]
      exact (norm_inv_two_real_le_one x hx).2
    exact hb.ultrametric_separation h1 h2
  obtain ⟨-, -, witness_result⟩ := hNO L Ω F b S V hb hV f hN
  obtain ⟨-, -, h_remainder_6⟩ := hNO L Ω F b S V hb hV g hN'
  have hA1 : ∀ β, V.is_wth_power_form f β → ∀ x, (sp x = β ∨ sp x = S.H_dominates_image β) ↔ V.height_function_structure_valuation_module_main_theorems b f β x := by
    intro β hr x
    constructor
    · intro hs
      by_cases hx : x.upper_tail_sup 0 f ∧ b (x.val f) ≤ 1
      · have hc := compatible_subring x hx.1 hx.2
        rcases hs with h | h
        · rw [h] at hc
          exact hc
        · rw [h] at hc
          exact (hCK.transition_invariant_iff _ _ x hc).2 (germ_symmetric (h_triangle_ineq hN β hr))
      · exfalso
        have hc := opens_base x hx
        have place_log_norm_eq : V.is_wth_power_form f (sp x) := by
          rcases hs with h | h
          · rw [h]
            exact hr
          · rw [h]
            exact (h_triangle_ineq hN β hr).2.1
        exact ((h_valuation_subring_closure (sp x)).2.2 ⟨hc.1, f_eval_zero _ x hx hc⟩) place_log_norm_eq
    · intro hc
      have hx1 : x.upper_tail_sup 0 f := hc.2.1
      have hx2 : b (x.val f) ≤ 1 := hb.le_of_tendsto_const (hc.2.2 f hCK.self)
      exact (witness_result β (sp x) hr).1 ((hCK.transition_invariant_iff β (sp x) x hc).1 (compatible_subring x hx1 hx2))
  have hA2 : ∀ β, ¬V.is_wth_power_form f β → ∀ x, (sp x = β ∨ sp x = S.H_dominates_image β) ↔ V.height_function_structure_valuation_module_main_theorems b g β x := by
    intro β hr x
    have hr' : V.is_wth_power_form g β := ((h_valuation_subring_closure β).2.1 hr).1
    have homogeneous_form_eval_diophantine_approximation_main_2 : V.ev β g = 0 := ((h_valuation_subring_closure β).2.1 hr).2
    constructor
    · intro hs
      by_cases hx : x.upper_tail_sup 0 f ∧ b (x.val f) ≤ 1
      · exfalso
        have hc := compatible_subring x hx.1 hx.2
        rcases hs with h | h
        · rw [h] at hc
          exact hr hc.1
        · rw [h] at hc
          have h2 := (h_triangle_ineq hN _ hc.1).2.1
          rw [S.involution_is_identity] at h2
          exact hr h2
      · have hc := opens_base x hx
        rcases hs with h | h
        · rw [h] at hc
          exact hc
        · rw [h] at hc
          exact (h_good_axioms.transition_invariant_iff _ _ x hc).2 (germ_symmetric (h_triangle_ineq hN' β hr'))
    · intro hc
      have hx : ¬(x.upper_tail_sup 0 f ∧ b (x.val f) ≤ 1) := by
        rintro ⟨h1, h2⟩
        have h3 := hr1 x h1 h2 hc.2.1
        have h4 := hc.2.2 g h_good_axioms.self
        rw [homogeneous_form_eval_diophantine_approximation_main_2, map_zero, sub_zero] at h4
        exact absurd h3 (not_le.2 h4)
      exact (h_remainder_6 β (sp x) hr').1 ((h_good_axioms.transition_invariant_iff β (sp x) x hc).1 (opens_base x hx))
  have fourier_parity : ∀ β, V.is_wth_power_form f β → (fun x => sp x = β ∨ sp x = S.H_dominates_image β) = V.height_function_structure_valuation_module_main_theorems b f β :=
    fun β hr => funext fun x => propext (hA1 β hr x)
  have implies_euclidean_plane : ∀ β, ¬V.is_wth_power_form f β → (fun x => sp x = β ∨ sp x = S.H_dominates_image β) = V.height_function_structure_valuation_module_main_theorems b g β :=
    fun β hr => funext fun x => propext (hA2 β hr x)
  refine ⟨sp, fun β => ?_, fun β hβ x => hA1 β (hN.glue β hβ).1 x, fun w hw => ?_⟩
  · by_cases hr : V.is_wth_power_form f β
    · rw [fourier_parity β hr]
      exact bound_result_2 L Ω F b S V hb hV f β hN hr
    · rw [implies_euclidean_plane β hr]
      exact bound_result_2 L Ω F b S V hb hV g β hN' ((h_valuation_subring_closure β).2.1 hr).1
  · by_cases hwf : w f ≤ 1
    · obtain ⟨β, hr, -, hloc⟩ := h_last_hypothesis_4 L Ω F b S V hb hV f w hN hw hwf
      exact ⟨β, by rw [fourier_parity β hr]; exact hloc⟩
    · have hwu : w (algebraMap Ω F u) ≤ 1 := by
        rw [hw]
        exact hbu
      have h_one_lt_wf : 1 < w f := not_le.1 hwf
      have h_weight_eq : w g < 1 := by
        rw [hg, hcst, map_inv₀, w.map_sub_eq_of_lt_left (lt_of_le_of_lt hwu h_one_lt_wf)]
        exact inv_lt_one_of_one_lt₀ h_one_lt_wf
      obtain ⟨β, hr, homogeneous_form_eval_diophantine_approximation_main_2, hloc⟩ := h_last_hypothesis_4 L Ω F b S V hb hV g w hN' hw h_weight_eq.le
      have hnr : ¬V.is_wth_power_form f β := (h_valuation_subring_closure β).2.2 ⟨hr, homogeneous_form_eval_diophantine_approximation_main_2 h_weight_eq⟩
      exact ⟨β, by rw [implies_euclidean_plane β hnr]; exact hloc⟩

end bounded_height_framework.reduced_basis_valuation.counting_bound_axioms
