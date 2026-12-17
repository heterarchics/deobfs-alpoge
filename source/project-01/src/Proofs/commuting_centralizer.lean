import Mathlib
import Proofs.period_matrix_transforms
import Proofs.tau_matrix_decomposition
import Proofs.matrix_tor_preserves
import Proofs.slice_lie_algebra
import Proofs.lie_cone_orbit_closure
import Proofs.compact_lie_projection
set_option autoImplicit false

noncomputable section
namespace matrix_quadratic_form_bounds
open Matrix
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra

variable {g : ℕ}

private def commuting_centralizer_set (t : real_matrix g ℚ) : Set (valuation_ring_structure g) :=
  {τ | τ ∈ symm_implies g ∧ ∀ A : real_matrix g ℚ, subring_second_projection_condition A → A * t = t * A → cast_to_complex τ * toR A = toR A * cast_to_complex τ}

private lemma kernel_nonempty (t : real_matrix g ℚ) (ht : subring_second_projection_condition t) : ∃ 𝔠 : Lie g, ∀ τ ∈ commuting_centralizer_set t,
    compatible_tau_lie 𝔠 τ ∧ cast_to_complex τ ∈ real_span_lie 𝔠 ∧ real_span_lie 𝔠 ⊓ P_monotone_decreasing τ = ⊥ := by
  obtain ⟨hinf, ⟨𝔰, h_secondary_thm, h_secondary_data⟩, -, hz, -⟩ := gl_secondary_theorem g
  obtain ⟨hz_singleton, h_property_6, hz_result⟩ := hz {t}
  obtain ⟨obtain_result_7, -, subring_projection_result⟩ := hz {B | subring_second_projection_condition B ∧ B * t = t * B}
  refine ⟨sInf {hz_singleton, obtain_result_7, 𝔰}, fun τ hτ => ?_⟩
  have hmem : ∀ A, A ∈ sInf ({hz_singleton, obtain_result_7, 𝔰} : Set (Lie g)) → subring_second_projection_condition A ∧ A * t = t * A := by
    intro A hA
    rw [← SetLike.mem_coe, LieSubalgebra.coe_sInf] at hA
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff, Set.iInter_iInter_eq_or_left,
      Set.iInter_iInter_eq_left, Set.mem_inter_iff, SetLike.mem_coe] at hA
    exact ⟨(h_secondary_thm A).1 hA.2.2, (h_property_6 A).1 hA.1 t rfl⟩
  have hcomm : ∀ Y ∈ real_span_lie (sInf ({hz_singleton, obtain_result_7, 𝔰} : Set (Lie g))), cast_to_complex τ * Y = Y * cast_to_complex τ := by
    intro Y hY
    have hle : real_span_lie (sInf ({hz_singleton, obtain_result_7, 𝔰} : Set (Lie g))) ≤
        LinearMap.ker (LinearMap.mulLeft ℝ (cast_to_complex τ) - LinearMap.mulRight ℝ (cast_to_complex τ)) := by
      refine Submodule.span_le.mpr ?_
      rintro _ ⟨A, hA, rfl⟩
      obtain ⟨hAs, h_extra_37⟩ := hmem A hA
      simp only [SetLike.mem_coe, LinearMap.mem_ker, LinearMap.sub_apply, LinearMap.mulLeft_apply,
        LinearMap.mulRight_apply, sub_eq_zero]
      exact hτ.2 A hAs h_extra_37
    have := hle hY
    simpa only [LinearMap.mem_ker, LinearMap.sub_apply, LinearMap.mulLeft_apply,
      LinearMap.mulRight_apply, sub_eq_zero] using this
  have left_kernel_of_one_minus_eps := ((period_domain_axiom_holds_matrix_quadratic_form_bounds g).1 τ hτ.1)
  refine ⟨⟨hτ.1, fun A hA => (hmem A hA).1, fun A hA => ?_⟩, ?_, ?_⟩
  · have h := hcomm (toR A) (Submodule.subset_span ⟨A, hA, rfl⟩)
    rw [h, sub_self]
    exact Submodule.zero_mem _
  · rw [hinf, Submodule.mem_iInf]
    intro 𝔥
    rw [Submodule.mem_iInf]
    intro h_intro_114
    rcases h_intro_114 with h | h | h
    · rw [h, hz_result]
      intro B hB
      rw [Set.mem_singleton_iff.mp hB]
      exact hτ.2 t ht rfl
    · rw [h, subring_projection_result]
      exact fun B hB => hτ.2 B hB.1 hB.2
    · rw [Set.mem_singleton_iff.mp h, h_secondary_data]
      exact left_kernel_of_one_minus_eps.2.1
  · refine eq_bot_iff.mpr fun Y hY => ?_
    obtain ⟨h_continuous_ext, h_decomp_14⟩ := Submodule.mem_inf.mp hY
    have hsum : cast_to_complex τ * Y + Y * cast_to_complex τ = 0 := by
      simpa only [P_monotone_decreasing, LinearMap.mem_ker, LinearMap.add_apply, LinearMap.mulLeft_apply,
        LinearMap.mulRight_apply] using h_decomp_14
    rw [← hcomm Y h_continuous_ext, ← two_smul ℝ] at hsum
    have h0 : cast_to_complex τ * Y = 0 := (smul_eq_zero.mp hsum).resolve_left two_ne_zero
    have : Y = 0 := calc
      Y = -(cast_to_complex τ * cast_to_complex τ) * Y := by rw [left_kernel_of_one_minus_eps.1, neg_neg, Matrix.one_mul]
      _ = -(cast_to_complex τ * (cast_to_complex τ * Y)) := by rw [neg_mul, Matrix.mul_assoc]
      _ = 0 := by rw [h0, Matrix.mul_zero, neg_zero]
    rw [this]
    exact Submodule.zero_mem _

theorem main_result_42 : special_elements_countable_zero_rank := by
  intro g
  refine ⟨?_, ?_⟩
  · have hsub : {τ : valuation_ring_structure g | trivial_ad_span_condition τ} ⊆ ⋃ t : real_matrix g ℚ, {τ | subring_second_projection_condition t ∧ τ ∈ commuting_centralizer_set t} := by
      rintro τ ⟨hs, t, ht, hτ⟩
      exact Set.mem_iUnion.mpr ⟨t, ht, hs, hτ⟩
    have : Countable (real_matrix g ℚ) :=
      inferInstanceAs (Countable (Fin g ⊕ Fin g → Fin g ⊕ Fin g → ℚ))
    refine Set.Countable.mono hsub (Set.countable_iUnion fun t => Set.Subsingleton.countable ?_)
    rintro τ ⟨ht, hτ⟩ τ' ⟨-, hτ'⟩
    obtain ⟨𝔠, h_span_def⟩ := kernel_nonempty t ht
    obtain ⟨h_dom, hcx, hbot⟩ := h_span_def τ hτ
    obtain ⟨lie_slice_prop, h_slice_property, -⟩ := (maximal_lie_algebra_slice_properties_hold g τ).2.2.2 hτ.1
    obtain ⟨-, -, -, h4, -⟩ := slice_set_lattice_properties_result g 𝔠 τ h_dom
    have h_coset_subset : shifted_set 𝔠 τ ⊆ shifted_set ⊥ τ := (h4 ⊥ lie_slice_prop).1.mpr (by rw [hbot]; exact bot_le)
    have hmem : τ' ∈ shifted_set 𝔠 τ := ⟨hτ'.1, Submodule.sub_mem _ (h_span_def τ' hτ').2.1 hcx⟩
    have := h_coset_subset hmem
    rw [h_slice_property, Set.mem_singleton_iff] at this
    exact this.symm
  · rintro τ ⟨hs, t, ht, hτ⟩
    obtain ⟨𝔠, h_span_def⟩ := kernel_nonempty t ht
    obtain ⟨-, hcx, hbot⟩ := h_span_def τ ⟨hs, hτ⟩
    have hmt : minimal_sub_object τ ≤ 𝔠 := ((gl_secondary_theorem g).2.2.2.2 τ hs).2 𝔠 hcx
    have hrs : real_span_lie (minimal_sub_object τ) ≤ real_span_lie 𝔠 :=
      Submodule.span_mono (Set.image_mono (SetLike.coe_subset_coe.mpr hmt))
    have heq : real_span_lie (minimal_sub_object τ) ⊓ P_monotone_decreasing τ = ⊥ := eq_bot_iff.mpr (hbot ▸ inf_le_inf_right _ hrs)
    unfold sd ex_mem_degree_sum
    rw [Submodule.finrank_eq_zero.mpr heq, Nat.zero_div]

end matrix_quadratic_form_bounds
