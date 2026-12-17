import Proofs.valuation_finitary_sum_properties
import Proofs.integral_point_characterization
import Proofs.frame_derivative_root
import Proofs.valuation_residue_approximation

namespace bounded_height_framework.reduced_basis_valuation.counting_bound_axioms

open Module Polynomial IntermediateField
open scoped NNReal Classical

theorem main_result_scaling_element_existence : scaling_element_existence_conditional := by
  intro hC hK h_module_ext hO L Ω F _ _ _ _ _ _ b S V hb hV f β y hn hβ hy
  have k := hK L Ω F b S V hb hV
  have ch := h_module_ext L Ω F b S V hb hV f hn.full
  have surjective_cover := (hO L Ω F b S V hb hV f hn).2.1
  let Y : ∀ i, S.K i := Function.update (fun i => algebraMap L _ (β.2.val y)) β.1 y
  have eigenvalue_condition_pullback : Y β.1 = y := Function.update_self ..
  have homogeneous_valuation_norm_bounds : ∀ i, i ≠ β.1 → Y i = algebraMap L _ (β.2.val y) := fun i h => Function.update_of_ne h ..
  have x2 : ∀ γ : S.dependent_pair_type, γ = β ∨ γ = S.H_dominates_image β → γ.2.upper_tail_sup 0 (Y γ.1) ∧ γ.2.val (Y γ.1) = β.2.val y := by
    have h0 : β.2.upper_tail_sup 0 (Y β.1) ∧ β.2.val (Y β.1) = β.2.val y := by rw [eigenvalue_condition_pullback]; exact ⟨hy, rfl⟩
    rintro γ (rfl | rfl)
    · exact h0
    · by_cases h : S.H_dominates_image β = β
      · rw [h]; exact h0
      · rw [homogeneous_valuation_norm_bounds _ (S.other β h)]
        exact ⟨valuation_subring_data_reduced_basis_valuation.zero_algebraMap _ hC.trivial_on_base _, valuation_subring_data_reduced_basis_valuation.val_algebraMap_eq_id _ hC.valuation_log_index_multiplicative_height_valuation_decompositio hC.multiplicative_to_additive_valuation hC.trivial_on_base hC.val_residue_approx _⟩
  let χ : S.dependent_pair_type → L := fun γ => if γ = β ∨ γ = S.H_dominates_image β then 1 else 0
  have : ∀ i, ∃ q : S.K i, (i ≠ β.1 → i ≠ (S.H_dominates_image β).1 → q = 0) ∧ ∀ P, V.is_wth_power_form f ⟨i, P⟩ → P.upper_tail_sup 0 q ∧ P.upper_tail_sup 0 (Y i * q) ∧
      (⟨i, P⟩ ∈ insert β S.count_in_N → P.val q = χ ⟨i, P⟩ ∧ P.val (Y i * q) = β.2.val y * χ ⟨i, P⟩) := fun i => by
    by_cases hi : i ≠ β.1 ∧ i ≠ (S.H_dominates_image β).1
    · have v0 : ∀ P : valuation_subring_data_reduced_basis_valuation L (S.K i), P.val 0 = 0 := fun P => (P.val_eq_zero_iff_nonunit hC (Or.inl rfl)).2 (Or.inl rfl)
      refine ⟨0, fun _ _ => rfl, fun P _ => ⟨Or.inl rfl, Or.inl (mul_zero _), fun _ => ?_⟩⟩
      have : χ ⟨i, P⟩ = 0 := if_neg fun h => h.elim (fun h => hi.1 (congrArg Sigma.fst h)) fun h =>
        hi.2 (congrArg Sigma.fst h)
      simp [this, v0]
    obtain ⟨Q, hQ⟩ := torsion_point_exponential hC ((k.val_ev_dominated_by_const i f).1 (ch.val_ev_dominated_by_const i)).2
    have fin : {P : valuation_subring_data_reduced_basis_valuation L (S.K i) | V.is_wth_power_form f ⟨i, P⟩ ∧ (⟨i, P⟩ ∈ insert β S.count_in_N ∨ ¬P.upper_tail_sup 0 (Y i))}.Finite := by
      refine (((insert β S.count_in_N).finite_toSet.preimage
        (sigma_mk_injective (β := fun i => valuation_subring_data_reduced_basis_valuation L (S.K i)) (i := i)).injOn).union
        (t := {P : valuation_subring_data_reduced_basis_valuation L (S.K i) | ¬P.upper_tail_sup 0 (Y i)}) ?_).subset fun P h => h.2.imp Finset.mem_coe.2 id
      by_cases h0 : Y i = 0
      · simp [h0, valuation_subring_data_reduced_basis_valuation.upper_tail_sup]
      · exact (hC.valuation_finite_support_3 _ _ _ h0).subset fun x h h1 => h (Or.inr h1.ge)
    obtain ⟨q, q_bracket_bound, pm_identity⟩ := hC.approx_one_extra_reg L (S.K i) fin.toFinset Q (fun P => algebraMap L _ (χ ⟨i, P⟩))
      (fun P => 1 + |P.to_fin_conversion (Y i)|) fun hh => hQ (fin.mem_toFinset.1 hh).1
    refine ⟨q, fun h1 h2 => absurd ⟨h1, h2⟩ hi, fun P hP => ?_⟩
    by_cases hT : P ∈ fin.toFinset
    · have h1 := (valuation_shift_equiv hC P _ _).1 (P.val_mono_valuation_algebraic_properties_3 (le_add_of_nonneg_right (abs_nonneg _)) (q_bracket_bound P hT))
      suffices P.upper_tail_sup 0 (Y i * q) ∧ P.val (Y i * q) = β.2.val y * χ ⟨i, P⟩ from ⟨h1.1, this.1, fun _ => ⟨h1.2, this.2⟩⟩
      by_cases h : (⟨i, P⟩ : S.dependent_pair_type) = β ∨ ⟨i, P⟩ = S.H_dominates_image β
      · have h2 := x2 _ h
        exact ⟨by simpa using P.field_valuation_mul hC.valuation_log_index_multiplicative_height_valuation_decompositio h2.1 h1.1, by
          rw [P.valuation_val_mul hC.valuation_log_index_multiplicative_height_valuation_decompositio hC.multiplicative_to_additive_valuation hC.trivial_on_base hC.val_residue_approx h2.1 h1.1, h1.2, ← h2.2]⟩
      · have h2 := P.field_valuation_mul hC.valuation_log_index_multiplicative_height_valuation_decompositio (Or.inr (le_refl (P.to_fin_conversion (Y i)))) (q_bracket_bound P hT)
        rw [← valuation_shift_equiv hC]
        simp only [χ, if_neg h, map_zero, sub_zero, mul_zero] at h2 ⊢
        exact P.val_mono_valuation_algebraic_properties_3 (by have := neg_abs_le (P.to_fin_conversion (Y i)); omega) h2
    · have h1 := pm_identity P hT (by rintro rfl; exact hQ hP)
      have h2 := not_or.1 fun h => hT (fin.mem_toFinset.2 ⟨hP, h⟩)
      exact ⟨h1, by simpa using P.field_valuation_mul hC.valuation_log_index_multiplicative_height_valuation_decompositio (not_not.1 h2.2) h1, fun h => absurd h h2.1⟩
  choose q q0 hq using this
  have sym : ∀ γ, χ γ = χ (S.H_dominates_image γ) := fun γ => by
    refine if_congr (or_comm.trans (or_congr ?_ S.conjugation_injective.eq_iff.symm)) rfl rfl
    exact ⟨fun h => by rw [h]; exact S.involution_is_identity β, fun h => by rw [← h]; exact (S.involution_is_identity γ).symm⟩
  have nd := fun γ (hγ : γ ∈ S.count_in_N) => (hq γ.1 γ.2 (hn.glue γ hγ).1).2.2 (Finset.mem_insert_of_mem hγ)
  obtain ⟨s, hs, e1⟩ := surjective_cover q (fun γ hγ => (hq _ _ hγ).1) fun γ hγ => by
    rw [(nd γ hγ).1, (nd _ (S.action_membership_equiv.2 hγ)).1]; exact sym γ
  obtain ⟨a, ha, e2⟩ := surjective_cover (fun i => Y i * q i) (fun γ hγ => (hq _ _ hγ).2.1) fun γ hγ => by
    rw [(nd γ hγ).2, (nd _ (S.action_membership_equiv.2 hγ)).2]; exact congrArg _ (sym γ)
  refine ⟨s, hs, a, ha, ?_, fun i h1 h2 => (hV.extend_valuation_zero _ _ (hs.2 i)).1 (by rw [e1, q0 i h1 h2]), by rw [e1, e2, eigenvalue_condition_pullback],
    fun h => by rw [e1, e2, homogeneous_valuation_norm_bounds _ (S.other β (S.mem_onepoint_image_iff.1 h)), Algebra.smul_def]⟩
  unfold valuation_reduction_data_reduced_basis_valuation.ev
  rw [e1, ((hq β.1 β.2 hβ).2.2 (Finset.mem_insert_self _ _)).1]
  exact if_pos (Or.inl rfl)

end bounded_height_framework.reduced_basis_valuation.counting_bound_axioms
