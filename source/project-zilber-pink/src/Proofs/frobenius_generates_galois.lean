import Mathlib
import Proofs.hecke_character_lseries
import Proofs.hecke_frobenius_ideals
import Proofs.arithmetic_frobenius_restriction
import Proofs.unramified_frobenius_abelian
import Proofs.galois_ideal_splitting

namespace invariant_function_structure

namespace artin_l_frobenius

open NumberField NumberField.InfinitePlace

noncomputable section

theorem frobenius_elements_generate_galois_group (h₁ : conductor_degree_bound_exists) {K L : Type} [Field K] [NumberField K] [Field L]
    [NumberField L] [Algebra K L] [IsGalois K L] (hc : IsCyclic Gal(L/K)) (m : Ideal (𝓞 K))
    (hm : m ≠ ⊥) :
    Subgroup.closure {g : Gal(L/K) | ∃ p : Ideal (𝓞 K), p.IsMaximal ∧ ¬ has_ramification_above K L p ∧
      IsCoprime p m ∧ main_conclusion_under_induction K L p = g} = ⊤ := by
  classical
  have hab : ∀ a b : Gal(L/K), a * b = b * a := by
    let _ := IsCyclic.commGroup (α := Gal(L/K))
    exact fun a b => mul_comm a b
  set G' := Subgroup.closure {g : Gal(L/K) | ∃ p : Ideal (𝓞 K), p.IsMaximal ∧ ¬ has_ramification_above K L p ∧
      IsCoprime p m ∧ main_conclusion_under_induction K L p = g} with hG'
  by_contra kernel_nonzero
  have hnorm : G'.Normal := ⟨fun n hn g => by rw [hab g n, mul_inv_cancel_right]; exact hn⟩
  set F := IntermediateField.fixedField G' with hF
  have hcF : IsCyclic Gal(F/K) :=
    isCyclic_of_surjective (AlgEquiv.restrictNormalHom F)
      (AlgEquiv.restrictNormalHom_surjective (F := K) (K₁ := F) L)
  have h_mem_k1 : 1 < Module.finrank K F := by
    have hpos : 0 < Module.finrank K F := Module.finrank_pos
    have hne1 : Module.finrank K F ≠ 1 := by
      intro h1
      rw [IntermediateField.finrank_eq_one_iff] at h1
      apply kernel_nonzero
      rw [← IntermediateField.fixingSubgroup_fixedField G', ← hF, h1,
        IntermediateField.fixingSubgroup_bot]
    omega
  obtain ⟨h_card_bound_16, h_second_10, h1_third_component, -⟩ := h₁ K L hc
  obtain ⟨witness_tuple_3, h_cast_abs_norm, h_mem_cond_3, h_conclusion_3⟩ := h₁ K F hcF
  set m' := witness_tuple_3 * h_card_bound_16 * m with hm'
  have h_m_ne_zero : m' ≠ ⊥ := by
    simp only [hm', ne_eq, Ideal.mul_eq_bot, not_or]
    exact ⟨⟨h_cast_abs_norm, h_second_10⟩, hm⟩
  have h_mul_le_8 : m' ≤ witness_tuple_3 := le_trans Ideal.mul_le_left Ideal.mul_le_left
  have hfin := h_conclusion_3 m' h_m_ne_zero h_mul_le_8
  have h_intro_15 : ∀ a b : Gal(F/K), a * b = b * a := by
    let _ := IsCyclic.commGroup (α := Gal(F/K))
    exact fun a b => mul_comm a b
  have padic_val_bound : equiv_class_count K F m' ≤ 1 := by
    apply equiv_class_count_bounded_by_one_under_lifting
    intro p hp pm_intertwining
    have h_pm_intertwining := pm_intertwining
    rw [hm', IsCoprime.mul_right_iff, IsCoprime.mul_right_iff] at h_pm_intertwining
    obtain ⟨⟨uniformizer_prop, hpL⟩, prod_nonneg_2⟩ := h_pm_intertwining
    have key : ∀ I : Ideal (𝓞 K), IsCoprime p I → ¬ I ≤ p := by
      intro I h hI
      rw [Ideal.isCoprime_iff_sup_eq, sup_eq_left.mpr hI] at h
      exact hp.ne_top h
    have h_no_ramification : ¬ has_ramification_above K L p := fun h => key _ hpL ((h1_third_component p hp).mpr h)
    have h_no_ramification_3 : ¬ has_ramification_above K F p := fun h => key _ uniformizer_prop ((h_mem_cond_3 p hp).mpr h)
    have hmem : main_conclusion_under_induction K L p ∈ G' := Subgroup.subset_closure ⟨p, hp, h_no_ramification, prod_nonneg_2, rfl⟩
    obtain ⟨Q, h_q_maximal, max_ideal_lies_over⟩ := Ideal.exists_maximal_ideal_liesOver_of_isIntegral (S := 𝓞 L) p
    have hQp : Q.under (𝓞 K) = p := max_ideal_lies_over.over.symm
    have hσ := unramified_frobenius_is_arith_frob hab hp h_no_ramification Q hQp
    have hres := frob_restricts_to_frob (F := F) Q _ hσ
    have h1 : (main_conclusion_under_induction K L p).restrictNormal F = 1 := by
      ext x
      rw [AlgEquiv.one_apply]
      have hc1 := AlgEquiv.restrictNormal_commutes (main_conclusion_under_induction K L p) F x
      change (((main_conclusion_under_induction K L p).restrictNormal F x : F) : L) = (x : L)
      change algebraMap F L ((main_conclusion_under_induction K L p).restrictNormal F x) = _
      rw [hc1]
      exact (IntermediateField.mem_fixedField_iff G' _).mp x.2 _ hmem
    rw [h1] at hres
    have : (Q.under (𝓞 F)).IsMaximal := by infer_instance
    have hQF : (Q.under (𝓞 F)).under (𝓞 K) = p := by rw [Ideal.under_under, hQp]
    have in_tsch_eval : main_conclusion_under_induction K F p = 1 := by
      have h2 := arith_frob_eq_frobenius h_intro_15 (Q.under (𝓞 F))
        (inertia_trivial_unramified_artin_l_frobenius h_no_ramification_3 _ hQF) 1 hres
      rwa [hQF] at h2
    obtain ⟨P, prime_annihilator_max, hPp, h_find_spec_3⟩ := maximal_ideal_splitting_galois h_intro_15 hp h_no_ramification_3 in_tsch_eval
    refine ⟨P, Ring.ne_bot_of_isMaximal_of_not_isField prime_annihilator_max (RingOfIntegers.not_isField F), ?_, h_find_spec_3⟩
    rw [Ideal.isCoprime_iff_sup_eq]
    by_contra hc'
    have hle : m'.map (algebraMap (𝓞 K) (𝓞 F)) ≤ P :=
      calc m'.map (algebraMap (𝓞 K) (𝓞 F)) ≤ P ⊔ m'.map (algebraMap (𝓞 K) (𝓞 F)) := le_sup_right
        _ = P := (prime_annihilator_max.eq_of_le hc' le_sup_left).symm
    rw [Ideal.map_le_iff_le_comap] at hle
    apply key m' pm_intertwining
    rw [← hPp]
    exact hle
  omega

end

end artin_l_frobenius

end invariant_function_structure
