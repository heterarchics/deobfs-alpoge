import Mathlib
import Proofs.hecke_character_lseries
import Proofs.height_one_rh_property
import Proofs.artin_l_function_characters
import Proofs.hecke_frobenius_ideals
import Proofs.unramified_frobenius_abelian
import Proofs.frobenius_generates_galois
import Proofs.cyclic_group_character
import Proofs.conductor_degree_bound
import Proofs.character_descend_fixed_field
import Proofs.frobenius_inertia_restriction
import Proofs.inertia_frobenius_character
import Proofs.ramification_different_ideal

namespace invariant_function_structure.hecke_characters_and_lseries

open NumberField NumberField.InfinitePlace Complex

noncomputable section

variable {K K' : Type} [Field K] [NumberField K] [Field K'] [NumberField K'] [Algebra K K']
  [IsGalois K K']

theorem character_equality_from_agreement (hr : Artin_from_Hecke) (hab : ∀ a b : Gal(K'/K), a * b = b * a)
    (χ χ' : Gal(K'/K) →* ℂˣ) (a : Ideal (𝓞 K)) (ha : a ≠ ⊥)
    (h : ∀ p : Ideal (𝓞 K), p.IsMaximal → ¬ a ≤ p →
      (smooth_sum_bound_property.choose_artin_l_function hr χ).toFun p = (smooth_sum_bound_property.choose_artin_l_function hr χ').toFun p) :
    χ = χ' := by
  classical
  set ψ : Gal(K'/K) →* ℂˣ := χ * χ'⁻¹ with h_cod_restrict
  have key : ∀ p : Ideal (𝓞 K), p.IsMaximal → ¬ a ≤ p → ¬ artin_l_frobenius.has_ramification_above K K' p →
      ψ (artin_l_frobenius.up_one_order_equiv K K' p) = 1 := by
    intro p hp hap h_diff_det_hyp
    obtain ⟨Q, h_witness_exists_2, hQl⟩ := Ideal.exists_maximal_ideal_liesOver_of_isIntegral (S := 𝓞 K') p
    have hQ : Q.under (𝓞 K) = p := hQl.over.symm
    have hσ := artin_l_frobenius.unramified_frobenius_is_arith_frob hab hp h_diff_det_hyp Q hQ
    have opaque_X_property_from_group_data := artin_l_frobenius.inertia_trivial_unramified_artin_l_frobenius h_diff_det_hyp Q hQ
    have e1 := (hr K K' χ).choose_spec.1 Q (artin_l_frobenius.up_one_order_equiv K K' p) hσ
    have e2 := (hr K K' χ').choose_spec.1 Q (artin_l_frobenius.up_one_order_equiv K K' p) hσ
    have hh := h p hp hap
    change (hr K K' χ).choose.toFun p = (hr K K' χ').choose.toFun p at hh
    rw [hQ] at e1 e2
    rw [e1, e2] at hh
    have triv : ∀ φ : Gal(K'/K) →* ℂˣ, ∀ g ∈ Q.inertia Gal(K'/K), φ g = 1 := by
      intro φ g hg
      rw [opaque_X_property_from_group_data] at hg
      rw [Subgroup.mem_bot.mp hg, map_one]
    rw [ite_eq_left_iff.mpr fun hn => absurd (triv χ) hn,
      ite_eq_left_iff.mpr fun hn => absurd (triv χ') hn] at hh
    have hχ : χ (artin_l_frobenius.up_one_order_equiv K K' p) = χ' (artin_l_frobenius.up_one_order_equiv K K' p) := Units.ext hh
    rw [h_cod_restrict, MonoidHom.mul_apply, MonoidHom.inv_apply, hχ, mul_inv_cancel]
  set S := (smooth_sum_bound_property.ramified_primes_finite_artin_l_function_frobenius (K := K) (L := K')).toFinset with hS
  set m : Ideal (𝓞 K) := a * ∏ v ∈ S, v.asIdeal with h_m_def
  have hm : m ≠ ⊥ := by
    rw [h_m_def, Ne, Ideal.mul_eq_bot, not_or]
    refine ⟨ha, ?_⟩
    rw [← Submodule.zero_eq_bot]
    exact Finset.prod_ne_zero_iff.mpr fun v _ => by rw [Submodule.zero_eq_bot]; exact v.ne_bot
  have good : ∀ p : Ideal (𝓞 K), p.IsMaximal → IsCoprime p m →
      ¬ a ≤ p ∧ ¬ artin_l_frobenius.has_ramification_above K K' p := by
    intro p hp hcop
    rw [Ideal.isCoprime_iff_sup_eq] at hcop
    have hmp : ¬ m ≤ p := by
      intro hle
      rw [sup_eq_left.mpr hle] at hcop
      exact hp.ne_top hcop
    refine ⟨fun hap => hmp (le_trans Ideal.mul_le_left hap), fun h_diff_det_hyp => hmp ?_⟩
    have hpb : p ≠ ⊥ := Ideal.IsMaximal.ne_bot_of_isIntegral_int p
    let v : IsDedekindDomain.HeightOneSpectrum (𝓞 K) := ⟨p, hp.isPrime, hpb⟩
    have boolean_component_weight : v ∈ S := by
      rw [hS, Set.Finite.mem_toFinset]
      intro Q h_witness_exists_2 hQ
      have := h_witness_exists_2
      change Q.under (𝓞 K) = p at hQ
      have hr' := h_diff_det_hyp
      rw [← hQ] at hr'
      exact (artin_l_frobenius.galois_character_descend.inertia_nontrivial_iff_split Q).mp hr'
    refine le_trans Ideal.mul_le_right (le_trans Ideal.prod_le_inf ?_)
    exact Finset.inf_le (f := fun v : IsDedekindDomain.HeightOneSpectrum (𝓞 K) => v.asIdeal) boolean_component_weight
  have hc : IsCyclic Gal(↥(artin_l_frobenius.galois_character_descend.fixed_field_of_character_galois_character_descend ψ)/K) :=
    artin_l_frobenius.injective_char_implies_cyclic _ (artin_l_frobenius.galois_character_descend.descended_character_injective ψ)
  have nonvanishing_persists_on_closed_ball_valuation_transfer_conjugat := artin_l_frobenius.frobenius_elements_generate_galois_group artin_l_frobenius.conductor_degree_bound_base_case hc m hm
  have existence_of_differentiable_determinant_function : ∀ g : Gal(↥(artin_l_frobenius.galois_character_descend.fixed_field_of_character_galois_character_descend ψ)/K), artin_l_frobenius.galois_character_descend.character_descend_to_fixed_field ψ g = 1 := by
    intro g
    have hg : g ∈ Subgroup.closure {g : Gal(↥(artin_l_frobenius.galois_character_descend.fixed_field_of_character_galois_character_descend ψ)/K) | ∃ p : Ideal (𝓞 K),
        p.IsMaximal ∧ ¬ artin_l_frobenius.has_ramification_above K (artin_l_frobenius.galois_character_descend.fixed_field_of_character_galois_character_descend ψ) p ∧ IsCoprime p m ∧
        artin_l_frobenius.up_one_order_equiv K (artin_l_frobenius.galois_character_descend.fixed_field_of_character_galois_character_descend ψ) p = g} := by
      rw [nonvanishing_persists_on_closed_ball_valuation_transfer_conjugat]; exact Subgroup.mem_top g
    have hle : Subgroup.closure {g : Gal(↥(artin_l_frobenius.galois_character_descend.fixed_field_of_character_galois_character_descend ψ)/K) | ∃ p : Ideal (𝓞 K),
        p.IsMaximal ∧ ¬ artin_l_frobenius.has_ramification_above K (artin_l_frobenius.galois_character_descend.fixed_field_of_character_galois_character_descend ψ) p ∧ IsCoprime p m ∧
        artin_l_frobenius.up_one_order_equiv K (artin_l_frobenius.galois_character_descend.fixed_field_of_character_galois_character_descend ψ) p = g} ≤ (artin_l_frobenius.galois_character_descend.character_descend_to_fixed_field ψ).ker := by
      rw [Subgroup.closure_le]
      rintro _ ⟨p, hp, h_mem_cond, hcop, rfl⟩
      obtain ⟨hap, h_diff_det_hyp⟩ := good p hp hcop
      obtain ⟨Q, h_witness_exists_2, hQl⟩ := Ideal.exists_maximal_ideal_liesOver_of_isIntegral (S := 𝓞 K') p
      have hQ : Q.under (𝓞 K) = p := hQl.over.symm
      have hσ := artin_l_frobenius.unramified_frobenius_is_arith_frob hab hp h_diff_det_hyp Q hQ
      have hτ := artin_l_frobenius.galois_character_descend.arithFrob_preserved_under_restriction (artin_l_frobenius.galois_character_descend.fixed_field_of_character_galois_character_descend ψ) hσ
      have hQF : (Q.under (𝓞 (artin_l_frobenius.galois_character_descend.fixed_field_of_character_galois_character_descend ψ))).under (𝓞 K) = p := by
        rw [Ideal.under_under]; exact hQ
      rw [← hQF] at h_mem_cond
      have e := artin_l_frobenius.galois_character_descend.character_frobenius_identity (artin_l_frobenius.galois_character_descend.character_descend_to_fixed_field ψ) h_mem_cond hτ
      rw [hQF] at e
      rw [SetLike.mem_coe, MonoidHom.mem_ker, e, artin_l_frobenius.galois_character_descend.descended_character_compatibility]
      exact key p hp hap h_diff_det_hyp
    exact hle hg
  have hψ : ψ = 1 := by
    ext1 σ
    rw [MonoidHom.one_apply, ← artin_l_frobenius.galois_character_descend.descended_character_compatibility ψ σ]
    exact existence_of_differentiable_determinant_function _
  ext1 σ
  have := DFunLike.congr_fun hψ σ
  rw [h_cod_restrict, MonoidHom.mul_apply, MonoidHom.inv_apply, MonoidHom.one_apply] at this
  exact mul_inv_eq_one.mp this

end

end invariant_function_structure.hecke_characters_and_lseries
