import Proofs.valuation_finitary_sum_properties
import Proofs.integral_point_characterization
import Proofs.frame_derivative_root
import Proofs.valuation_residue_approximation

namespace bounded_height_framework.reduced_basis_valuation.counting_bound_axioms

open Module Polynomial IntermediateField
open scoped NNReal Classical

theorem perturbation_implies_main : perturbation_property_chain := by
  intro hC hG hK h_module_ext L Ω F _ _ _ _ _ _ b S V hb hV f hf g hg
  have k := hK L Ω F b S V hb hV
  have ch := h_module_ext L Ω F b S V hb hV f hf
  have hf' : solution_completeness b V.v f⁻¹ := fun w => by
    rw [← hf w]
    exact ⟨fun h => by simpa using ((hG L Ω F b hb w _).2 h).2.1, fun h => ((hG L Ω F b hb w _).2 h).2.1⟩
  have ch' := h_module_ext L Ω F b S V hb hV _ hf'
  have pair_zero_eq_encode_decode_state : f ≠ 0 := by simpa using ch.frame_element_membership 0
  have u1 : ∀ i, V.v i f = 1 := fun i => ((hG L Ω F b hb _ _).2 (ch.val_ev_dominated_by_const i)).1
  obtain ⟨n, hn⟩ := valuation_divisibility_bound_valuation_residue_field_approximation hC (inv_ne_zero pair_zero_eq_encode_decode_state) (a := g) (by simpa using hg.1)
  obtain ⟨R, hR⟩ := ch.ring
  obtain ⟨R', hR'⟩ := ch'.ring
  refine ⟨n + 1, fun ν => ?_⟩
  have g1 : card_le_pow_self Ω ν * g ∈ V.A Ω f := hR.le (R.mul_mem (hR.ge (ch.const _ (hb.sum_log_terms_bounded ν))) (hR.ge hg))
  have g2 : card_le_pow_self Ω ν * g * f⁻¹ ^ n ∈ V.A Ω f⁻¹ := by
    rw [mul_assoc]
    exact hR'.le (R'.mul_mem (hR'.ge (ch'.const _ (hb.sum_log_terms_bounded ν))) (hR'.ge ⟨hn, fun i => by simpa [u1] using hg.2 i⟩))
  generalize card_le_pow_self Ω ν * g = h at g1 g2
  have s1 : f ^ (n + 1) + h ∈ V.A Ω f := hR.le (R.add_mem (R.pow_mem (hR.ge ch.self) _) (hR.ge g1))
  have m_theorem : ∀ β, V.is_wth_power_form (f ^ (n + 1) + h) β ↔ V.is_wth_power_form f β := fun β => by
    have h2 := ch'.reg _ g2 β
    unfold valuation_reduction_data_reduced_basis_valuation.is_wth_power_form at h2 ⊢
    rw [hV.cast_zmod_mul _ _ _ (g1.2 _) (by simp [u1]), hV.red_pow_nat (by simp [u1]), hV.red_inv_val_eq_one (u1 _)] at h2
    rw [hV.cast_zmod_add _ _ _ (by simp [u1]) (g1.2 _), hV.red_pow_nat (u1 _).le]
    exact valuation_polynomial_criterion hC _ ((hV.red_ne_zero_iff_val_eq_one (u1 _).le).1 (u1 _)) n (ch.reg h g1 β) h2
  refine ⟨fun w => ⟨fun hw => (hf w).1 ?_, ?_⟩, fun x => valuation_polynomial_criterion hC x pair_zero_eq_encode_decode_state n (g1.1 x) (g2.1 x), m_theorem⟩
  · have he := fun c => (hw c).1
    have h1 := ((hG L Ω F b hb w _).1 he).1 hw
    have h2 : w f ≤ 1 := not_lt.1 fun h2 => by
      have h3 : w f⁻¹ ≤ 1 := by rw [map_inv₀]; exact (inv_lt_one_of_one_lt₀ h2).le
      have h4 : w ((f ^ (n + 1) + h) * f⁻¹ ^ n) ≤ 1 := by
        rw [map_mul, map_pow]; exact mul_le_one' h1.1 (pow_le_one₀ zero_le h3)
      refine h2.not_ge ?_
      convert w.map_sub_le h4 (ch'.val _ g2 w he h3).1 using 2
      rw [inv_pow]
      field_simp
      ring
    exact ((hG L Ω F b hb w _).1 he).2 ⟨h2, fun l hl => ((ch.val _ s1 w he h2).2 l hl).elim h1.2⟩
  · rintro ⟨i, rfl⟩
    refine (k.val_ev_dominated_by_const i _).2 ⟨s1.2 i, fun l hl => ?_⟩
    obtain ⟨P, hP⟩ := torsion_point_exponential hC ((k.val_ev_dominated_by_const i f).1 (ch.val_ev_dominated_by_const i)).2
    exact hP ((m_theorem ⟨i, P⟩).1 (by unfold valuation_reduction_data_reduced_basis_valuation.is_wth_power_form; rw [hl]; exact P.zero_algebraMap hC.trivial_on_base l))

end bounded_height_framework.reduced_basis_valuation.counting_bound_axioms
