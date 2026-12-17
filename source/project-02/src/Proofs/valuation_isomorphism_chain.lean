import Proofs.valuation_chart_existence
import Proofs.valuation_scaling_properties

noncomputable section

namespace bounded_height_framework.reduced_basis_valuation.valuation_chart_existence

open Module
open scoped NNReal Classical

theorem valuation_isomorphism_implication_chain : setup_skeleton_isomorphism_implies_action_condition := by
  intro G K hF hR L Ω F _ _ _ _ _ _ t hB X b S M hM S' M' hM' j h1 h2 π hπ
  have hm := K.move L Ω F t hB X b S' M' hM' F j h1
  rw [show b.1.comap j.τ.toRingHom = b.1 from Valuation.ext h2] at hm
  obtain ⟨I, choice_I2_lower_bound, choice_alpha_exponential_bound, e, he, upper_half_digit⟩ := hF L Ω F t hB X b S M hM S' _ hm π fun i => Valuation.ext (hπ i)
  have r := hR L Ω F t hB X b S M hM S' _ hm e upper_half_digit
  refine ⟨I, choice_I2_lower_bound, choice_alpha_exponential_bound, ?_⟩
  rw [← he]
  refine ⟨fun β => (r β).2.1, fun x β => (r β).1 x, fun β => Eq.trans ?_ (r β).2.2, e.bijective,
    fun β f hf => ((upper_half_digit β).2 f hf).1⟩
  exact congrArg (fun a => neg_log (M'.v _ a)) (j.σ.apply_symm_apply _).symm

end bounded_height_framework.reduced_basis_valuation.valuation_chart_existence
