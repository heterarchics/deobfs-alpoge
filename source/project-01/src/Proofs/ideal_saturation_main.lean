import Proofs.diophantine_axiom_framework
import Proofs.linear_indep_specialization

set_option autoImplicit false

open MvPolynomial

namespace ideal_saturation_main_theorems

theorem implies_main_statement_ideal_saturation_main_theorems : diophantine_full_statement_extends_hypotheses → fraction_ring_transfer := by
  intro full_closure_structure_instance s N n d a b A E _ _ _ _ _ _ F mu
  obtain ⟨⟨e, -, he⟩, tb⟩ := full_closure_structure_instance.logHeight_sum_bound s N d
  have prod_type_decidable : ∀ (L : Type) [Field L] (φ : A →+* L), logHeight_sum_bound d (map φ F) = span_2 φ (logHeight_sum_bound d F) := fun L _ φ => funext fun β =>
    MvPolynomial.ext _ _ fun α => by rw [he, span_2, coeff_map, coeff_map, he]
  have ms := (full_closure_structure_instance.matrix_substitution_polynomial s N A F).2.2.2.2.2.1
  have dt : ∀ (L : Type) [Field L] (φ : A →+* L) I, (jacobian_coefficient_matrix I (map φ F)).det = φ (jacobian_coefficient_matrix I F).det := fun L _ φ I => by
    rw [(ms L φ).2.2.1, φ.map_det]
    rfl
  obtain ⟨u₁, n₁, h₁⟩ := p_adic_quotient_completion.alternant_sum F (fun π : Equiv.Perm (Fin (s + 1)) => Prod.map π id) fun π => Equiv.Perm.sign π
  obtain ⟨sum_problem_instance_parameters, n₂, h₂⟩ := p_adic_quotient_completion.lifts_to_property E (logHeight_sum_bound d F)
  obtain ⟨u₃, n₃, h₃⟩ := full_closure_structure_instance.h_base_change_prop N n d a b A E _ (logHeight_sum_bound d F) (tb A F mu).1
  refine ⟨u₁ * sum_problem_instance_parameters * u₃, mul_ne_zero (mul_ne_zero n₁ n₂) n₃, fun L _ φ u0 h => ?_⟩
  rw [map_mul, map_mul, mul_ne_zero_iff, mul_ne_zero_iff] at u0
  have r := h.rank
  have c := h.nice
  rw [prod_type_decidable] at r c
  refine ⟨h.pos, (map_ne_zero_iff _ (map_injective _ (IsFractionRing.injective A E))).2 fun z => h.ne (by rw [z, map_zero]),
    (ms E _).2.2.2.2 d mu, h₁ L φ u0.1.1 h.alt E _, ?_, ?_, h.trans.imp fun I hI => ?_⟩
  · rw [prod_type_decidable]
    exact (h₂ L φ u0.1.2).trans r
  · rw [prod_type_decidable]
    exact h₃ L φ u0.2 c
  · rw [dt] at hI ⊢
    exact (map_ne_zero_iff _ (IsFractionRing.injective A E)).2 fun z => hI (by rw [z, map_zero])

end ideal_saturation_main_theorems
