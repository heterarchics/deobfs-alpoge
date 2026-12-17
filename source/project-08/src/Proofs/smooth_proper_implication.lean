import Proofs.field_valuation_structure

noncomputable section

namespace bounded_height_framework.smooth_proper_integral_curve

open height_bound_conjectures_2

theorem cyclotomic_and_scalar_extension : herbrand_valuation_lifts_implies_curve_axiom := by
  intro hFG factorization_eq intro_hypothesis_6 hR F _ _ C
  have h_le_hi : purely_transcendental F C.field := ⟨(factorization_eq F C).1, intro_hypothesis_6 F C⟩
  have h_bound_59 : C.triple_from_pair = intermediate_submodule_field_extension_valuation F C.field := by
    obtain ⟨e, he⟩ := (factorization_eq F C).2
    have hx : ∀ x : C.X,
        kaehler_submodule_span_bounded_height_framework F (stalk_subring_function_field x : Set C.field) = kaehler_submodule_span_bounded_height_framework F ((e x).1 : Set C.field) := by
      intro x
      rw [← (he x).1]
      rfl
    simp only [triple_from_pair, intermediate_submodule_field_extension_valuation, hx]
    rw [e.iInf_comp
      (g := fun W : {W : ValuationSubring C.field // Over F W} => kaehler_submodule_span_bounded_height_framework F (W.1 : Set C.field))]
    rw [iInf_subtype']
  refine ⟨h_le_hi, h_bound_59, ?_, hR F C⟩
  exact ((hFG F C.field).1 C.complexity_degree).2 ⟨h_le_hi, by rw [complexity_degree, h_bound_59]⟩

end bounded_height_framework.smooth_proper_integral_curve
