import Proofs.valuation_determinant_bounds

noncomputable section

namespace bounded_height_framework.scheme_height_bounds.Loc

open Module reduced_basis_valuation Val
open scoped NNReal Classical

theorem local_result_prop_13 : local_prop_six_hypothesis_implication := by
  intro T hb hI _ h1 L Ω F _ _ _ _ _ _ t₀ hB hg X b S M hM hS E hE A hA φ hφ ha g hg'
  have hC := T.extended_scheme_structure_instance.def_X
  have interleaved_element_construction := hb L Ω F t₀ hB X b S M hM.pre
  choose! a a1 a2 using ha
  choose! d d1 d2 using h1 L Ω F t₀ hB hg X b S M hM hS 30 (by norm_num) E hE
  choose ρ r1 u u1 v v1 r2 using fun β => (T.loc.split L Ω F t₀ hB X b S M hM.pre β).2 _ (((interleaved_element_construction 30).1 g).mp hg' β)
  have a3 : ∀ β ∈ E, a β ∈ bounded_degree_set X b.1 2 := fun β h => (interleaved_element_construction 2).2.2.1 (span_monotone_localization_main_results (fun _ h => element_in_span_localization_main_results (hA h)) (a1 β h))
  have m1 : ∑ β ∈ E, ρ β • (a β * d β) ∈ bounded_hull (weight_function_sieve_bilinear_intersection_axioms b.1) (cross_product_finset A (bounded_degree_set X b.1 30)) := weighted_sum_linearity _ _ fun β h =>
    negative_part_smul (r1 β) (linear_map_preserves_span_localization_main_results (.mulRight Ω (d β)) (fun a h' => element_in_span_localization_main_results (by exact ⟨a, h', _, d1 β h, rfl⟩)) (a1 β h))
  refine ⟨φ * g - ∑ β ∈ E, ρ β • (a β * d β), (interleaved_element_construction 32).2.2.1 ?_, fun β hβ => ?_, by simpa using m1⟩
  · rw [sub_eq_add_neg, ← neg_one_smul Ω (_ : F)]
    refine construction_additive (element_in_span_localization_main_results ((interleaved_element_construction 2).2.2.2 30 ⟨φ, hφ, g, hg', rfl⟩)) (negative_part_smul (by simp) (span_monotone_localization_main_results ?_ m1))
    rintro _ ⟨x, hx, y, hy, rfl⟩
    exact element_in_span_localization_main_results ((interleaved_element_construction 2).2.2.2 30 ⟨x, hA hx, y, hy, rfl⟩)
  obtain ⟨-, ring_int_embedding, aeval_ring_hom_transcendence_composite_result, j_cusp_form_discriminant_decay, -, h_main_implication, -⟩ := hI L Ω F t₀ hB X b S M hM.pre β
  have ceiling_quotient_formula := Finset.sum_induction _ (par_span_condition M β) aeval_ring_hom_transcendence_composite_result ring_int_embedding fun γ (h : γ ∈ E) =>
    j_cusp_form_discriminant_decay _ (h_main_implication (-ρ γ) (by simpa using r1 γ) _ (((interleaved_element_construction 2).1 _).mp (a3 γ h) β)) _ (d2 γ h β hβ)
  convert aeval_ring_hom_transcendence_composite_result _ _ (aeval_ring_hom_transcendence_composite_result _ _ (j_cusp_form_discriminant_decay _ (((interleaved_element_construction 30).1 g).mp hg' β) _ (a2 β hβ))
    (j_cusp_form_discriminant_decay _ (((interleaved_element_construction 2).1 _).mp (a3 β hβ) β) _ ⟨_, u1 β, _, v1 β, rfl⟩)) ceiling_quotient_formula using 1
  simp only [mul_sub, Finset.sum_sub_distrib, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq, if_pos hβ, sub_mul,
    Finset.sum_mul, map_neg, neg_mul, Finset.sum_neg_distrib, Algebra.smul_def]
  rw [Finset.sum_congr rfl fun γ _ => show algebraMap Ω F (ρ γ) * (a γ * d γ) * M.gen X β ^ 32 =
    algebraMap Ω F (ρ γ) * (a γ * M.gen X β ^ 2) * (d γ * M.gen X β ^ 30) by ring]
  linear_combination a β * M.gen X β ^ 2 * r2 β

end bounded_height_framework.scheme_height_bounds.Loc
