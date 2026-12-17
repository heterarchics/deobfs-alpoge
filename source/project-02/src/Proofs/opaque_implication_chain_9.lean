import Proofs.norm_bound_approximation
import Proofs.valuation_subring_comap_2

noncomputable section

namespace bounded_height_framework.scheme_height_bounds.extended_scheme_cofinal_bounds

open Module reduced_basis_valuation IntermediateField main_theorems_and_valuation_conditions
open scoped NNReal Classical Matrix

theorem trivial_implication : implication_chain_seven_hypotheses_to_conclusion_d := by
  intro k valuation_extension_property_via_adjoin product_gaussian_measure hT hB hN hG L Ω K _ _ _ _ _ t x hb hK A A' hA r κ ν P G D full_reduction_construction admissible_degree_instances h B z hI hn ε e M hε he hM
  have := hK.closed
  have extended_model := k.local_existence_main hb
  obtain ⟨⟨m, hm⟩, -, hm'⟩ := hT L Ω t hb _ ν h.combined_axioms ε hε
  have hg := hG L Ω K t x hb hK A A' hA r κ ν P G D full_reduction_construction admissible_degree_instances h ε e m M he hm hM
  have hf : bilinear_form_nonneg_extended_scheme_cofinal_bounds L Ω B (ef K t) := by
    rw [ef, mk_word, dif_pos ⟨1, by simp, one_ne_zero⟩]
    exact hI.effective_hilbert_nullstellensatz_char_zero_reduction_valuation _
  have top : ∀ N, B N (M (.last _) - D) = B N (full_reduction_construction - admissible_degree_instances) := fun N =>
    (valuation_extension_property_via_adjoin.T_r_determine_point L Ω K t x hb hK B hI N _).1 _ 1 one_ne_zero fun V hV => by
      obtain ⟨b, hV⟩ := (valuation_extension_property_via_adjoin.under L Ω t hb K V).1.1 hV
      obtain ⟨u, hu⟩ := (product_gaussian_measure K V).1 (full_reduction_construction - admissible_degree_instances)
      exact ⟨u, ((hg b V hV).1 u).2 hu, by rwa [one_mul]⟩
  have two : ∀ (i : Fin (r + 1)) N, bilinear_form_nonneg_extended_scheme_cofinal_bounds L Ω B N → borel_step (Ω := Ω) ν ε i * B N (ef K t) ≤ B N (M i.castSucc - D) ∧
      B N (M i.castSucc - D) ≤ borel_step (Ω := Ω) ν ε i * B N (ef K t) + B N admissible_degree_instances := fun i N hN => by
    obtain ⟨h0, h1, h2⟩ := hm' m hm i
    have e1 : (fun b => -neg_log (b.1 (m b i i)⁻¹)) = (-1 : ℝ) • fun b : ring_hom_data L t => -neg_log (b.1 (m b i i)) :=
      funext fun b => by simp [valuation_inv_reduced_basis_valuation]
    have p1 := hB L Ω K t x hb hK B N _ (fun b => m b i i) hN h0 h1 fun b V hV u hu => ((hg b V hV).2.1 i u).1 hu
    have p2 := hB L Ω K t x hb hK B N _ (fun b => (m b i i)⁻¹) hN (fun b => inv_ne_zero (h0 b))
      (e1 ▸ extended_model.map₂ (fun u _ => (-1 : ℝ) * u) _ _ (by simp) h1 h1) fun b V hV u hu => ((hg b V hV).2.1 i u).2 hu
    rw [e1, extended_model.integral_axioms_2.smul _ _ h1, map_sub] at p2
    rw [h2] at p1 p2
    exact ⟨p1, by linarith⟩
  have threshold_bound_height_bound_thue_siegel : ∀ i : Fin (r + 1), B (ef K t) (M i.castSucc - D) = 0 := fun i => by
    have := two i _ hf
    rw [hn.d_dx2, hn.main_upper_bound_expression] at this
    linarith [this.1, this.2]
  refine ⟨by rw [top, map_sub, hn.matrix_factorization_inductive, sub_zero], by rw [top, map_sub, hn.main_upper_bound_expression, sub_zero], fun i => ⟨?_, threshold_bound_height_bound_thue_siegel i⟩,
    fun a ha ha' => ?_⟩
  · have := two i _ hn.h_bilinear_nonneg_2
    rw [hn.matrix_factorization_inductive, hI.symm full_reduction_construction (ef K t)] at this
    linarith [this.1, this.2]
  have low : ∀ i : Fin r, B (M i.castSucc.castSucc - D) (M i.castSucc.castSucc - D) = 0 := fun i => by
    rw [(valuation_extension_property_via_adjoin.T_r_determine_point L Ω K t x hb hK B hI _ _).2 _ (hm' m hm i.castSucc).2.1 fun b =>
      ⟨_, (neg_neg _).symm, fun V hV => (hg b V hV).2.2 a ha (fun e => ha' b e V hV) i⟩, hI.symm, threshold_bound_height_bound_thue_siegel, mul_zero]
  obtain ⟨n1, shift_two_2⟩ := hN L Ω K t x hb hK B hI _ r G e M hM
  have t1 : B (M (.last _) - D) (M (.last _) - D) = B full_reduction_construction full_reduction_construction + B admissible_degree_instances admissible_degree_instances := by
    rw [top, hI.symm, top]
    simp only [map_sub, LinearMap.sub_apply, hn.matrix_factorization_inductive, hI.symm admissible_degree_instances full_reduction_construction]
    ring
  have t2 : B (M (.last _)) admissible_degree_instances = -B admissible_degree_instances admissible_degree_instances := by
    have := top admissible_degree_instances
    rw [map_sub, map_sub, hI.symm admissible_degree_instances D, hI.symm admissible_degree_instances full_reduction_construction, hn.polynomial_automorphism_dynamics, hn.matrix_factorization_inductive, hI.symm admissible_degree_instances (M _)] at this
    linarith
  have a2 := (two (.last r) _ shift_two_2).1
  have a1 := (two (.last r) _ n1).2
  have a0 := (two (.last r) _ hn.h_bilinear_nonneg_3).2
  have a3 := threshold_bound_height_bound_thue_siegel (.last r)
  rw [hI.symm, LinearMap.map_sub₂] at a3
  rw [LinearMap.map_add₂, LinearMap.map_add₂] at a2
  rw [Fin.sum_univ_castSucc, Fin.sum_univ_castSucc, Finset.sum_eq_zero fun i _ => low i, t1, LinearMap.map_sub₂]
  rw [hn.polynomial_automorphism_dynamics, ← sub_eq_zero.1 a3] at a0
  linarith [hn.commutation_relation_with_lifting]

end bounded_height_framework.scheme_height_bounds.extended_scheme_cofinal_bounds
