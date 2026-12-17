import Proofs.norm_bound_approximation
import Proofs.valuation_subring_comap_2

noncomputable section

namespace bounded_height_framework.scheme_height_bounds.extended_scheme_cofinal_bounds

open Module reduced_basis_valuation IntermediateField main_theorems_and_valuation_conditions
open scoped NNReal Classical Matrix

theorem bilinear_form_transfer {L Ω K : Type} [Field L] [Field Ω] [Field K] [Algebra L Ω] [Algebra Ω K] {t : Ω} {x : K}
    {B : lattice_integral_closure K →ₗ[ℚ] lattice_integral_closure K →ₗ[ℚ] ℝ} (hI : bilinear_form_axioms L t x B) {ι : Type} [Fintype ι] {s : ι → K} (hs : s ≠ 0) :
    bilinear_form_nonneg_extended_scheme_cofinal_bounds L Ω B (mk_word s) := by
  obtain ⟨i, hi⟩ := Function.ne_iff.1 hs
  rw [mk_word, dif_pos ⟨s i, by simp, hi⟩]
  exact hI.effective_hilbert_nullstellensatz_char_zero_reduction_valuation _

theorem implication_chain_e_result : multidegree_valuation := by
  intro k valuation_extension_property_via_adjoin product_gaussian_measure pointwise_eq_of_set_family sigma_fst_is_nat_fn hT hG hN hF hS L Ω K _ _ _ _ _ t x hb hK A A' hA r κ ν P G D full_reduction_construction admissible_degree_instances h B z hI hn hst
  obtain ⟨a, ha0, ha⟩ := h.flat
  obtain ⟨ε, hε, hg⟩ := hG L Ω t hb r ν P a h.combined_axioms ha0
  obtain ⟨homogeneous_submodule_as_span, hfl⟩ := hF L Ω K t x hb hK A A' hA r κ ν P G D full_reduction_construction admissible_degree_instances h
  obtain ⟨e, he⟩ := hfl ε hε
  obtain ⟨e', coroot_commutes_with_other_e⟩ := hfl 1 (by simp)
  obtain ⟨M, hM⟩ := pointwise_eq_of_set_family L Ω K t x hb hK _ _ G e homogeneous_submodule_as_span
  obtain ⟨M', hM'⟩ := pointwise_eq_of_set_family L Ω K t x hb hK _ _ G e' homogeneous_submodule_as_span
  obtain ⟨p1, p2, two_pow_le_ack_three, pow_four_le_two_pow⟩ := hS L Ω K t x hb hK A A' hA r κ ν P G D full_reduction_construction admissible_degree_instances h B z hI hn ε e M hε he hM
  obtain ⟨q_bracket_bound, pm_identity, ev_negation_identity, -⟩ := hS L Ω K t x hb hK A A' hA r κ ν P G D full_reduction_construction admissible_degree_instances h B z hI hn 1 e' M' (by simp) coroot_commutes_with_other_e hM'
  have s1 := (hT L Ω t hb _ ν h.combined_axioms ε hε).2.1
  have s2 := (hT L Ω t hb _ ν h.combined_axioms 1 (by simp)).2.1
  set δ := volume_of_submodule ν (⊤ : Submodule Ω (Fin (r + 1) → Ω))
  have hδ : 0 ≤ δ := s2 ▸ Finset.sum_nonneg fun i _ => hst i
  have hf : bilinear_form_nonneg_extended_scheme_cofinal_bounds L Ω B (ef K t) := bilinear_form_transfer hI (Function.ne_iff.2 ⟨0, by simp⟩)
  have fL := hn.fL
  have bounded_element_submodule := hn.bounded_element_submodule
  refine le_of_forall_pos_le_add fun η hη => ?_
  obtain ⟨q, integral_valued_implies_bounded_denominator, norm_inv_two_rat_le_one⟩ := exists_rat_btwn (lt_add_of_pos_right δ (div_pos hη fL))
  have zero_character_bounded_denominator : (0 : ℝ) < q := hδ.trans_lt integral_valued_implies_bounded_denominator
  have ev : ∀ N, B (full_reduction_construction + q • ef K t) N = B full_reduction_construction N + q * B (ef K t) N := fun N => by
    simp [Rat.smul_def]
  have HH : B (full_reduction_construction + q • ef K t) (full_reduction_construction + q • ef K t) = B full_reduction_construction full_reduction_construction + 2 * q * B (ef K t) full_reduction_construction := by
    rw [ev, hI.symm full_reduction_construction, hI.symm (ef K t) (_ + _), ev, ev, hn.d_dx2, hI.symm full_reduction_construction (ef K t)]
    ring
  have Hc : B (full_reduction_construction + q • ef K t) (∑ i, (M i - D)) = B full_reduction_construction full_reduction_construction + (q + δ) * B (ef K t) full_reduction_construction := by
    rw [map_sum, Fin.sum_univ_castSucc, ev, p1, p2, ← s1, add_mul, Finset.sum_mul,
      Finset.sum_congr rfl fun i _ => by rw [ev, (two_pow_le_ack_three i).1, (two_pow_le_ack_three i).2, mul_zero, add_zero]]
    ring
  have hH : 0 < B full_reduction_construction full_reduction_construction + 2 * q * B (ef K t) full_reduction_construction := by positivity
  have key := sigma_fst_is_nat_fn L Ω K t x hb hK B hI _ _ G e e' M M' D (full_reduction_construction + q • ef K t) hM hM'.1 (fun i => ?_) (fun N hN' => ?_)
    (HH ▸ hH) (hN L Ω K t x hb hK A A' hA r κ ν P G D full_reduction_construction admissible_degree_instances h)
  · rw [HH, Hc] at key
    have ceiling_quotient_formula : (B full_reduction_construction full_reduction_construction + (q + δ) * B (ef K t) full_reduction_construction) ^ 2 ≤ (B full_reduction_construction full_reduction_construction + 2 * q * B (ef K t) full_reduction_construction) ^ 2 :=
      pow_le_pow_left₀ (by positivity) (by nlinarith) 2
    have degree_formula_local_embedding_approximation := pow_four_le_two_pow a hg ha
    have unit_shift_lemma : 3 * ∑ i, B (M i - D) (M i - D) ≤ B full_reduction_construction full_reduction_construction + 2 * q * B (ef K t) full_reduction_construction :=
      le_of_mul_le_mul_right (by nlinarith) hH
    have pair_four_eq_neg_2 := mul_lt_mul_of_pos_right norm_inv_two_rat_le_one fL
    rw [add_mul, div_mul_cancel₀ _ fL.ne'] at pair_four_eq_neg_2
    linarith
  · rw [ev]
    refine Fin.lastCases ?_ (fun i => ?_) i
    · rw [q_bracket_bound, pm_identity]
      positivity
    · rw [(ev_negation_identity i).1, (ev_negation_identity i).2, mul_zero, add_zero]
      exact mul_nonneg (hst i) fL.le
  · rw [ev]
    exact add_nonneg (hn.h_bilinear_nonneg_2 N hN') (mul_nonneg zero_character_bounded_denominator.le (hf N hN'))

end bounded_height_framework.scheme_height_bounds.extended_scheme_cofinal_bounds
