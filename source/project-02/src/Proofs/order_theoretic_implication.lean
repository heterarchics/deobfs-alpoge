import Proofs.quadratic_form_valuation
import Proofs.bounded_submodule_norm
import Proofs.valuation_reduction_map_2

noncomputable section

namespace bounded_height_framework.scheme_height_bounds.integral_element_structure

open Module reduced_basis_valuation IntermediateField MvPolynomial
open scoped NNReal Classical Pointwise MonomialOrder

theorem main_result_256 : prop_order_nonvanishing := by
  intro ⟨_, hA⟩ hG hL hM L Ω K _ _ _ _ _ t x ht hx B hB W _ _ _ G D c ch hc A
  have := hx.closed
  obtain ⟨g1, g2⟩ := hG Ω K x hx W G
  rw [hc.span] at g1 g2
  obtain ⟨s, rfl⟩ := IsNoetherian.noetherian A
  induction s using Finset.induction_on with
  | empty => simp [hc.bot.1, norm_bot_eq_zero hA hx]
  | insert w s _ ih =>
  rw [Finset.coe_insert]
  by_cases hw : w ∈ Submodule.span K (s : Set W)
  · rwa [Submodule.span_insert_eq_span hw]
  rw [Submodule.span_insert, sup_comm]
  generalize Submodule.span K (s : Set W) = A at ih hw
  obtain ⟨M, hS⟩ := (hL L Ω K t x ht hx W G A w).1 hc.span hw
  obtain ⟨f, pair_zero_eq_encode_decode_state, f1⟩ := LinearMap.exists_extend_of_notMem (0 : A →ₗ[K] K) hw 1
  have spec_inclusion_localization : ∀ z ∈ A, f z = 0 := fun z hz => LinearMap.congr_fun pair_zero_eq_encode_decode_state ⟨z, hz⟩
  have tail_zero_implies_bounded : w ∈ A ⊔ K ∙ w := Submodule.mem_sup_right (Submodule.mem_span_singleton_self w)
  have dec : ∀ v ∈ A ⊔ K ∙ w, ∃ z ∈ A, v = f v • w + z := fun v frame_derivative_formula => by
    obtain ⟨z, hz, y, hy, rfl⟩ := Submodule.mem_sup.1 frame_derivative_formula
    obtain ⟨a, rfl⟩ := Submodule.mem_span_singleton.1 hy
    exact ⟨z, hz, by simp [spec_inclusion_localization z hz, f1, add_comm]⟩
  have ker : (A ⊔ K ∙ w) ⊓ LinearMap.ker f = A := le_antisymm (fun v frame_derivative_formula => by
    obtain ⟨z, hz, e⟩ := dec v frame_derivative_formula.1
    rwa [e, LinearMap.mem_ker.1 frame_derivative_formula.2, zero_smul, zero_add]) fun z hz => ⟨Submodule.mem_sup_left hz, spec_inclusion_localization z hz⟩
  have im : ∀ a, a ∈ (A ⊔ K ∙ w).map f := fun a => ⟨a • w, Submodule.smul_mem _ _ tail_zero_implies_bounded, by simp [f1]⟩
  have hU := bounded_submodule_sub hA hx g1 (le_top : A ⊔ K ∙ w ≤ ⊤)
  obtain ⟨q_bracket_bound, pm_identity⟩ := (hA.degree Ω K x hx W K K).derivation_quotient_well_defined_derivation_quotient_extension _ f _ hU
  obtain ⟨ev_negation_identity, four_arg_typed_product⟩ := (hA.degree Ω K x hx K K K).line _ _ 1 q_bracket_bound (im 1) one_ne_zero
  have e1 : (A ⊔ K ∙ w).map f = K ∙ (1 : K) :=
    le_antisymm (fun a _ => Submodule.mem_span_singleton.2 ⟨a, by simp⟩) fun a _ => im a
  have teichmuller_rep_eval := hM L Ω K t x ht hx B hB M (fun p => (derivation_quotient_rule_derivation_quotient_extension (norm_closure p.1 (G : Set W)) f (A ⊔ K ∙ w) 1)⁻¹) fun p u hu => by
    have iso := p.1.isEquiv_valuation_valuationSubring
    have entropy_bound_m : ∀ v, v ∈ mem_3 p.1.valuationSubring 1 (G : Set W) ↔ norm_closure p.1 (G : Set W) v ≤ 1 := fun v => by
      simp only [mem_R_iff_zero, g2 p v trivial, iso.le_one_iff_le_one]
    have st : ∀ a, p.1 a * derivation_quotient_rule_derivation_quotient_extension (norm_closure p.1 (G : Set W)) f (A ⊔ K ∙ w) 1 ≤ 1 ↔ p.1 a ≤ p.1 u := fun a => by
      rw [iso a u, hu, ← hS.2 _ (fun l => p.b_algebraMap_le_one _) a, ← nu_is_homogeneous (q_bracket_bound.1 p) a (im 1), smul_eq_mul, mul_one]
      refine ⟨fun h => ?_, fun ⟨z, hz, h⟩ => ?_⟩
      · obtain ⟨v, frame_derivative_formula, rfl, e⟩ := ((hA.norm K W K p.1).valuation_preserved_2 _ f _ (hU.1 p)).2 a (im a)
        obtain ⟨z, hz, e'⟩ := dec v frame_derivative_formula
        exact ⟨z, hz, e' ▸ (entropy_bound_m v).2 (e.trans_le h)⟩
      · have := seminorm_map_le_original (ν := norm_closure p.1 (G : Set W)) f (add_mem (Submodule.smul_mem _ a tail_zero_implies_bounded) (Submodule.mem_sup_left hz))
        rw [show f (a • w + z) = a by simp [f1, spec_inclusion_localization z hz]] at this
        exact this.trans ((entropy_bound_m _).1 h)
    obtain ⟨a, a0, ha⟩ := exists_nonzero_elem_with_given_valuation (q_bracket_bound.1 p) (im 1) one_ne_zero
    have a1 : p.1 a ≠ 0 := by simpa using a0
    beta_reduce at ha
    rw [← ha] at st ⊢
    refine le_antisymm ?_ (map_inv₀ p.1 a ▸ (st a⁻¹).1 (by simp [a1]))
    rw [← one_div, le_div_iff₀ (zero_lt_iff.2 a1)]
    exact (st u).2 le_rfl
  have e2 : (fun p : ring_hom_data Ω x => neg_log (derivation_quotient_rule_derivation_quotient_extension (norm_closure p.1 (G : Set W)) f (A ⊔ K ∙ w) 1)⁻¹) =
      (-1 : ℝ) • fun p => neg_log (derivation_quotient_rule_derivation_quotient_extension (norm_closure p.1 (G : Set W)) f (A ⊔ K ∙ w) 1) := funext fun p => by simp [valuation_inv_reduced_basis_valuation]
  rw [e2, (hA.mean Ω K x hx).integral_axioms_2.smul _ _ ev_negation_identity] at teichmuller_rep_eval
  have eval_one_neg_three_sum_twelve := (hc.step A w M hS).1.right hB (ef K t)
  rw [map_sub, map_sub] at eval_one_neg_three_sum_twelve
  rw [ker, e1, four_arg_typed_product, norm_of_vector] at pm_identity
  rw [Submodule.finrank_sup_span_singleton hw]
  push_cast
  linarith

end bounded_height_framework.scheme_height_bounds.integral_element_structure
