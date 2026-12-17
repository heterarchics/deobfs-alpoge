import Proofs.span_valuation_bound
import Proofs.bounded_submodule_norm

noncomputable section

namespace bounded_height_framework.scheme_height_bounds.integral_element_structure

open Module reduced_basis_valuation IntermediateField MvPolynomial
open scoped NNReal Classical Pointwise MonomialOrder

theorem schwarz_type_rank_bound {L Ω K F W σ : Type} [Field L] [Field Ω] [Field K] [Field F] [Algebra L Ω] [Algebra Ω K]
    [Algebra F K] [IsAlgClosed K] [AddCommGroup W] [Module K W] [Fintype σ] {o : monomial_order_type σ} {G : Finset W} {e : Basis σ K W}
    {M : σ → lattice_integral_closure K} {E : lattice_integral_closure K} {H : σ → Finset (σ →₀ F)} (h : height_condition_complex L Ω o G e M E H) (S₀ : Finset F) {m : ℕ}
    {α : σ →₀ ℕ} (hα : ∑ i, α i = m) :
    equivalent_characters L Ω (mono M α + (norm_of_finset K S₀ + (m : ℚ) • E)) (tag_of K S₀ (fun i => (H i).image (· i)) α) := fun V hV => by
  rw [add_left_comm, ← hα, ← mono_shift, tag_of, S_bound_add_le_shift, S_bound_add_le_shift, valuation_mono_divisor, valuation_mono_divisor]
  congr 1
  exact Finset.prod_congr rfl fun i _ => by rw [(h i).2.2 V hV]

theorem trivial_proposition_chain_holds : prop_implication_chain_f_valuation_module_main_theorems := by
  intro _ hG h_intro_var_18 h_param_13 h_intro_var_50 h_last_component_13 L Ω K _ _ _ _ _ t x ht hx B hB F _ _ _ _ _ y hy W σ _ _ _ o G e M hc hσ E H hH S₀ hW
  have := hx.closed
  obtain ⟨C, hC⟩ := h_last_component_13 L Ω K t x ht hx B hB F y hy σ S₀ _ hW
  refine ⟨C, fun m I hI => ?_⟩
  obtain ⟨-, h⟩ := h_intro_var_18 L Ω K t x ht hx F W σ o G e M hc m I
  obtain ⟨nonvanishing_persists_on_closed_ball_valuation_transfer_conjugat, hgr⟩ := h (norm_of_finset K S₀ + (m : ℚ) • E)
  choose! φ p1 p2 two_pow_le_ack_three using h_param_13 L Ω K t x ht hx F W σ o G e M hc E H hH S₀ (hW hσ.some).1 m I hI
  obtain ⟨g1, g2⟩ := span_valuation_bound_valuation_module_main_theorems hG ht nonvanishing_persists_on_closed_ball_valuation_transfer_conjugat (I.biUnion fun α => (cross_product_finset S₀ (fun i => (H i).image (· i)) α).image (φ α))
    fun V hV s hs => by
      obtain ⟨α, hα, hs⟩ := Finset.mem_biUnion.mp hs
      obtain ⟨r, hr, rfl⟩ := Finset.mem_image.mp hs
      exact p1 α hα r hr V hV
  let _ := finset_linear_order_lift o I
  obtain ⟨ν', U', e1, e2, k, -⟩ := h_intro_var_50 L Ω K t x ht hx B hB F y hy _ I _ _ _ _ _ hgr g1
  have key := fun α : I => hC α.1 (ν' α) (U' α) ((k α).1.T_r_determine_point (schwarz_type_rank_bound hH S₀ (hI α α.2).1)) fun s hs => by
    obtain ⟨q_bracket_bound, pm_identity⟩ := g2 (φ α s) (Finset.mem_coe.mpr (Finset.mem_biUnion.mpr ⟨α, α.2, Finset.mem_image_of_mem _ hs⟩))
    obtain ⟨ev_negation_identity, four_arg_typed_product⟩ := (k α).2 _ q_bracket_bound fun β hβ => p2 α α.2 s hs β hβ
    have : (lcoeff F α.1).restrictScalars Ω (φ α s) = s := two_pow_le_ack_three α α.2 s hs
    rw [this] at ev_negation_identity four_arg_typed_product
    exact ⟨ev_negation_identity, fun b => (four_arg_typed_product b).trans (pm_identity b)⟩
  refine ⟨_, _, g1, ?_, ?_⟩
  · rw [e1]
    push_cast
    exact Finset.sum_congr rfl fun α _ => by rw [(key α).1, (schwarz_type_rank_bound hH S₀ (hI α α.2).1).valuation_eventually_max.threshold_count hB]
  · have : C * (m + 1) * I.card = ∑ _α : I, C * (m + 1) := by simp [mul_comm]
    rw [e2, this, ← Finset.sum_sub_distrib]
    refine Finset.sum_le_sum fun α _ => ?_
    have s := (schwarz_type_rank_bound hH S₀ (hI α α.2).1).valuation_eventually_max
    have := (key α).2
    rw [s.scaled_finrank_bilinear_form hB s, ← (hI α α.2).1]
    push_cast
    exact this

end bounded_height_framework.scheme_height_bounds.integral_element_structure
