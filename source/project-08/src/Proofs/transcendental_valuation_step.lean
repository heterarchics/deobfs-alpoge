module

public import Proofs.hensel_embedding_extension

@[expose] public section

namespace valuation_height_bounds_4.quadratic_field_height_bounds

open Module Polynomial IntermediateField
open valuation_height_bounds_4.heights_valuations_kahler valuation_height_bounds_4.collinear_cospherical_decomposition

variable {k K : Type} [Field k] [Field K] [Algebra k K]

private lemma basis_degree_sum_identity (𝓑 : witt_polynomial_data k K) :
    ∑ l, 𝓑.d l = Fintype.card 𝓑.witt_polynomial_data_index_type + 𝓑.m := by
  have h : ∀ i : Fin 𝓑.m, 𝓑.d i.succ = (𝓑.d i.succ - 1) + 1 := fun i =>
    (Nat.sub_add_cancel (𝓑.d_pos _ (Fin.succ_ne_zero i))).symm
  rw [Fintype.card_sigma, Fin.sum_univ_succ, Fin.sum_univ_succ]
  simp only [Fintype.card_fin, 𝓑.d_zero]
  rw [Finset.sum_congr rfl fun i _ => h i, Finset.sum_add_distrib]
  simp

private lemma aeval_is_integral_integral_closure_valuation_2 (t : K) (p : k[X]) :
    IsIntegral (Algebra.adjoin k {t}) (aeval t p) :=
  isIntegral_algebraMap (x := (⟨aeval t p, aeval_mem_adjoin_singleton k t⟩ : Algebra.adjoin k {t}))

theorem main_implication_chain_one_step : main_implication_chain_one_quadratic_field_height_bounds := by
  classical
  intro hsmooth h_bound_59 hdisc h_branch k K _ _ _ _ t A hK ht hA h_diff_det_hyp
  obtain ⟨𝓑, rfl, h_cover_6⟩ := hsmooth k K hK t ht
  obtain ⟨hω, Δ, hΔ, total_coeff_degree, hc⟩ := hdisc k K 𝓑
  have gen_bound := (h_bound_59 k K 𝓑).2.2.2.1 h_cover_6
  have hfin : FiniteDimensional k⟮𝓑.t⟯ K := 𝓑.ω.finiteDimensional_of_finite
  have bounded_integral_power_and_root : ∀ c ∈ A, Δ.eval c = 0 := by
    intro c hc'
    obtain ⟨O, y, hO, hy, h_bound_61⟩ := h_diff_det_hyp c hc'
    refine h_branch k K 𝓑.t Δ ht hfin (fun s hs => ?_) c O y hO hy h_bound_61
    obtain ⟨c, hsum⟩ := hc s fun l => hs _ (hω l)
    rw [hsum]
    exact IsIntegral.sum _ fun l _ => (aeval_is_integral_integral_closure_valuation_2 _ _).mul (hω l)
  have hcard : A.card ≤ Δ.natDegree := by
    refine (Finset.card_le_card fun c hc' => ?_).trans
      ((Multiset.toFinset_card_le _).trans (card_roots' Δ))
    exact Multiset.mem_toFinset.2 ((mem_roots hΔ).2 (bounded_integral_power_and_root c hc'))
  rw [finrank_eq_card_basis 𝓑.ω, Fintype.card_fin] at hA
  have := basis_degree_sum_identity 𝓑
  omega

end valuation_height_bounds_4.quadratic_field_height_bounds
