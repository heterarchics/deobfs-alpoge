import Proofs.eval_at_root_eq

noncomputable section

namespace bounded_height_framework.scheme_height_bounds.Val

open Module reduced_basis_valuation IntermediateField Polynomial
open scoped Classical

namespace polynomial_eval_and_trace_coeff

theorem trace_equals_neg_next_charpoly_coeff {L K : Type} [Field L] [Field K] [Algebra L K] [FiniteDimensional L K]
    (φ : K) : Algebra.trace L K φ = -(LinearMap.mulLeft L φ).charpoly.nextCoeff := by
  rw [Algebra.trace_apply, LinearMap.trace_eq_matrix_trace L (Module.finBasis L K),
    Matrix.trace_eq_neg_charpoly_nextCoeff, LinearMap.charpoly_toMatrix]
  rfl

end polynomial_eval_and_trace_coeff

open polynomial_eval_and_trace_coeff in
theorem val_prop_4_main_result : val_prop_4 := by
  intro hC hO hT k K _ _ _ _ X s b hb φ hφ c hc
  obtain ⟨hx, hfin, -, -, hy⟩ := hO k K X s b hb
  have : IsAlgClosed k := alg_closed_char_zero_with_transcendental_ext.h_alg_closed (k := k) (F := K)
  have : CharZero k := alg_closed_char_zero_with_transcendental_ext.char_zero_k (k := k) (F := K)
  have l_nonzero_on_ball : k⟮X.x⟯ ≠ ⊥ := by
    intro h
    have hmem : X.x ∈ k⟮X.x⟯ := mem_adjoin_simple_self k X.x
    rw [h, IntermediateField.mem_bot] at hmem
    obtain ⟨a, ha⟩ := hmem
    exact hx (ha ▸ isAlgebraic_algebraMap a)
  obtain ⟨supported_by_k, -⟩ := hC.intermediate_field k K k⟮X.x⟯ l_nonzero_on_ball
  set L := k⟮X.x⟯ with hL
  set g : L := AdjoinSimple.gen k X.x with g_def_2
  have hg : algebraMap L K g = X.x := AdjoinSimple.algebraMap_gen k X.x
  have hxc : ∀ a : k, X.x - algebraMap k K a ≠ 0 := fun a h =>
    hx (by rw [sub_eq_zero.mp h]; exact isAlgebraic_algebraMap a)
  have is_unit_preserved_under_ring_map : algebraMap L K (g - algebraMap k L c) = X.x - algebraMap k K c := by
    rw [map_sub, hg, ← IsScalarTower.algebraMap_apply]
  have alg_elem_in_bot_over_alg_closed : g - algebraMap k L c ≠ 0 := by
    intro h
    apply hxc c
    rw [← is_unit_preserved_under_ring_map, h, map_zero]
  have : alg_closed_char_zero_with_transcendental_ext k (RatFunc k) := (hC.rational_genus_zero k).1
  obtain ⟨-, hex, -⟩ := hC.rational_place k
  let e := RatFunc.algEquivOfTranscendental X.x hx
  have heX : e RatFunc.X = g := by
    rw [← RatFunc.algEquivOfTranscendental_symm_gen X.x hx]
    exact e.apply_symm_apply _
  let ψ : FieldIsomorphism k (RatFunc k) L := ⟨e.toRingEquiv, RingEquiv.refl k, fun a => e.commutes a⟩
  obtain ⟨P₀, hP₀, huniq⟩ := hex c
  set P : valuation_subring_data_reduced_basis_valuation k L := P₀.map_3 ψ with h_p_def_4
  have hPc : P.to_fin_conversion (g - algebraMap k L c) = 1 := by
    have h := (hC.frame_place_compat k (RatFunc k) L ψ P₀ (RatFunc.X - algebraMap k (RatFunc k) c)).1
    have h' : ψ.σ (RatFunc.X - algebraMap k (RatFunc k) c) = g - algebraMap k L c := by
      show e (RatFunc.X - algebraMap k (RatFunc k) c) = _
      rw [map_sub, heX, AlgEquiv.commutes]
    rw [h', hP₀] at h
    exact h
  have h_unique_3 : ∀ P' : valuation_subring_data_reduced_basis_valuation k L, P'.to_fin_conversion (g - algebraMap k L c) = 1 → P' = P := by
    intro P' hP'
    have h := (hC.frame_place_compat k L (RatFunc k) ψ.symm P' (g - algebraMap k L c)).1
    have h' : ψ.symm.σ (g - algebraMap k L c) = RatFunc.X - algebraMap k (RatFunc k) c := by
      show e.symm (g - algebraMap k L c) = _
      rw [map_sub, AlgEquiv.commutes, g_def_2, RatFunc.algEquivOfTranscendental_symm_gen]
    rw [h', hP'] at h
    calc P' = (P'.map_3 ψ.symm).map_3 ψ := (valuation_subring_data_reduced_basis_valuation.valuation_map_map_symm_id_rev ψ P').symm
      _ = P := by rw [huniq _ h]
  have h_equiv : ∀ Q : valuation_subring_data_reduced_basis_valuation k K, Q.upper_tail_sup 1 (X.x - algebraMap k K c) → Q.restrict_2 L = P ∧ Q.restricted_degree L = 1 := by
    intro Q hQ
    obtain ⟨-, -, hK, hK0, -⟩ := (hy Q).2 c hQ
    have h1 : Q.to_fin_conversion (X.x - algebraMap k K c) = 1 := by
      have := hK0 hc
      omega
    have h2 := hC.valuation_compat_ext k L K Q _ alg_elem_in_bot_over_alg_closed
    rw [is_unit_preserved_under_ring_map, h1] at h2
    have hr : ((Q.restricted_degree L : ℕ) : ℤ) = 1 := Int.eq_one_of_mul_eq_one_right (by positivity) h2.symm
    have ho : (Q.restrict_2 L).to_fin_conversion (g - algebraMap k L c) = 1 := by
      rw [hr, one_mul] at h2
      exact h2.symm
    exact ⟨h_unique_3 _ ho, by exact_mod_cast hr⟩
  have bound_monotone_exponent : ∀ Q : valuation_subring_data_reduced_basis_valuation k K, Q.restrict_2 L = P → Q.upper_tail_sup 1 (X.x - algebraMap k K c) := by
    intro Q hQ
    have h2 := hC.valuation_compat_ext k L K Q _ alg_elem_in_bot_over_alg_closed
    rw [is_unit_preserved_under_ring_map, hQ, hPc, mul_one] at h2
    refine Or.inr ?_
    rw [h2]
    rcases Nat.eq_zero_or_pos (Q.restricted_degree L) with h0 | h0
    · exfalso
      rw [h0, Nat.cast_zero] at h2
      have hi : Q.upper_tail_sup 0 (X.x - algebraMap k K c)⁻¹ := Q.integral_inv_of_unit_residue hC (hxc c) h2
      have i_le_k_pow13 : (X.x - algebraMap k K c)⁻¹ ∈ Q.R := (hC.valuation_ring_char k K Q _).2 hi
      have hPR : (g - algebraMap k L c)⁻¹ ∈ P.R := by
        rw [← hQ]
        show (g - algebraMap k L c)⁻¹ ∈ Q.R.comap (algebraMap L K)
        rw [ValuationSubring.mem_comap, map_inv₀, is_unit_preserved_under_ring_map]
        exact i_le_k_pow13
      have independent_on_Z := (hC.valuation_ring_char k L P _).1 hPR
      rw [P.iff_le_valuation (inv_ne_zero alg_elem_in_bot_over_alg_closed), P.valuation_inv_negates hC.valuation_log_index_multiplicative_height_valuation_decompositio alg_elem_in_bot_over_alg_closed, hPc] at independent_on_Z
      omega
    · exact_mod_cast h0
  have hreg : ∀ Q : valuation_subring_data_reduced_basis_valuation k K, Q.restrict_2 L = P → Q.upper_tail_sup 0 φ := fun Q hQ =>
    hφ Q ((hy Q).2 c (bound_monotone_exponent Q hQ)).1
  obtain ⟨S, hS, h_deg, coefficients_realizable_as_mvpolynomials⟩ := hC.charpoly_product_over_places k L K P φ hreg
  obtain ⟨S', hS', hsum⟩ := hC.place_split_sum_eq_deg k L K P
  have main_implication_20 : S' = S := Finset.ext fun Q => by rw [← hS', hS]
  have h_diff_det_hyp : ∀ Q ∈ S, Q.restricted_degree L = 1 := fun Q hQ => (h_equiv Q (bound_monotone_exponent Q ((hS Q).2 hQ))).2
  have hcard : S.card = finrank L K := by
    rw [← hsum, main_implication_20, Finset.card_eq_sum_ones]
    exact Finset.sum_congr rfl fun Q hQ => (h_diff_det_hyp Q hQ).symm
  have total_coeff_degree : (LinearMap.mulLeft L φ).charpoly.natDegree = finrank L K :=
    LinearMap.charpoly_natDegree _
  have hpos : 0 < finrank L K := Module.finrank_pos
  have H_product_rule : ∏ Q ∈ S, (Polynomial.X - C (Q.val φ)) ^ Q.restricted_degree L = ∏ Q ∈ S, (Polynomial.X - C (Q.val φ)) :=
    Finset.prod_congr rfl fun Q hQ => by rw [h_diff_det_hyp Q hQ, pow_one]
  rw [H_product_rule, total_coeff_degree] at coefficients_realizable_as_mvpolynomials
  have co_intertwining := congrArg (fun p => p.coeff (finrank L K - 1)) coefficients_realizable_as_mvpolynomials
  simp only [finsetSum_coeff, coeff_C_mul_X_pow] at co_intertwining
  have hlt : finrank L K - 1 < finrank L K + 1 := by omega
  simp only [Finset.sum_ite_eq, Finset.mem_range, hlt, ↓reduceIte] at co_intertwining
  have hnd : (∏ Q ∈ S, (Polynomial.X - C (Q.val φ))).natDegree = finrank L K := by
    rw [natDegree_finsetProd_X_sub_C_eq_card, hcard]
  have hnc := prod_X_sub_C_nextCoeff (s := S) (fun Q => Q.val φ)
  rw [nextCoeff_of_natDegree_pos (by omega), hnd] at hnc
  have pred_trace := trace_equals_neg_next_charpoly_coeff (L := L) φ
  rw [nextCoeff_of_natDegree_pos (by omega), total_coeff_degree] at pred_trace
  have hIs : aeval g (sqrt_eight_lambda_eta X φ) = Algebra.trace L K φ := (hT k K X φ hφ).1
  calc (sqrt_eight_lambda_eta X φ).eval c = P.val (aeval g (sqrt_eight_lambda_eta X φ)) := (valuation_commutes_with_aeval_algebraic_independence_derivations_2 hC P (Or.inr hPc.ge) _).symm
    _ = P.val (-(LinearMap.mulLeft L φ).charpoly.coeff (finrank L K - 1)) := by rw [hIs, pred_trace]
    _ = -P.val ((LinearMap.mulLeft L φ).charpoly.coeff (finrank L K - 1)) := P.val_neg_height_bound_valuation_framework hC (h_deg _)
    _ = ∑ Q ∈ S, Q.val φ := by rw [co_intertwining, hnc, neg_neg]
    _ = ∑ᶠ (y : valuation_subring_data_reduced_basis_valuation k K) (_ : y.upper_tail_sup 1 (X.x - algebraMap k K c)), y.val φ :=
      (finsum_cond_eq_sum_of_cond_iff _ fun {Q} _ =>
        ⟨fun h => (hS Q).1 (h_equiv Q h).1, fun h => bound_monotone_exponent Q ((hS Q).2 h)⟩).symm

end bounded_height_framework.scheme_height_bounds.Val
