import Proofs.galois_valuation_separation
import Proofs.galois_valuation_coeff

namespace bounded_height_framework.schneider_transcendence_height.galois_valuation_kahler

open Polynomial

variable {k K E : Type} [Field k] [Field K] [Field E] [Algebra k E] [Algebra K E]

private theorem kaehler_differential_smul_galois_valuation_kahler (y : E) : KaehlerDifferential.D k E y = y • log_derivatives k y := by
  by_cases hy : y = 0
  · simp [hy]
  · rw [log_derivatives, smul_smul, mul_inv_cancel₀ hy, one_smul]

private theorem kaehler_differential_eval_polynomial (q : E[X]) (γ : E) :
    KaehlerDifferential.D k E (q.eval γ) = q.sum (fun j c => γ ^ j • KaehlerDifferential.D k E c) +
      (derivative q).eval γ • KaehlerDifferential.D k E γ := by
  induction q using Polynomial.induction_on' with
  | add p q hp hq =>
    rw [eval_add, map_add, hp, hq, sum_add_index _ _ _ (fun j => by simp)
      (fun j a b => by rw [map_add, smul_add]), derivative_add, eval_add, add_smul]
    abel
  | monomial n c =>
    rw [eval_monomial, sum_monomial_index _ _ (by simp), derivative_monomial,
      eval_monomial, Derivation.leibniz,
      Derivation.leibniz_pow]
    module

theorem kaehler_differential_valuation_bound
    [FiniteDimensional K E] [IsGalois K E] (O : ValuationSubring E)
    (hσ : ∀ (σ : E ≃ₐ[K] E) x, σ x ∈ O ↔ x ∈ O)
    {γ : E} (hγ : γ ≠ 0) (hsep : ∀ σ : E ≃ₐ[K] E, σ γ = γ ∨ O.valuation (σ γ - γ) = O.valuation γ) :
    log_derivatives k γ ∈ kahler_span k O (Set.range (algebraMap K E)) := by
  classical
  obtain ⟨hcard, -, complex_sign_to_zmod2, hdist⟩ := galois_conjugates_valuation_separation O hσ hsep
  set v := O.valuation
  set P := minpoly K γ
  set Q := P.map (algebraMap K E) with hQ
  have hint : IsIntegral K γ := Algebra.IsIntegral.isIntegral γ
  have h_witness_exists_3 : Q.Monic := (minpoly.monic hint).map _
  have hq_exists : Q.natDegree = P.natDegree := natDegree_map _
  have hd : 0 < P.natDegree := minpoly.natDegree_pos hint
  have h_log_height_nonneg_2 : Q ≠ 0 := h_witness_exists_3.ne_zero
  rw [aroots_def] at hcard complex_sign_to_zmod2 hdist
  have h_roots_card_eq_degree : Multiset.card Q.roots = Q.natDegree :=
    le_antisymm (card_roots' Q) (by rw [hq_exists, ← hcard]; exact Multiset.toFinset_card_le _)
  have roots_nodup : Q.roots.Nodup :=
    Multiset.toFinset_card_eq_card_iff_nodup.mp (by rw [hcard, h_roots_card_eq_degree, hq_exists])
  have h_eval_zero_2 : Q.eval γ = 0 := by rw [hQ, eval_map_algebraMap, minpoly.aeval]
  have h_gamma_in_roots : γ ∈ Q.roots := (mem_roots h_log_height_nonneg_2).mpr h_eval_zero_2
  have homogeneous_poly_deriv_at_zero : (derivative Q).eval γ = ((Q.roots.erase γ).map fun a => γ - a).prod := by
    conv_lhs => rw [← prod_multiset_X_sub_C_of_monic_of_roots_card_eq h_witness_exists_3 h_roots_card_eq_degree]
    exact eval_multiset_prod_X_sub_C_derivative h_gamma_in_roots
  have derivative_eval_val : v ((derivative Q).eval γ) = v γ ^ (P.natDegree - 1) := by
    rw [homogeneous_poly_deriv_at_zero, map_multiset_prod, Multiset.map_map, Multiset.map_congr rfl (g := fun _ => v γ) ?_,
      Multiset.map_const', Multiset.prod_replicate, Multiset.card_erase_of_mem h_gamma_in_roots, h_roots_card_eq_degree, hq_exists,
      Nat.pred_eq_sub_one]
    intro a ha
    have ha' := roots_nodup.mem_erase_iff.mp ha
    exact hdist γ (Multiset.mem_toFinset.mpr h_gamma_in_roots) a (Multiset.mem_toFinset.mpr ha'.2)
      (Ne.symm ha'.1)
  set g := γ * (derivative Q).eval γ with hg
  have injective_power_product : v g = v γ ^ P.natDegree := by
    rw [hg, map_mul, derivative_eval_val, ← pow_succ', Nat.sub_add_cancel hd]
  have hg0 : g ≠ 0 := by
    intro h
    have h' := injective_power_product
    rw [h, map_zero] at h'
    exact pow_ne_zero _ ((Valuation.ne_zero_iff _).mpr hγ) h'.symm
  have hbound : ∀ j, v (Q.coeff j * γ ^ j) ≤ v γ ^ P.natDegree := by
    intro j
    by_cases hj : j = Q.natDegree
    · rw [hj, ← leadingCoeff, h_witness_exists_3.leadingCoeff, one_mul, map_pow, hq_exists]
    · rw [← eraseLead_coeff_of_ne j hj]
      apply valuation_coeff_bound_galois_valuation_kahler O Q.roots.toFinset hγ complex_sign_to_zmod2 hdist
      · rw [hcard, ← hq_exists]
        rcases eraseLead_natDegree_lt_or_eraseLead_eq_zero Q with h | h
        · exact h
        · rw [h, natDegree_zero, hq_exists]
          exact hd
      · intro r hr
        have hr0 : Q.eval r = 0 := ((mem_roots h_log_height_nonneg_2).mp (Multiset.mem_toFinset.mp hr))
        have h := congrArg (eval r) (eraseLead_add_monomial_natDegree_leadingCoeff Q)
        rw [eval_add, eval_monomial, h_witness_exists_3.leadingCoeff, one_mul, hr0, add_eq_zero_iff_eq_neg] at h
        rw [h, Valuation.map_neg, map_pow, complex_sign_to_zmod2 r hr, hq_exists]
  have fiber_product_construction : log_derivatives k γ = Q.sum (fun j c => (-(c * γ ^ j) / g) • log_derivatives k c) := by
    have h0 := kaehler_differential_eval_polynomial (k := k) Q γ
    rw [h_eval_zero_2, map_zero] at h0
    have h1 : Q.sum (fun j c => (-(c * γ ^ j) / g) • log_derivatives k c) =
        (-g⁻¹) • Q.sum (fun j c => γ ^ j • KaehlerDifferential.D k E c) := by
      simp only [Polynomial.sum, Finset.smul_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [kaehler_differential_smul_galois_valuation_kahler, smul_smul, smul_smul]
      congr 1
      ring
    rw [h1, eq_neg_of_add_eq_zero_left h0.symm, smul_neg, neg_smul, neg_neg, smul_smul, log_derivatives]
    congr 1
    have hD : (derivative Q).eval γ ≠ 0 := right_ne_zero_of_mul hg0
    rw [hg]
    field_simp
  rw [fiber_product_construction]
  refine Submodule.sum_mem _ fun j _ => ?_
  have hx : -(Q.coeff j * γ ^ j) / g ∈ O := by
    rw [← O.valuation_le_one_iff, map_div₀, Valuation.map_neg,
      div_le_one₀ (zero_lt_iff.mpr ((Valuation.ne_zero_iff _).mpr hg0)), injective_power_product]
    exact hbound j
  have hmem : (⟨_, hx⟩ : O) • log_derivatives k (Q.coeff j) ∈ kahler_span k O (Set.range (algebraMap K E)) :=
    Submodule.smul_mem _ _
      (Submodule.subset_span ⟨Q.coeff j, ⟨P.coeff j, (coeff_map _ _).symm⟩, rfl⟩)
  exact hmem

end bounded_height_framework.schneider_transcendence_height.galois_valuation_kahler
