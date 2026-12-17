import Proofs.schanuel_main_implications

noncomputable section

namespace bounded_height_framework.schanuel_main

open bounded_height_framework.height_valuation_transfer

namespace aeval_valuation_subring

open MvPolynomial

variable {L K : Type} [Field L] [Field K] [Algebra L K]

theorem aeval_divide_homogeneous {M : ℕ} (x : Fin (M + 1) → K) (b : Fin (M + 1)) (hb : x b ≠ 0)
    (G : MvPolynomial (Fin (M + 1)) L) {n : ℕ} (hG : G.IsHomogeneous n) :
    aeval x G / x b ^ n = aeval (fun i => x i / x b) G := by
  rw [div_eq_iff (pow_ne_zero _ hb), aeval_def, aeval_def, eval₂_eq, eval₂_eq, Finset.sum_mul]
  refine Finset.sum_congr rfl fun d hd => ?_
  rw [hG.degree_eq_sum_deg_support hd, ← Finset.prod_pow_eq_pow_sum, mul_assoc,
    ← Finset.prod_mul_distrib]
  congr 1
  refine Finset.prod_congr rfl fun i _ => ?_
  rw [div_pow, div_mul_cancel₀ _ (pow_ne_zero _ hb)]

theorem aeval_fin_bot_in_adjoin (O : ValuationSubring K) (hL : ∀ a : L, algebraMap L K a ∈ O) {σ : Type}
    (y : σ → K) (hy : ∀ i, y i ∈ O) (G : MvPolynomial σ L) : aeval y G ∈ O := by
  refine MvPolynomial.induction_on (motive := fun G => aeval y G ∈ O) G (fun a => ?_)
    (fun P Q hP hQ => ?_) (fun P i hP => ?_)
  · simpa using hL a
  · simpa using add_mem hP hQ
  · simpa using mul_mem hP (hy i)

theorem valuation_le_one_on_integral_element {X : bounded_height_framework.V.extended_scheme_height_properties.auxiliary_polynomial_system_height_bound_transcendence L K} (Δ : delta_structure X)
    (O : ValuationSubring K) (hL : ∀ a : L, algebraMap L K a ∈ O) {j : Fin Δ.count} {z : K}
    (h : Δ.dominates_at_j O j z) :
    O.valuation z ≤ 1 := by
  obtain ⟨b, l, hb, frame_derivative_formula, -⟩ := h
  rw [frame_derivative_formula, aeval_divide_homogeneous X.x b (X.x_ne b) _ (Δ.homogeneous j l)]
  exact (O.valuation_le_one_iff _).2 (aeval_fin_bot_in_adjoin O hL _ hb _)

end aeval_valuation_subring

theorem aeval_valuation_subring : valuation_membership_from_structural_schanuel_main_2 := by
  intro L K _ _ _ p m O η
  refine ⟨fun ⟨t, c, z, hc, hz, hη⟩ => ?_, fun X Δ hL ⟨t, c, z, approximation_step_frobenius_approximation_convergence, almost_every, hc, hη⟩ => ?_⟩
  · refine ⟨t, fun a => c a * ∏ e, ∏ i, z a e i, z, fun a => mul_mem (hc a)
      (prod_mem fun e _ => prod_mem fun i _ => hz a e i), hη.trans (Finset.sum_congr rfl
        fun a _ => ?_)⟩
    by_cases h : ∏ e, ∏ i, z a e i = 0
    · obtain ⟨e, -, he⟩ := Finset.prod_eq_zero_iff.1 h
      obtain ⟨i, -, hi⟩ := Finset.prod_eq_zero_iff.1 he
      have hw : V.extended_scheme_height_properties.kaehler_differential_wedge L p (z a e) = 0 :=
        AlternatingMap.map_coord_zero _ i (by simp [hi])
      have ht : (PiTensorProduct.tprod K fun e => V.extended_scheme_height_properties.kaehler_differential_wedge L p (z a e) :
          V.extended_scheme_height_properties.tensor_exterior_power L K p m) = 0 :=
        MultilinearMap.map_coord_zero _ e hw
      rw [ht, smul_zero, smul_zero]
    · rw [mul_div_cancel_right₀ _ h]
  · refine ⟨t, c, z, fun a => ?_, hη⟩
    have h1 : ∏ e, ∏ i, O.valuation (z a e i) ^ (approximation_step_frobenius_approximation_convergence a e i).elim 0 Δ.weight ≤ 1 := by
      refine Finset.prod_le_one fun e _ => Finset.prod_le_one fun i _ => ?_
      have hl := almost_every a e i
      cases hlo : approximation_step_frobenius_approximation_convergence a e i with
      | none => simp
      | some j =>
        rw [hlo] at hl
        rcases hl with hq | ⟨hw, -⟩
        · exact pow_le_one'
            (_root_.bounded_height_framework.schanuel_main.aeval_valuation_subring.valuation_le_one_on_integral_element Δ O hL hq) _
        · simp [hw]
    have h2 := (hc a).trans h1
    refine (O.valuation_le_one_iff _).1 ?_
    by_contra hn
    exact absurd h2 (not_le.2 (one_lt_pow' (not_le.1 hn) Δ.system_positive_at_index.ne'))

end bounded_height_framework.schanuel_main
