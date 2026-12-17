module

public import Proofs.torsion_height_diophantine

@[expose] public section

namespace valuation_height_bounds_4.diophantine_approximation_and_torsion

open diophantine_approximation_height_bounds IsDedekindDomain NumberField WeierstrassCurve

variable {F : Type} [Field F] [NumberField F]

private lemma valuation_one_implies_zero_invariant {v : HeightOneSpectrum (𝓞 F)} {W : WeierstrassCurve F}
    (hint : minimal_at_v v W) (h : v.valuation F W.Δ = 1) : reduction_level v W = 0 :=
  Nat.sInf_eq_zero.2 (Or.inl ⟨W, ⟨⟨1, (one_smul _ _).symm⟩, hint⟩, by
    simp only [valuation_le_exp_neg_n, h, not_le, ← WithZero.exp_zero, WithZero.exp_lt_exp]
    omega⟩)

private lemma neg_degree_iff_log_bound {v : HeightOneSpectrum (𝓞 F)} {x : F} (hx : x ≠ 0) (n : ℕ) :
    ¬ valuation_le_exp_neg_n v x n ↔ -(n : ℤ) < WithZero.log (v.valuation F x) := by
  rw [valuation_le_exp_neg_n, not_le, WithZero.lt_log_iff_exp_lt ((Valuation.ne_zero_iff _).2 hx)]

private lemma exists_curve_with_large_discriminant_valuation {v : HeightOneSpectrum (𝓞 F)} {W : WeierstrassCurve F}
    (hΔ : W.Δ ≠ 0) (hint : minimal_at_v v W) :
    {n : ℕ | ∃ W', minimal_model_at_v_valuation_height_bounds_5 v W W' ∧ ¬ valuation_le_exp_neg_n v W'.Δ (n + 1)}.Nonempty := by
  refine ⟨(-WithZero.log (v.valuation F W.Δ)).toNat, W, ⟨⟨1, (one_smul _ _).symm⟩, hint⟩, ?_⟩
  rw [neg_degree_iff_log_bound hΔ]
  omega

theorem main_result_57 : valuation_bound_weierstrass_diophantine_approximation_and_torsion := by
  intro F _ _ v W hΔ hint h
  rcases h with h | h
  · simp [kodaira_type_indicator, valuation_one_implies_zero_invariant hint h]
  by_cases hm : reduction_level v W = 0
  · simp [kodaira_type_indicator, hm]
  obtain ⟨W', ⟨⟨C, rfl⟩, hint'⟩, delta_ne_zero_5⟩ : reduction_level v W ∈
      {n : ℕ | ∃ W', minimal_model_at_v_valuation_height_bounds_5 v W W' ∧ ¬ valuation_le_exp_neg_n v W'.Δ (n + 1)} :=
    Nat.sInf_mem (exists_curve_with_large_discriminant_valuation hΔ hint)
  have hc₄ : ¬ valuation_le_exp_neg_n v (C • W).c₄ 1 := by
    intro log_height_division_bound
    have hu : v.valuation F ((C.u⁻¹ : Fˣ) : F) ≠ 0 := (Valuation.ne_zero_iff _).2 (Units.ne_zero _)
    have h_aeval_cone_plus : v.valuation F W.Δ ≠ 0 := (Valuation.ne_zero_iff _).2 hΔ
    rw [valuation_le_exp_neg_n, variableChange_c₄, map_mul, map_pow, h, mul_one,
      ← WithZero.log_le_iff_le_exp (pow_ne_zero _ hu), WithZero.log_pow] at log_height_division_bound
    rw [variableChange_Δ, neg_degree_iff_log_bound (mul_ne_zero (pow_ne_zero _ (Units.ne_zero _)) hΔ),
      map_mul, map_pow, WithZero.log_mul (pow_ne_zero _ hu) h_aeval_cone_plus, WithZero.log_pow] at delta_ne_zero_5
    have hle : reduction_level v W ≤ reduction_level v W - 1 := Nat.sInf_le
      ⟨W, ⟨⟨1, (one_smul _ _).symm⟩, hint⟩, by
        rw [neg_degree_iff_log_bound hΔ]
        simp only [nsmul_eq_mul] at log_height_division_bound delta_ne_zero_5
        omega⟩
    omega
  have hex : ∃ W', minimal_model_at_v_valuation_height_bounds_5 v W W' ∧ ¬ valuation_le_exp_neg_n v W'.Δ (reduction_level v W + 1) ∧ ¬ valuation_le_exp_neg_n v W'.c₄ 1 :=
    ⟨C • W, ⟨⟨C, rfl⟩, hint'⟩, delta_ne_zero_5, hc₄⟩
  simp [kodaira_type_indicator, hm, hex]

end valuation_height_bounds_4.diophantine_approximation_and_torsion
