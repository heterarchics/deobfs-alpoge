module
public import Proofs.minimal_weierstrass_equation

@[expose] public section

namespace valuation_height_bounds_4

open IsDedekindDomain NumberField WeierstrassCurve Module

variable {F L : Type} [Field F] [NumberField F] [Field L] [NumberField L] [Algebra F L]

omit [NumberField L] in
theorem height_one_spectrum_lifting (v : HeightOneSpectrum (𝓞 F)) :
    ∃ P : HeightOneSpectrum (𝓞 L), P.asIdeal.comap (algebraMap (𝓞 F) (𝓞 L)) = v.asIdeal := by
  obtain ⟨Q, hQ, h_q_exists_5⟩ := Ideal.exists_maximal_ideal_liesOver_of_isIntegral (S := 𝓞 L) v.asIdeal
  exact ⟨⟨Q, hQ.isPrime, Ideal.ne_bot_of_liesOver_of_ne_bot v.ne_bot Q⟩, h_q_exists_5.over.symm⟩

omit [NumberField F] in
private theorem inertia_valuation_decrease (P : HeightOneSpectrum (𝓞 L))
    {σ : L ≃ₐ[F] L} (hσ : σ ∈ P.asIdeal.inertia (L ≃ₐ[F] L)) {y : L}
    (hy : P.valuation L y ≤ 1) : P.valuation L (σ y - y) < 1 := by
  have hint : ∀ x : 𝓞 L, P.valuation L (σ (x : L) - x) < 1 := by
    intro x
    have h := (P.valuation_lt_one_iff_mem (K := L) (σ • x - x)).2 (Ideal.mem_inertia.1 hσ x)
    exact h
  obtain ⟨n, d, hnd⟩ := P.exists_primeCompl_mul_eq_of_integer y hy
  have hd : P.valuation L ((d : 𝓞 L) : L) = 1 :=
    (P.valuation_eq_one_iff_notMem (K := L)).2 d.prop
  have sigma_threshold : P.valuation L (σ ((d : 𝓞 L) : L)) = 1 := by
    have h : σ ((d : 𝓞 L) : L) = ((d : 𝓞 L) : L) + (σ ((d : 𝓞 L) : L) - (d : 𝓞 L)) := by ring
    rw [h, Valuation.map_add_eq_of_lt_left _ (by rw [hd]; exact hint _), hd]
  have sigma_mul_eq : σ y * σ ((d : 𝓞 L) : L) = σ ((n : 𝓞 L) : L) := by
    rw [← map_mul]
    exact congrArg σ hnd
  have key : (σ y - y) * σ ((d : 𝓞 L) : L) =
      (σ ((n : 𝓞 L) : L) - (n : 𝓞 L)) - y * (σ ((d : 𝓞 L) : L) - (d : 𝓞 L)) := by
    linear_combination sigma_mul_eq - hnd
  have hlt : P.valuation L ((σ y - y) * σ ((d : 𝓞 L) : L)) < 1 := by
    rw [key]
    refine Valuation.map_sub_lt _ (hint n) ?_
    rw [map_mul]
    calc P.valuation L y * P.valuation L (σ ((d : 𝓞 L) : L) - (d : 𝓞 L))
        ≤ 1 * P.valuation L (σ ((d : 𝓞 L) : L) - (d : 𝓞 L)) := by gcongr
      _ < 1 := by rw [one_mul]; exact hint d
  rwa [map_mul, sigma_threshold, mul_one] at hlt

omit [NumberField F] in
private theorem inertia_group_equals_decomposition_group (P : HeightOneSpectrum (𝓞 L)) :
    decomposition_group_at_height_one F P = P.asIdeal.inertia (L ≃ₐ[F] L) := by
  ext σ
  refine ⟨fun hσ => Ideal.mem_inertia.2 fun x => ?_, fun hσ y hy =>
    ⟨inertia_valuation_decrease P hσ hy,
      inertia_valuation_decrease P (inv_mem hσ) hy⟩⟩
  rw [← P.valuation_lt_one_iff_mem (K := L)]
  exact (hσ (x : L) (P.valuation_le_one (K := L) x)).1

theorem ramification_index_formula_valuation_height_bounds_5 [IsGalois F L] (v : HeightOneSpectrum (𝓞 F))
    (P : HeightOneSpectrum (𝓞 L))
    (h_matrix_identity : P.asIdeal.comap (algebraMap (𝓞 F) (𝓞 L)) = v.asIdeal) (r : F) :
    valuation_log_at P (algebraMap F L r) = Nat.card (decomposition_group_at_height_one F P) * valuation_log_at v r := by
  have : P.asIdeal.LiesOver v.asIdeal := ⟨h_matrix_identity.symm⟩
  have add_order_eq_n :
      valuation_log_at P (algebraMap F L r) = (v.asIdeal.ramificationIdx' P.asIdeal : ℤ) * valuation_log_at v r := by
    simp only [valuation_log_at, ← HeightOneSpectrum.valuation_liesOver L v P r, WithZero.log_pow,
      nsmul_eq_mul, mul_neg]
  rw [add_order_eq_n, inertia_group_equals_decomposition_group, Ideal.card_inertia_eq_ramificationIdxIn v.asIdeal P.asIdeal,
    Ideal.ramificationIdxIn_eq_ramificationIdx v.asIdeal P.asIdeal (L ≃ₐ[F] L),
    Ideal.ramificationIdx'_eq_ramificationIdx v.asIdeal P.asIdeal v.ne_bot]

end valuation_height_bounds_4
