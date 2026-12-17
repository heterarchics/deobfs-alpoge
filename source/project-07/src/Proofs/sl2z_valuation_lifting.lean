module
public import Proofs.sl2z_mod_p_algebraicity
public import Proofs.valuation_residue_frobenius
public import Proofs.perm_polynomial_sl2
public import Proofs.valuation_matrix_reduction
public import Proofs.pocklington_lattice_approx
public import Proofs.valuation_height_lower
public import Proofs.mobius_valuation_lifting

@[expose] public section

namespace valuation_height_bounds_4

open diophantine_approximation_height_bounds IsDedekindDomain NumberField Real Module UpperHalfPlane Matrix
open scoped MatrixGroups

section Helpers

private lemma SL2Z_action_implies_mobius (g : SL(2, ℤ)) {τ σ : ℍ} (h : g • τ = σ) : perm_preserves_agreement_sets g.1 τ σ := by
  refine ⟨by simp, ?_⟩
  have hD : ((g 1 0 : ℤ) : ℂ) * τ + ((g 1 1 : ℤ) : ℂ) ≠ 0 := by
    intro h0
    have hasFDeriv_im_of_hasDerivAt := congrArg Complex.im h0
    have hasFDeriv_re_of_hasDerivAt := congrArg Complex.re h0
    simp at hasFDeriv_im_of_hasDerivAt hasFDeriv_re_of_hasDerivAt
    have hc : g 1 0 = 0 := by
      rcases hasFDeriv_im_of_hasDerivAt with h | h
      · exact_mod_cast h
      · exact absurd h τ.im_pos.ne'
    have hd : g 1 1 = 0 := by simpa [hc] using hasFDeriv_re_of_hasDerivAt
    have det_bound_divisibility := g.2
    rw [Matrix.det_fin_two] at det_bound_divisibility
    simp [hc, hd] at det_bound_divisibility
  have e := congrArg UpperHalfPlane.coe h
  rw [coe_specialLinearGroup_apply] at e
  simp only [algebraMap_int_eq, eq_intCast, Complex.ofReal_intCast] at e
  rw [div_eq_iff hD] at e
  rw [e]
  ring

private lemma mobius_composition_valuation_height_bounds_5_3 {X Y : Matrix (Fin 2) (Fin 2) ℤ} {τ σ ρ : ℍ} (hX : perm_preserves_agreement_sets X τ σ)
    (hY : perm_preserves_agreement_sets Y σ ρ) : perm_preserves_agreement_sets (Y * X) τ ρ := by
  refine ⟨by rw [Matrix.det_mul]; exact mul_pos hY.1 hX.1, ?_⟩
  obtain ⟨-, hX⟩ := hX
  obtain ⟨-, hY⟩ := hY
  simp only [Matrix.mul_apply, Fin.sum_univ_two, Int.cast_add, Int.cast_mul]
  linear_combination ((X 1 0 : ℂ) * τ + X 1 1) * hY + ((Y 0 0 : ℂ) - Y 1 0 * ρ) * hX

private lemma relation_invariance_under_sl2z (g : SL(2, ℤ)) {A : Matrix (Fin 2) (Fin 2) ℤ} {τ : ℍ}
    (h : perm_preserves_agreement_sets A τ τ) : perm_preserves_agreement_sets (g.1 * (A * (g⁻¹).1)) (g • τ) (g • τ) :=
  mobius_composition_valuation_height_bounds_5_3 (mobius_composition_valuation_height_bounds_5_3 (SL2Z_action_implies_mobius g⁻¹ (inv_smul_smul g τ)) h) (SL2Z_action_implies_mobius g rfl)

variable {F : Type} [Field F] [NumberField F]

private lemma valuation_lt_one_of_indicator_eq_one {v : HeightOneSpectrum (𝓞 F)} {x : F}
    (h : valuation_log_at v x = 1) : v.valuation F x < 1 := by
  unfold valuation_log_at at h
  have h0 : v.valuation F x ≠ 0 := by
    intro h0
    rw [h0, WithZero.log_zero] at h
    simp at h
  rw [← WithZero.exp_log h0, show WithZero.log (v.valuation F x) = -1 by omega,
    ← WithZero.exp_zero, WithZero.exp_lt_exp]
  norm_num

private lemma valuation_eq_one_of_indicator_zero {v : HeightOneSpectrum (𝓞 F)} {x : F} (hx : x ≠ 0)
    (h : valuation_log_at v x = 0) : v.valuation F x = 1 := by
  unfold valuation_log_at at h
  have h0 : v.valuation F x ≠ 0 := (Valuation.ne_zero_iff _).2 hx
  rw [← WithZero.exp_log h0, show WithZero.log (v.valuation F x) = 0 by omega, WithZero.exp_zero]

private lemma indicator_preserved_under_comap {K L : Type} [Field K] [NumberField K] [Field L] [NumberField L]
    [Algebra K L] (q : HeightOneSpectrum (𝓞 K)) (w : HeightOneSpectrum (𝓞 L))
    (hw : w.asIdeal.comap (algebraMap (𝓞 K) (𝓞 L)) = q.asIdeal) {x : K} (h : valuation_log_at q x = 0) :
    valuation_log_at w (algebraMap K L x) = 0 := by
  rcases eq_or_ne x 0 with rfl | hx
  · simp [valuation_log_at]
  have : w.asIdeal.LiesOver q.asIdeal := ⟨hw.symm⟩
  unfold valuation_log_at
  rw [← HeightOneSpectrum.valuation_liesOver L q w x, valuation_eq_one_of_indicator_zero hx h, one_pow,
    WithZero.log_one, neg_zero]

private lemma ideal_lifting_along_extension {L M : Type} [Field L] [NumberField L] [Field M] [NumberField M]
    [Algebra L M] (w : HeightOneSpectrum (𝓞 L)) :
    ∃ w' : HeightOneSpectrum (𝓞 M), w'.asIdeal.comap (algebraMap (𝓞 L) (𝓞 M)) = w.asIdeal := by
  obtain ⟨⟨Q, hQp, hQl⟩⟩ := (inferInstance : Nonempty (w.asIdeal.primesOver (𝓞 M)))
  exact ⟨⟨Q, hQp, Ideal.ne_bot_of_liesOver_of_ne_bot w.ne_bot Q⟩, hQl.over.symm⟩

private lemma uniformizer_existence_two_step {K L M : Type} [Field K] [NumberField K] [Field L] [NumberField L]
    [Algebra K L] [Field M] [NumberField M] [Algebra L M] (q : HeightOneSpectrum (𝓞 K))
    (w : HeightOneSpectrum (𝓞 L)) (hw : w.asIdeal.comap (algebraMap (𝓞 K) (𝓞 L)) = q.asIdeal)
    (w' : HeightOneSpectrum (𝓞 M)) (hw' : w'.asIdeal.comap (algebraMap (𝓞 L) (𝓞 M)) = w.asIdeal) :
    ∃ ϖ : K, valuation_log_at q ϖ = 1 ∧ w'.valuation M (algebraMap L M (algebraMap K L ϖ)) < 1 := by
  obtain ⟨u, hu⟩ := q.intValuation_exists_uniformizer
  have : w.asIdeal.LiesOver q.asIdeal := ⟨hw.symm⟩
  have : w'.asIdeal.LiesOver w.asIdeal := ⟨hw'.symm⟩
  have boolean_component_weight : q.valuation K (algebraMap (𝓞 K) K u) = WithZero.exp (-1) := by
    rw [HeightOneSpectrum.valuation_of_algebraMap, hu]
  refine ⟨algebraMap (𝓞 K) K u, by simp [valuation_log_at, boolean_component_weight], ?_⟩
  rw [← HeightOneSpectrum.valuation_liesOver M w w', ← HeightOneSpectrum.valuation_liesOver L q w, boolean_component_weight]
  have h1 : (WithZero.exp (-1 : ℤ)) < 1 := by
    rw [← WithZero.exp_zero, WithZero.exp_lt_exp]
    norm_num
  exact pow_lt_one₀ zero_le (pow_lt_one₀ zero_le h1
    (Ideal.IsDedekindDomain.ramificationIdx'_ne_zero_of_liesOver w.asIdeal q.ne_bot))
    (Ideal.IsDedekindDomain.ramificationIdx'_ne_zero_of_liesOver w'.asIdeal w.ne_bot)

end Helpers

open Classical in
private lemma main_elliptic_curve_congruence_estimate (hT : axiom_bundle_for_modular_invariant_program) {K L : Type} [Field K] [NumberField K]
    [Field L] [NumberField L] [Algebra K L] [FiniteDimensional K L] [IsGalois K L]
    (ι : L →+* ℂ) (p : ℕ) [Fact p.Prime] (hp : 1000 ≤ p) (W : WeierstrassCurve K) (hΔ : W.Δ ≠ 0)
    (e : (Fin 2 → ZMod p) →+ (W.baseChange L).toAffine.Point)
    (he : Function.Injective e ∧ ∀ T, p • T = 0 → T ∈ e.range) (τ : ℍ)
    (hτ : ∃ Λ : PeriodPair, period_pair_matches_invariants (W.map (ι.comp (algebraMap K L))) Λ ∧
      (τ : ℂ) = Λ.ω₁ / Λ.ω₂ ∧ ∀ v : Fin 2 → ZMod p, v ≠ 0 →
        ι ((e v).xRep 0) = Λ.weierstrassP (((v 0).val * Λ.ω₂ - (v 1).val * Λ.ω₁) / p) -
          ι (algebraMap K L W.b₂) / 12)
    (l : ℕ) (hl : l.Prime) (h_norm_bound_5 : 5 ≤ l) (ring_equiv_mul_div_identity : l ≠ p) {M : Type} [Field M] [NumberField M]
    [Algebra L M] (ιM : M →+* ℂ) (incl_mem : ιM.comp (algebraMap L M) = ι)
    (hζ : ∃ z : M, ιM z = std_add_char_zmod p)
    (preservation : ∀ (τ₀ : ℍ) (A : Matrix (Fin 2) (Fin 2) ℤ), A.det = l → perm_preserves_agreement_sets A τ₀ τ₀ →
      (∃ x : M, ιM x = modular_j_invariant_ratio τ₀) ∧ ∀ (k : Fin 3) (v : Fin 2 → ZMod p), v ≠ 0 →
        ∃ x : M, ιM x = power_of_twelve_p k p * scaled_weierstrass_triple k p v τ₀)
    (q : HeightOneSpectrum (𝓞 K)) (hq : Ideal.absNorm q.asIdeal = l)
    (w : HeightOneSpectrum (𝓞 L)) (hw : w.asIdeal.comap (algebraMap (𝓞 K) (𝓞 L)) = q.asIdeal)
    (w' : HeightOneSpectrum (𝓞 M)) (hw' : w'.asIdeal.comap (algebraMap (𝓞 L) (𝓞 M)) = w.asIdeal)
    (ϖ : K) (hϖ : valuation_log_at q ϖ = 1) (h_aux : w'.valuation M (algebraMap L M (algebraMap K L ϖ)) < 1)
    (hj : j_invariant_variant W ≠ 0 ∧ j_invariant_variant W ≠ 1728 ∧ valuation_log_at q (j_invariant_variant W) = 0 ∧ valuation_log_at q (j_invariant_variant W - 1728) = 0)
    (σ : L ≃ₐ[K] L) (hσ : fixed_point_mod_prime_ideal l w σ) (h_matrix : Matrix (Fin 2) (Fin 2) (ZMod p))
    (h_sum_log_nonneg : ∀ v, WeierstrassCurve.Affine.Point.map (W' := W) (σ : L →ₐ[K] L) (e v) = e (h_matrix.mulVec v)) :
    ∃ (τ₀ : ℍ) (A' : Matrix (Fin 2) (Fin 2) ℤ) (j₀ : M), A'.det = l ∧ perm_preserves_agreement_sets A' τ₀ τ₀ ∧
      A'.map ((↑) : ℤ → ZMod p) = h_matrix ∧ ιM j₀ = modular_j_invariant_ratio τ₀ ∧
      w'.valuation M ((algebraMap L M (algebraMap K L (j_invariant_variant W)) - j₀) ^ 2) ≤
        w'.valuation M (algebraMap L M (algebraMap K L ϖ)) ∧
      ∀ (k : Fin 3) (v : Fin 2 → ZMod p), v ≠ 0 → ∃ x : M,
        ιM x = power_of_twelve_p k p * scaled_weierstrass_triple k p v τ₀ ∧
        w'.valuation M (algebraMap L M (weber_function_value k p W (e v)) - x) < 1 := by
  obtain ⟨τ₀, A, j₀, hA, h_tau_pos, sieve_bound, nonvanishing_persists_on_closed_ball_valuation_transfer_conjugat⟩ := valuation_bound_for_j_invariant_difference hT ι l hl h_norm_bound_5 ιM incl_mem
    (fun τ₀ A h₁ h₂ => (preservation τ₀ A h₁ h₂).1) q hq w hw w' hw' ϖ hϖ (j_invariant_variant W)
    (Or.inr (Or.inr ⟨hj.2.2.1, hj.2.2.2⟩))
  have h_approx_bound_6 : w'.valuation M (algebraMap L M (algebraMap K L (j_invariant_variant W)) - j₀) < 1 := by
    by_contra h
    replace h := not_lt.1 h
    have h2 : 1 ≤ w'.valuation M ((algebraMap L M (algebraMap K L (j_invariant_variant W)) - j₀) ^ 2) := by
      rw [map_pow]
      exact one_le_pow₀ h
    exact lt_irrefl _ ((h2.trans nonvanishing_persists_on_closed_ball_valuation_transfer_conjugat).trans_lt h_aux)
  have h_j_in_q : q.valuation K (j_invariant_variant W) ≤ 1 := (valuation_eq_one_of_indicator_zero hj.1 hj.2.2.1).le
  obtain ⟨g, hg⟩ := height_one_spectrum_main_valuation_height_bounds_5_2 hT ι p W e he τ hτ hΔ l hl h_norm_bound_5 ring_equiv_mul_div_identity ιM incl_mem hζ
    (fun τ₀ A h₁ h₂ => (preservation τ₀ A h₁ h₂).2) q hq w hw w' hw' h_j_in_q τ₀ A hA h_tau_pos j₀ sieve_bound h_approx_bound_6
  have hA₁ : (g.1 * (A * (g⁻¹).1)).det = l := by
    rw [Matrix.det_mul, Matrix.det_mul, Matrix.SpecialLinearGroup.det_coe,
      Matrix.SpecialLinearGroup.det_coe, hA, one_mul, mul_one]
  have hj₁ : ιM j₀ = modular_j_invariant_ratio (g • τ₀) := sieve_bound.trans ((hT.fiber_cardinality_bound_weierstrass_curve_lattice_embedding.2 τ₀ (g • τ₀)).2 ⟨g, rfl⟩)
  obtain ⟨A', h_lifting_exists, lifting_galois_weierstrass, matrix_lift_exists⟩ := matrix_lifting_galois_weierstrass hT ι p hp W e he τ hτ hΔ l hl
    h_norm_bound_5 ring_equiv_mul_div_identity ιM incl_mem q hq w hw w' hw' hj σ hσ h_matrix h_sum_log_nonneg (g • τ₀) _ hA₁ (relation_invariance_under_sl2z g h_tau_pos) j₀ hj₁ h_approx_bound_6 hg
  exact ⟨g • τ₀, A', j₀, h_lifting_exists, lifting_galois_weierstrass, matrix_lift_exists, hj₁, nonvanishing_persists_on_closed_ball_valuation_transfer_conjugat, hg⟩

private lemma reduction_not_scalar_mod_p {p l : ℕ} [Fact p.Prime] (hl : l.Prime) (ring_equiv_mul_div_identity : 4 * l < p ^ 2)
    {A : Matrix (Fin 2) (Fin 2) ℤ} {τ₀ : ℍ} (hA : A.det = l) (h_tau_pos : perm_preserves_agreement_sets A τ₀ τ₀) (s : ZMod p) :
    A.map ((↑) : ℤ → ZMod p) ≠ s • 1 := by
  intro hs
  have height_zero_one_bound : ((A 0 1 : ℤ) : ZMod p) = 0 := by simpa using congrFun (congrFun hs 0) 1
  have eval_sum_result : ((A 1 0 : ℤ) : ZMod p) = 0 := by simpa using congrFun (congrFun hs 1) 0
  have h_val_bound_8 : ((A 0 0 : ℤ) : ZMod p) = s := by simpa using congrFun (congrFun hs 0) 0
  have hd_one_one : ((A 1 1 : ℤ) : ZMod p) = s := by simpa using congrFun (congrFun hs 1) 1
  obtain ⟨b', hb'⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd _ p).1 height_zero_one_bound
  obtain ⟨c', hc'⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd _ p).1 eval_sum_result
  obtain ⟨u, hu⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd (A 0 0 - A 1 1) p).1
    (by push_cast; rw [h_val_bound_8, hd_one_one, sub_self])
  rw [Matrix.det_fin_two] at hA
  obtain ⟨-, h⟩ := h_tau_pos
  set a := A 0 0
  set b := A 0 1
  set c := A 1 0
  set d := A 1 1
  have hy := τ₀.im_pos
  have hasFDeriv_re_of_hasDerivAt : (a : ℝ) * τ₀.re + b = (c * τ₀.re + d) * τ₀.re - c * τ₀.im ^ 2 := by
    have := congrArg Complex.re h
    simp at this
    linear_combination this
  have hasFDeriv_im_of_hasDerivAt : ((a : ℝ) - d - 2 * c * τ₀.re) * τ₀.im = 0 := by
    have := congrArg Complex.im h
    simp at this
    linear_combination this
  have block_sign_matrix : (a : ℝ) - d = 2 * c * τ₀.re := by
    have := (mul_eq_zero.1 hasFDeriv_im_of_hasDerivAt).resolve_right hy.ne'
    linarith
  have hD : (((a - d) ^ 2 + 4 * b * c : ℤ) : ℝ) = -4 * c ^ 2 * τ₀.im ^ 2 := by
    push_cast
    linear_combination (4 * (c : ℝ)) * hasFDeriv_re_of_hasDerivAt + ((a : ℝ) - d - 2 * c * τ₀.re) * block_sign_matrix
  have h_obtain_mid : (a - d) ^ 2 + 4 * b * c ≤ 0 := by
    have : (((a - d) ^ 2 + 4 * b * c : ℤ) : ℝ) ≤ 0 := by
      rw [hD]
      nlinarith [sq_nonneg (c : ℝ), sq_nonneg τ₀.im]
    exact_mod_cast this
  have one_le_ba_aeval : -4 * (l : ℤ) ≤ (a - d) ^ 2 + 4 * b * c := by nlinarith [sq_nonneg (a + d)]
  have mul_ineq : (a - d) ^ 2 + 4 * b * c = (p : ℤ) ^ 2 * (u ^ 2 + 4 * b' * c') := by
    rw [hu, hb', hc']
    ring
  have h_four_l_lt_p_sq : 4 * (l : ℤ) < (p : ℤ) ^ 2 := by exact_mod_cast ring_equiv_mul_div_identity
  have hp0 : (0 : ℤ) < (p : ℤ) := by exact_mod_cast (Fact.out : p.Prime).pos
  have hp2 : (0 : ℤ) < (p : ℤ) ^ 2 := by positivity
  have transition_matrix_existence : u ^ 2 + 4 * b' * c' = 0 := by
    rw [mul_ineq] at h_obtain_mid one_le_ba_aeval
    have h1 : u ^ 2 + 4 * b' * c' ≤ 0 := by
      by_contra hk
      nlinarith [not_le.1 hk]
    have h2 : -1 < u ^ 2 + 4 * b' * c' := by
      by_contra hk
      nlinarith [not_lt.1 hk]
    omega
  have hD0 : ((a - d) ^ 2 + 4 * b * c : ℤ) = 0 := by rw [mul_ineq, transition_matrix_existence, mul_zero]
  have hc0 : c = 0 := by
    have h0 : (-4 * (c : ℝ) ^ 2 * τ₀.im ^ 2) = 0 := by rw [← hD, hD0, Int.cast_zero]
    have : (c : ℝ) = 0 := by
      have hy2 : τ₀.im ^ 2 ≠ 0 := pow_ne_zero 2 hy.ne'
      have : (c : ℝ) ^ 2 = 0 := by
        have := mul_eq_zero.1 h0
        rcases this with h | h
        · have := mul_eq_zero.1 h
          rcases this with h | h
          · norm_num at h
          · exact h
        · exact absurd h hy2
      exact pow_eq_zero_iff (n := 2) (by norm_num) |>.1 this
    exact_mod_cast this
  have h_a_eq_d : a = d := by
    have : (a : ℝ) = d := by rw [hc0] at block_sign_matrix; push_cast at block_sign_matrix; linarith
    exact_mod_cast this
  have corollary_Q : b = 0 := by
    have : (b : ℝ) = 0 := by rw [hc0, h_a_eq_d] at hasFDeriv_re_of_hasDerivAt; push_cast at hasFDeriv_re_of_hasDerivAt; linarith
    exact_mod_cast this
  rw [hc0, corollary_Q, h_a_eq_d] at hA
  have h2 : (d.natAbs ^ 2 : ℕ) = l := by
    have := congrArg Int.natAbs hA
    simp only [mul_zero, sub_zero, Int.natAbs_mul, Int.natAbs_natCast] at this
    rw [sq]
    exact this
  exact Nat.Prime.not_prime_pow le_rfl (h2 ▸ hl)

open Classical in
theorem galois_action_matrix_not_scalar (hT : axiom_bundle_for_modular_invariant_program) {K L : Type} [Field K] [NumberField K] [Field L] [NumberField L] [Algebra K L]
    [FiniteDimensional K L] [IsGalois K L]
    (ι : L →+* ℂ) (p : ℕ) [Fact p.Prime] (hp : 1000 ≤ p) (W : WeierstrassCurve K) (hΔ : W.Δ ≠ 0)
    (e : (Fin 2 → ZMod p) →+ (W.baseChange L).toAffine.Point)
    (he : Function.Injective e ∧ ∀ T, p • T = 0 → T ∈ e.range) (τ : ℍ)
    (hτ : ∃ Λ : PeriodPair, period_pair_matches_invariants (W.map (ι.comp (algebraMap K L))) Λ ∧
      (τ : ℂ) = Λ.ω₁ / Λ.ω₂ ∧ ∀ v : Fin 2 → ZMod p, v ≠ 0 →
        ι ((e v).xRep 0) = Λ.weierstrassP (((v 0).val * Λ.ω₂ - (v 1).val * Λ.ω₁) / p) -
          ι (algebraMap K L W.b₂) / 12)
    (l : ℕ) (hl : l.Prime) (h_norm_bound_5 : 5 ≤ l) (ring_equiv_mul_div_identity : l ≠ p) (h_witness_21 : (3 * l : ℝ) < (p : ℝ) ^ (1 / 4 : ℝ))
    (q : HeightOneSpectrum (𝓞 K)) (hq : Ideal.absNorm q.asIdeal = l)
    (hj : j_invariant_variant W ≠ 0 ∧ j_invariant_variant W ≠ 1728 ∧ valuation_log_at q (j_invariant_variant W) = 0 ∧ valuation_log_at q (j_invariant_variant W - 1728) = 0)
    (w : HeightOneSpectrum (𝓞 L)) (hw : w.asIdeal.comap (algebraMap (𝓞 K) (𝓞 L)) = q.asIdeal)
    (σ : L ≃ₐ[K] L) (hσ : fixed_point_mod_prime_ideal l w σ) (M : Matrix (Fin 2) (Fin 2) (ZMod p))
    (hM : ∀ v, WeierstrassCurve.Affine.Point.map (W' := W) (σ : L →ₐ[K] L) (e v) = e (M.mulVec v)) :
    ∀ s : ZMod p, M ≠ s • 1 := by
  intro s hs
  obtain ⟨Mf, instF, alg_points_inst, alg_struct_morphism, ιM, incl_mem, hζ, preservation⟩ := number_field_extension_with_algebraic_points hT ι p l hl
  obtain ⟨w', hw'⟩ := ideal_lifting_along_extension (M := Mf) w
  obtain ⟨ϖ, hϖ, h_aux⟩ := uniformizer_existence_two_step q w hw w' hw'
  obtain ⟨τ₀, A', j₀, det_bound_divisibility, h_apply_2, is_unit_preserved_under_ring_map, -⟩ := main_elliptic_curve_congruence_estimate hT ι p hp W hΔ e he τ hτ l hl
    h_norm_bound_5 ring_equiv_mul_div_identity ιM incl_mem hζ preservation q hq w hw w' hw' ϖ hϖ h_aux hj σ hσ M hM
  have intertwining_structured_decomposition_partition_3 : (p : ℝ) ^ (1 / 4 : ℝ) ≤ p := by
    calc (p : ℝ) ^ (1 / 4 : ℝ) ≤ (p : ℝ) ^ (1 : ℝ) :=
          Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast (by omega : 1 ≤ p)) (by norm_num)
      _ = p := Real.rpow_one _
  have h_mem_integer_ne : 3 * l < p := by exact_mod_cast h_witness_21.trans_le intertwining_structured_decomposition_partition_3
  have h_inv_bound : 4 * l < p ^ 2 := by nlinarith
  exact reduction_not_scalar_mod_p hl h_inv_bound det_bound_divisibility h_apply_2 s (is_unit_preserved_under_ring_map.trans hs)

open Classical in
theorem galois_weierstrass_torsion_point (hT : axiom_bundle_for_modular_invariant_program) {K L : Type} [Field K] [NumberField K] [Field L] [NumberField L] [Algebra K L]
    [FiniteDimensional K L] [IsGalois K L]
    (ι : L →+* ℂ) (p : ℕ) [Fact p.Prime] (hp : 1000 ≤ p) (W : Fin 2 → WeierstrassCurve K) (hΔ : ∀ i, (W i).Δ ≠ 0)
    (e : ∀ i, (Fin 2 → ZMod p) →+ ((W i).baseChange L).toAffine.Point)
    (he : ∀ i, Function.Injective (e i) ∧ ∀ T, p • T = 0 → T ∈ (e i).range) (τ : Fin 2 → ℍ)
    (hτ : ∀ i, ∃ Λ : PeriodPair, period_pair_matches_invariants ((W i).map (ι.comp (algebraMap K L))) Λ ∧
      (τ i : ℂ) = Λ.ω₁ / Λ.ω₂ ∧ ∀ v : Fin 2 → ZMod p, v ≠ 0 →
        ι ((e i v).xRep 0) = Λ.weierstrassP (((v 0).val * Λ.ω₂ - (v 1).val * Λ.ω₁) / p) -
          ι (algebraMap K L (W i).b₂) / 12)
    {t : ZMod p} {N A r : ℕ} {b : Fin r → ℍ → ℂ} {β : Fin r → ℕ → cyclotomic_subring p} {n : ℕ}
    {m : Matrix (Fin 2) (Fin 2) (ZMod p) → Fin r → Fin r → cyclotomic_subring p}
    {R : Matrix (Fin 2) (Fin 2) (ZMod p) → ℍ → ℍ → ℂ} (hR : pseudodifferential_structure t N A r b β n m R) (ψ : Matrix (Fin 2) (Fin 2) (ZMod p)) (hψ : ψ.det = t) (ht : t ≠ 0) (ρ : L)
    (hρ : ι ρ = R ψ (τ 0) (τ 1)) (h_q_pow_le_rho : ρ ≠ 0) (l : ℕ) (hl : l.Prime) (h_norm_bound_5 : 5 ≤ l) (ring_equiv_mul_div_identity : l ≠ p)
    (h_witness_21 : (3 * l : ℝ) < (p : ℝ) ^ (1 / 4 : ℝ)) (q : HeightOneSpectrum (𝓞 K))
    (hq : Ideal.absNorm q.asIdeal = l)
    (hj : ∀ i, (j_invariant_variant (W i) = 0 ∧ l % 3 = 1) ∨ (j_invariant_variant (W i) = 1728 ∧ l % 4 = 1) ∨
      (j_invariant_variant (W i) ≠ 0 ∧ j_invariant_variant (W i) ≠ 1728 ∧ valuation_log_at q (j_invariant_variant (W i)) = 0 ∧ valuation_log_at q (j_invariant_variant (W i) - 1728) = 0))
    (w : HeightOneSpectrum (𝓞 L)) (hw : w.asIdeal.comap (algebraMap (𝓞 K) (𝓞 L)) = q.asIdeal)
    (σ : L ≃ₐ[K] L) (hσ : fixed_point_mod_prime_ideal l w σ) (M : Fin 2 → Matrix (Fin 2) (Fin 2) (ZMod p))
    (hM : ∀ i (v : Fin 2 → ZMod p), WeierstrassCurve.Affine.Point.map (W' := W i) (σ : L →ₐ[K] L) (e i v) =
      e i ((M i).mulVec v))
    (h_degree_cond : ψ * M 0 = M 1 * ψ ∨ (W 0 = W 1 ∧ τ 0 = τ 1 ∧ (∀ v : Fin 2 → ZMod p, (e 0 v).xRep 0 = (e 1 v).xRep 0) ∧
      ∃ (a c : ZMod p) (J : Matrix (Fin 2) (Fin 2) (ZMod p)), ψ = a • 1 + J ∧ J.trace = 0 ∧ J ≠ 0 ∧
        M 0 * J = c • (J * M 0))) :
    height_one_spectrum_bound_condition_valuation_height_bounds_5 p A N ρ (algebraMap K L (j_invariant_variant (W 0))) (algebraMap K L (j_invariant_variant (W 1))) w
      (⌊(p : ℝ) ^ (1 / 4 : ℝ) / (3 * l)⌋₊ * (w.asIdeal.ramificationIdx (𝓞 K) : ℝ) / 6) := by
  by_cases hs : ∃ i, j_invariant_variant (W i) = 0 ∨ j_invariant_variant (W i) = 1728
  · exact isogeny_height_bound_main_valuation_height_bounds_5_2 hT ι p hp W hΔ e he τ hτ hR ψ hψ ht ρ hρ h_q_pow_le_rho l hl
      h_norm_bound_5 ring_equiv_mul_div_identity h_witness_21 q hq hj w hw hs σ hσ M hM h_degree_cond
  have hgen : ∀ i, j_invariant_variant (W i) ≠ 0 ∧ j_invariant_variant (W i) ≠ 1728 ∧ valuation_log_at q (j_invariant_variant (W i)) = 0 ∧
      valuation_log_at q (j_invariant_variant (W i) - 1728) = 0 := by
    intro i
    have hi : j_invariant_variant (W i) ≠ 0 ∧ j_invariant_variant (W i) ≠ 1728 := by
      refine ⟨fun h => hs ⟨i, Or.inl h⟩, fun h => hs ⟨i, Or.inr h⟩⟩
    rcases hj i with h | h | h
    · exact absurd h.1 hi.1
    · exact absurd h.1 hi.2
    · exact h
  obtain ⟨Mf, instF, alg_points_inst, alg_struct_morphism, ιM, incl_mem, hζ, preservation⟩ := number_field_extension_with_algebraic_points hT ι p l hl
  obtain ⟨w', hw'⟩ := ideal_lifting_along_extension (M := Mf) w
  obtain ⟨ϖ, hϖ, h_aux⟩ := uniformizer_existence_two_step q w hw w' hw'
  have hK₀ : ∀ k : ℕ, k ≤ ⌊(p : ℝ) ^ (1 / 4 : ℝ) / (3 * l)⌋₊ →
      (k : ℝ) ≤ (p : ℝ) ^ (1 / 4 : ℝ) / (3 * l) :=
    fun k hk => (Nat.le_floor_iff (by positivity)).1 hk
  have cl_plus_aj_bound : (N * ⌊(p : ℝ) ^ (1 / 4 : ℝ) / (3 * l)⌋₊ * (w.asIdeal.ramificationIdx (𝓞 K) : ℝ) / 6) ≤
      valuation_log_at w ρ := by
    rcases h_degree_cond with h | ⟨hW, obtain_result, hx, a, c, J, h_psi_zero, h_witness_46, j_squared_eq_neg_one, height_sum_bound_3⟩
    · have h_sequence_prop := fun i => main_elliptic_curve_congruence_estimate hT ι p hp (W i) (hΔ i) (e i) (he i) (τ i) (hτ i)
        l hl h_norm_bound_5 ring_equiv_mul_div_identity ιM incl_mem hζ preservation q hq w hw w' hw' ϖ hϖ h_aux (hgen i) σ hσ (M i) (hM i)
      choose τ₀ A' j₀ det_bound_divisibility h_apply_2 is_unit_preserved_under_ring_map sieve_bound nonvanishing_persists_on_closed_ball_valuation_transfer_conjugat hmt using h_sequence_prop
      obtain ⟨X₀, h_x_nonneg, h_lattice_approx_conclusion⟩ := pocklington_lattice_approximation hT p l hl h_witness_21 (τ₀ 0) (τ₀ 1) (A' 0) (A' 1)
        (det_bound_divisibility 0) (det_bound_divisibility 1) (h_apply_2 0) (h_apply_2 1) ψ (hψ ▸ ht) (Or.inl (by rw [is_unit_preserved_under_ring_map 0, is_unit_preserved_under_ring_map 1]; exact h))
      exact main_height_lower_bound_valuation_height_bounds_5 hT ι p hp W hΔ e he τ hτ hR ψ hψ ht ρ hρ h_q_pow_le_rho l hl h_norm_bound_5 ring_equiv_mul_div_identity ιM incl_mem hζ preservation
        q hq w hw w' hw' ϖ hϖ hgen τ₀ A' det_bound_divisibility h_apply_2 j₀ sieve_bound nonvanishing_persists_on_closed_ball_valuation_transfer_conjugat hmt X₀ h_x_nonneg _
        (fun k from_membership hk => h_lattice_approx_conclusion k from_membership (hK₀ k hk))
    · obtain ⟨τ₀, A', j₀, det_bound_divisibility, h_apply_2, is_unit_preserved_under_ring_map, sieve_bound, nonvanishing_persists_on_closed_ball_valuation_transfer_conjugat, hmt⟩ := main_elliptic_curve_congruence_estimate hT ι p hp (W 0)
        (hΔ 0) (e 0) (he 0) (τ 0) (hτ 0) l hl h_norm_bound_5 ring_equiv_mul_div_identity ιM incl_mem hζ preservation q hq w hw w' hw' ϖ hϖ h_aux (hgen 0)
        σ hσ (M 0) (hM 0)
      obtain ⟨X₀, h_x_nonneg, h_lattice_approx_conclusion⟩ := pocklington_lattice_approximation hT p l hl h_witness_21 τ₀ τ₀ A' A' det_bound_divisibility det_bound_divisibility h_apply_2 h_apply_2 ψ
        (hψ ▸ ht) (Or.inr ⟨rfl, rfl, a, c, J, h_psi_zero, h_witness_46, j_squared_eq_neg_one, by rw [is_unit_preserved_under_ring_map]; exact height_sum_bound_3⟩)
      have hwv : ∀ (k : Fin 3) v, weber_function_value k p (W 1) (e 1 v) = weber_function_value k p (W 0) (e 0 v) := by
        intro k v
        simp only [weber_function_value, ← hx v, hW]
      refine main_height_lower_bound_valuation_height_bounds_5 hT ι p hp W hΔ e he τ hτ hR ψ hψ ht ρ hρ h_q_pow_le_rho l hl h_norm_bound_5 ring_equiv_mul_div_identity ιM incl_mem hζ preservation
        q hq w hw w' hw' ϖ hϖ hgen (fun _ => τ₀) (fun _ => A') (fun _ => det_bound_divisibility) (fun _ => h_apply_2)
        (fun _ => j₀) (fun _ => sieve_bound) ?_ ?_ X₀ h_x_nonneg _ (fun k from_membership hk => h_lattice_approx_conclusion k from_membership (hK₀ k hk))
      · refine Fin.forall_fin_two.2 ⟨nonvanishing_persists_on_closed_ball_valuation_transfer_conjugat, ?_⟩
        simpa only [hW] using nonvanishing_persists_on_closed_ball_valuation_transfer_conjugat
      · refine Fin.forall_fin_two.2 ⟨hmt, fun k v boolean_component_weight => ?_⟩
        rw [hwv]
        exact hmt k v boolean_component_weight
  unfold height_one_spectrum_bound_condition_valuation_height_bounds_5 height_one_weighted_sum
  rw [indicator_preserved_under_comap q w hw (hgen 0).2.2.1, indicator_preserved_under_comap q w hw (hgen 1).2.2.1]
  simp only [Int.cast_zero, min_self, add_zero, mul_zero, zero_add]
  convert cl_plus_aj_bound using 1
  ring

end valuation_height_bounds_4
