import Proofs.jacobian_kernel_spanning
import Proofs.finite_place_adelic_bound
import Proofs.adelic_height_bound_3

noncomputable section

namespace bounded_height_framework.height_conjecture_bundle

open diophantine_approximation_height_bounds NumberField Height Module Matrix bounded_height_framework.V.algebraic_independence_bounding bounded_height_framework.V.adelic_transcendence_setup.weighted_family
open Fintype (card)

namespace adelic_height_bounds

theorem padic_norm_dichotomy {p : ℕ} [Fact p.Prime] {r : ℚ} (h : padicNorm p r ≤ p) :
    padicNorm p r ≤ 1 ∨ padicNorm p r = p := by
  by_cases hr : r = 0
  · left
    simp [hr]
  rw [padicNorm.eq_zpow_of_nonzero hr] at h ⊢
  have hp : (1 : ℚ) < p := by exact_mod_cast (Fact.out : p.Prime).one_lt
  rcases le_or_gt (-padicValRat p r) 0 with h0 | h0
  · left
    exact zpow_le_one_of_nonpos₀ hp.le h0
  · right
    have h1 : -padicValRat p r ≤ 1 := by
      by_contra hc
      push_neg at hc
      have := zpow_lt_zpow_right₀ hp hc
      rw [zpow_one] at this
      linarith
    rw [show -padicValRat p r = 1 by omega, zpow_one]

theorem log_ceil_exp_le_two_x {Λ : ℝ} (hΛ : 0 ≤ Λ) : Real.log (⌈Real.exp Λ⌉₊ : ℝ) ≤ Λ + 1 := by
  have h1 : 1 ≤ Real.exp Λ := Real.one_le_exp hΛ
  have hc : (⌈Real.exp Λ⌉₊ : ℝ) < Real.exp Λ + 1 := Nat.ceil_lt_add_one (by positivity)
  have he : 2 ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
  have hle : (⌈Real.exp Λ⌉₊ : ℝ) ≤ Real.exp (Λ + 1) := by
    rw [Real.exp_add]
    nlinarith [Real.exp_pos Λ]
  have hpos : (0 : ℝ) < ⌈Real.exp Λ⌉₊ := lt_of_lt_of_le (by linarith) (Nat.le_ceil _)
  calc Real.log (⌈Real.exp Λ⌉₊ : ℝ) ≤ Real.log (Real.exp (Λ + 1)) := Real.log_le_log hpos hle
    _ = Λ + 1 := Real.log_exp _

end adelic_height_bounds

open adelic_height_bounds in
theorem product_fiber_local_sections : single_object_property := by
  intro hP hU G hD g σ ν _ _ _ _ ρ hcard hρ F _ _ total_coeff_degree x v hT hx
  obtain ⟨s, -, u, hu, h_deformation, -, h_j_bound_5⟩ := hD g (σ ⊕ ν) F x hcard total_coeff_degree hx
  have h_u_fourth_bound : ∀ a, (u a ∘ Sum.inl) ᵥ* Matrix.of v = u a := fun a =>
    jacobian_kernel_identity hT fun i => hu a (ρ i) (hρ i) (hT.1 i)
  have hσ : card σ ≤ g := le_trans (Nat.le_add_right (card σ) (card ν)) (by rw [← Fintype.card_sum]; exact hcard)
  rcases h_deformation (card σ) hσ (Sum.inl ∘ (Fintype.equivFin σ).symm) with hE | hli
  · left
    exact type_equiv_preserves_property (Fintype.equivFin σ).symm hE
  right
  intro N k Ψ A B hΨ hcap hB hA bdd_above_witness
  set e : Fin s → σ → F := fun a => u a ∘ Sum.inl with he
  have matrix_mul_eq_u : ∀ a, e a ᵥ* Matrix.of v = u a := fun a => h_u_fourth_bound a
  have h_ring_extension : LinearIndependent F fun t : σ => fun a => e a t := by
    have := hli.comp (Fintype.equivFin σ) (Fintype.equivFin σ).injective
    simpa [Function.comp_def, he] using this
  obtain ⟨a, hβ⟩ := nonzero_multilinear_map_on_spanning_set Ψ hΨ (span_range_f_is_top h_ring_extension)
  set β := Ψ fun i => e (a i) with h_degree_bound_33
  set Λ : ℝ := (∑ l, ht (x l)) / (g + 1) with hΛ
  have hd : (0 : ℝ) < finrank ℚ F := by exact_mod_cast Module.finrank_pos
  have h_norm_nonzero : 0 ≤ Λ := by
    refine div_nonneg (Finset.sum_nonneg fun l _ => ?_) (by positivity)
    unfold ht
    exact div_nonneg (Height.zero_le_logHeight₁ _) hd.le
  obtain ⟨q, n, hw, hsum⟩ := hP F
  set M : ℕ := ⌈Real.exp Λ⌉₊ with hM
  have hM1 : Real.exp Λ ≤ M := Nat.le_ceil _
  have m_pos_x : (0 : ℝ) < M := lt_of_lt_of_le (Real.exp_pos _) hM1
  have h_submodule_le : ∀ w : InfinitePlace F, A w ≤ N * Real.log M - Real.log (w β) := by
    intro w
    have nonvanishing_log_representation : ∀ i, has_bounded_lift w.1 x (((M : F)⁻¹ • e (a i)) ᵥ* Matrix.of v) := by
      intro i l
      show w _ ≤ 1
      rw [Matrix.smul_vecMul, matrix_mul_eq_u, Pi.smul_apply, smul_eq_mul, mul_div_assoc, map_mul, map_inv₀,
        w.map_natCast]
      rw [inv_mul_le_iff₀ m_pos_x, mul_one]
      exact (h_j_bound_5.1 w (a i) l).trans hM1
    have h := hA w _ nonvanishing_log_representation
    rw [MultilinearMap.map_smul_univ, smul_eq_mul, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
      map_mul, map_pow, map_inv₀, w.map_natCast] at h
    have weight_diff_eq_g : 0 < w β := w.pos_iff.2 hβ
    have he_applied : (0 : ℝ) < ((M : ℝ)⁻¹) ^ N := pow_pos (inv_pos.2 m_pos_x) _
    have hl := (Real.log_le_iff_le_exp (mul_pos he_applied weight_diff_eq_g)).2 h
    rw [Real.log_mul he_applied.ne' weight_diff_eq_g.ne', Real.log_pow, Real.log_inv] at hl
    linarith
  have h_place_bound_7 : ∀ w : FinitePlace F, B w ≤ -Real.log (w β) + k * (n w * Real.log (q w : ℕ) -
      Real.log (Ideal.absNorm w.maximalIdeal.asIdeal)) := by
    intro w
    haveI : Fact (q w : ℕ).Prime := ⟨(q w).2⟩
    obtain ⟨hn, complex_sign_to_zmod2, h_log_le_transfer, hunit⟩ := hw w
    have hN1 : (1 : ℝ) < Ideal.absNorm w.maximalIdeal.asIdeal := by
      have := NumberField.HeightOneSpectrum.one_lt_absNorm (FinitePlace.maximalIdeal w)
      exact_mod_cast this
    have h_val_integrality : (Ideal.absNorm w.maximalIdeal.asIdeal : ℝ) ≤ ((q w : ℕ) : ℝ) ^ n w := by exact_mod_cast h_log_le_transfer
    have integral_valued_implies_bounded_denominator : w (((q w : ℕ)) : F) < 1 := by
      have := complex_sign_to_zmod2 ((q w : ℕ) : ℚ)
      rw [Rat.cast_natCast] at this
      rw [this, padicNorm.padicNorm_p_of_prime]
      have hqr : (1 : ℝ) < (q w : ℕ) := by exact_mod_cast (q w).2.one_lt
      refine pow_lt_one₀ (by positivity) ?_ hn.ne'
      push_cast
      exact inv_lt_one_of_one_lt₀ hqr
    obtain ⟨ρ', h_rho_le_q, norm_rho_w_lt⟩ := h_j_bound_5.2 (q w)
    obtain ⟨π, hπ⟩ := hU F w
    have hr : ∀ a', w ((ρ' a' : ℚ) : F) ≤ 1 ∨ w ((ρ' a' : ℚ) : F) = ((q w : ℕ) : ℝ) ^ n w := by
      intro a'
      rw [complex_sign_to_zmod2]
      rcases padic_norm_dichotomy (h_rho_le_q a') with h1 | h1
      · left
        exact pow_le_one₀ (by exact_mod_cast padicNorm.nonneg _) (by exact_mod_cast h1)
      · right
        rw [h1, Rat.cast_natCast]
    have hc : ∀ l, ∃ c : F, w c ≤ 1 ∧ (w (x l) = 1 → w c ≤ (Ideal.absNorm w.maximalIdeal.asIdeal : ℝ)⁻¹) ∧
        ∀ a', w ((e a' ᵥ* Matrix.of v) l / x l - c * ((ρ' a' : ℚ) : F)) ≤ 1 := by
      intro l
      obtain ⟨c, hc1, hcu, hca⟩ := norm_rho_w_lt w integral_valued_implies_bounded_denominator l
      refine ⟨c, hc1, fun h => hunit c (hcu h), fun a' => ?_⟩
      rw [matrix_mul_eq_u]
      exact hca a'
    have hloc := multilinear_map_adelic_bound w x (Matrix.of v) e (fun a' => ((ρ' a' : ℚ) : F)) _ π hN1 h_val_integrality hπ hr hc Ψ hcap
      (B w) (bdd_above_witness w) a
    have weight_diff_eq_g : 0 < w β := FinitePlace.pos_iff.2 hβ
    have hQp : (0 : ℝ) < ((q w : ℕ) : ℝ) ^ n w := pow_pos (by exact_mod_cast (q w).2.pos) _
    have hMp : (0 : ℝ) < (Ideal.absNorm w.maximalIdeal.asIdeal : ℝ)⁻¹ := inv_pos.2 (by linarith)
    have hl := Real.log_le_log weight_diff_eq_g hloc
    rw [Real.log_mul (pow_pos (mul_pos hQp hMp) _).ne' (Real.exp_pos _).ne', Real.log_exp, Real.log_pow,
      Real.log_mul hQp.ne' hMp.ne', Real.log_inv, Real.log_pow] at hl
    linarith
  have h_sum_bound_11 := norm_sum_le_sup _ _ hsum hβ k (N * Real.log M) A B hB h_submodule_le h_place_bound_7
  refine h_sum_bound_11.trans ?_
  have log_rank_bound : (finrank ℚ F : ℝ) * Λ = (∑ l, logHeight₁ (x l)) / (g + 1) := by
    rw [hΛ, mul_div_assoc', Finset.mul_sum]
    congr 1
    refine Finset.sum_congr rfl fun l _ => ?_
    unfold ht
    rw [mul_div_assoc', mul_div_cancel_left₀ _ hd.ne']
  have h_log_nonneg_4 := log_ceil_exp_le_two_x h_norm_nonzero
  have hN : (0 : ℝ) ≤ N := Nat.cast_nonneg _
  have : (finrank ℚ F : ℝ) * (N * Real.log M) ≤ N * ((finrank ℚ F : ℝ) * Λ + finrank ℚ F) := by
    have := mul_le_mul_of_nonneg_left h_log_nonneg_4 (mul_nonneg hd.le hN)
    nlinarith
  rw [log_rank_bound] at this
  linarith

end bounded_height_framework.height_conjecture_bundle
