module
public import Proofs.modular_valuation_height
public import Proofs.q_expansion_conjecture_2
public import Proofs.elliptic_valuation_period
public import Proofs.valuation_ramification_sum

@[expose] public section

namespace valuation_height_bounds_3

open diophantine_approximation_height_bounds IsDedekindDomain NumberField Real Module UpperHalfPlane Matrix
open scoped MatrixGroups Classical NNReal

section section_ctx_5

variable {K : Type} [Field K] [NumberField K] (u : HeightOneSpectrum (𝓞 K))

private lemma valuation_le_one_implies_log_index_nonneg {x : K} (h : u.valuation K x ≤ 1) :
    0 ≤ valuation_log_at u x := by
  rcases eq_or_ne x 0 with rfl | hx
  · simp [valuation_log_at]
  have boolean_component_weight : u.valuation K x ≠ 0 := (Valuation.ne_zero_iff _).2 hx
  have hl : WithZero.log (u.valuation K x) ≤ 0 := by
    rw [← WithZero.exp_le_exp, WithZero.exp_log boolean_component_weight, WithZero.exp_zero]
    exact h
  unfold valuation_log_at
  omega

private lemma valuation_eq_one_implies_log_index_zero {x : K} (h : u.valuation K x = 1) :
    valuation_log_at u x = 0 := by
  simp [valuation_log_at, h]

private lemma log_index_zero_implies_valuation_eq_one {x : K} (hx : x ≠ 0) (h : valuation_log_at u x = 0) :
    u.valuation K x = 1 := by
  have boolean_component_weight : u.valuation K x ≠ 0 := (Valuation.ne_zero_iff _).2 hx
  have hl : WithZero.log (u.valuation K x) = 0 := by simpa [valuation_log_at] using h
  rw [← WithZero.exp_log boolean_component_weight, hl, WithZero.exp_zero]

private lemma valuation_of_naturals_le_one_valuation_height_bounds_5 (n : ℕ) : u.valuation K n ≤ 1 := by
  simpa using u.valuation_le_one (K := K) (n : 𝓞 K)

end section_ctx_5

section Torsion

variable {F L : Type} [Field F] [Field L] [Algebra F L]

private lemma galois_map_preserves_x_coordinate {W : WeierstrassCurve F} (σ : L ≃ₐ[F] L)
    (P : (W.baseChange L).toAffine.Point) :
    (WeierstrassCurve.Affine.Point.map (W' := W) (σ : L →ₐ[F] L) P).xRep 0 = σ (P.xRep 0) := by
  rcases P with _ | ⟨x, y, h⟩
  · simp [WeierstrassCurve.Affine.Point.map, WeierstrassCurve.Affine.Point.xRep]
  · simp [WeierstrassCurve.Affine.Point.map_some]

private lemma galois_map_preserves_nonzero_point {W : WeierstrassCurve F} (σ : L ≃ₐ[F] L)
    {P : (W.baseChange L).toAffine.Point} (hP : P ≠ 0) :
    WeierstrassCurve.Affine.Point.map (W' := W) (σ : L →ₐ[F] L) P ≠ 0 := by
  rcases P with _ | ⟨x, y, h⟩
  · exact absurd rfl hP
  · rw [WeierstrassCurve.Affine.Point.map_some]
    exact WeierstrassCurve.Affine.Point.some_ne_zero _

end Torsion

private lemma c4_c6_delta_j_invariant_identity {F : Type} [Field F] (W : WeierstrassCurve F) (hΔ : W.Δ ≠ 0) :
    (W.c₄ * W.c₆ / W.Δ) ^ 12 = j_invariant_variant W ^ 4 * (j_invariant_variant W - 1728) ^ 6 / W.Δ ^ 2 := by
  have h1 : j_invariant_variant W - 1728 = W.c₆ ^ 2 / W.Δ := by
    rw [j_invariant_variant, eq_div_iff hΔ, sub_mul, div_mul_cancel₀ _ hΔ]
    linear_combination (-1 : F) * W.c_relation
  rw [h1, j_invariant_variant]
  field_simp

variable {F L : Type} [Field F] [NumberField F] [Field L] [NumberField L] [Algebra F L]
  [FiniteDimensional F L] [IsGalois F L]

omit [FiniteDimensional F L] [IsGalois F L] in
private lemma valuation_extends_to_extension {w : HeightOneSpectrum (𝓞 L)}
    {v : HeightOneSpectrum (𝓞 F)} (hwv : lies_over_height_one w v) {x : F} (hx : v.valuation F x = 1) :
    w.valuation L (algebraMap F L x) = 1 := by
  have hx0 : x ≠ 0 := by
    rintro rfl
    rw [map_zero] at hx
    exact zero_ne_one hx
  refine log_index_zero_implies_valuation_eq_one w ((map_ne_zero _).2 hx0) ?_
  rw [valuation_compatibility_algebra_map hwv, valuation_eq_one_implies_log_index_zero v hx, mul_zero]

theorem scalar_matrix_from_galois
    (det_bound : theta_modular_covariance) (h_w_le_lift : existence_of_beta_sequence_valuation_height_bounds_5) (noetherian_implies_local_constancy : eisenstein_relations) (h_tau_2 : distinct_j_invariants_and_beta_pair)
    (h_intro_var_13 : sl2_action_polynomial_identity) (h_jacobian_comp : matrix_factorization_finite_set) (h_gen_membership : j_invariant_surjective_equiv) (left_kernel_of_one_minus_eps : j_equals_analytic_j_valuation_height_bounds_5)
    (h_q_plus_one_bound : single_function_q_expansion_conjecture_valuation_height_bounds_5_3) (h_q_lt_two_pow : vector_q_expansion_conjecture_valuation_height_bounds_5_3)
    {W : WeierstrassCurve F} (hΔ : W.Δ ≠ 0) {p : ℕ} [Fact p.Prime] (hp : 37 ≤ p) {ι : L →+* ℂ}
    {ζ : L} (hζ : IsPrimitiveRoot ζ p) (P : Weierstrass_cyclotomic_data F L W p ι ζ) {w : HeightOneSpectrum (𝓞 L)}
    {v : HeightOneSpectrum (𝓞 F)} (hwv : lies_over_height_one w v) (le_self_pow_six : valuation_log_at v (6 * p : F) = 0)
    (hj₁ : v.valuation F (j_invariant_variant W) ≤ 1) (sieve_bound : ¬ v.valuation F (j_invariant_variant W) < 1)
    (hj₂ : ¬ v.valuation F (j_invariant_variant W - 1728) < 1) {σ : L ≃ₐ[F] L}
    {M : Matrix (Fin 2) (Fin 2) (ZMod p)} (hσ : valuation_fixed_by_galois_valuation_height_bounds_5 w σ) (hM : galois_action_on_torsion_valuation_height_bounds_5 P.e σ M) :
    ∃ s : ZMod p, M = s • 1 := by
  have hj : 0 ≤ valuation_log_at v (j_invariant_variant W) := valuation_le_one_implies_log_index_nonneg v hj₁
  have index_bound : v.valuation F (j_invariant_variant W) = 1 := le_antisymm hj₁ (not_lt.1 sieve_bound)
  have h_1728_ne_zero : v.valuation F (1728 : F) ≤ 1 := by
    exact_mod_cast valuation_of_naturals_le_one_valuation_height_bounds_5 v 1728
  have h_j_invariant_val : v.valuation F (j_invariant_variant W - 1728) = 1 :=
    le_antisymm ((Valuation.map_sub _ _ _).trans (max_le hj₁ h_1728_ne_zero)) (not_lt.1 hj₂)
  obtain ⟨j_invariant_from_period_pair, h_s_lt_j_plus_l⟩ : ∃ j_invariant_from_period_pair : L, j_invariant_from_period_pair = algebraMap F L (j_invariant_variant W) := ⟨_, rfl⟩
  have h_nilpotent : w.valuation L j_invariant_from_period_pair = 1 := by rw [h_s_lt_j_plus_l]; exact valuation_extends_to_extension hwv index_bound
  have valuation_j_inv : w.valuation L (j_invariant_from_period_pair - 1728) = 1 := by
    rw [h_s_lt_j_plus_l, ← map_ofNat (algebraMap F L) 1728, ← map_sub]
    exact valuation_extends_to_extension hwv h_j_invariant_val
  set X : (Fin 2 → ZMod p) → L := fun b => (P.e b).xRep 0 + algebraMap F L W.b₂ / 12 with hX
  set C : L := algebraMap F L (W.c₄ * W.c₆ / W.Δ) with hC
  set D : L := algebraMap F L W.Δ ^ 2 with hD
  have h_mono : C ^ 12 = j_invariant_from_period_pair ^ 4 * (j_invariant_from_period_pair - 1728) ^ 6 / D := by
    rw [hC, ← map_pow, c4_c6_delta_j_invariant_identity W hΔ, map_div₀, map_mul, map_pow, map_pow,
      map_pow, map_sub, map_ofNat, h_s_lt_j_plus_l]
  have h_proportionality : w.valuation L (C ^ 12) * w.valuation L D = 1 := by
    have hD0 : D ≠ 0 := pow_ne_zero _ ((map_ne_zero _).2 hΔ)
    rw [← map_mul, h_mono, div_mul_cancel₀ _ hD0, map_mul, map_pow, map_pow, h_nilpotent, valuation_j_inv]
    simp
  have hint : ∀ a, a ≠ 0 → w.valuation L (C * X a) ≤ 1 := by
    intro a ha
    have hY := valuation_bound_j_invariant_expression det_bound h_w_le_lift noetherian_implies_local_constancy h_tau_2 h_intro_var_13 h_jacobian_comp h_gen_membership left_kernel_of_one_minus_eps hΔ hp hζ P hwv le_self_pow_six
      hj a ha
    have h12 : w.valuation L ((C * X a) ^ 12) ≤ 1 := by
      have e : (C * X a) ^ 12 = C ^ 12 * D * (X a ^ 12 / D) := by
        have hD0 : D ≠ 0 := pow_ne_zero _ ((map_ne_zero _).2 hΔ)
        field_simp
      rw [e, map_mul, map_mul, h_proportionality, one_mul]
      exact hY
    rw [map_pow] at h12
    exact (pow_le_one_iff (by norm_num)).1 h12
  have h_inverse_ext : ∀ a, σ (X a) = X (M.mulVec a) := by
    intro a
    simp only [hX]
    rw [map_add, map_div₀, AlgEquiv.commutes, map_ofNat, ← galois_map_preserves_x_coordinate σ, hM a]
  have h_approx_bound_5 : ∀ a, a ≠ 0 → w.valuation L (C * X (M.mulVec a) - C * X a) < 1 := by
    intro a ha
    have h := hσ (C * X a) (hint a ha)
    rwa [map_mul, hC, AlgEquiv.commutes, ← hC, h_inverse_ext] at h
  have hsep : ∀ a b, a ≠ 0 → b ≠ 0 → a ≠ b → a ≠ -b → w.valuation L (C * X a - C * X b) = 1 := by
    intro a b ha hb hab hab'
    have hU := valuation_exact_one_difference_x_coords det_bound h_w_le_lift noetherian_implies_local_constancy h_tau_2 h_intro_var_13 h_jacobian_comp h_gen_membership left_kernel_of_one_minus_eps hΔ hp hζ P hwv le_self_pow_six
      hj a b ha hb hab hab'
    have e : (C * X a - C * X b) ^ 12 =
        C ^ 12 * D * (((P.e a).xRep 0 - (P.e b).xRep 0) ^ 12 / algebraMap F L W.Δ ^ 2) := by
      have hD0 : D ≠ 0 := pow_ne_zero _ ((map_ne_zero _).2 hΔ)
      rw [← hD]
      simp only [hX]
      field_simp
      ring
    have h12 : w.valuation L (C * X a - C * X b) ^ 12 = 1 := by
      rw [← map_pow, e, map_mul, map_mul, h_proportionality, one_mul, hU]
    exact (pow_eq_one_iff_of_nonneg zero_le (by norm_num)).1 h12
  have pm_intertwining : ∀ a, M.mulVec a = a ∨ M.mulVec a = -a := by
    intro a
    rcases eq_or_ne a 0 with rfl | ha
    · left
      simp
    have analytic_at_m : M.mulVec a ≠ 0 := by
      intro h0
      have h := hM a
      rw [h0, map_zero] at h
      exact galois_map_preserves_nonzero_point σ
        (fun h' => ha (P.e_injective (by rw [h', map_zero]))) h
    by_contra kernel_nonzero
    push Not at kernel_nonzero
    have h1 := hsep _ _ analytic_at_m ha kernel_nonzero.1 kernel_nonzero.2
    have h2 := h_approx_bound_5 a ha
    rw [h1] at h2
    exact lt_irrefl _ h2
  have h_nonneg_2 : 7 ≤ p := by omega
  have hμ : ({1, -1} : Finset (Matrix (Fin 2) (Fin 2) (ZMod p))).card ≤ 6 :=
    (Finset.card_le_two).trans (by norm_num)
  obtain ⟨U, hU, hMU⟩ := h_jacobian_comp p {1, -1} M 1 h_nonneg_2 hμ fun a => by
    rcases pm_intertwining a with h | h
    · exact ⟨1, by simp, by simp [h]⟩
    · exact ⟨-1, by simp, by simp [h, Matrix.neg_mulVec]⟩
  rw [Matrix.mul_one] at hMU
  rcases Finset.mem_insert.1 hU with rfl | hU
  · exact ⟨1, by simp [hMU]⟩
  · rw [Finset.mem_singleton.1 hU] at hMU
    exact ⟨-1, by simp [hMU]⟩

end valuation_height_bounds_3
