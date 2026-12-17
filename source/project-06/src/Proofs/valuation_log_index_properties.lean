module
public import Proofs.inertia_galois_action
public import Proofs.valuation_ramification_sum
public import Proofs.weierstrass_valuation_vector

@[expose] public section

namespace valuation_height_bounds_3

open diophantine_approximation_height_bounds IsDedekindDomain NumberField Real Module UpperHalfPlane Matrix
open scoped MatrixGroups Classical

section section_ctx_5

variable {K : Type} [Field K] [NumberField K] (u : HeightOneSpectrum (𝓞 K))

private lemma height_one_weight_mul {x y : K} (hx : x ≠ 0) (hy : y ≠ 0) :
    valuation_log_at u (x * y) = valuation_log_at u x + valuation_log_at u y := by
  simp only [valuation_log_at, map_mul]
  rw [WithZero.log_mul ((Valuation.ne_zero_iff _).2 hx) ((Valuation.ne_zero_iff _).2 hy)]
  ring

private lemma height_one_weight_pow (x : K) (n : ℕ) : valuation_log_at u (x ^ n) = n * valuation_log_at u x := by
  simp [valuation_log_at, WithZero.log_pow]

private lemma valuation_one_implies_zero_valuation_height_bounds_5 {x : K} (h : u.valuation K x = 1) : valuation_log_at u x = 0 := by
  simp [valuation_log_at, h]

private lemma zero_implies_valuation_one {x : K} (hx : x ≠ 0) (h : valuation_log_at u x = 0) :
    u.valuation K x = 1 := by
  have boolean_component_weight : u.valuation K x ≠ 0 := (Valuation.ne_zero_iff _).2 hx
  have hl : WithZero.log (u.valuation K x) = 0 := by simpa [valuation_log_at] using h
  rw [← WithZero.exp_log boolean_component_weight, hl, WithZero.exp_zero]

private lemma positive_implies_valuation_lt_one {x : K} (h : 0 < valuation_log_at u x) : u.valuation K x < 1 := by
  have hx : x ≠ 0 := by
    rintro rfl
    simp [valuation_log_at] at h
  have boolean_component_weight : u.valuation K x ≠ 0 := (Valuation.ne_zero_iff _).2 hx
  have hl : WithZero.log (u.valuation K x) < 0 := by simp only [valuation_log_at] at h; omega
  rwa [WithZero.log_lt_iff_lt_exp boolean_component_weight, WithZero.exp_zero] at hl

private lemma valuation_of_naturals_bounded (n : ℕ) : u.valuation K n ≤ 1 := by
  simpa using u.valuation_le_one (K := K) (n : 𝓞 K)

private lemma with_zero_mult_eq_one_imp_eq_one {a b : WithZero (Multiplicative ℤ)} (ha : a ≤ 1) (hb : b ≤ 1)
    (h : a * b = 1) : a = 1 :=
  le_antisymm ha (h ▸ mul_le_of_le_one_right' hb)

private lemma valuation_six_p_zero_implies_conditions {p : ℕ} [Fact p.Prime] (h : valuation_log_at u (6 * p : K) = 0) :
    u.valuation K p = 1 ∧ u.valuation K 1728 = 1 := by
  have hp0 : (p : K) ≠ 0 := Nat.cast_ne_zero.2 (Fact.out : p.Prime).ne_zero
  have h_not_in_ideal_3 : u.valuation K (6 * p) = 1 :=
    zero_implies_valuation_one u (mul_ne_zero (by norm_num) hp0) h
  have valuation_bound_3 : u.valuation K 6 ≤ 1 := by exact_mod_cast valuation_of_naturals_bounded u 6
  have h_two_pow_bound : u.valuation K 2 ≤ 1 := by exact_mod_cast valuation_of_naturals_bounded u 2
  have h_val_bound_7 : u.valuation K 3 ≤ 1 := by exact_mod_cast valuation_of_naturals_bounded u 3
  rw [map_mul] at h_not_in_ideal_3
  have reduction_coordinate_height_dichotomy : u.valuation K 6 = 1 := with_zero_mult_eq_one_imp_eq_one valuation_bound_3 (valuation_of_naturals_bounded u p) h_not_in_ideal_3
  have h2 : u.valuation K 2 = 1 := by
    refine with_zero_mult_eq_one_imp_eq_one h_two_pow_bound h_val_bound_7 ?_
    rw [← map_mul]
    norm_num [reduction_coordinate_height_dichotomy]
  refine ⟨with_zero_mult_eq_one_imp_eq_one (valuation_of_naturals_bounded u p) valuation_bound_3 (by rw [mul_comm]; exact h_not_in_ideal_3), ?_⟩
  have : (1728 : K) = 6 ^ 3 * 2 ^ 3 := by norm_num
  rw [this, map_mul, map_pow, map_pow, reduction_coordinate_height_dichotomy, h2]
  simp

private lemma valuation_j_minus_1728 {j : K} (h_1728_ne_zero : u.valuation K 1728 = 1) (hj : 0 < valuation_log_at u j) :
    u.valuation K (j - 1728) = 1 := by
  rw [Valuation.map_sub_eq_of_lt_right _ (by rw [h_1728_ne_zero]; exact positive_implies_valuation_lt_one u hj),
    h_1728_ne_zero]

private lemma valuation_j_from_j_minus_1728 {j : K} (h_1728_ne_zero : u.valuation K 1728 = 1)
    (hj : 0 < valuation_log_at u (j - 1728)) : u.valuation K j = 1 := by
  have : j = (j - 1728) + 1728 := by ring
  rw [this, Valuation.map_add_eq_of_lt_right _ (by rw [h_1728_ne_zero]; exact positive_implies_valuation_lt_one u hj),
    h_1728_ne_zero]

private lemma root_of_unity_valuation_one_valuation_height_bounds_5 {x : K} {n : ℕ} (hn : n ≠ 0) (hx : x ^ n = 1) :
    u.valuation K x = 1 := by
  have hx0 : x ≠ 0 := by
    rintro rfl
    simp [zero_pow hn] at hx
  have boolean_component_weight : u.valuation K x ≠ 0 := (Valuation.ne_zero_iff _).2 hx0
  have hl : n • WithZero.log (u.valuation K x) = 0 := by
    rw [← WithZero.log_pow, ← map_pow, hx, map_one, WithZero.log_one]
  have h_last_bound : WithZero.log (u.valuation K x) = 0 := by
    simpa [hn] using hl
  rw [← WithZero.exp_log boolean_component_weight, h_last_bound, WithZero.exp_zero]

private lemma valuation_mu_minus_one {p : ℕ} (hp : p ≠ 0) {μ : K} (hμ : μ ^ p = 1) (hμ1 : μ ≠ 1)
    (hpu : u.valuation K p = 1) : u.valuation K (μ - 1) = 1 := by
  have hg : ∑ i ∈ Finset.range p, μ ^ i = 0 := by
    have := geom_sum_mul μ p
    rw [hμ, sub_self] at this
    exact (mul_eq_zero.1 this).resolve_right (sub_ne_zero.2 hμ1)
  have hsum : (p : K) = ∑ i ∈ Finset.range p, (1 - μ ^ i) := by
    rw [Finset.sum_sub_distrib, hg]
    simp
  have padic_val_bound : ∀ i, u.valuation K (∑ j ∈ Finset.range i, μ ^ j) ≤ 1 := fun i =>
    Valuation.map_sum_le _ fun j _ => by rw [map_pow, root_of_unity_valuation_one_valuation_height_bounds_5 u hp hμ, one_pow]
  have log_height_bound_2 : ∀ i ∈ Finset.range p, u.valuation K (1 - μ ^ i) ≤ u.valuation K (μ - 1) := by
    intro i _
    have : 1 - μ ^ i = -((∑ j ∈ Finset.range i, μ ^ j) * (μ - 1)) := by
      rw [geom_sum_mul]; ring
    rw [this, Valuation.map_neg, map_mul]
    exact mul_le_of_le_one_left' (padic_val_bound i)
  have independent_on_Z : 1 ≤ u.valuation K (μ - 1) := by
    rw [← hpu, hsum]
    exact Valuation.map_sum_le _ log_height_bound_2
  refine le_antisymm ?_ independent_on_Z
  calc u.valuation K (μ - 1) ≤ max (u.valuation K μ) (u.valuation K 1) := Valuation.map_sub _ _ _
    _ = 1 := by rw [root_of_unity_valuation_one_valuation_height_bounds_5 u hp hμ, map_one, max_self]

end section_ctx_5


section Torsion

variable {F L : Type} [Field F] [Field L] [Algebra F L]

private lemma affine_point_map_x_coordinate_valuation_height_bounds_5 {W : WeierstrassCurve F} (σ : L ≃ₐ[F] L) (P : (W.baseChange L).toAffine.Point) :
    (WeierstrassCurve.Affine.Point.map (W' := W) (σ : L →ₐ[F] L) P).xRep 0 = σ (P.xRep 0) := by
  rcases P with _ | ⟨x, y, h⟩
  · simp [WeierstrassCurve.Affine.Point.map, WeierstrassCurve.Affine.Point.xRep]
  · simp [WeierstrassCurve.Affine.Point.map_some]

private lemma matrix_representation_exists {W : WeierstrassCurve F} {p : ℕ} [Fact p.Prime]
    {ι : L →+* ℂ} {ζ : L} (P : Weierstrass_cyclotomic_data F L W p ι ζ) (σ : L ≃ₐ[F] L) :
    ∃ M : Matrix (Fin 2) (Fin 2) (ZMod p), galois_action_on_torsion_valuation_height_bounds_5 P.e σ M := by
  set φ := WeierstrassCurve.Affine.Point.map (W' := W) (σ : L →ₐ[F] L)
  have hmem : ∀ a, ∃ b, P.e b = φ (P.e a) := fun a => by
    refine P.torsion_in_range _ ?_
    rw [← map_nsmul, ← map_nsmul]
    have : p • a = 0 := by
      ext i
      simp
    rw [this, map_zero, map_zero]
  choose g hg using hmem
  let G : (Fin 2 → ZMod p) →+ (Fin 2 → ZMod p) :=
    { toFun := g
      map_zero' := P.e_injective (by rw [hg, map_zero, map_zero])
      map_add' := fun a b => P.e_injective (by rw [hg, map_add, map_add, map_add, hg, hg]) }
  refine ⟨LinearMap.toMatrix' (G.toZModLinearMap p), fun a => ?_⟩
  rw [LinearMap.toMatrix'_mulVec]
  exact (hg a).symm

end Torsion

private lemma c4_c6_over_delta_identity {F : Type} [Field F] (W : WeierstrassCurve F) (hΔ : W.Δ ≠ 0) :
    (W.c₄ * W.c₆ / W.Δ) ^ 12 = j_invariant_variant W ^ 4 * (j_invariant_variant W - 1728) ^ 6 / W.Δ ^ 2 := by
  have h1 : j_invariant_variant W - 1728 = W.c₆ ^ 2 / W.Δ := by
    rw [j_invariant_variant, eq_div_iff hΔ, sub_mul, div_mul_cancel₀ _ hΔ]
    linear_combination (-1 : F) * W.c_relation
  rw [h1, j_invariant_variant]
  field_simp

variable {F L : Type} [Field F] [NumberField F] [Field L] [NumberField L] [Algebra F L]
  [FiniteDimensional F L] [IsGalois F L]

theorem weierstrass_point_reduction
    (det_bound : theta_modular_covariance) (h_w_le_lift : existence_of_beta_sequence_valuation_height_bounds_5) (noetherian_implies_local_constancy : eisenstein_relations) (h_tau_2 : distinct_j_invariants_and_beta_pair)
    (h_intro_var_13 : sl2_action_polynomial_identity) (h_jacobian_comp : matrix_factorization_finite_set) (h_gen_membership : j_invariant_surjective_equiv) (left_kernel_of_one_minus_eps : j_equals_analytic_j_valuation_height_bounds_5)
    {W : WeierstrassCurve F} (hΔ : W.Δ ≠ 0) {p : ℕ} [Fact p.Prime] (hp : 37 ≤ p) {ι : L →+* ℂ} {ζ : L}
    (hζ : IsPrimitiveRoot ζ p) (P : Weierstrass_cyclotomic_data F L W p ι ζ) {w : HeightOneSpectrum (𝓞 L)}
    {v : HeightOneSpectrum (𝓞 F)} (hwv : lies_over_height_one w v) (le_self_pow_six : valuation_log_at v (6 * p : F) = 0)
    (boolean_component_weight : (0 < valuation_log_at v (j_invariant_variant W) ∧ ¬ (3 : ℤ) ∣ valuation_log_at v (j_invariant_variant W)) ∨
      (0 < valuation_log_at v (j_invariant_variant W - 1728) ∧ ¬ (2 : ℤ) ∣ valuation_log_at v (j_invariant_variant W - 1728))) :
    ∃ (σ : L ≃ₐ[F] L) (M : Matrix (Fin 2) (Fin 2) (ZMod p)), valuation_fixed_by_galois_valuation_height_bounds_5 w σ ∧
      galois_action_on_torsion_valuation_height_bounds_5 P.e σ M ∧ ∀ s : ZMod p, M ≠ s • 1 := by
  have hp0 : p ≠ 0 := (Fact.out : p.Prime).ne_zero
  have h_valuation_cond := (valuation_six_p_zero_implies_conditions v le_self_pow_six).2
  have h_j_pow_eq_w_pow : valuation_log_at w (6 * p : L) = 0 := by
    have := valuation_compatibility_algebra_map hwv (6 * p : F)
    rw [le_self_pow_six, mul_zero, map_mul, map_natCast, map_ofNat] at this
    exact this
  obtain ⟨h_submodule_pow_le, valuation_cond⟩ := valuation_six_p_zero_implies_conditions w h_j_pow_eq_w_pow
  have hj0 : 0 ≤ valuation_log_at v (j_invariant_variant W) := by
    rcases boolean_component_weight with ⟨h, -⟩ | ⟨h, -⟩
    · exact h.le
    · rw [valuation_one_implies_zero_valuation_height_bounds_5 v (valuation_j_from_j_minus_1728 v h_valuation_cond h)]
  obtain ⟨a, -, ha⟩ := exists_nonzero_vector_valuation_one det_bound h_w_le_lift noetherian_implies_local_constancy h_tau_2 h_intro_var_13 h_jacobian_comp h_gen_membership left_kernel_of_one_minus_eps hΔ hp
    hζ P hwv le_self_pow_six hj0
  obtain ⟨X, hX⟩ : ∃ X : (Fin 2 → ZMod p) → L,
      X = fun b => (P.e b).xRep 0 + algebraMap F L W.b₂ / 12 := ⟨_, rfl⟩
  obtain ⟨j_invariant_from_period_pair, h_s_lt_j_plus_l⟩ : ∃ j_invariant_from_period_pair : L, j_invariant_from_period_pair = algebraMap F L (j_invariant_variant W) := ⟨_, rfl⟩
  have he0 : 0 < ramification_index_of_height_one (F := F) w := Ideal.ramificationIdx_pos _ _
  have hY : w.valuation L (X a ^ 12 / algebraMap F L W.Δ ^ 2) = 1 := by rw [hX]; exact ha
  have log_height_nonneg_2 : X a ^ 12 / algebraMap F L W.Δ ^ 2 ≠ 0 := fun h => by
    rw [h, map_zero] at hY
    exact zero_ne_one hY
  set ξ := algebraMap F L (W.c₄ * W.c₆ / W.Δ) * X a with hξ
  have house_pow_le_pow_house : ξ ^ 12 = j_invariant_from_period_pair ^ 4 * (j_invariant_from_period_pair - 1728) ^ 6 * (X a ^ 12 / algebraMap F L W.Δ ^ 2) := by
    rw [hξ, mul_pow, ← map_pow, c4_c6_over_delta_identity W hΔ, map_div₀, map_mul, map_pow, map_pow,
      map_pow, map_sub, map_ofNat, h_s_lt_j_plus_l]
    ring
  have h12 : j_invariant_from_period_pair ≠ 0 → j_invariant_from_period_pair - 1728 ≠ 0 →
      12 * valuation_log_at w ξ = 4 * valuation_log_at w j_invariant_from_period_pair + 6 * valuation_log_at w (j_invariant_from_period_pair - 1728) := fun h0 h1 => by
    have := height_one_weight_pow w ξ 12
    rw [house_pow_le_pow_house, height_one_weight_mul w (mul_ne_zero (pow_ne_zero _ h0) (pow_ne_zero _ h1)) log_height_nonneg_2,
      height_one_weight_mul w (pow_ne_zero _ h0) (pow_ne_zero _ h1), height_one_weight_pow, height_one_weight_pow,
      valuation_one_implies_zero_valuation_height_bounds_5 w hY] at this
    push_cast at this
    linarith
  have product_rule_arg : ¬ (ramification_index_of_height_one (F := F) w : ℤ) ∣ valuation_log_at w ξ := by
    rintro ⟨k, hk⟩
    have he : (ramification_index_of_height_one (F := F) w : ℤ) ≠ 0 := by exact_mod_cast he0.ne'
    rcases boolean_component_weight with ⟨hpos, h3⟩ | ⟨hpos, h2⟩
    · have h_nilpotent : valuation_log_at w j_invariant_from_period_pair = ramification_index_of_height_one (F := F) w * valuation_log_at v (j_invariant_variant W) := by
        rw [h_s_lt_j_plus_l]; exact valuation_compatibility_algebra_map hwv _
      have j_pos : 0 < valuation_log_at w j_invariant_from_period_pair := by rw [h_nilpotent]; exact mul_pos (by exact_mod_cast he0) hpos
      have hj1 := valuation_j_minus_1728 w valuation_cond j_pos
      have h0 : j_invariant_from_period_pair ≠ 0 := by
        rintro rfl
        simp [valuation_log_at] at j_pos
      have h1 : j_invariant_from_period_pair - 1728 ≠ 0 := fun h => by
        rw [h, map_zero] at hj1
        exact zero_ne_one hj1
      have := h12 h0 h1
      rw [valuation_one_implies_zero_valuation_height_bounds_5 w hj1, h_nilpotent, hk] at this
      refine h3 ⟨k, mul_left_cancel₀ he ?_⟩
      linarith
    · have h_nilpotent : valuation_log_at w (j_invariant_from_period_pair - 1728) =
          ramification_index_of_height_one (F := F) w * valuation_log_at v (j_invariant_variant W - 1728) := by
        rw [← valuation_compatibility_algebra_map hwv, map_sub, map_ofNat, h_s_lt_j_plus_l]
      have j_pos : 0 < valuation_log_at w (j_invariant_from_period_pair - 1728) := by
        rw [h_nilpotent]; exact mul_pos (by exact_mod_cast he0) hpos
      have hj1 := valuation_j_from_j_minus_1728 w valuation_cond j_pos
      have h0 : j_invariant_from_period_pair ≠ 0 := fun h => by
        rw [h, map_zero] at hj1
        exact zero_ne_one hj1
      have h1 : j_invariant_from_period_pair - 1728 ≠ 0 := by
        intro h
        rw [h] at j_pos
        simp [valuation_log_at] at j_pos
      have := h12 h0 h1
      rw [valuation_one_implies_zero_valuation_height_bounds_5 w hj1, h_nilpotent, hk] at this
      refine h2 ⟨k, mul_left_cancel₀ he ?_⟩
      linarith
  obtain ⟨σ, hσ, homogeneous_component_preserved_under_move⟩ := nonfixed_element_under_inertia hwv ξ product_rule_arg
  obtain ⟨M, hM⟩ := matrix_representation_exists P σ
  refine ⟨σ, M, hσ, hM, fun s hs => ?_⟩
  have hζ1 : ζ ^ p = 1 := hζ.pow_eq_one
  have h_v_zeta_eq_one : w.valuation L ζ = 1 := root_of_unity_valuation_one_valuation_height_bounds_5 w hp0 hζ1
  have sigma_zeta_eq : σ ζ = ζ := by
    by_contra kernel_nonzero
    have zeta_nonneg : ζ ≠ 0 := hζ.ne_zero hp0
    have hμ : (σ ζ * ζ⁻¹) ^ p = 1 := by
      rw [mul_pow, inv_pow, ← map_pow, hζ1, map_one, inv_one, mul_one]
    have hμ1 : σ ζ * ζ⁻¹ ≠ 1 := fun h => kernel_nonzero (by rwa [mul_inv_eq_one₀ zeta_nonneg] at h)
    have hdiff : σ ζ - ζ = ζ * (σ ζ * ζ⁻¹ - 1) := by
      field_simp
    have hlt := hσ ζ h_v_zeta_eq_one.le
    rw [hdiff, map_mul, h_v_zeta_eq_one, one_mul, valuation_mu_minus_one w hp0 hμ hμ1 h_submodule_pow_le] at hlt
    exact lt_irrefl _ hlt
  have det_bound_divisibility : M.det = 1 := by
    have hc := P.cyclotomic σ M hM
    rw [sigma_zeta_eq] at hc
    have complex_sign_to_zmod2 : M.det.val = 1 :=
      hζ.pow_inj (ZMod.val_lt _) (Fact.out : p.Prime).one_lt (by rw [pow_one]; exact hc.symm)
    rw [← ZMod.natCast_zmod_val M.det, complex_sign_to_zmod2, Nat.cast_one]
  rw [hs, Matrix.det_smul, Matrix.det_one, Fintype.card_fin, mul_one, sq] at det_bound_divisibility
  have analytic_at_m : M.mulVec a = a ∨ M.mulVec a = -a := by
    rcases mul_self_eq_one_iff.1 det_bound_divisibility with rfl | rfl
    · left
      simp [hs]
    · right
      funext i
      fin_cases i <;> simp [hs]
  apply homogeneous_component_preserved_under_move
  have h_inverse_ext : σ (X a) = X (M.mulVec a) := by
    rw [hX]
    simp only
    rw [map_add, map_div₀, AlgEquiv.commutes, map_ofNat, ← affine_point_map_x_coordinate_valuation_height_bounds_5 σ, hM a]
  rw [hξ, map_mul, AlgEquiv.commutes, h_inverse_ext]
  rcases analytic_at_m with h | h
  · rw [h]
  · rw [h, hX]
    simp


end valuation_height_bounds_3
