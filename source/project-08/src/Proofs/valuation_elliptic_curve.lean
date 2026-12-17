module
public import Proofs.galois_torsion_valuation
public import Proofs.eisenstein_norm_prime
public import Proofs.valuation_base_change
public import Proofs.elliptic_addition_poly
public import Proofs.scaled_valuation_properties

@[expose] public section

namespace valuation_height_bounds_4

open diophantine_approximation_height_bounds IsDedekindDomain NumberField WeierstrassCurve
open scoped Classical

open elliptic_torsion_valuation

section Main

variable {L : Type} [Field L] [NumberField L] {w : HeightOneSpectrum (𝓞 L)}

private lemma valuation_add_lt_valuation_height_bounds_5 {a b : L} {r : WithZero (Multiplicative ℤ)} (ha : w.valuation L a < r)
    (hb : w.valuation L b < r) : w.valuation L (a + b) < r :=
  Valuation.map_add_lt _ ha hb

private lemma valuation_mul_lt {a b : L} {r : WithZero (Multiplicative ℤ)} (ha : w.valuation L a ≤ 1)
    (hb : w.valuation L b < r) : w.valuation L (a * b) < r := by
  rw [map_mul]
  exact lt_of_le_of_lt (mul_le_of_le_one_left' ha) hb

private lemma valuation_mul_lt_strict {a b : L} {r : WithZero (Multiplicative ℤ)} (ha : w.valuation L a < 1)
    (hb : w.valuation L b ≤ r) (hr : r ≠ 0) : w.valuation L (a * b) < r := by
  rw [map_mul]
  calc w.valuation L a * w.valuation L b ≤ w.valuation L a * r := by gcongr
    _ < 1 * r := mul_lt_mul_of_pos_right ha (zero_lt_iff.2 hr)
    _ = r := one_mul r

private lemma valuation_sub_le_one_valuation_height_bounds_5 {a c : L} (h : w.valuation L (a - c) < 1) (hc : w.valuation L c ≤ 1) :
    w.valuation L a ≤ 1 := by
  have e : a = (a - c) + c := by ring
  rw [e]
  exact le_trans (Valuation.map_add _ _ _) (max_le h.le hc)

omit [NumberField L] in
private lemma x_coordinate_equality_from_x0 {E : WeierstrassCurve L} {P Q : E.toAffine.Point} (hP : P ≠ 0)
    (hQ : Q ≠ 0) (h : P.xRep 0 = Q.xRep 0) : P.xRep = Q.xRep := by
  cases P with
  | zero => exact absurd rfl hP
  | some x y h₁ =>
    cases Q with
    | zero => exact absurd rfl hQ
    | some x' y' h₂ =>
      simp only [Affine.Point.xRep_some, Matrix.cons_val_zero] at h ⊢
      rw [h]

end Main

section Final

private lemma galois_x_coordinate_compat {F L : Type} [Field F] [Field L] [Algebra F L] (W : WeierstrassCurve F)
    (σ : L ≃ₐ[F] L) (P : (W.baseChange L).toAffine.Point) :
    (galois_action_on_affine_points W σ P).xRep 0 = σ (P.xRep 0) := by
  cases P with
  | zero =>
    change (galois_action_on_affine_points W σ 0).xRep 0 = σ ((0 : (W.baseChange L).toAffine.Point).xRep 0)
    rw [map_zero, Affine.Point.xRep_zero]; simp
  | some x y h => rfl

private lemma primitive_root_12_cube_squared {L : Type} [Field L] {ξ : L} (hξ : IsPrimitiveRoot ξ 12) :
    (ξ ^ 3) ^ 2 + 1 = 0 := by
  have h12 : ξ ^ 12 = 1 := hξ.pow_eq_one
  have reduction_coordinate_height_dichotomy : ξ ^ 6 ≠ 1 := hξ.pow_ne_one_of_pos_of_lt (by norm_num) (by norm_num)
  have : (ξ ^ 6 - 1) * (ξ ^ 6 + 1) = 0 := by linear_combination h12
  rcases mul_eq_zero.1 this with h | h
  · exact absurd (sub_eq_zero.1 h) reduction_coordinate_height_dichotomy
  · linear_combination h

private lemma no_small_divisor_of_large_prime {p : ℕ} (p_ge_five : 5 ≤ p) {c : ℤ} (hc0 : 0 < c) (hc : c ≤ 3)
    (h : (p : ℤ) ∣ c) : False := by
  have := Int.le_of_dvd hc0 h
  omega

theorem implies_prop_implication_chain_c : valuation_bound_to_main_congruence := by
  intro hI left_kernel_of_one_minus_eps F L _ _ _ _ W p T w ξ hΔ hp p_ge_five hT hξ h_intro_b
  obtain ⟨reduction_coordinate_height_dichotomy, hc', σ, hσ, threshold_2, S, hS, filtered_set⟩ := h_intro_b
  have h_aeval_equality : (W.baseChange L).Δ ≠ 0 := by
    simp only [WeierstrassCurve.baseChange, map_Δ]
    exact (map_ne_zero_iff _ (algebraMap F L).injective).2 hΔ
  have h_ne_zero_right : w.valuation L (W.baseChange L).Δ ≠ 0 := by simpa using h_aeval_equality
  have hc : w.valuation L ((W.baseChange L).c₄ ^ 3) ≤ w.valuation L (W.baseChange L).Δ := by
    have e1 : algebraMap F L (W.c₄ ^ 3 / W.Δ) =
        (W.baseChange L).c₄ ^ 3 / (W.baseChange L).Δ := by
      simp [WeierstrassCurve.baseChange]
    rw [e1, map_div₀] at hc'
    calc w.valuation L ((W.baseChange L).c₄ ^ 3)
        = w.valuation L ((W.baseChange L).c₄ ^ 3) / w.valuation L (W.baseChange L).Δ *
          w.valuation L (W.baseChange L).Δ := (div_mul_cancel₀ _ h_ne_zero_right).symm
      _ ≤ 1 * w.valuation L (W.baseChange L).Δ := by gcongr
      _ = _ := one_mul _
  have hG : torsion_valuation_hypotheses w (W.baseChange L) p := ⟨h_aeval_equality, hp, p_ge_five, reduction_coordinate_height_dichotomy, hc⟩
  obtain ⟨v2, v3, -⟩ := valuation_six_p_eq_one_decompose w p reduction_coordinate_height_dichotomy
  have h12 : w.valuation L 12 = 1 := by
    rw [show (12 : L) = 2 * 2 * 3 by norm_num, map_mul, map_mul, v2, v3]; simp
  have galois_in_zmultiples : galois_action_on_affine_points W σ T ∈ AddSubgroup.zmultiples T := threshold_2
  obtain ⟨n, hn⟩ := AddSubgroup.mem_zmultiples_iff.1 galois_in_zmultiples
  have hpT : p • T = 0 := by rw [← hT]; exact addOrderOf_nsmul_eq_zero T
  have valuation_subring_integral_2 : T ≠ 0 := by
    intro h; rw [h, addOrderOf_zero] at hT; exact hp.one_lt.ne hT
  obtain ⟨k, hk, h_x_nonneg⟩ := torsion_point_valuation_condition hI left_kernel_of_one_minus_eps hG T hT
  set P₀ := k • T with h_p_zero_def
  have hcop : Nat.Coprime p k := by
    rcases hk with rfl | rfl
    · exact Nat.coprime_one_right p
    · exact (Nat.coprime_primes hp Nat.prime_two).2 (by omega)
  have h_add_order : addOrderOf P₀ = p := by
    have norm_inv_two_complex_le_one : (addOrderOf T).Coprime k := by rw [hT]; exact hcop
    rw [h_p_zero_def, norm_inv_two_complex_le_one.addOrderOf_nsmul, hT]
  have bound_helper : ∀ m : ℤ, p • (m • P₀) = 0 := by
    intro m; rw [smul_comm, h_p_zero_def, smul_comm p k T, hpT, smul_zero, smul_zero]
  have hdvd : ∀ m : ℤ, m • P₀ = 0 → (p : ℤ) ∣ m := by
    intro m hm; rw [← h_add_order]; exact addOrderOf_dvd_iff_zsmul_eq_zero.2 hm
  have hP₀ : p • P₀ = 0 := by simpa using bound_helper 1
  have h_p_ne_zero_2 : P₀ ≠ 0 := by
    intro h; rw [h, addOrderOf_zero] at h_add_order; exact hp.one_lt.ne h_add_order
  have h_galois_action_3 : galois_action_on_affine_points W σ P₀ = n • P₀ := by
    rw [h_p_zero_def, map_nsmul, ← hn, smul_comm]
  have h_galois_action_2 : ∀ m : ℤ, galois_action_on_affine_points W σ (m • P₀) = (m * n) • P₀ := by
    intro m; rw [map_zsmul, h_galois_action_3, smul_smul]
  have h_trace_mem := valuation_y_exact_eq_delta hI left_kernel_of_one_minus_eps hG P₀ hP₀ h_p_ne_zero_2
  have xi_ne_zero : w.valuation L (x_plus_b2 _ P₀) ≠ 0 := by
    intro h; rw [h, zero_pow (by norm_num)] at h_x_nonneg; exact h_ne_zero_right h_x_nonneg.symm
  have h_cc_nonzero : w.valuation L (y_plus_a1x_a3 _ P₀) ≠ 0 := by
    intro h; rw [h, zero_pow (by norm_num)] at h_trace_mem; exact h_ne_zero_right h_trace_mem.symm
  have h_contradiction : x_plus_b2 _ P₀ ≠ 0 := by simpa using xi_ne_zero
  have h_y_plus_a1x_nonzero : y_plus_a1x_a3 _ P₀ ≠ 0 := by simpa using h_cc_nonzero
  have h_max_bound_2 : ∀ P : (W.baseChange L).toAffine.Point, p • P = 0 →
      w.valuation L (x_plus_b2 _ P) ≤ w.valuation L (x_plus_b2 _ P₀) := by
    intro P hP
    refine le_of_pow_le_pow_left₀ (n := 6) (by norm_num) zero_le ?_
    rw [h_x_nonneg]; exact (valuation_bound_torsion hI hG P hP).1
  have h_prop_3 : ∀ P Q : (W.baseChange L).toAffine.Point, p • P = 0 → p • Q = 0 → P ≠ 0 → Q ≠ 0 →
      w.valuation L (x_plus_b2 _ P - x_plus_b2 _ Q) < w.valuation L (x_plus_b2 _ P₀) →
      w.valuation L (y_plus_a1x_a3 _ P - y_plus_a1x_a3 _ Q) < w.valuation L (y_plus_a1x_a3 _ P₀) → P = Q := by
    intro P Q hP hQ hP0 h_log_height_nonneg hx hy
    refine torsion_injectivity_valuation left_kernel_of_one_minus_eps hG P Q hP hQ hP0 h_log_height_nonneg ?_ ?_
    · rw [← h_x_nonneg]; exact pow_lt_pow_left₀ hx zero_le (by norm_num)
    · rw [← h_trace_mem]; exact pow_lt_pow_left₀ hy zero_le (by norm_num)
  obtain ⟨α, total_degree_bound_3⟩ : ∃ α, α = x_plus_b2 _ (galois_action_on_affine_points W σ P₀) / x_plus_b2 _ P₀ := ⟨_, rfl⟩
  obtain ⟨χ, chi_eq_zero⟩ : ∃ χ, χ = y_plus_a1x_a3 _ (galois_action_on_affine_points W σ P₀) / y_plus_a1x_a3 _ P₀ := ⟨_, rfl⟩
  have apply_single_index : ∀ P, p • P = 0 →
      w.valuation L (x_plus_b2 _ (galois_action_on_affine_points W σ P) - α * x_plus_b2 _ P) <
        w.valuation L (x_plus_b2 _ P₀) := by
    intro P hP; rw [total_degree_bound_3]; exact galois_x_coordinate_valuation_inequality hI hG hσ P₀ h_x_nonneg P hP
  have E2 : ∀ P, p • P = 0 →
      w.valuation L (y_plus_a1x_a3 _ (galois_action_on_affine_points W σ P) - χ * y_plus_a1x_a3 _ P) <
        w.valuation L (y_plus_a1x_a3 _ P₀) := by
    intro P hP; rw [chi_eq_zero]; exact galois_z_coordinate_valuation_inequality hI left_kernel_of_one_minus_eps hG hσ P₀ hP₀ h_p_ne_zero_2 P hP
  have hX1 : x_plus_b2 _ (galois_action_on_affine_points W σ P₀) = α * x_plus_b2 _ P₀ := by rw [total_degree_bound_3, div_mul_cancel₀ _ h_contradiction]
  have h_r_bound_le_qy : y_plus_a1x_a3 _ (galois_action_on_affine_points W σ P₀) = χ * y_plus_a1x_a3 _ P₀ := by rw [chi_eq_zero, div_mul_cancel₀ _ h_y_plus_a1x_nonzero]
  have hP1 : galois_action_on_affine_points W σ P₀ = n • P₀ := h_galois_action_3
  have hP2 : galois_action_on_affine_points W σ (galois_action_on_affine_points W σ P₀) = (n * n) • P₀ := by rw [hP1, h_galois_action_2]
  have h_theta : galois_action_on_affine_points W σ (galois_action_on_affine_points W σ (galois_action_on_affine_points W σ P₀)) = (n * n * n) • P₀ := by rw [hP2, h_galois_action_2]
  have t1 : p • galois_action_on_affine_points W σ P₀ = 0 := by rw [hP1]; exact bound_helper n
  have t2 : p • galois_action_on_affine_points W σ (galois_action_on_affine_points W σ P₀) = 0 := by rw [hP2]; exact bound_helper _
  have fourier_parity_2 := apply_single_index T hpT
  have h_prod_ne_zero : T.xRep 0 = 1 → (p : ℤ) ∣ n - 1 ∨ (p : ℤ) ∣ n + 1 := by
    intro h1
    have hx : (galois_action_on_affine_points W σ T).xRep = T.xRep := by
      refine x_coordinate_equality_from_x0 (galois_preserves_nonzero_points W σ valuation_subring_integral_2) valuation_subring_integral_2 ?_
      rw [galois_x_coordinate_compat, h1, map_one]
    have hd : ∀ c : ℤ, c • T = 0 → (p : ℤ) ∣ c := by
      intro c hc; rw [← hT]; exact addOrderOf_dvd_iff_zsmul_eq_zero.2 hc
    rcases Affine.Point.eq_or_eq_neg_of_xRep_eq_xRep hx with h | h
    · left; apply hd; rw [sub_smul, hn, h, one_smul, sub_self]
    · right; apply hd; rw [add_smul, hn, h, one_smul, neg_add_cancel]
  have h_valuation_lt_one_2 : ∀ c : L, w.valuation L c < 1 → ∀ P, p • P = 0 →
      w.valuation L (c * x_plus_b2 _ P) < w.valuation L (x_plus_b2 _ P₀) :=
    fun c hc P hP => valuation_mul_lt_strict hc (h_max_bound_2 P hP) xi_ne_zero
  have hv1 : ∀ c : L, w.valuation L c ≤ 1 → w.valuation L (c - 1) ≤ 1 := fun c hc =>
    le_trans (Valuation.map_sub _ _ _) (max_le hc (by simp))
  rcases galois_torsion_valuation_dichotomy hI left_kernel_of_one_minus_eps hG hσ P₀ hP₀ h_p_ne_zero_2 h_x_nonneg S hS filtered_set ξ hξ with
    ⟨hα, hχ, h_c_sq_bound, hj⟩ | ⟨θ, hθ, hα, hχ, h_c6_eq, hj⟩
  ·
    rw [← total_degree_bound_3] at hα
    rw [← chi_eq_zero] at hχ
    have hα1 : w.valuation L α ≤ 1 :=
      valuation_sub_le_one_valuation_height_bounds_5 (c := -1) (by rwa [sub_neg_eq_add]) (by simp)
    have h2 : galois_action_on_affine_points W σ (galois_action_on_affine_points W σ P₀) = -P₀ := by
      refine h_prop_3 _ _ t2 (by rw [smul_neg, hP₀, neg_zero])
        (galois_preserves_nonzero_points W σ (galois_preserves_nonzero_points W σ h_p_ne_zero_2))
        (neg_ne_zero.2 h_p_ne_zero_2) ?_ ?_
      · rw [(x_plus_b2_neg_p _ P₀).1]
        have e : x_plus_b2 _ (galois_action_on_affine_points W σ (galois_action_on_affine_points W σ P₀)) - x_plus_b2 _ P₀ =
            (x_plus_b2 _ (galois_action_on_affine_points W σ (galois_action_on_affine_points W σ P₀)) - α * x_plus_b2 _ (galois_action_on_affine_points W σ P₀)) +
              (α + 1) * ((α - 1) * x_plus_b2 _ P₀) := by rw [hX1]; ring
        rw [e]
        refine valuation_add_lt_valuation_height_bounds_5 (apply_single_index _ t1) (valuation_mul_lt_strict hα ?_ xi_ne_zero)
        rw [map_mul]; exact mul_le_of_le_one_left' (hv1 α hα1)
      · rw [(x_plus_b2_neg_p _ P₀).2]
        have e : y_plus_a1x_a3 _ (galois_action_on_affine_points W σ (galois_action_on_affine_points W σ P₀)) - -y_plus_a1x_a3 _ P₀ =
            (y_plus_a1x_a3 _ (galois_action_on_affine_points W σ (galois_action_on_affine_points W σ P₀)) - χ * y_plus_a1x_a3 _ (galois_action_on_affine_points W σ P₀)) +
              (χ ^ 2 + 1) * y_plus_a1x_a3 _ P₀ := by rw [h_r_bound_le_qy]; ring
        rw [e]
        exact valuation_add_lt_valuation_height_bounds_5 (E2 _ t1) (valuation_mul_lt_strict hχ le_rfl h_cc_nonzero)
    have hdn : (p : ℤ) ∣ n * n + 1 := by
      apply hdvd; rw [add_smul, ← hP2, h2, one_smul, neg_add_cancel]
    obtain ⟨l, hl⟩ : ∃ l : ℕ, (l : ℤ) = n % p :=
      ⟨(n % p).toNat, Int.toNat_of_nonneg (Int.emod_nonneg _ (by exact_mod_cast hp.ne_zero))⟩
    have h_u_exists : l • T = galois_action_on_affine_points W σ T := by
      rw [← natCast_zsmul, hl, ← hn]
      have := mod_addOrderOf_zsmul T n
      rwa [hT] at this
    have h_mod_eq : (l : ℤ) ≡ n [ZMOD p] := by rw [hl]; exact Int.mod_modEq n p
    have hdl : (p : ℤ) ∣ (l : ℤ) ^ 2 + 1 := by
      refine Int.modEq_zero_iff_dvd.1 (((h_mod_eq.pow 2).add_right 1).trans ?_)
      refine Int.modEq_zero_iff_dvd.2 ?_
      rw [sq]; exact hdn
    obtain ⟨a, b, hab, h_le_iterate_2⟩ := sum_of_two_squares_mod_p_divisibility p hp l hdl
    have h_lt_ne_zero : l • T ≠ 0 := by rw [h_u_exists]; exact galois_preserves_nonzero_points W σ valuation_subring_integral_2
    have h_x_rep_ne_one : T.xRep 0 ≠ 1 := by
      intro h1
      rcases h_prod_ne_zero h1 with h | h
      · have := dvd_sub hdn (dvd_mul_of_dvd_left h (n + 1))
        rw [show n * n + 1 - (n - 1) * (n + 1) = 2 by ring] at this
        exact no_small_divisor_of_large_prime p_ge_five (by norm_num) (by norm_num) this
      · have := dvd_sub hdn (dvd_mul_of_dvd_left h (n - 1))
        rw [show n * n + 1 - (n + 1) * (n - 1) = 2 by ring] at this
        exact no_small_divisor_of_large_prime p_ge_five (by norm_num) (by norm_num) this
    have morphism_evaluation_at_points : w.valuation L (12 * ((l • T).xRep 0 - (-1) * T.xRep 0) +
        (1 - (-1)) * (W.baseChange L).b₂) ^ 6 < w.valuation L (W.baseChange L).Δ := by
      have e : 12 * ((l • T).xRep 0 - (-1) * T.xRep 0) + (1 - (-1)) * (W.baseChange L).b₂ =
          (x_plus_b2 _ (galois_action_on_affine_points W σ T) - α * x_plus_b2 _ T) + (α + 1) * x_plus_b2 _ T := by
        rw [← h_u_exists, x_plus_b2_finite_point _ _ h_lt_ne_zero, x_plus_b2_finite_point _ _ valuation_subring_integral_2]; ring
      rw [e, ← h_x_nonneg]
      exact pow_lt_pow_left₀ (valuation_add_lt_valuation_height_bounds_5 fourier_parity_2 (h_valuation_lt_one_2 _ hα T hpT)) zero_le (by norm_num)
    refine ⟨1728, a, b, l, ξ ^ 3, ⟨Or.inl ⟨rfl, primitive_root_12_cube_squared hξ, hab, hdl⟩, h_le_iterate_2⟩,
      by push_cast; exact hj, ?_⟩
    intro L' _ _ _ w' e t₀ C ε T' he boolean_component_weight _
    exact valuation_bound_under_base_change (W.baseChange L) w T l 1728 (ξ ^ 3) (-1)
      (Or.inl ⟨rfl, rfl, h_c_sq_bound⟩) h12 valuation_subring_integral_2 h_x_rep_ne_one h_lt_ne_zero morphism_evaluation_at_points L' w' e t₀ C ε T' he boolean_component_weight
  ·
    rw [← total_degree_bound_3] at hα
    rw [← chi_eq_zero] at hχ
    have h_last_4 : θ ^ 3 = 1 := by linear_combination (θ - 1) * hθ
    have val_map_eq_theta : w.valuation L θ = 1 := by
      refine (pow_left_inj₀ zero_le zero_le (n := 3) (by norm_num)).1 ?_
      rw [← map_pow, h_last_4, map_one, one_pow]
    have hα1 : w.valuation L α ≤ 1 := valuation_sub_le_one_valuation_height_bounds_5 hα val_map_eq_theta.le
    obtain ⟨s, hs, hχs⟩ : ∃ s : ℤ, (s = 1 ∨ s = -1) ∧ w.valuation L (χ - s) < 1 := by
      rcases hχ with h | h
      · exact ⟨1, Or.inl rfl, by simpa using h⟩
      · exact ⟨-1, Or.inr rfl, by simpa [sub_neg_eq_add] using h⟩
    have hss : s * s = 1 := by rcases hs with rfl | rfl <;> norm_num
    have hvs : w.valuation L (s : L) ≤ 1 := by rcases hs with rfl | rfl <;> simp
    have h_cont_diff_2 : w.valuation L χ ≤ 1 := valuation_sub_le_one_valuation_height_bounds_5 hχs hvs
    have hsP : ∀ P : (W.baseChange L).toAffine.Point,
        x_plus_b2 _ (s • P) = x_plus_b2 _ P ∧ y_plus_a1x_a3 _ (s • P) = s * y_plus_a1x_a3 _ P := by
      intro P
      rcases hs with rfl | rfl
      · simp
      · refine ⟨by rw [neg_smul, one_smul, (x_plus_b2_neg_p _ P).1], ?_⟩
        rw [neg_smul, one_smul, (x_plus_b2_neg_p _ P).2]; push_cast; ring
    have hα3 : w.valuation L (α ^ 3 - 1) < 1 := by
      have e : α ^ 3 - 1 = (α ^ 2 + α * θ + θ ^ 2) * (α - θ) := by linear_combination h_last_4
      rw [e]
      refine valuation_mul_lt ?_ hα
      refine le_trans (Valuation.map_add _ _ _) (max_le (le_trans (Valuation.map_add _ _ _)
        (max_le ?_ ?_)) ?_)
      · rw [map_pow]; exact pow_le_one₀ zero_le hα1
      · rw [map_mul, val_map_eq_theta, mul_one]; exact hα1
      · rw [map_pow, val_map_eq_theta, one_pow]
    have valuation_bound_6 : w.valuation L (χ ^ 3 - s) < 1 := by
      have e : χ ^ 3 - s = (χ ^ 2 + s * χ + s * s) * (χ - s) := by
        linear_combination (s : L) * (by exact_mod_cast hss : ((s : L) * s = 1))
      rw [e]
      refine valuation_mul_lt ?_ hχs
      refine le_trans (Valuation.map_add _ _ _) (max_le (le_trans (Valuation.map_add _ _ _)
        (max_le ?_ ?_)) ?_)
      · rw [map_pow]; exact pow_le_one₀ zero_le h_cont_diff_2
      · rw [map_mul]; exact mul_le_one' hvs h_cont_diff_2
      · rw [map_mul]; exact mul_le_one' hvs hvs
    have h3 : galois_action_on_affine_points W σ (galois_action_on_affine_points W σ (galois_action_on_affine_points W σ P₀)) = s • P₀ := by
      refine h_prop_3 _ _ (by rw [h_theta]; exact bound_helper _) (by rw [smul_comm, hP₀, smul_zero])
        (galois_preserves_nonzero_points W σ (galois_preserves_nonzero_points W σ (galois_preserves_nonzero_points W σ h_p_ne_zero_2))) ?_ ?_ ?_
      · intro h0
        have := congrArg (x_plus_b2 _) h0
        rw [(hsP P₀).1] at this
        exact h_contradiction this
      · rw [(hsP P₀).1]
        have e : x_plus_b2 _ (galois_action_on_affine_points W σ (galois_action_on_affine_points W σ (galois_action_on_affine_points W σ P₀))) - x_plus_b2 _ P₀ =
            (x_plus_b2 _ (galois_action_on_affine_points W σ (galois_action_on_affine_points W σ (galois_action_on_affine_points W σ P₀))) -
              α * x_plus_b2 _ (galois_action_on_affine_points W σ (galois_action_on_affine_points W σ P₀))) +
              α * (x_plus_b2 _ (galois_action_on_affine_points W σ (galois_action_on_affine_points W σ P₀)) - α * x_plus_b2 _ (galois_action_on_affine_points W σ P₀)) +
              (α ^ 3 - 1) * x_plus_b2 _ P₀ := by rw [hX1]; ring
        rw [e]
        exact valuation_add_lt_valuation_height_bounds_5 (valuation_add_lt_valuation_height_bounds_5 (apply_single_index _ t2) (valuation_mul_lt hα1 (apply_single_index _ t1))) (valuation_mul_lt_strict hα3 le_rfl xi_ne_zero)
      · rw [(hsP P₀).2]
        have e : y_plus_a1x_a3 _ (galois_action_on_affine_points W σ (galois_action_on_affine_points W σ (galois_action_on_affine_points W σ P₀))) - s * y_plus_a1x_a3 _ P₀ =
            (y_plus_a1x_a3 _ (galois_action_on_affine_points W σ (galois_action_on_affine_points W σ (galois_action_on_affine_points W σ P₀))) -
              χ * y_plus_a1x_a3 _ (galois_action_on_affine_points W σ (galois_action_on_affine_points W σ P₀))) +
              χ * (y_plus_a1x_a3 _ (galois_action_on_affine_points W σ (galois_action_on_affine_points W σ P₀)) - χ * y_plus_a1x_a3 _ (galois_action_on_affine_points W σ P₀)) +
              (χ ^ 3 - s) * y_plus_a1x_a3 _ P₀ := by rw [h_r_bound_le_qy]; ring
        rw [e]
        exact valuation_add_lt_valuation_height_bounds_5 (valuation_add_lt_valuation_height_bounds_5 (E2 _ t2) (valuation_mul_lt h_cont_diff_2 (E2 _ t1))) (valuation_mul_lt_strict valuation_bound_6 le_rfl h_cc_nonzero)
    have h_dvd_cubic : (p : ℤ) ∣ n * n * n - s := by
      apply hdvd; rw [sub_smul, ← h_theta, h3, sub_self]
    have hns : ¬ (p : ℤ) ∣ n - s := by
      intro h
      have h0 : (n - s) • P₀ = 0 := addOrderOf_dvd_iff_zsmul_eq_zero.1 (by rw [h_add_order]; exact h)
      rw [sub_smul, sub_eq_zero, ← hP1] at h0
      have hx := congrArg (x_plus_b2 _) h0
      rw [(hsP P₀).1, hX1] at hx
      have hα' : α = 1 := by
        have := mul_right_cancel₀ h_contradiction (hx.trans (one_mul _).symm); exact this
      rw [hα'] at hα
      have e : (3 : L) = (2 + θ) * (1 - θ) := by linear_combination hθ
      have : w.valuation L (3 : L) < 1 := by
        rw [e]; refine valuation_mul_lt ?_ hα
        refine le_trans (Valuation.map_add _ _ _) (max_le ?_ val_map_eq_theta.le)
        have := v2; simp [this]
      rw [v3] at this; exact lt_irrefl _ this
    have vec_dot_prop : (p : ℤ) ∣ n * n + s * n + 1 := by
      have e : n * n * n - s = (n - s) * (n * n + s * n + 1) := by linear_combination n * hss
      rw [e] at h_dvd_cubic
      rcases (Nat.prime_iff_prime_int.1 hp).dvd_or_dvd h_dvd_cubic with h | h
      · exact absurd h hns
      · exact h
    obtain ⟨l, hl⟩ : ∃ l : ℕ, (l : ℤ) = s * n % p :=
      ⟨(s * n % p).toNat, Int.toNat_of_nonneg (Int.emod_nonneg _ (by exact_mod_cast hp.ne_zero))⟩
    have h_u_exists : l • T = s • galois_action_on_affine_points W σ T := by
      rw [← natCast_zsmul, hl, ← hn, smul_smul]
      have := mod_addOrderOf_zsmul T (s * n)
      rwa [hT] at this
    have h_mod_eq : (l : ℤ) ≡ s * n [ZMOD p] := by rw [hl]; exact Int.mod_modEq _ p
    have hdl : (p : ℤ) ∣ (l : ℤ) ^ 2 + l + 1 := by
      refine Int.modEq_zero_iff_dvd.1 ((((h_mod_eq.pow 2).add h_mod_eq).add_right 1).trans ?_)
      refine Int.modEq_zero_iff_dvd.2 ?_
      have e : (s * n) ^ 2 + s * n + 1 = n * n + s * n + 1 := by linear_combination (n * n) * hss
      rw [e]; exact vec_dot_prop
    obtain ⟨a, b, hab, h_le_iterate_2⟩ := eisenstein_norm_representing_prime p hp p_ge_five l hdl
    have h_lt_ne_zero : l • T ≠ 0 := by
      rw [h_u_exists]; intro h0
      rcases hs with rfl | rfl
      · rw [one_smul] at h0; exact galois_preserves_nonzero_points W σ valuation_subring_integral_2 h0
      · rw [neg_smul, one_smul, neg_eq_zero] at h0; exact galois_preserves_nonzero_points W σ valuation_subring_integral_2 h0
    have h_x_rep_ne_one : T.xRep 0 ≠ 1 := by
      intro h1
      rcases h_prod_ne_zero h1 with h | h
      · have := dvd_sub vec_dot_prop (dvd_mul_of_dvd_left h (n + 1 + s))
        rw [show n * n + s * n + 1 - (n - 1) * (n + 1 + s) = 2 + s by ring] at this
        rcases hs with rfl | rfl
        · exact no_small_divisor_of_large_prime p_ge_five (by norm_num) (by norm_num) this
        · exact no_small_divisor_of_large_prime p_ge_five (by norm_num) (by norm_num) this
      · have := dvd_sub vec_dot_prop (dvd_mul_of_dvd_left h (n - 1 + s))
        rw [show n * n + s * n + 1 - (n + 1) * (n - 1 + s) = 2 - s by ring] at this
        rcases hs with rfl | rfl
        · exact no_small_divisor_of_large_prime p_ge_five (by norm_num) (by norm_num) this
        · exact no_small_divisor_of_large_prime p_ge_five (by norm_num) (by norm_num) this
    have morphism_evaluation_at_points : w.valuation L (12 * ((l • T).xRep 0 - θ * T.xRep 0) +
        (1 - θ) * (W.baseChange L).b₂) ^ 6 < w.valuation L (W.baseChange L).Δ := by
      have e : 12 * ((l • T).xRep 0 - θ * T.xRep 0) + (1 - θ) * (W.baseChange L).b₂ =
          (x_plus_b2 _ (galois_action_on_affine_points W σ T) - α * x_plus_b2 _ T) + (α - θ) * x_plus_b2 _ T := by
        rw [← (hsP (galois_action_on_affine_points W σ T)).1, ← h_u_exists, x_plus_b2_finite_point _ _ h_lt_ne_zero, x_plus_b2_finite_point _ _ valuation_subring_integral_2]; ring
      rw [e, ← h_x_nonneg]
      exact pow_lt_pow_left₀ (valuation_add_lt_valuation_height_bounds_5 fourier_parity_2 (h_valuation_lt_one_2 _ hα T hpT)) zero_le (by norm_num)
    refine ⟨0, a, b, l, θ, ⟨Or.inr ⟨rfl, hθ, hab, hdl⟩, h_le_iterate_2⟩, by push_cast; simpa using hj, ?_⟩
    intro L' _ _ _ w' e t₀ C ε T' he boolean_component_weight _
    exact valuation_bound_under_base_change (W.baseChange L) w T l 0 θ θ
      (Or.inr ⟨rfl, rfl, h_c6_eq⟩) h12 valuation_subring_integral_2 h_x_rep_ne_one h_lt_ne_zero morphism_evaluation_at_points L' w' e t₀ C ε T' he boolean_component_weight

theorem implies_main_congruence_condition : main_congruence_condition_valuation_height_bounds_5 :=
  implies_prop_implication_chain_c main_result_torsion_point_valuation_bound torsion_point_injectivity_unconditional

end Final

end valuation_height_bounds_4
