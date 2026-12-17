module

public import Proofs.torsion_valuation_height

@[expose] public section

namespace valuation_height_bounds_4.valuation_torsion_bounds

open valuation_height_bounds_4 diophantine_approximation_height_bounds IsDedekindDomain NumberField WeierstrassCurve
open scoped Classical

section Transport

variable {F L : Type} [Field F] [NumberField F] [Field L] [NumberField L] [Algebra F L]

lemma valuation_le_one_preserved_under_extension {v : HeightOneSpectrum (𝓞 F)} {w : HeightOneSpectrum (𝓞 L)}
    (hvw : w.asIdeal.LiesOver v.asIdeal) {z : F} (hz : v.valuation F z ≤ 1) :
    w.valuation L (algebraMap F L z) ≤ 1 ∧
      (v.valuation F z < 1 → w.valuation L (algebraMap F L z) < 1) := by
  obtain ⟨n, ⟨d, hd⟩, hnd⟩ := v.exists_primeCompl_mul_eq_of_integer (K := F) z hz
  have hcomm : ∀ r : 𝓞 F, algebraMap F L (algebraMap (𝓞 F) F r) =
      algebraMap (𝓞 L) L (algebraMap (𝓞 F) (𝓞 L) r) := fun r => rfl
  have diagonal_neg_x : algebraMap (𝓞 F) (𝓞 L) d ∉ w.asIdeal := by
    intro h
    apply hd
    rw [hvw.over]
    exact h
  have h_forall_k_j : w.valuation L (algebraMap F L (algebraMap (𝓞 F) F d)) = 1 := by
    rw [hcomm]
    exact le_antisymm (w.valuation_le_one _)
      (not_lt.mp fun h => diagonal_neg_x ((w.valuation_lt_one_iff_mem _).mp h))
  have hmul : w.valuation L (algebraMap F L z) =
      w.valuation L (algebraMap (𝓞 L) L (algebraMap (𝓞 F) (𝓞 L) n)) := by
    rw [← hcomm, ← hnd, map_mul, map_mul, h_forall_k_j, mul_one]
  refine ⟨hmul ▸ w.valuation_le_one _, fun hlt => ?_⟩
  rw [hmul, w.valuation_lt_one_iff_mem]
  have residue_map_dvd : v.valuation F (algebraMap (𝓞 F) F d) = 1 :=
    le_antisymm (v.valuation_le_one _) (not_lt.mp fun h => hd ((v.valuation_lt_one_iff_mem _).mp h))
  have hn' : v.valuation F (algebraMap (𝓞 F) F n) < 1 := by
    rw [← hnd, map_mul]
    simpa [residue_map_dvd] using hlt
  have hn : n ∈ v.asIdeal := (v.valuation_lt_one_iff_mem (K := F) n).mp hn'
  rw [hvw.over] at hn
  exact hn

end Transport

section Local

variable {L : Type} [Field L] [NumberField L] (w : HeightOneSpectrum (𝓞 L))

lemma valuation_natural_number_le_one_valuation_torsion_bounds (n : ℕ) : w.valuation L (n : L) ≤ 1 := by
  simpa using w.valuation_le_one (K := L) (n : 𝓞 L)

lemma product_eq_one_implies_each_one {Γ : Type} [LinearOrderedCommMonoidWithZero Γ] {a b : Γ}
    (ha : a ≤ 1) (hb : b ≤ 1) (h : a * b = 1) : a = 1 :=
  le_antisymm ha (by
    calc (1 : Γ) = a * b := h.symm
      _ ≤ a * 1 := by gcongr
      _ = a := mul_one a)

lemma valuation_six_p_unit_implies_two_three_unit {p : ℕ} (h_not_in_ideal_2 : w.valuation L (6 * p : L) = 1) :
    w.valuation L (2 : L) = 1 ∧ w.valuation L (3 : L) = 1 := by
  have h2 : w.valuation L (2 : L) ≤ 1 := by simpa using valuation_natural_number_le_one_valuation_torsion_bounds w 2
  have h3 : w.valuation L (3 : L) ≤ 1 := by simpa using valuation_natural_number_le_one_valuation_torsion_bounds w 3
  have hp := valuation_natural_number_le_one_valuation_torsion_bounds w p
  have reduction_coordinate_height_dichotomy : w.valuation L (6 * p : L) = w.valuation L (2 : L) * w.valuation L (3 : L) *
      w.valuation L (p : L) := by
    rw [← map_mul, ← map_mul]; norm_num
  rw [reduction_coordinate_height_dichotomy] at h_not_in_ideal_2
  have h23 := product_eq_one_implies_each_one (mul_le_one' h2 h3) hp h_not_in_ideal_2
  refine ⟨product_eq_one_implies_each_one h2 h3 h23, ?_⟩
  rw [mul_comm] at h23
  exact product_eq_one_implies_each_one h3 h2 h23


lemma valuation_product_strict_valuation_torsion_bounds {a b : L} (ha : w.valuation L a ≤ 1)
    (hb : w.valuation L b < 1) : w.valuation L (a * b) < 1 := by
  rw [Valuation.map_mul]
  calc w.valuation L a * w.valuation L b ≤ 1 * w.valuation L b := by gcongr
    _ < 1 := by simpa using hb

lemma valuation_difference_product_strict {a b c d : L} (ha : w.valuation L a ≤ 1)
    (hd : w.valuation L d ≤ 1) (hac : w.valuation L (a - c) < 1)
    (homogeneous_poly_eval_bound_galois_valuation_analytic_structure : w.valuation L (b - d) < 1) : w.valuation L (a * b - c * d) < 1 := by
  have e : a * b - c * d = a * (b - d) + d * (a - c) := by ring
  rw [e]
  exact Valuation.map_add_lt _ (valuation_product_strict_valuation_torsion_bounds w ha homogeneous_poly_eval_bound_galois_valuation_analytic_structure)
    (valuation_product_strict_valuation_torsion_bounds w hd hac)

lemma valuation_close_to_unit_is_unit {a b : L} (hb : w.valuation L b = 1)
    (hab : w.valuation L (a - b) < 1) : w.valuation L a = 1 := by
  have e : a = (a - b) + b := by ring
  rw [e, Valuation.map_add_eq_of_lt_right _ (hab.trans_eq hb.symm), hb]

lemma valuation_power_difference_strict {a b : L} (ha : w.valuation L a = 1) (hb : w.valuation L b = 1)
    (hab : w.valuation L (a - b) < 1) (n : ℤ) : w.valuation L (a ^ n - b ^ n) < 1 := by
  have logHeight_nat_bound : ∀ m : ℕ, w.valuation L (a ^ m - b ^ m) < 1 := by
    intro m
    induction m with
    | zero => simp
    | succ m ih =>
      have e : a ^ (m + 1) - b ^ (m + 1) = a * (a ^ m - b ^ m) + b ^ m * (a - b) := by ring
      rw [e]
      refine Valuation.map_add_lt _ ?_ ?_
      · exact valuation_product_strict_valuation_torsion_bounds w ha.le ih
      · exact valuation_product_strict_valuation_torsion_bounds w (by simp [Valuation.map_pow, hb]) hab
  have ha0 : a ≠ 0 := by rintro rfl; simp at ha
  have corollary_Q : b ≠ 0 := by rintro rfl; simp at hb
  rcases Int.eq_nat_or_neg n with ⟨m, rfl | rfl⟩
  · simpa using logHeight_nat_bound m
  · have e : a ^ (-(m : ℤ)) - b ^ (-(m : ℤ)) = (b ^ m - a ^ m) * (a ^ m * b ^ m)⁻¹ := by
      rw [zpow_neg, zpow_neg, zpow_natCast, zpow_natCast]
      field_simp
    rw [e, Valuation.map_mul, Valuation.map_inv, Valuation.map_mul, Valuation.map_pow,
      Valuation.map_pow, ha, hb, Valuation.map_sub_swap]
    simpa using logHeight_nat_bound m

lemma valuation_root_of_unity_classification {ζ : L} {d : ℕ} (hd : 0 < d) (hζ : w.valuation L (ζ ^ d - 1) < 1)
    (hprim : ∀ i : ℕ, 0 < i → i < d → w.valuation L (ζ ^ i - 1) = 1) (n : ℤ) :
    w.valuation L ζ = 1 ∧ ((d : ℤ) ∣ n → w.valuation L (ζ ^ n - 1) < 1) ∧
      (¬ (d : ℤ) ∣ n → w.valuation L (ζ ^ n - 1) = 1) := by
  have moller_column_decomposition : w.valuation L (ζ ^ d) = 1 :=
    valuation_close_to_unit_is_unit w (by simp) hζ
  have hz : w.valuation L ζ = 1 := by
    rw [Valuation.map_pow] at moller_column_decomposition
    rcases lt_trichotomy (w.valuation L ζ) 1 with h | h | h
    · exact absurd moller_column_decomposition (pow_lt_one₀ zero_le h hd.ne').ne
    · exact h
    · exact absurd moller_column_decomposition (one_lt_pow₀ h hd.ne').ne'
  have zeta_nonneg : ζ ≠ 0 := by rintro rfl; simp at hz
  have det_nonzero_3 : (0 : ℤ) < d := by exact_mod_cast hd
  set q := n / d
  set r := n % d
  have hr0 : 0 ≤ r := Int.emod_nonneg _ det_nonzero_3.ne'
  have hrd : r < d := Int.emod_lt_of_pos _ det_nonzero_3
  have hsplit : ζ ^ n = (ζ ^ d) ^ q * ζ ^ r := by
    rw [← zpow_natCast, ← zpow_mul, ← zpow_add₀ zeta_nonneg, Int.mul_ediv_add_emod]
  have hnr : w.valuation L (ζ ^ n - ζ ^ r) < 1 := by
    have e : ζ ^ n - ζ ^ r = ζ ^ r * ((ζ ^ d) ^ q - 1 ^ q) := by rw [hsplit, one_zpow]; ring
    rw [e]
    refine valuation_product_strict_valuation_torsion_bounds w (by rw [map_zpow₀, hz, one_zpow]) ?_
    exact valuation_power_difference_strict w moller_column_decomposition (by simp) (by simpa using hζ) q
  refine ⟨hz, fun hdn => ?_, fun hdn => ?_⟩
  · have : r = 0 := Int.emod_eq_zero_of_dvd hdn
    simpa [this] using hnr
  · have hr : r ≠ 0 := fun h => hdn (Int.dvd_of_emod_eq_zero h)
    obtain ⟨i, hi⟩ := Int.eq_ofNat_of_zero_le hr0
    have kernel_preservation_bounded_height_polynomials_and_eigenform_exi : 0 < i := by omega
    have fiber_product_construction : i < d := by omega
    have e : ζ ^ n - 1 = (ζ ^ n - ζ ^ r) + (ζ ^ r - 1) := by ring
    have hri : w.valuation L (ζ ^ r - 1) = 1 := by
      rw [hi, zpow_natCast]; exact hprim i kernel_preservation_bounded_height_polynomials_and_eigenform_exi fiber_product_construction
    rw [e, Valuation.map_add_eq_of_lt_right _ (hnr.trans_eq hri.symm), hri]

lemma valuation_le_one_preserved_by_galois {F : Type} [Field F] [Algebra F L] {σ : L ≃ₐ[F] L}
    (hσ : galois_fixed_valuation w σ) {x : L} (hx : w.valuation L x ≤ 1) : w.valuation L (σ x) ≤ 1 := by
  have e : σ x = x + (σ x - x) := by ring
  rw [e]
  exact Valuation.map_add_le _ hx (hσ x hx).le

lemma galois_power_preserves_valuation {F : Type} [Field F] [Algebra F L] {σ : L ≃ₐ[F] L} (hσ : galois_fixed_valuation w σ)
    (j : ℕ) : galois_fixed_valuation w (σ ^ j) := by
  induction j with
  | zero => intro x _; simp
  | succ j ih =>
    intro x hx
    rw [pow_succ, AlgEquiv.mul_apply]
    have e : (σ ^ j) (σ x) - x = ((σ ^ j) (σ x) - σ x) + (σ x - x) := by ring
    rw [e]
    exact Valuation.map_add_lt _ (ih _ (valuation_le_one_preserved_by_galois w hσ hx)) (hσ x hx)

lemma iterated_galois_valuation_inequality {F : Type} [Field F] [Algebra F L] {σ : L ≃ₐ[F] L}
    (hσ : galois_fixed_valuation w σ) {ϖ ζ : L} (hϖ : ϖ ≠ 0) (hζ : w.valuation L ζ = 1)
    (prim_condition : w.valuation L (σ ϖ - ζ * ϖ) < w.valuation L ϖ)
    (j : ℕ) (n : ℤ) (t : L) (ht : t ≠ 0) (htv : w.valuation L t = w.valuation L ϖ ^ n) :
    w.valuation L ((σ ^ j) t - ζ ^ ((j : ℤ) * n) * t) < w.valuation L t := by
  have cons_le_sum_pairs : w.valuation L ϖ ≠ 0 := by simpa using hϖ
  have h_v_pos_2 : 0 < w.valuation L ϖ := zero_lt_iff.mpr cons_le_sum_pairs
  set r₁ := σ ϖ / ϖ with hr₁
  have h_val_lt_one_13 : w.valuation L (r₁ - ζ) < 1 := by
    have e : σ ϖ - ζ * ϖ = ϖ * (r₁ - ζ) := by rw [hr₁]; field_simp
    rw [e, Valuation.map_mul] at prim_condition
    exact lt_of_mul_lt_mul_left (prim_condition.trans_eq (mul_one _).symm) zero_le
  have valuation_le_one_3 : w.valuation L r₁ ≤ 1 := (valuation_close_to_unit_is_unit w hζ h_val_lt_one_13).le
  have reduce_polynomial_identity_to_S : ∀ j : ℕ, ∃ r : L, (σ ^ j) ϖ = ϖ * r ∧ w.valuation L (r - ζ ^ j) < 1 := by
    intro j
    induction j with
    | zero => exact ⟨1, by simp, by simp⟩
    | succ j ih =>
      obtain ⟨r, hr, h_inductive⟩ := ih
      refine ⟨r * (σ ^ j) r₁, ?_, ?_⟩
      · have e : σ ϖ = ϖ * r₁ := by rw [hr₁]; field_simp
        rw [pow_succ, AlgEquiv.mul_apply, e, map_mul, hr, mul_assoc]
      · rw [pow_succ]
        refine valuation_difference_product_strict w
          (valuation_close_to_unit_is_unit w (by simp [Valuation.map_pow, hζ]) h_inductive).le hζ.le h_inductive ?_
        have e : (σ ^ j) r₁ - ζ = ((σ ^ j) r₁ - r₁) + (r₁ - ζ) := by ring
        rw [e]
        exact Valuation.map_add_lt _ (galois_power_preserves_valuation w hσ j r₁ valuation_le_one_3) h_val_lt_one_13
  obtain ⟨r, hr, h_inductive⟩ := reduce_polynomial_identity_to_S j
  have delta_eval_ne_zero : w.valuation L (ζ ^ j) = 1 := by simp [Valuation.map_pow, hζ]
  have hrv : w.valuation L r = 1 := valuation_close_to_unit_is_unit w delta_eval_ne_zero h_inductive
  set u := t / ϖ ^ n with hu
  have htu : t = ϖ ^ n * u := by rw [hu]; field_simp
  have huv : w.valuation L u = 1 := by
    have quadratic_form_real_part_nonnegativity : w.valuation L ϖ ^ n ≠ 0 := zpow_ne_zero _ cons_le_sum_pairs
    rw [hu, Valuation.map_div, map_zpow₀, ← htv, div_self (htv ▸ quadratic_form_real_part_nonnegativity)]
  have h_sigma_property : w.valuation L ((σ ^ j) u - u) < 1 := galois_power_preserves_valuation w hσ j u huv.le
  have log_bound : w.valuation L (r ^ n * (σ ^ j) u - (ζ ^ j) ^ n * u) < 1 :=
    valuation_difference_product_strict w (by rw [map_zpow₀, hrv, one_zpow]) huv.le
      (valuation_power_difference_strict w hrv delta_eval_ne_zero h_inductive n) h_sigma_property
  have e : (σ ^ j) t - ζ ^ ((j : ℤ) * n) * t =
      ϖ ^ n * (r ^ n * (σ ^ j) u - (ζ ^ j) ^ n * u) := by
    rw [htu, map_mul, map_zpow₀, hr, zpow_mul, zpow_natCast, mul_zpow]
    ring
  rw [e, Valuation.map_mul, htu, Valuation.map_mul, huv, mul_one, map_zpow₀]
  exact mul_lt_of_lt_one_right (zpow_pos h_v_pos_2 n) log_bound

end Local

section step_function_structure_matrix_step_filtration_foundations

variable {L : Type} [Field L] (W : WeierstrassCurve L)

lemma weierstrass_affine_equation_rearranged {x y : L} (h : W.toAffine.Equation x y) :
    432 * (2 * y + W.a₁ * x + W.a₃) ^ 2 =
      (12 * x + W.b₂) ^ 3 - 3 * W.c₄ * (12 * x + W.b₂) - 2 * W.c₆ := by
  rw [Affine.equation_iff] at h
  simp only [WeierstrassCurve.b₂, WeierstrassCurve.b₄, WeierstrassCurve.b₆, WeierstrassCurve.c₄,
    WeierstrassCurve.c₆]
  linear_combination 1728 * h

end step_function_structure_matrix_step_filtration_foundations

section Doubling

open WeierstrassCurve

variable {K : Type} [Field K] (W : WeierstrassCurve K)

lemma add_x_formula_for_tangent [CharZero K] {x y : K} (hY : 2 * y + W.a₁ * x + W.a₃ ≠ 0) :
    12 * W.toAffine.addX x x (W.toAffine.slope x x y y) + W.b₂ =
      ((12 * x + W.b₂) ^ 2 - W.c₄) ^ 2 / (192 * (2 * y + W.a₁ * x + W.a₃) ^ 2) -
        2 * (12 * x + W.b₂) := by
  have kernel_nonzero : y ≠ W.toAffine.negY x y := by
    intro h
    apply hY
    rw [Affine.negY] at h
    linear_combination h
  have hℓ : W.toAffine.slope x x y y * (2 * y + W.a₁ * x + W.a₃) =
      3 * x ^ 2 + 2 * W.a₂ * x + W.a₄ - W.a₁ * y := by
    rw [Affine.slope_of_Y_ne rfl kernel_nonzero,
      show y - W.toAffine.negY x y = 2 * y + W.a₁ * x + W.a₃ by rw [Affine.negY]; ring,
      div_mul_cancel₀ _ hY]
  rw [Affine.addX]
  generalize W.toAffine.slope x x y y = ℓ at hℓ ⊢
  rw [eq_sub_iff_add_eq, eq_div_iff (mul_ne_zero (by norm_num) (pow_ne_zero 2 hY))]
  simp only [b₂, b₄, c₄]
  linear_combination (2304 * (ℓ * (2 * y + W.a₁ * x + W.a₃) + (3 * x ^ 2 + 2 * W.a₂ * x + W.a₄ -
    W.a₁ * y)) + 2304 * W.a₁ * (2 * y + W.a₁ * x + W.a₃)) * hℓ

lemma torsion_point_order_not_two_or_three {p : ℕ} (hp : p.Prime) (p_ge_five : 5 ≤ p) (R : W.toAffine.Point)
    (hR : p • R = 0) (h : R + R = 0 ∨ R + R + R = 0) : R = 0 := by
  have factorial_smul_divided_power : addOrderOf R ∣ p := addOrderOf_dvd_of_nsmul_eq_zero hR
  have h_j_bound_2 : ∃ k, k ≤ 3 ∧ addOrderOf R ∣ k ∧ 0 < k := by
    rcases h with h | h
    · exact ⟨2, by norm_num, addOrderOf_dvd_of_nsmul_eq_zero (by rw [two_nsmul]; exact h),
        by norm_num⟩
    · refine ⟨3, le_rfl, addOrderOf_dvd_of_nsmul_eq_zero ?_, by norm_num⟩
      rw [succ_nsmul, two_nsmul]; exact h
  obtain ⟨k, k_at_least_three, hdk, transition_matrix_existence⟩ := h_j_bound_2
  rcases hp.eq_one_or_self_of_dvd _ factorial_smul_divided_power with h1 | h1
  · exact AddMonoid.addOrderOf_eq_one_iff.mp h1
  · have := Nat.le_of_dvd transition_matrix_existence hdk
    omega

end Doubling

section l_function_analytic

variable {L : Type} [Field L] [NumberField L] (w : HeightOneSpectrum (𝓞 L))

lemma mul_lt_mul_of_pos_left_ordered_group {Γ : Type} [LinearOrderedCommGroupWithZero Γ] {a b c : Γ}
    (hc : c ≠ 0) (h : a < b) : c * a < c * b := by
  exact mul_lt_mul_of_pos_left h (zero_lt_iff.mpr hc)

lemma pow_strict_mono_ordered_group {Γ : Type} [LinearOrderedCommGroupWithZero Γ] {a b : Γ} (h : a < b)
    (n : ℕ) (hn : n ≠ 0) : a ^ n < b ^ n := by
  exact pow_lt_pow_left₀ h zero_le hn

lemma valuation_sum_power_lt_bound {n : ℕ} {a b : L} {D : WithZero (Multiplicative ℤ)}
    (ha : w.valuation L (a ^ n) < D)
    (hb : w.valuation L (b ^ n) < D) : w.valuation L ((a + b) ^ n) < D := by
  rw [map_pow] at *
  rcases le_total (w.valuation L a) (w.valuation L b) with h | h
  · exact lt_of_le_of_lt (pow_le_pow_left' (Valuation.map_add_le _ h le_rfl) n) hb
  · exact lt_of_le_of_lt (pow_le_pow_left' (Valuation.map_add_le _ le_rfl h) n) ha

lemma valuation_neg_power_lt_bound {n : ℕ} {a : L} {D : WithZero (Multiplicative ℤ)}
    (ha : w.valuation L (a ^ n) < D) :
    w.valuation L ((-a) ^ n) < D := by
  rwa [map_pow, Valuation.map_neg, ← map_pow]

lemma valuation_diff_power_lt_bound {n : ℕ} {a b : L} {D : WithZero (Multiplicative ℤ)}
    (ha : w.valuation L (a ^ n) < D)
    (hb : w.valuation L (b ^ n) < D) : w.valuation L ((a - b) ^ n) < D := by
  rw [sub_eq_add_neg]
  exact valuation_sum_power_lt_bound w ha (valuation_neg_power_lt_bound w hb)

lemma valuation_unit_mul_power_eq {n : ℕ} {u a : L} (hu : w.valuation L u = 1) :
    w.valuation L ((u * a) ^ n) = w.valuation L (a ^ n) := by
  rw [map_pow, map_pow, map_mul, hu, one_mul]

lemma valuation_cubed_times_sixth_power_bound {c X : L} {D : WithZero (Multiplicative ℤ)} (hc : w.valuation L (c ^ 3) ≤ D)
    (hX : w.valuation L (X ^ 6) < D) : w.valuation L ((c * X) ^ 2) < D := by
  have hD : D ≠ 0 := ne_of_gt (lt_of_le_of_lt zero_le hX)
  rw [map_pow] at hc hX ⊢
  rw [map_mul]
  refine lt_of_pow_lt_pow_left' 3 ?_
  calc ((w.valuation L c * w.valuation L X) ^ 2) ^ 3 =
        (w.valuation L c ^ 3) ^ 2 * w.valuation L X ^ 6 := by
        simp only [← pow_mul, mul_pow]
    _ ≤ D ^ 2 * w.valuation L X ^ 6 := by gcongr
    _ < D ^ 2 * D := mul_lt_mul_of_pos_left_ordered_group (pow_ne_zero 2 hD) hX
    _ = D ^ 3 := (pow_succ D 2).symm

end l_function_analytic

section Exact

variable {L : Type} [Field L] [NumberField L] (w : HeightOneSpectrum (𝓞 L))

lemma valuation_of_2y_plus_a1x_a3_for_torsion (hInt : torsion_point_valuation_bound_valuation_height_bounds_5) (hInj : torsion_point_injectivity)
    (W : WeierstrassCurve L) {p : ℕ} (hΔ : W.Δ ≠ 0) (hp : p.Prime) (p_ge_five : 5 ≤ p)
    (h_not_in_ideal_2 : w.valuation L (6 * p : L) = 1) (hc : w.valuation L (W.c₄ ^ 3) ≤ w.valuation L W.Δ)
    {x y : L} (h : W.toAffine.Nonsingular x y)
    (hR : p • (Affine.Point.some x y h : W.toAffine.Point) = 0) :
    w.valuation L ((2 * y + W.a₁ * x + W.a₃) ^ 4) = w.valuation L W.Δ := by
  have h_valid_pair := (hInt L W w p x y h hΔ hp h_not_in_ideal_2 hc hR).2
  refine le_antisymm h_valid_pair (not_lt.mp fun hlt => ?_)
  have h' : W.toAffine.Nonsingular x (W.toAffine.negY x y) := (Affine.nonsingular_neg x y).mpr h
  have hR' : p • (Affine.Point.some x (W.toAffine.negY x y) h' : W.toAffine.Point) = 0 := by
    rw [← Affine.Point.neg_some h, smul_neg, hR, neg_zero]
  have hD0 : w.valuation L W.Δ ≠ 0 := by simpa using hΔ
  have h_eval_pair := (hInj L W w p x y x (W.toAffine.negY x y) h h' hΔ hp h_not_in_ideal_2 hc hR hR'
    (by rw [sub_self, mul_zero, zero_pow (by norm_num), map_zero]; exact zero_lt_iff.mpr hD0)
    (by
      have e : 2 * (y - W.toAffine.negY x y) + W.a₁ * (x - x) =
          2 * (2 * y + W.a₁ * x + W.a₃) := by simp only [Affine.negY]; ring
      rw [e, valuation_unit_mul_power_eq w (valuation_six_p_unit_implies_two_three_unit w h_not_in_ideal_2).1]
      exact hlt)).2
  have hneg : (Affine.Point.some x y h : W.toAffine.Point) = -Affine.Point.some x y h := by
    rw [Affine.Point.neg_some]
    simp only [Affine.Point.some.injEq, true_and]
    exact h_eval_pair
  have h2 : (Affine.Point.some x y h : W.toAffine.Point) + Affine.Point.some x y h = 0 := by
    nth_rewrite 2 [hneg]
    exact add_neg_cancel _
  exact absurd (torsion_point_order_not_two_or_three W hp p_ge_five _ hR (Or.inl h2)) (by rintro ⟨⟩)

lemma valuation_of_12x_plus_b2_for_torsion (hInt : torsion_point_valuation_bound_valuation_height_bounds_5) (hInj : torsion_point_injectivity)
    (W : WeierstrassCurve L) {p : ℕ} (hΔ : W.Δ ≠ 0) (hp : p.Prime) (p_ge_five : 5 ≤ p)
    (h_not_in_ideal_2 : w.valuation L (6 * p : L) = 1)
    (hc : (w.valuation L (W.c₆ ^ 2) < w.valuation L W.Δ ∧
        w.valuation L (W.c₄ ^ 3) = w.valuation L W.Δ) ∨
      (w.valuation L (W.c₄ ^ 3) < w.valuation L W.Δ ∧
        w.valuation L (W.c₆ ^ 2) = w.valuation L W.Δ))
    {x y : L} (h : W.toAffine.Nonsingular x y)
    (hR : p • (Affine.Point.some x y h : W.toAffine.Point) = 0) :
    w.valuation L ((12 * x + W.b₂) ^ 6) = w.valuation L W.Δ := by
  have hc' : w.valuation L (W.c₄ ^ 3) ≤ w.valuation L W.Δ := by
    rcases hc with hc | hc
    · exact hc.2.le
    · exact hc.1.le
  refine le_antisymm (hInt L W w p x y h hΔ hp h_not_in_ideal_2 hc' hR).1 (not_lt.mp fun hX => ?_)
  obtain ⟨h2, h3⟩ := valuation_six_p_unit_implies_two_three_unit w h_not_in_ideal_2
  have hD0 : w.valuation L W.Δ ≠ 0 := by simpa using hΔ
  have h_valid_pair := valuation_of_2y_plus_a1x_a3_for_torsion w hInt hInj W hΔ hp p_ge_five h_not_in_ideal_2 hc' h hR
  have h_log_432 : w.valuation L (432 : L) = 1 := by
    rw [show (432 : L) = 2 ^ 4 * 3 ^ 3 by norm_num, map_mul, map_pow, map_pow, h2, h3]
    simp
  have h_scale_bound : w.valuation L (192 : L) = 1 := by
    rw [show (192 : L) = 2 ^ 6 * 3 by norm_num, map_mul, map_pow, h2, h3]
    simp
  have hrhs : ∀ X' : L, w.valuation L (X' ^ 6) < w.valuation L W.Δ →
      w.valuation L ((X' ^ 3 - 3 * W.c₄ * X') ^ 2) < w.valuation L W.Δ := by
    intro X' hX'
    refine valuation_diff_power_lt_bound w (by rw [← pow_mul]; exact hX') ?_
    rw [mul_assoc, valuation_unit_mul_power_eq w h3]
    exact valuation_cubed_times_sixth_power_bound w hc' hX'
  have h_valuation_eq : w.valuation L (((2 * y + W.a₁ * x + W.a₃) ^ 2) ^ 2) = w.valuation L W.Δ := by
    rw [← pow_mul]; exact h_valid_pair
  rcases hc with ⟨h_c6_eq, -⟩ | ⟨h_c_sq_bound, -⟩
  · have e := weierstrass_affine_equation_rearranged W h.1
    have h_j_bound_2 : w.valuation L ((432 * (2 * y + W.a₁ * x + W.a₃) ^ 2) ^ 2) <
        w.valuation L W.Δ := by
      rw [e]
      refine valuation_diff_power_lt_bound w (hrhs _ hX) ?_
      rw [valuation_unit_mul_power_eq w h2]
      exact h_c6_eq
    rw [valuation_unit_mul_power_eq w h_log_432, h_valuation_eq] at h_j_bound_2
    exact lt_irrefl _ h_j_bound_2
  · have log_height_nonneg_2 : 2 * y + W.a₁ * x + W.a₃ ≠ 0 := by
      intro h0
      rw [h0, zero_pow (by norm_num), map_zero] at h_valid_pair
      exact hD0 h_valid_pair.symm
    have kernel_nonzero : y ≠ W.toAffine.negY x y := by
      intro h'
      apply log_height_nonneg_2
      rw [Affine.negY] at h'
      linear_combination h'
    have h₂ := Affine.nonsingular_add h h (fun hxy => kernel_nonzero hxy.right)
    have bound_add_diophantine_approximation_bounds_7 : (Affine.Point.some x y h : W.toAffine.Point) + Affine.Point.some x y h =
        Affine.Point.some _ _ h₂ := Affine.Point.add_self_of_Y_ne kernel_nonzero
    have hX₂ := add_x_formula_for_tangent W log_height_nonneg_2
    generalize W.toAffine.addY x x y (W.toAffine.slope x x y y) = y₂ at h₂ bound_add_diophantine_approximation_bounds_7
    generalize W.toAffine.addX x x (W.toAffine.slope x x y y) = x₂ at h₂ bound_add_diophantine_approximation_bounds_7 hX₂
    have hR₂ : p • (Affine.Point.some x₂ y₂ h₂ : W.toAffine.Point) = 0 := by
      rw [← bound_add_diophantine_approximation_bounds_7, nsmul_add, hR, add_zero]
    have hA : w.valuation L (((12 * x + W.b₂) ^ 2 - W.c₄) ^ 3) < w.valuation L W.Δ :=
      valuation_diff_power_lt_bound w (by rw [← pow_mul]; exact hX) h_c_sq_bound
    have hT : w.valuation L ((((12 * x + W.b₂) ^ 2 - W.c₄) ^ 2 /
        (192 * (2 * y + W.a₁ * x + W.a₃) ^ 2)) ^ 6) < w.valuation L W.Δ := by
      have fiber_product_construction : ∀ A B : L, B ≠ 0 → (A ^ 2 / (192 * B ^ 2)) ^ 6 * ((192 : L) ^ 6 * (B ^ 4) ^ 3) =
          (A ^ 3) ^ 4 := by
        intro A B hB
        field_simp
      have boolean_component_weight := congrArg (w.valuation L) (fiber_product_construction ((12 * x + W.b₂) ^ 2 - W.c₄) _ log_height_nonneg_2)
      rw [map_mul, map_mul, map_pow (w.valuation L) (192 : L), h_scale_bound, one_pow, one_mul,
        map_pow (w.valuation L) ((2 * y + W.a₁ * x + W.a₃) ^ 4), h_valid_pair,
        map_pow (w.valuation L) (((12 * x + W.b₂) ^ 2 - W.c₄) ^ 3)] at boolean_component_weight
      by_contra independent_on_Z
      push Not at independent_on_Z
      have hle : w.valuation L W.Δ ^ 4 ≤
          w.valuation L (((12 * x + W.b₂) ^ 2 - W.c₄) ^ 3) ^ 4 := by
        rw [← boolean_component_weight, pow_succ']
        exact mul_le_mul' independent_on_Z le_rfl
      exact absurd hle (not_le.mpr (pow_strict_mono_ordered_group hA 4 (by norm_num)))
    have val_bound : w.valuation L ((12 * x₂ + W.b₂) ^ 6) < w.valuation L W.Δ := by
      rw [hX₂]
      refine valuation_diff_power_lt_bound w hT ?_
      rw [valuation_unit_mul_power_eq w h2]
      exact hX
    have e₁ := weierstrass_affine_equation_rearranged W h.1
    have e₂ := weierstrass_affine_equation_rearranged W h₂.1
    have hz : w.valuation L (((2 * y + W.a₁ * x + W.a₃ - (2 * y₂ + W.a₁ * x₂ + W.a₃)) *
        (2 * y + W.a₁ * x + W.a₃ + (2 * y₂ + W.a₁ * x₂ + W.a₃))) ^ 2) < w.valuation L W.Δ := by
      rw [← valuation_unit_mul_power_eq w h_log_432]
      have e : 432 * ((2 * y + W.a₁ * x + W.a₃ - (2 * y₂ + W.a₁ * x₂ + W.a₃)) *
          (2 * y + W.a₁ * x + W.a₃ + (2 * y₂ + W.a₁ * x₂ + W.a₃))) =
          ((12 * x + W.b₂) ^ 3 - 3 * W.c₄ * (12 * x + W.b₂)) -
            ((12 * x₂ + W.b₂) ^ 3 - 3 * W.c₄ * (12 * x₂ + W.b₂)) := by
        linear_combination e₁ - e₂
      rw [e]
      exact valuation_diff_power_lt_bound w (hrhs _ hX) (hrhs _ val_bound)
    have neg_low_s : w.valuation L ((2 * y + W.a₁ * x + W.a₃ - (2 * y₂ + W.a₁ * x₂ + W.a₃)) ^ 4) <
          w.valuation L W.Δ ∨
        w.valuation L ((2 * y + W.a₁ * x + W.a₃ + (2 * y₂ + W.a₁ * x₂ + W.a₃)) ^ 4) <
          w.valuation L W.Δ := by
      by_contra hno
      push Not at hno
      have h4 := pow_strict_mono_ordered_group hz 2 (by norm_num)
      rw [← map_pow, ← pow_mul, mul_pow, map_mul] at h4
      have hle : w.valuation L W.Δ ^ 2 ≤
          w.valuation L ((2 * y + W.a₁ * x + W.a₃ - (2 * y₂ + W.a₁ * x₂ + W.a₃)) ^ (2 * 2)) *
            w.valuation L ((2 * y + W.a₁ * x + W.a₃ + (2 * y₂ + W.a₁ * x₂ + W.a₃)) ^ (2 * 2)) := by
        rw [sq]
        exact mul_le_mul' hno.1 hno.2
      exact absurd h4 (not_lt.mpr hle)
    have h_deriv_continuous : w.valuation L ((12 * (x₂ - x)) ^ 6) < w.valuation L W.Δ := by
      rw [show 12 * (x₂ - x) = (12 * x₂ + W.b₂) - (12 * x + W.b₂) by ring]
      exact valuation_diff_power_lt_bound w val_bound hX
    have h_ideal_neq : (Affine.Point.some x y h : W.toAffine.Point) ≠ 0 := by rintro ⟨⟩
    rcases neg_low_s with hm | hm
    · obtain ⟨ex, eval_mv_poly_map⟩ := hInj L W w p x₂ y₂ x y h₂ h hΔ hp h_not_in_ideal_2 hc' hR₂ hR h_deriv_continuous (by
        rw [show 2 * (y₂ - y) + W.a₁ * (x₂ - x) =
          -(2 * y + W.a₁ * x + W.a₃ - (2 * y₂ + W.a₁ * x₂ + W.a₃)) by ring]
        exact valuation_neg_power_lt_bound w hm)
      subst x₂ y₂
      have homogeneous_component_id : (Affine.Point.some x y h : W.toAffine.Point) + Affine.Point.some x y h =
          Affine.Point.some x y h := bound_add_diophantine_approximation_bounds_7
      simp at homogeneous_component_id
    · have h' : W.toAffine.Nonsingular x (W.toAffine.negY x y) :=
        (Affine.nonsingular_neg x y).mpr h
      have hR' : p • (Affine.Point.some x (W.toAffine.negY x y) h' : W.toAffine.Point) = 0 := by
        rw [← Affine.Point.neg_some h, smul_neg, hR, neg_zero]
      obtain ⟨ex, eval_mv_poly_map⟩ := hInj L W w p x₂ y₂ x (W.toAffine.negY x y) h₂ h' hΔ hp h_not_in_ideal_2 hc' hR₂ hR'
        h_deriv_continuous (by
          rw [show 2 * (y₂ - W.toAffine.negY x y) + W.a₁ * (x₂ - x) =
            2 * y + W.a₁ * x + W.a₃ + (2 * y₂ + W.a₁ * x₂ + W.a₃) by simp only [Affine.negY]; ring]
          exact hm)
      subst x₂ y₂
      have hneg : (Affine.Point.some x y h : W.toAffine.Point) + Affine.Point.some x y h =
          -Affine.Point.some x y h := by
        rw [bound_add_diophantine_approximation_bounds_7, Affine.Point.neg_some]
      have h_l_apply : (Affine.Point.some x y h : W.toAffine.Point) + Affine.Point.some x y h +
          Affine.Point.some x y h = 0 := by
        rw [hneg, neg_add_cancel]
      exact h_ideal_neq (torsion_point_order_not_two_or_three W hp p_ge_five _ hR (Or.inr h_l_apply))

end Exact


section close_mod_one_relation

variable {L : Type} [Field L] [NumberField L] (w : HeightOneSpectrum (𝓞 L))

lemma valuation_congruence_transitivity {t s η ε : L} (ht : t ≠ 0)
    (h1 : w.valuation L (s - η * t) < w.valuation L t) (h2 : w.valuation L (η - ε) < 1) :
    w.valuation L (s - ε * t) < w.valuation L t := by
  have e1 : s - ε * t = (s - η * t) + (η - ε) * t := by ring
  have height_of_finite_family_nonneg : w.valuation L t ≠ 0 := by simpa using ht
  rw [e1]
  refine Valuation.map_add_lt _ h1 ?_
  rw [map_mul, mul_comm]
  simpa using mul_lt_mul_of_pos_left_ordered_group height_of_finite_family_nonneg h2

end close_mod_one_relation

end valuation_height_bounds_4.valuation_torsion_bounds
