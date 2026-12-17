module
public import Proofs.slope_counting_bound

@[expose] public section

noncomputable section
namespace bounded_height_framework.valid_construction.hilbert_irreducibility_main
namespace diophantine_approximation_bounds_5
open MvPolynomial

theorem perturbed_linear_approximation_bounds {a a' b' κ B u v d : ℝ} (d_finrank : |a' - a| = d) (hd : 0 < d)
    (h_kappa_eq_sum : κ ≤ d / 4) (hB0 : 0 < B) (hB : 4 * |b'| / d ≤ B) (boolean_component_weight : B ≤ v) (global_presentation_existence_conjecture_trivial : v ≤ 2 * B)
    (hu : |u - a * v| ≤ κ * v) :
    d * B / 2 ≤ |u - a' * v - b'| ∧ |u - a' * v - b'| ≤ 3 * d * B ∧
      0 < (u - a' * v - b') * (a - a') := by
  have hB' : 4 * |b'| ≤ B * d := (div_le_iff₀ hd).1 hB
  have cons_le_sum_pairs : 0 < v := hB0.trans_le boolean_component_weight
  have h_extra_bound_4 : κ * v ≤ d * v / 4 := by nlinarith
  have h_zero_eq : |b'| ≤ d * v / 4 := by nlinarith
  have hr : |(u - a' * v - b') - (a - a') * v| ≤ d * v / 2 := by
    have h1 : (u - a' * v - b') - (a - a') * v = (u - a * v) - b' := by ring
    rw [h1]
    have := abs_sub (u - a * v) b'
    linarith
  have hx : |(a - a') * v| = d * v := by rw [abs_mul, abs_sub_comm, d_finrank, abs_of_pos cons_le_sum_pairs]
  have ideal_restriction_norm_bound : d * v / 2 ≤ |u - a' * v - b'| := by
    have h2 : (a - a') * v = (u - a' * v - b') - ((u - a' * v - b') - (a - a') * v) := by ring
    have := abs_sub (u - a' * v - b') ((u - a' * v - b') - (a - a') * v)
    rw [← h2, hx] at this
    linarith
  have bound_monotone_exponent : |u - a' * v - b'| ≤ 3 * d * B := by
    have h2 : u - a' * v - b' = ((u - a' * v - b') - (a - a') * v) + (a - a') * v := by ring
    have := abs_add_le ((u - a' * v - b') - (a - a') * v) ((a - a') * v)
    rw [← h2, hx] at this
    nlinarith
  refine ⟨by nlinarith, bound_monotone_exponent, ?_⟩
  have hxr : -(d * |(u - a' * v - b') - (a - a') * v|) ≤
      (a - a') * ((u - a' * v - b') - (a - a') * v) := by
    have := neg_abs_le ((a - a') * ((u - a' * v - b') - (a - a') * v))
    rwa [abs_mul, abs_sub_comm a a', d_finrank] at this
  have hsq : (a - a') * (a - a') = d * d := by
    rw [← d_finrank, abs_mul_abs_self]
    ring
  have h3 : (u - a' * v - b') * (a - a') =
      (a - a') * (a - a') * v + (a - a') * ((u - a' * v - b') - (a - a') * v) := by ring
  rw [h3, hsq]
  nlinarith [mul_le_mul_of_nonneg_left hr hd.le, mul_pos (mul_pos hd hd) cons_le_sum_pairs]

theorem signed_value_absolute_bounds {σ ς s : ℝ} (hσ : 0 < σ) (h_mono_3 : ς = 1 ∨ ς = -1) (h1 : σ ≤ ς * s)
    (h2 : ς * s ≤ 2 * σ) : σ ≤ |s| ∧ |s| ≤ 2 * σ := by
  rcases h_mono_3 with rfl | rfl
  · rw [one_mul] at h1 h2
    rw [abs_of_pos (by linarith)]
    exact ⟨h1, h2⟩
  · rw [neg_one_mul] at h1 h2
    rw [abs_of_neg (by linarith)]
    exact ⟨h1, h2⟩

theorem same_sign_product_positive {σ ς s s' : ℝ} (hσ : 0 < σ) (h_mono_3 : ς = 1 ∨ ς = -1) (h : σ ≤ ς * s)
    (h' : σ ≤ ς * s') : 0 < s * s' := by
  rcases h_mono_3 with rfl | rfl <;> nlinarith

theorem product_positive_from_same_sign {x t t' : ℝ} (h : 0 < t * x) (h' : 0 < t' * x) : 0 < t * t' := by
  by_contra hc
  push Not at hc
  nlinarith [mul_pos h h', mul_self_nonneg x, mul_nonpos_iff.2 (Or.inr ⟨hc, mul_self_nonneg x⟩)]

theorem parametric_inequality_bound_diophantine_approximation_bounds_4 {y B σ K Γ Cb algebraic_height_bounds_3 extension_agrees_on_keys d e l w : ℝ} (hy : 1 ≤ y) (hB : 0 < B) (hσ : 0 < σ)
    (hK : 1 ≤ K) (hΓ : 0 ≤ Γ) (h_gamma_le_k : Γ ≤ K) (range_bdd_above : 0 ≤ Cb) (hCs : 0 ≤ algebraic_height_bounds_3) (cone_element_from_finset : 0 ≤ extension_agrees_on_keys)
    (hd : 0 < d) (he : 0 < e) (sigma_b_ne_zero : K * y ^ 32 ≤ σ * B) (sigma_b_le_bound : σ * B ≤ algebraic_height_bounds_3 * y ^ 49)
    (h_sigma_le : σ ≤ B) (hl : l = B / y ^ 25) (hw : w = Cb * (Γ * y ^ 49 / (σ * B ^ 2) + l * σ / B)) :
    (2 * B / e / l + 1) * (extension_agrees_on_keys * (1 + max 1 ((l + w) / d) * (w + w))) ≤
      (2 / e + 1) * (extension_agrees_on_keys * (1 + (2 * (Cb * (1 + algebraic_height_bounds_3)) +
        2 * (Cb * (1 + algebraic_height_bounds_3) + (Cb * (1 + algebraic_height_bounds_3)) ^ 2) / d))) * y ^ 41 := by
  have hy0 : 0 < y := by linarith
  have y_ne_zero_2 := hy0.ne'
  have h_b_stable := hB.ne'
  have h_det_ne_zero_8 := hd.ne'
  have h_ne_symm := he.ne'
  obtain ⟨C₁, hC₁⟩ : ∃ c, c = Cb * (1 + algebraic_height_bounds_3) := ⟨_, rfl⟩
  rw [← hC₁]
  have h_c1_nonneg : 0 ≤ C₁ := hC₁ ▸ mul_nonneg range_bdd_above (by linarith)
  have h_last_bound : 0 < l := hl ▸ div_pos hB (pow_pos hy0 25)
  have valuation_bound_7 : l * y ^ 25 = B := by rw [hl]; field_simp
  have eval_ne_zero : y ^ 16 ≤ B := by
    have h1 : (y ^ 16) ^ 2 ≤ B ^ 2 := by
      calc (y ^ 16) ^ 2 = 1 * y ^ 32 := by ring
        _ ≤ K * y ^ 32 := mul_le_mul_of_nonneg_right hK (pow_pos hy0 32).le
        _ ≤ σ * B := sigma_b_ne_zero
        _ ≤ B * B := mul_le_mul_of_nonneg_right h_sigma_le hB.le
        _ = B ^ 2 := by ring
    exact (pow_le_pow_iff_left₀ (pow_pos hy0 16).le hB.le two_ne_zero).1 h1
  have hw0 : 0 ≤ w := by
    rw [hw]
    exact mul_nonneg range_bdd_above (add_nonneg
      (div_nonneg (mul_nonneg hΓ (pow_pos hy0 49).le) (mul_pos hσ (pow_pos hB 2)).le)
      (div_nonneg (mul_nonneg h_last_bound.le hσ.le) hB.le))
  have a1 : Γ * y ^ 49 / (σ * B ^ 2) ≤ y ^ 24 / B := by
    rw [div_le_div_iff₀ (mul_pos hσ (pow_pos hB 2)) hB]
    calc Γ * y ^ 49 * B = (Γ * y ^ 32) * (y ^ 17 * B) := by ring
      _ ≤ (K * y ^ 32) * (y ^ 17 * B) :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right h_gamma_le_k (pow_pos hy0 32).le)
            (mul_pos (pow_pos hy0 17) hB).le
      _ ≤ (σ * B) * (y ^ 24 * B) :=
          mul_le_mul sigma_b_ne_zero (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hy (by norm_num)) hB.le)
            (mul_pos (pow_pos hy0 17) hB).le (mul_pos hσ hB).le
      _ = y ^ 24 * (σ * B ^ 2) := by ring
  have a2 : l * σ / B ≤ algebraic_height_bounds_3 * y ^ 24 / B := by
    apply div_le_div_of_nonneg_right _ hB.le
    have h1 : l * σ * y ^ 25 ≤ algebraic_height_bounds_3 * y ^ 24 * y ^ 25 := by
      calc l * σ * y ^ 25 = σ * (l * y ^ 25) := by ring
        _ = σ * B := by rw [valuation_bound_7]
        _ ≤ algebraic_height_bounds_3 * y ^ 49 := sigma_b_le_bound
        _ = algebraic_height_bounds_3 * y ^ 24 * y ^ 25 := by ring
    exact le_of_mul_le_mul_right h1 (pow_pos hy0 25)
  obtain ⟨h, hh⟩ : ∃ c, c = y ^ 24 / B := ⟨_, rfl⟩
  have linear_map_diff : w ≤ C₁ * h := by
    rw [hw, hh, hC₁]
    calc Cb * (Γ * y ^ 49 / (σ * B ^ 2) + l * σ / B) ≤ Cb * (y ^ 24 / B + algebraic_height_bounds_3 * y ^ 24 / B) :=
          mul_le_mul_of_nonneg_left (add_le_add a1 a2) range_bdd_above
      _ = Cb * (1 + algebraic_height_bounds_3) * (y ^ 24 / B) := by ring
  have h_le_pow_eight : h ≤ y ^ 8 := by
    rw [hh, div_le_iff₀ hB]
    calc y ^ 24 = y ^ 8 * y ^ 16 := by ring
      _ ≤ y ^ 8 * B := mul_le_mul_of_nonneg_left eval_ne_zero (pow_pos hy0 8).le
  have hlh : l * h ≤ 1 := by
    have h1 : l * h * y = 1 := by rw [hl, hh]; field_simp
    nlinarith
  have h_pow_ge_one : 1 ≤ y ^ 16 := one_le_pow₀ hy
  have h_pow_eq_k : y ^ 8 ≤ y ^ 16 := pow_le_pow_right₀ hy (by norm_num)
  have j_inv_cubed_eq : w ≤ C₁ * y ^ 16 :=
    linear_map_diff.trans ((mul_le_mul_of_nonneg_left h_le_pow_eight h_c1_nonneg).trans (mul_le_mul_of_nonneg_left h_pow_eq_k h_c1_nonneg))
  have h_log_height_7 : l * w ≤ C₁ * y ^ 16 := by
    calc l * w ≤ l * (C₁ * h) := mul_le_mul_of_nonneg_left linear_map_diff h_last_bound.le
      _ = C₁ * (l * h) := by ring
      _ ≤ C₁ * 1 := mul_le_mul_of_nonneg_left hlh h_c1_nonneg
      _ ≤ C₁ * y ^ 16 := mul_le_mul_of_nonneg_left h_pow_ge_one h_c1_nonneg
  have hww : w ^ 2 ≤ C₁ ^ 2 * y ^ 16 := by
    calc w ^ 2 ≤ (C₁ * y ^ 8) ^ 2 :=
          pow_le_pow_left₀ hw0 (linear_map_diff.trans (mul_le_mul_of_nonneg_left h_le_pow_eight h_c1_nonneg)) 2
      _ = C₁ ^ 2 * y ^ 16 := by ring
  have hM : max 1 ((l + w) / d) * (w + w) ≤ (2 * C₁ + 2 * (C₁ + C₁ ^ 2) / d) * y ^ 16 := by
    have hq : 0 ≤ (l + w) / d := div_nonneg (by linarith) hd.le
    have hmax : max 1 ((l + w) / d) ≤ 1 + (l + w) / d := max_le (by linarith) (by linarith)
    have h2 : 2 * (l * w + w ^ 2) ≤ 2 * ((C₁ + C₁ ^ 2) * y ^ 16) := by nlinarith
    calc max 1 ((l + w) / d) * (w + w) ≤ (1 + (l + w) / d) * (w + w) :=
          mul_le_mul_of_nonneg_right hmax (by linarith)
      _ = 2 * w + 2 * (l * w + w ^ 2) / d := by field_simp; ring
      _ ≤ 2 * (C₁ * y ^ 16) + 2 * ((C₁ + C₁ ^ 2) * y ^ 16) / d :=
          add_le_add (by linarith) (div_le_div_of_nonneg_right h2 hd.le)
      _ = (2 * C₁ + 2 * (C₁ + C₁ ^ 2) / d) * y ^ 16 := by ring
  have omega1_relation : 0 ≤ max 1 ((l + w) / d) * (w + w) :=
    mul_nonneg (zero_le_one.trans (le_max_left _ _)) (by linarith)
  have hL : 2 * B / e / l + 1 ≤ (2 / e + 1) * y ^ 25 := by
    have h1 : 2 * B / e / l = 2 / e * y ^ 25 := by rw [← valuation_bound_7]; field_simp
    have h2 : 1 ≤ y ^ 25 := one_le_pow₀ hy
    rw [h1]
    calc 2 / e * y ^ 25 + 1 ≤ 2 / e * y ^ 25 + y ^ 25 := by linarith
      _ = (2 / e + 1) * y ^ 25 := by ring
  have hE : 0 ≤ (2 / e + 1) * y ^ 25 :=
    mul_nonneg (by have := div_pos two_pos he; linarith) (pow_pos hy0 25).le
  calc (2 * B / e / l + 1) * (extension_agrees_on_keys * (1 + max 1 ((l + w) / d) * (w + w)))
      ≤ ((2 / e + 1) * y ^ 25) * (extension_agrees_on_keys * ((1 + (2 * C₁ + 2 * (C₁ + C₁ ^ 2) / d)) * y ^ 16)) := by
        refine mul_le_mul hL (mul_le_mul_of_nonneg_left ?_ cone_element_from_finset) (mul_nonneg cone_element_from_finset (by linarith)) hE
        nlinarith
    _ = (2 / e + 1) * (extension_agrees_on_keys * (1 + (2 * C₁ + 2 * (C₁ + C₁ ^ 2) / d))) * y ^ 41 := by ring

theorem multivariate_polynomial_cardinality_bound (F : MvPolynomial (Fin 2) ℝ) (k : ℕ) (a b a' b' κ algebraic_height_bounds_3 Γ extension_agrees_on_keys : ℝ) (hk : 2 ≤ k)
    (block_sign_matrix : a' ≠ a) (hκ : 0 < κ) (hκ₁ : κ ≤ 1 / 4) (h_kappa_eq_sum : κ ≤ |a' - a| / 4)
    (hsupp : ∀ m ∈ F.support, (m 0 + m 1 < 2 * k ∨ (m 0 = k ∧ m 1 = k)) ∧ ¬ (m 0 + 1 = k ∧ m 1 = k))
    (htop : ∃ m ∈ F.support, m 0 = k ∧ m 1 = k) (height_product_bound_height_invariance_and_dependence : polynomial_coefficient_inequality_hilbert_irreducibility_main)
    (hR : ∀ (s t w l : ℝ) (T : Finset (ℤ × ℤ)), 0 ≤ w → 1 ≤ l →
      (∀ z ∈ T, |(z.1 : ℝ) - a * z.2 - s| ≤ w ∧ |(z.2 : ℝ) - t| ≤ l) →
        (T.card : ℝ) ≤ extension_agrees_on_keys * (1 + l * (w + w))) :
    ∃ K B₀ C : ℝ, 0 < K ∧ ∀ (y B σ ς : ℝ) (T : Finset (ℤ × ℤ)), 1 ≤ y → B₀ ≤ B → 1 ≤ B →
      K * y ^ 32 / B ≤ σ → (ς = 1 ∨ ς = -1) →
      (∀ z ∈ T, B ≤ (z.2 : ℝ) ∧ (z.2 : ℝ) ≤ 2 * B ∧ |(z.1 : ℝ) - a * z.2| ≤ κ * z.2 ∧
        |(z.1 : ℝ) - a * z.2 - b| * z.2 ≤ algebraic_height_bounds_3 * y ^ 49 ∧
        |eval ![(z.1 : ℝ) - a * z.2 - b, (z.1 : ℝ) - a' * z.2 - b'] ((pderiv 0)^[k - 2] F)| ≤
          Γ * B ^ (k - 2) * y ^ 49 ∧
        σ ≤ ς * ((z.1 : ℝ) - a * z.2 - b) ∧ ς * ((z.1 : ℝ) - a * z.2 - b) ≤ 2 * σ) →
      (T.card : ℝ) ≤ C * y ^ 41 := by
  obtain ⟨d, d_finrank⟩ : ∃ c, |a' - a| = c := ⟨_, rfl⟩
  have hd : 0 < d := d_finrank ▸ abs_pos.mpr (sub_ne_zero.mpr block_sign_matrix)
  rw [d_finrank] at h_kappa_eq_sum
  obtain ⟨e, e_def⟩ : ∃ c, c = min (d / 2) (1 / (3 * d)) := ⟨_, rfl⟩
  have he : 0 < e := e_def ▸ lt_min (by positivity) (by positivity)
  have he1 : e ≤ d / 2 := e_def ▸ min_le_left _ _
  have e2_intertwining : e * (3 * d) ≤ 1 := by
    have h1 : e ≤ 1 / (3 * d) := e_def ▸ min_le_right _ _
    rwa [le_div_iff₀ (by positivity)] at h1
  obtain ⟨Cb, h_one_le_cb, range_bdd_above⟩ := height_product_bound_height_invariance_and_dependence F k e hk he hsupp htop
  have h_cb_nonneg : 0 ≤ Cb := by linarith
  have cone_element_from_finset : 0 ≤ extension_agrees_on_keys := by
    have h1 := hR 0 0 0 1 ∅ le_rfl le_rfl (by simp)
    simpa using h1
  have h_conj_product : 0 ≤ max Γ 0 := le_max_right _ _
  have term_jgmsav : 0 ≤ max algebraic_height_bounds_3 0 := le_max_right _ _
  have hC₁ : 0 ≤ Cb * (1 + max algebraic_height_bounds_3 0) := mul_nonneg h_cb_nonneg (by linarith)
  have hC : 0 ≤ (2 / e + 1) * (extension_agrees_on_keys * (1 + (2 * (Cb * (1 + max algebraic_height_bounds_3 0)) +
      2 * (Cb * (1 + max algebraic_height_bounds_3 0) + (Cb * (1 + max algebraic_height_bounds_3 0)) ^ 2) / d))) := by
    refine mul_nonneg (by have := div_pos two_pos he; linarith) (mul_nonneg cone_element_from_finset ?_)
    have : 0 ≤ 2 * (Cb * (1 + max algebraic_height_bounds_3 0) + (Cb * (1 + max algebraic_height_bounds_3 0)) ^ 2) / d := by positivity
    linarith
  refine ⟨max 1 (max Cb Γ), max Cb (max (2 * |b|) (4 * |b'| / d)),
    (2 / e + 1) * (extension_agrees_on_keys * (1 + (2 * (Cb * (1 + max algebraic_height_bounds_3 0)) +
      2 * (Cb * (1 + max algebraic_height_bounds_3 0) + (Cb * (1 + max algebraic_height_bounds_3 0)) ^ 2) / d))),
    lt_of_lt_of_le one_pos (le_max_left _ _), ?_⟩
  intro y B σ ς T hy hB hB1 hσ h_mono_3 hT
  have hy0 : 0 < y := by linarith
  rcases T.eq_empty_or_nonempty with rfl | ⟨z₀, hz₀⟩
  · simp only [Finset.card_empty, Nat.cast_zero]
    exact mul_nonneg hC (pow_pos hy0 41).le
  have hB0 : 0 < B := by linarith
  have hK1 : 1 ≤ max 1 (max Cb Γ) := le_max_left _ _
  have h_cb_le_max : Cb ≤ max 1 (max Cb Γ) := (le_max_left _ _).trans (le_max_right _ _)
  have h_gamma_le_k : max Γ 0 ≤ max 1 (max Cb Γ) :=
    max_le ((le_max_right _ _).trans (le_max_right _ _)) (zero_le_one.trans hK1)
  have sigma_b_ne_zero : max 1 (max Cb Γ) * y ^ 32 ≤ σ * B := (div_le_iff₀ hB0).1 hσ
  have h_sigma_exists : 0 < σ := lt_of_lt_of_le (div_pos (mul_pos (by linarith) (pow_pos hy0 32)) hB0) hσ
  have h_cb_le_b : Cb ≤ B := (le_max_left _ _).trans hB
  have h_bounded_height_3n : 2 * |b| ≤ B := ((le_max_left _ _).trans (le_max_right _ _)).trans hB
  have h_b_in_b : 4 * |b'| / d ≤ B := ((le_max_right _ _).trans (le_max_right _ _)).trans hB
  have cb_le_sigma_b : Cb ≤ σ * B :=
    h_cb_le_max.trans ((le_mul_of_one_le_right (by linarith) (one_le_pow₀ hy)).trans sigma_b_ne_zero)
  obtain ⟨hv1, global_presentation_existence_conjecture_trivial, hu, integrality_under_hasse_derivative_property, -, hs1, pfaffian_as_determinant_of_submatrix⟩ := hT z₀ hz₀
  obtain ⟨group_action_jet_smoothness, transcendence_basis_implies_intermediate_field_generation⟩ := signed_value_absolute_bounds h_sigma_exists h_mono_3 hs1 pfaffian_as_determinant_of_submatrix
  have h_sigma_le : σ ≤ B := by
    have h1 := abs_sub ((z₀.1 : ℝ) - a * z₀.2) b
    rw [sub_sub] at h1
    have h2 : κ * z₀.2 ≤ B / 2 := by
      calc κ * z₀.2 ≤ 1 / 4 * z₀.2 := mul_le_mul_of_nonneg_right hκ₁ (by linarith)
        _ ≤ B / 2 := by linarith
    rw [sub_sub] at group_action_jet_smoothness
    linarith
  have sigma_b_le_bound : σ * B ≤ max algebraic_height_bounds_3 0 * y ^ 49 := by
    calc σ * B ≤ |(z₀.1 : ℝ) - a * z₀.2 - b| * z₀.2 :=
          mul_le_mul group_action_jet_smoothness hv1 hB0.le (abs_nonneg _)
      _ ≤ algebraic_height_bounds_3 * y ^ 49 := integrality_under_hasse_derivative_property
      _ ≤ max algebraic_height_bounds_3 0 * y ^ 49 := mul_le_mul_of_nonneg_right (le_max_left _ _) (pow_pos hy0 49).le
  have hG : max Γ 0 * B ^ (k - 2) * y ^ 49 ≤ σ ^ 2 * B ^ k := by
    have hk' : B ^ k = B ^ (k - 2) * B ^ 2 := by rw [← pow_add, Nat.sub_add_cancel hk]
    have h1 : max Γ 0 * y ^ 49 ≤ (max 1 (max Cb Γ) * y ^ 32) ^ 2 := by
      calc max Γ 0 * y ^ 49 ≤ (max 1 (max Cb Γ) * max 1 (max Cb Γ)) * y ^ 64 :=
            mul_le_mul (h_gamma_le_k.trans (le_mul_of_one_le_right (by linarith) hK1))
              (pow_le_pow_right₀ hy (by norm_num)) (pow_pos hy0 49).le
              (mul_self_nonneg _)
        _ = (max 1 (max Cb Γ) * y ^ 32) ^ 2 := by ring
    rw [hk']
    calc max Γ 0 * B ^ (k - 2) * y ^ 49 = (max Γ 0 * y ^ 49) * B ^ (k - 2) := by ring
      _ ≤ (max 1 (max Cb Γ) * y ^ 32) ^ 2 * B ^ (k - 2) :=
          mul_le_mul_of_nonneg_right h1 (pow_pos hB0 _).le
      _ ≤ (σ * B) ^ 2 * B ^ (k - 2) :=
          mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) sigma_b_ne_zero 2) (pow_pos hB0 _).le
      _ = σ ^ 2 * (B ^ (k - 2) * B ^ 2) := by ring
  have existence_special_eigenvector : ∀ z ∈ T, (σ ≤ |(z.1 : ℝ) - a * z.2 - b| ∧ |(z.1 : ℝ) - a * z.2 - b| ≤ 2 * σ ∧
      e * B ≤ |(z.1 : ℝ) - a' * z.2 - b'| ∧ e * |(z.1 : ℝ) - a' * z.2 - b'| ≤ B ∧
      |eval ![(z.1 : ℝ) - a * z.2 - b, (z.1 : ℝ) - a' * z.2 - b'] ((pderiv 0)^[k - 2] F)| ≤
        max Γ 0 * B ^ (k - 2) * y ^ 49) ∧ 0 < ((z.1 : ℝ) - a' * z.2 - b') * (a - a') ∧
      σ ≤ ς * ((z.1 : ℝ) - a * z.2 - b) := by
    intro z hz
    obtain ⟨hv1, global_presentation_existence_conjecture_trivial, hu, -, homogeneous_poly_deriv_at_zero, hs1, pfaffian_as_determinant_of_submatrix⟩ := hT z hz
    obtain ⟨main_result_with_hypotheses_padic_matrix_lie_algebra, htu, height_one_spectrum_of_maximal⟩ := perturbed_linear_approximation_bounds d_finrank hd h_kappa_eq_sum hB0 h_b_in_b hv1 global_presentation_existence_conjecture_trivial hu
    refine ⟨⟨(signed_value_absolute_bounds h_sigma_exists h_mono_3 hs1 pfaffian_as_determinant_of_submatrix).1, (signed_value_absolute_bounds h_sigma_exists h_mono_3 hs1 pfaffian_as_determinant_of_submatrix).2,
      (mul_le_mul_of_nonneg_right he1 hB0.le).trans (by rw [div_mul_eq_mul_div]; exact main_result_with_hypotheses_padic_matrix_lie_algebra),
      ?_, ?_⟩,
      height_one_spectrum_of_maximal, hs1⟩
    · calc e * |(z.1 : ℝ) - a' * z.2 - b'| ≤ e * (3 * d * B) := mul_le_mul_of_nonneg_left htu he.le
        _ = e * (3 * d) * B := by ring
        _ ≤ 1 * B := mul_le_mul_of_nonneg_right e2_intertwining hB0.le
        _ = B := one_mul B
    refine homogeneous_poly_deriv_at_zero.trans (mul_le_mul_of_nonneg_right ?_ (pow_pos hy0 49).le)
    exact mul_le_mul_of_nonneg_right (le_max_left _ _) (pow_pos hB0 _).le
  have ht : ∀ z ∈ T, -(B / e) ≤ (z.1 : ℝ) - a' * z.2 - b' ∧
      (z.1 : ℝ) - a' * z.2 - b' ≤ -(B / e) + 2 * B / e := by
    intro z hz
    have h1 : |(z.1 : ℝ) - a' * z.2 - b'| ≤ B / e := by
      rw [le_div_iff₀ he, mul_comm]
      exact (existence_special_eigenvector z hz).1.2.2.2.1
    have h2 : -(B / e) + 2 * B / e = B / e := by ring
    rw [h2]
    exact abs_le.1 h1
  have hw0 : 0 ≤ Cb * (max Γ 0 * y ^ 49 / (σ * B ^ 2) + B / y ^ 25 * σ / B) :=
    mul_nonneg h_cb_nonneg (add_nonneg
      (div_nonneg (mul_nonneg h_conj_product (pow_pos hy0 49).le) (mul_pos h_sigma_exists (pow_pos hB0 2)).le)
      (div_nonneg (mul_nonneg (div_pos hB0 (pow_pos hy0 25)).le h_sigma_exists.le) hB0.le))
  have hs : ∀ z ∈ T, ∀ z' ∈ T,
      |((z.1 : ℝ) - a' * z.2 - b') - ((z'.1 : ℝ) - a' * z'.2 - b')| ≤ B / y ^ 25 →
        |((z.1 : ℝ) - a * z.2 - b) - ((z'.1 : ℝ) - a * z'.2 - b)| ≤
          Cb * (max Γ 0 * y ^ 49 / (σ * B ^ 2) + B / y ^ 25 * σ / B) := by
    intro z hz z' hz' z_decomposition
    obtain ⟨hp, htp, homogeneous_submodule_as_span⟩ := existence_special_eigenvector z hz
    obtain ⟨hp', h_special_eigenvector, lin_indep_bound⟩ := existence_special_eigenvector z' hz'
    have key : |((z.1 : ℝ) - a * z.2 - b) - ((z'.1 : ℝ) - a * z'.2 - b)| ≤
        Cb * (max Γ 0 * B ^ (k - 2) * y ^ 49 / (σ * B ^ k) +
          |((z.1 : ℝ) - a' * z.2 - b') - ((z'.1 : ℝ) - a' * z'.2 - b')| * σ / B) :=
      range_bdd_above B σ (max Γ 0 * B ^ (k - 2) * y ^ 49)
        ![(z.1 : ℝ) - a * z.2 - b, (z'.1 : ℝ) - a * z'.2 - b]
        ![(z.1 : ℝ) - a' * z.2 - b', (z'.1 : ℝ) - a' * z'.2 - b'] h_cb_le_b cb_le_sigma_b h_sigma_le hG
        (same_sign_product_positive h_sigma_exists h_mono_3 homogeneous_submodule_as_span lin_indep_bound) (product_positive_from_same_sign htp h_special_eigenvector)
        (Fin.forall_fin_two.2 ⟨hp, hp'⟩)
    have hb_cast_k : B ^ (k - 2) ≠ 0 := pow_ne_zero _ hB0.ne'
    have h1 : max Γ 0 * B ^ (k - 2) * y ^ 49 / (σ * B ^ k) = max Γ 0 * y ^ 49 / (σ * B ^ 2) := by
      rw [show B ^ k = B ^ (k - 2) * B ^ 2 by rw [← pow_add, Nat.sub_add_cancel hk],
        show max Γ 0 * B ^ (k - 2) * y ^ 49 = B ^ (k - 2) * (max Γ 0 * y ^ 49) by ring,
        show σ * (B ^ (k - 2) * B ^ 2) = B ^ (k - 2) * (σ * B ^ 2) by ring,
        mul_div_mul_left _ _ hb_cast_k]
    rw [h1] at key
    refine key.trans (mul_le_mul_of_nonneg_left (add_le_add le_rfl ?_) h_cb_nonneg)
    exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right z_decomposition h_sigma_exists.le) hB0.le
  have h_ball_bound := strip_counting_bound a a' b b' extension_agrees_on_keys block_sign_matrix hR T (-(B / e)) (2 * B / e) (B / y ^ 25)
    (Cb * (max Γ 0 * y ^ 49 / (σ * B ^ 2) + B / y ^ 25 * σ / B)) (div_pos hB0 (pow_pos hy0 25))
    hw0 (div_nonneg (by linarith) he.le) ht hs
  rw [d_finrank] at h_ball_bound
  exact h_ball_bound.trans (parametric_inequality_bound_diophantine_approximation_bounds_4 hy hB0 h_sigma_exists hK1 h_conj_product h_gamma_le_k h_cb_nonneg term_jgmsav cone_element_from_finset hd he sigma_b_ne_zero sigma_b_le_bound h_sigma_le
    rfl rfl)

end diophantine_approximation_bounds_5
end bounded_height_framework.valid_construction.hilbert_irreducibility_main
