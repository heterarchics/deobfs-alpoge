import Proofs.discriminant_height_main

noncomputable section

open MeasureTheory Metric Set Filter Topology
open scoped ENNReal NNReal

namespace bounded_height_framework.height_bound_conjectures_2.adelic_structure
open main_multivariable_approximation (complex_vector_main_multivariable_approximation squared_norm_sum_main_multivariable_approximation)

variable {X : Type} {n d : ℕ}

private lemma open_box_equals_pi_ball (h_q : complex_vector_main_multivariable_approximation n) (ρ : Fin n → ℝ) :
    product_ball h_q ρ = univ.pi fun i => ball (h_q i) (ρ i) := by
  ext ζ
  simp [product_ball, dist_eq_norm]

private lemma open_box_is_open (h_q : complex_vector_main_multivariable_approximation n) (ρ : Fin n → ℝ) : IsOpen (product_ball h_q ρ) := by
  rw [open_box_equals_pi_ball]
  exact isOpen_set_pi finite_univ fun i _ => isOpen_ball

private lemma open_box_is_convex (h_q : complex_vector_main_multivariable_approximation n) (ρ : Fin n → ℝ) : Convex ℝ (product_ball h_q ρ) := by
  rw [open_box_equals_pi_ball]
  exact convex_pi fun i _ => convex_ball _ _

private lemma open_box_subset_double_ball {h_q c : complex_vector_main_multivariable_approximation n} {ρ : Fin n → ℝ} {r : ℝ} (hr : 0 < r) (h₀ : h_q ∈ ball c r)
    (hρ : ∀ i, ρ i ≤ r) : product_ball h_q ρ ⊆ ball c (2 * r) := by
  intro ζ hζ
  rw [mem_ball, dist_pi_lt_iff (by linarith)]
  rw [mem_ball, dist_pi_lt_iff hr] at h₀
  intro i
  have h1 := hζ i
  have h2 := h₀ i
  rw [dist_eq_norm] at h2 ⊢
  calc ‖ζ i - c i‖ = ‖(ζ i - h_q i) + (h_q i - c i)‖ := by congr 1; ring
    _ ≤ ‖ζ i - h_q i‖ + ‖h_q i - c i‖ := norm_add_le _ _
    _ < ρ i + r := add_lt_add h1 h2
    _ ≤ 2 * r := by linarith [hρ i]

private lemma nonzero_determinant_implies_injective {y : complex_vector_main_multivariable_approximation d} (h : distance_p1X_2L y ≠ 0) : Function.Injective y := by
  intro i j hij
  by_contra kernel_nonzero
  apply h
  exact Finset.prod_eq_zero (Finset.mem_univ i)
    (Finset.prod_eq_zero (Finset.mem_erase.2 ⟨Ne.symm kernel_nonzero, Finset.mem_univ j⟩) (by rw [hij, sub_self]))

private lemma monomial_norm_product_formula (a : Fin n → ℕ) (ζ : complex_vector_main_multivariable_approximation n) :
    ‖grid_point a ζ‖ = ∏ i, if 0 < a i then ‖ζ i‖ else 1 := by
  rw [grid_point, norm_prod, Finset.prod_filter]

private lemma nonzero_monomial_implies_nonzero_coordinate {a : Fin n → ℕ} {ζ : complex_vector_main_multivariable_approximation n} (h : grid_point a ζ ≠ 0) {i : Fin n}
    (hi : 0 < a i) : ζ i ≠ 0 := fun h0 =>
  h (Finset.prod_eq_zero (Finset.mem_filter.2 ⟨Finset.mem_univ i, hi⟩) h0)

private lemma product_of_powers_nonzero {a : Fin n → ℕ} {ζ : complex_vector_main_multivariable_approximation n} (h : ∀ i, 0 < a i → ζ i ≠ 0) :
    ∏ i, ζ i ^ a i ≠ 0 :=
  Finset.prod_ne_zero_iff.2 fun i _ => by
    rcases Nat.eq_zero_or_pos (a i) with hi | hi
    · simp [hi]
    · exact pow_ne_zero _ (h i hi)

private def normalize_vector (Y : complex_vector_main_multivariable_approximation (d + 2)) : complex_vector_main_multivariable_approximation (d + 2) := fun j => (Y j - Y 0) / (Y 1 - Y 0)

private lemma fin_one_ne_zero_discriminant_height_main : (1 : Fin (d + 2)) ≠ 0 := by simp

private lemma normalize_preserves_injectivity {Y : complex_vector_main_multivariable_approximation (d + 2)} (h : Function.Injective Y) :
    Function.Injective (normalize_vector Y) := by
  have height_zero_one_bound : Y 1 - Y 0 ≠ 0 := sub_ne_zero.2 (h.ne fin_one_ne_zero_discriminant_height_main)
  intro i j hij
  apply h
  have hij' : (Y i - Y 0) / (Y 1 - Y 0) = (Y j - Y 0) / (Y 1 - Y 0) := hij
  rwa [div_left_inj' height_zero_one_bound, sub_left_inj] at hij'

private lemma normalize_recovers_y {y Y : complex_vector_main_multivariable_approximation (d + 2)} {l : Fin (d + 2)} (h : y = y l • Y) (h0 : y 0 = 0)
    (h1 : y 1 = 1) : normalize_vector Y = y := by
  have moment_generating_function : ∀ j, y j = y l * Y j := fun j => by
    have hj := congrFun h j
    rwa [Pi.smul_apply, smul_eq_mul] at hj
  have e1 : y l * Y 1 = 1 := by rw [← moment_generating_function, h1]
  have hl : y l ≠ 0 := left_ne_zero_of_mul_eq_one e1
  have log_height_nonneg_5 : Y 0 = 0 := (mul_eq_zero.1 (by rw [← moment_generating_function, h0])).resolve_left hl
  have h_r_bound_le_qy : Y 1 ≠ 0 := right_ne_zero_of_mul_eq_one e1
  funext j
  simp only [normalize_vector, log_height_nonneg_5, sub_zero]
  rw [moment_generating_function j, div_eq_iff h_r_bound_le_qy]
  linear_combination (-Y j) * e1

private lemma normalize_continuous_on {O : Set (complex_vector_main_multivariable_approximation n)} {Y : complex_vector_main_multivariable_approximation n → complex_vector_main_multivariable_approximation (d + 2)} (hY : ContinuousOn Y O)
    (hinj : ∀ ζ ∈ O, Function.Injective (Y ζ)) : ContinuousOn (fun ζ => normalize_vector (Y ζ)) O := by
  have hc : ∀ j, ContinuousOn (fun ζ => Y ζ j) O := fun j => (continuous_apply j).comp_continuousOn hY
  refine continuousOn_pi.2 fun j => ?_
  exact ((hc j).sub (hc 0)).div ((hc 1).sub (hc 0)) fun ζ hζ => sub_ne_zero.2 ((hinj ζ hζ).ne fin_one_ne_zero_discriminant_height_main)

private lemma pointwise_norm_bound [TopologicalSpace X] {X' : Type} [TopologicalSpace X'] (lift : section_lifting_property)
    {U : structure_with_polynomial_data X n} {T : local_data_structure_discriminant_height_main X n} {y : X → complex_vector_main_multivariable_approximation (d + 2)} {κ φ : X → ℝ} {a : Fin n → ℕ} {π : X' → X} {e : ℕ}
    {f : X' → ℂ} {M C m_bound : ℝ} (hT : T.is_valid_path U) (hcover : T.V.degree_d_covering π e) (hlift : admits_covering_lift y π)
    (hy : ∀ x, y x 0 = 0 ∧ y x 1 = 1) (hmono : T.monomial_dominates_vector y a)
    (hcan : ∀ ζ ∈ T.base_preimage, T.J (T.ι ζ) / grid_point a ζ ≠ 0 ∧
      |κ (T.ι ζ) - Real.log (‖T.J (T.ι ζ) / grid_point a ζ‖ ^ 2)| ≤ m_bound) (hC : 0 ≤ C * M)
    (hbound : ∀ (h_q : complex_vector_main_multivariable_approximation n) (ρ : Fin n → ℝ) (τ : complex_vector_main_multivariable_approximation n → X'), (∀ i, 0 < ρ i) → h_q ∈ T.base_preimage →
      product_ball h_q ρ ⊆ ball T.c (2 * T.r) → (T.V.pull π).local_section (product_ball h_q ρ ∩ T.base_preimage) τ →
      (∀ ζ ∈ product_ball h_q ρ ∩ T.base_preimage, π (τ ζ) = T.ι ζ) →
        ‖f (τ h_q)‖ ^ 2 * ∏ i, ρ i ^ 2 ≤ C * M * Real.exp (φ (T.ι h_q)) * ‖T.J (T.ι h_q)‖ ^ 2)
    {z : X'} (hz : π z ∈ T.V.Ω) (hball : T.V.p (π z) ∈ ball T.c T.r) (hι : T.ι (T.V.p (π z)) = π z) :
    ‖f z‖ ^ 2 ≤ C * M * Real.exp m_bound * ((‖T.c‖ + T.r + 1) / T.r) ^ (2 * n) * Real.exp (κ (π z) + φ (π z)) := by
  have valid_branch_chart_2 := hT.1.1
  obtain ⟨-, hr, threshold_bound_2⟩ := hT
  set h_q := T.V.p (π z)
  set R := ‖T.c‖ + T.r + 1
  have hc0 := norm_nonneg T.c
  have hR1 : 1 ≤ R := by linarith
  have h_size_bound_4 : T.r ≤ R := by linarith
  set s := T.r / R with h_sigma_over_sqrt_m
  have hs0 : 0 < s := div_pos hr (by linarith)
  have hs1 : s ≤ 1 := (div_le_one (by linarith)).2 h_size_bound_4
  have hsr : s ≤ T.r := div_le_self hr.le hR1
  have hdom : h_q ∈ T.base_preimage := ⟨ball_subset_ball (by linarith) hball, valid_branch_chart_2.2.1 _ hz⟩
  obtain ⟨hl, hκ⟩ := hcan h_q hdom
  have denominator_ne_zero_x : grid_point a h_q ≠ 0 := fun h => hl (by rw [h, div_zero])
  have hnorm : ∀ i, ‖h_q i‖ ≤ R := by
    intro i
    have h1 : ‖h_q i - T.c i‖ < T.r := by
      rw [mem_ball, dist_pi_lt_iff hr] at hball
      simpa [dist_eq_norm] using hball i
    have h2 : ‖T.c i‖ ≤ ‖T.c‖ := norm_le_pi_norm T.c i
    calc ‖h_q i‖ = ‖(h_q i - T.c i) + T.c i‖ := by congr 1; ring
      _ ≤ ‖h_q i - T.c i‖ + ‖T.c i‖ := norm_add_le      _ _
      _ ≤ R := by linarith
  set w : Fin n → ℝ := fun i => if 0 < a i then ‖h_q i‖ else 1 with hw
  set ρ : Fin n → ℝ := fun i => s * w i with hρ
  have rho_pos : ∀ i, 0 < ρ i := by
    intro i
    refine mul_pos hs0 ?_
    simp only [hw]
    split_ifs with h
    · exact norm_pos_iff.2 (nonzero_monomial_implies_nonzero_coordinate denominator_ne_zero_x h)
    · exact one_pos
  have h_theta_bound_2 : ∀ i, ρ i ≤ T.r := by
    intro i
    simp only [hρ, hw]
    split_ifs with h
    · calc s * ‖h_q i‖ ≤ s * R := mul_le_mul_of_nonneg_left (hnorm i) hs0.le
        _ = T.r := by rw [h_sigma_over_sqrt_m]; field_simp
    · linarith
  have h_rho_le_norm : ∀ i, 0 < a i → ρ i ≤ ‖h_q i‖ := by
    intro i hi
    simp only [hρ, hw, hi, ite_true]
    exact mul_le_of_le_one_left (norm_nonneg _) hs1
  have hsub : product_ball h_q ρ ⊆ ball T.c (2 * T.r) := open_box_subset_double_ball hr hball h_theta_bound_2
  have hO : ∀ ζ ∈ product_ball h_q ρ, ∀ i, 0 < a i → ζ i ≠ 0 := by
    intro ζ hζ i hi h0
    have h1 := hζ i
    rw [h0, zero_sub, norm_neg] at h1
    linarith [h_rho_le_norm i hi]
  obtain ⟨l, Y, h_mono_decomposition, h_continuous_ext, term_zveexh, h_kappa_prop⟩ := hmono
  have hinj : ∀ ζ ∈ product_ball h_q ρ, Function.Injective (Y ζ) := by
    intro ζ hζ
    refine nonzero_determinant_implies_injective fun hg => ?_
    have h1 := (h_kappa_prop ζ (hsub hζ)).2.1
    rw [hg, norm_zero, mul_zero] at h1
    exact product_of_powers_nonzero (hO ζ hζ) (norm_le_zero_iff.1 h1)
  have h_valid_branch : T.V.local_section {ζ ∈ product_ball h_q ρ | MvPolynomial.eval ζ T.V.Δ ≠ 0} T.ι :=
    ⟨(open_box_is_open h_q ρ).inter (isOpen_ne_fun (MvPolynomial.continuous_eval _) continuous_const),
      threshold_bound_2.2.1.mono fun ζ hζ => ⟨hsub hζ.1, hζ.2⟩, fun ξ hξ => threshold_bound_2.2.2 ξ ⟨hsub hξ.1, hξ.2⟩⟩
  have h_set_eq_singleton : {ζ ∈ product_ball h_q ρ | MvPolynomial.eval ζ T.V.Δ ≠ 0} = product_ball h_q ρ ∩ T.base_preimage := by
    ext ζ
    constructor
    · rintro ⟨h1, h2⟩
      exact ⟨h1, hsub h1, h2⟩
    · rintro ⟨h1, -, h2⟩
      exact ⟨h1, h2⟩
  have hmem : h_q ∈ product_ball h_q ρ := fun i => by simpa using rho_pos i
  obtain ⟨τ, hτ, h_tau0_nonneg, h_condition_4⟩ := lift n (d + 2) e X X' T.V y π (product_ball h_q ρ) T.ι (fun ζ => normalize_vector (Y ζ)) h_q z hcover
    hlift (open_box_is_open h_q ρ) (open_box_is_convex h_q ρ) h_valid_branch (normalize_continuous_on (h_continuous_ext.mono hsub) hinj)
    (fun ζ hζ => ⟨normalize_preserves_injectivity (hinj ζ hζ),
      fun hΔ => normalize_recovers_y (term_zveexh ζ ⟨hsub hζ, hΔ⟩) (hy _).1 (hy _).2⟩) hmem hdom.2 hι.symm
  rw [h_set_eq_singleton] at hτ
  have hB := hbound h_q ρ τ rho_pos hdom hsub hτ fun ζ hζ => h_condition_4 ζ hζ.1 hζ.2.2
  rw [h_tau0_nonneg, hι] at hB
  rw [hι] at hκ hl
  have H_product_rule : ∏ i, ρ i ^ 2 = s ^ (2 * n) * ‖grid_point a h_q‖ ^ 2 := by
    rw [monomial_norm_product_formula, ← Finset.prod_pow]
    simp only [hρ, mul_pow, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin, ← pow_mul, hw]
  have j_eq_formula : ‖T.J (π z)‖ ^ 2 ≤ Real.exp (κ (π z) + m_bound) * ‖grid_point a h_q‖ ^ 2 := by
    have hpos : 0 < ‖T.J (π z) / grid_point a h_q‖ ^ 2 := by positivity
    have nonvanishing_log_representation : Real.log (‖T.J (π z) / grid_point a h_q‖ ^ 2) ≤ κ (π z) + m_bound := by linarith [(abs_le.1 hκ).1]
    have h := (Real.log_le_iff_le_exp hpos).1 nonvanishing_log_representation
    rw [norm_div, div_pow, div_le_iff₀ (by positivity)] at h
    exact h
  have hW : 0 < ‖grid_point a h_q‖ ^ 2 := by positivity
  have v_le_bound_expr : ‖f z‖ ^ 2 * s ^ (2 * n) ≤ C * M * Real.exp m_bound * Real.exp (κ (π z) + φ (π z)) := by
    have h2 : ‖f z‖ ^ 2 * s ^ (2 * n) * ‖grid_point a h_q‖ ^ 2 ≤
        C * M * Real.exp m_bound * Real.exp (κ (π z) + φ (π z)) * ‖grid_point a h_q‖ ^ 2 := by
      calc ‖f z‖ ^ 2 * s ^ (2 * n) * ‖grid_point a h_q‖ ^ 2 = ‖f z‖ ^ 2 * ∏ i, ρ i ^ 2 := by rw [H_product_rule]; ring
        _ ≤ C * M * Real.exp (φ (π z)) * ‖T.J (π z)‖ ^ 2 := hB
        _ ≤ C * M * Real.exp (φ (π z)) * (Real.exp (κ (π z) + m_bound) * ‖grid_point a h_q‖ ^ 2) :=
          mul_le_mul_of_nonneg_left j_eq_formula (mul_nonneg hC (Real.exp_pos _).le)
        _ = C * M * Real.exp m_bound * Real.exp (κ (π z) + φ (π z)) * ‖grid_point a h_q‖ ^ 2 := by
          rw [show κ (π z) + φ (π z) = φ (π z) + κ (π z) by ring, Real.exp_add, Real.exp_add]; ring
    exact le_of_mul_le_mul_right h2 hW
  have h_rs_bound : (R / T.r) ^ (2 * n) = (s ^ (2 * n))⁻¹ := by rw [h_sigma_over_sqrt_m, ← inv_pow, inv_div]
  rw [h_rs_bound, mul_assoc (C * M * Real.exp m_bound), mul_comm ((s ^ (2 * n))⁻¹), ← mul_assoc, ← div_eq_mul_inv,
    le_div_iff₀ (by positivity)]
  exact v_le_bound_expr

theorem pullback_weight_bundle_main_theorem : pullback_weight_bundle := by
  intro f_is_additive common lift bound comb n d N c X _ U y κ T σ a hU hy hA v X' _ π e hπ hlift f hf
  obtain ⟨hfhol, hfzero, hf_zero_cond⟩ := hf
  refine ⟨hfhol, hfzero, ?_⟩
  have derivation_comb_zero := comb n d N c X U y κ T σ a hU hy hA
  have hφc : ContinuousOn (U.weighted_sum_of_generators y κ v) U.Ω := (derivation_comb_zero v).2.1
  have h_obtained_13 : ContinuousOn κ U.Ω := by
    have h := (derivation_comb_zero (0, 0, 1)).2.1
    convert h using 1
    funext x
    simp [structure_with_polynomial_data.weighted_sum_of_generators]
  set M : ℝ≥0 := ((U.pull π).top_val fun z => ‖f z‖ₑ ^ 2 * ENNReal.ofReal (Real.exp (-U.weighted_sum_of_generators y κ v (π z)))).toNNReal
    with matrix_def_proof
  have hM : ((U.pull π).top_val fun z => ‖f z‖ₑ ^ 2 * ENNReal.ofReal (Real.exp (-U.weighted_sum_of_generators y κ v (π z)))) ≤ M := by
    rw [matrix_def_proof]
    exact (ENNReal.coe_toNNReal hf_zero_cond.ne).ge
  have hSB := fun γ => bound n X U (T γ) (U.weighted_sum_of_generators y κ v) hU (hA.covers.1 γ) hφc ((derivation_comb_zero v).2.2 γ)
  choose hsb h_sb witness_c using hSB
  choose m_bound h_canonical using hA.canonical
  set K : Fin N → ℝ := fun γ => hsb γ * M * Real.exp (m_bound γ) *
    ((‖(T γ).c‖ + (T γ).r + 1) / (T γ).r) ^ (2 * n) with h_k_def_2
  have hK0 : ∀ γ, 0 ≤ K γ := by
    intro γ
    have hr := (hA.covers.1 γ).2.1
    have := h_sb γ
    positivity
  have v_le_bound_expr : ∀ z, π z ∈ U.Ω → (∀ γ, π z ∈ (T γ).V.Ω) →
      ‖f z‖ ^ 2 ≤ (∑ γ, K γ) * Real.exp (κ (π z) + U.weighted_sum_of_generators y κ v (π z)) := by
    intro z hz cubic_diophantine_bound_for_helper_fn
    obtain ⟨γ, hb, hι⟩ := hA.covers.2 (π z) hz cubic_diophantine_bound_for_helper_fn
    have hcover : (T γ).V.degree_d_covering π e :=
      ((f_is_additive.change n X U (T γ).V (T γ).J hU (hA.covers.1 γ).1).2.2.2 X' π e hπ).1
    have h := pointwise_norm_bound lift (hA.covers.1 γ) hcover hlift (fun x => (hy.2.1 x).2) (hA.monomial γ)
      (h_canonical γ) (mul_nonneg (h_sb γ) M.2)
      (fun h_q ρ τ h1 h2 h3 h4 h5 => witness_c γ X' π e f M h_q ρ τ hπ hfhol hM h1 h2 h3 h4 h5) (cubic_diophantine_bound_for_helper_fn γ) hb hι
    exact h.trans (mul_le_mul_of_nonneg_right (Finset.single_le_sum (fun γ _ => hK0 γ) (Finset.mem_univ γ))
      (Real.exp_pos _).le)
  have valid_branch_chart_2 := (f_is_additive.cover n X X' U π e hU.1 hπ).1
  have hfc : ContinuousOn f (π ⁻¹' U.Ω) := (f_is_additive.lintegral_tsum_ite_eq_change_of_vars n X' (U.pull π) valid_branch_chart_2).2.2.2.2.2.1 f hfhol
  have h_quotient_eq_3 : ContinuousOn π (π ⁻¹' U.Ω) := hπ.1.continuousOn
  have alg_elem_in_bot_over_alg_closed : ContinuousOn (fun z => (∑ γ, K γ) * Real.exp (κ (π z) + U.weighted_sum_of_generators y κ v (π z))) (π ⁻¹' U.Ω) :=
    continuousOn_const.mul ((h_obtained_13.comp h_quotient_eq_3 fun _ hz => hz).add (hφc.comp h_quotient_eq_3 fun _ hz => hz)).rexp
  have h_second_component_14 := (common n N X U (fun γ => (T γ).V) (fun γ => (T γ).J) hU fun γ => (hA.covers.1 γ).1).2.2 X' π e hπ
  refine ⟨∑ γ, K γ, fun z hz => ?_⟩
  have hsub : π ⁻¹' {x ∈ U.Ω | ∀ γ, x ∈ (T γ).V.Ω} ⊆ π ⁻¹' U.Ω := fun _ h => h.1
  exact ContinuousWithinAt.closure_le (h_second_component_14 hz) (((hfc.norm.pow 2) z hz).mono hsub) ((alg_elem_in_bot_over_alg_closed z hz).mono hsub)
    fun z' hz' => v_le_bound_expr z' hz'.1 hz'.2

end bounded_height_framework.height_bound_conjectures_2.adelic_structure
