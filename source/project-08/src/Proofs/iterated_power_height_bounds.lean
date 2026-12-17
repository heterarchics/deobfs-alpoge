module
public import Proofs.torsion_height_bound_3

@[expose] public section

namespace valuation_height_bounds_4.galois_torsion_height

open diophantine_approximation_height_bounds IsDedekindDomain NumberField Real Module Matrix WeierstrassCurve
open scoped MatrixGroups Classical

variable {F : Type} [Field F] [NumberField F]

theorem log_lower_bound_large_prime (p : ℕ) (hp : (2 : ℝ) ^ 200 ≤ p) : 138 ≤ log p := by
  have h2 : (0 : ℝ) < 2 ^ 200 := by positivity
  have h := Real.log_le_log h2 hp
  rw [Real.log_pow] at h
  have := Real.log_two_gt_d9
  push_cast at h
  linarith

theorem height_1728_bound_galois_torsion_height : ht (1728 : F) ≤ log 1728 := by
  have hd : (0 : ℝ) < finrank ℚ F := by exact_mod_cast Module.finrank_pos
  have hs : (1728 : F) = ∑ _i ∈ Finset.range 1728, (1 : F) := by
    simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one]
    norm_num
  have h := Height.logHeight₁_sum_le (Finset.range 1728) (fun _ => (1 : F))
  simp only [Height.logHeight₁_one, Finset.sum_const_zero, add_zero, Finset.card_range,
    NumberField.totalWeight_eq_finrank] at h
  rw [← hs] at h
  unfold ht
  rw [div_le_iff₀ hd]
  push_cast at h
  linarith

theorem height_bound_log_p_squared (W : WeierstrassCurve F) (p : ℕ) (hΔ : W.Δ ≠ 0)
    (hp : (2 : ℝ) ^ 200 ≤ p) (hc : W.c₄ = 0 ∨ W.c₆ = 0) : ht (j_invariant_variant W) ≤ log p ^ 21 := by
  have hL := log_lower_bound_large_prime p hp
  have complexification_tensor_lift : log p ≤ log p ^ 21 := by
    calc log p = log p ^ 1 := (pow_one _).symm
      _ ≤ log p ^ 21 := pow_le_pow_right₀ (by linarith) (by norm_num)
  rcases hc with hc | hc
  · have : j_invariant_variant W = 0 := by simp [j_invariant_variant, hc]
    rw [this]
    unfold ht
    rw [Height.logHeight₁_zero, zero_div]
    linarith
  · have hj : j_invariant_variant W = 1728 := by
      have hr := W.c_relation
      rw [hc] at hr
      unfold j_invariant_variant
      rw [div_eq_iff hΔ]
      linear_combination -hr
    rw [hj]
    have h1 := height_1728_bound_galois_torsion_height (F := F)
    have h2 : log (1728 : ℝ) ≤ log p := by
      apply Real.log_le_log (by norm_num)
      calc (1728 : ℝ) ≤ 2 ^ 200 := by norm_num
        _ ≤ p := hp
    linarith

def tower_double_exp_valuation_height_bounds_5 (k : ℕ) : ℕ := 2 ^ 2 ^ k

theorem tower_exponent_bound_equals_iterated_power_two_2170 : tower_exponent_bound_valuation_height_bounds_5_2 = tower_double_exp_valuation_height_bounds_5 2170 := rfl

theorem iterated_power_two_lower_bound_2po (k : ℕ) (hk : 11 ≤ k) : 2 ^ 2000 ≤ tower_double_exp_valuation_height_bounds_5 k :=
  Nat.pow_le_pow_right (by norm_num)
    (le_trans (by norm_num) (Nat.pow_le_pow_right (by norm_num) hk))

theorem constant_equals_fibonacci_160 : security_parameter_bound = tower_double_exp_valuation_height_bounds_5 160 := rfl

theorem tower_degree_monotone {a b : ℕ} (h : a ≤ b) : tower_double_exp_valuation_height_bounds_5 a ≤ tower_double_exp_valuation_height_bounds_5 b :=
  Nat.pow_le_pow_right (by norm_num) (Nat.pow_le_pow_right (by norm_num) h)

theorem le_galois_torsion_height : security_parameter_bound ≤ tower_exponent_bound_valuation_height_bounds_5_2 := by
  rw [constant_equals_fibonacci_160, tower_exponent_bound_equals_iterated_power_two_2170]
  exact tower_degree_monotone (by norm_num)

theorem p_large_lower_bounds (p : ℕ) (hp : tower_exponent_bound_valuation_height_bounds_5_2 ≤ p) :
    1000 ≤ log p ∧ (2 : ℝ) ^ 200 ≤ p := by
  have h1 : 2 ^ 2000 ≤ tower_exponent_bound_valuation_height_bounds_5_2 :=
    tower_exponent_bound_equals_iterated_power_two_2170 ▸ iterated_power_two_lower_bound_2po 2170 (by norm_num)
  have h2 : (2 : ℝ) ^ 2000 ≤ p := by exact_mod_cast le_trans h1 hp
  have h3 : (2 : ℝ) ^ 200 ≤ p := le_trans (pow_le_pow_right₀ (by norm_num) (by norm_num)) h2
  refine ⟨?_, h3⟩
  have h := Real.log_le_log (by positivity) h2
  rw [Real.log_pow] at h
  have := Real.log_two_gt_d9
  push_cast at h
  linarith

omit [NumberField F] in
theorem gal_action_composition (W : WeierstrassCurve F)
    (σ τ : AlgebraicClosure F ≃ₐ[F] AlgebraicClosure F) (P : weierstrass_points_algebraic_closure W) :
    galois_action_on_weierstrass_points W (σ * τ) P = galois_action_on_weierstrass_points W σ (galois_action_on_weierstrass_points W τ P) := by
  cases P <;> rfl

omit [NumberField F] in
theorem identity_element_left_mul (W : WeierstrassCurve F) (P : weierstrass_points_algebraic_closure W) :
    galois_action_on_weierstrass_points W 1 P = P := by
  cases P <;> rfl

omit [NumberField F] in
theorem gal_action_inverse (W : WeierstrassCurve F)
    (σ : AlgebraicClosure F ≃ₐ[F] AlgebraicClosure F) (P : weierstrass_points_algebraic_closure W) :
    galois_action_on_weierstrass_points W σ⁻¹ (galois_action_on_weierstrass_points W σ P) = P := by
  rw [← gal_action_composition, inv_mul_cancel, identity_element_left_mul]

theorem zmod_p_smul_eq_zero_galois_torsion_height (p : ℕ) (v : Fin 2 → ZMod p) : p • v = 0 := by
  ext i
  simp

omit [NumberField F] in
theorem gal_action_as_matrix (W : WeierstrassCurve F) (p : ℕ) [Fact p.Prime]
    (e : (Fin 2 → ZMod p) →+ weierstrass_points_algebraic_closure W) (he : full_p_torsion_embedding W p e)
    (σ : AlgebraicClosure F ≃ₐ[F] AlgebraicClosure F) :
    ∃ M : Matrix (Fin 2) (Fin 2) (ZMod p), ∀ v, galois_action_on_weierstrass_points W σ (e v) = e (M *ᵥ v) := by
  have hex : ∀ v, ∃ w, e w = galois_action_on_weierstrass_points W σ (e v) := by
    intro v
    obtain ⟨w, hw⟩ := he.2 (galois_action_on_weierstrass_points W σ (e v)) (by
      rw [← map_nsmul, ← map_nsmul, zmod_p_smul_eq_zero_galois_torsion_height, map_zero, map_zero])
    exact ⟨w, hw⟩
  choose f hf using hex
  let fa : (Fin 2 → ZMod p) →+ (Fin 2 → ZMod p) :=
    { toFun := f
      map_zero' := he.1 (by rw [hf, map_zero, map_zero])
      map_add' := fun v w => he.1 (by rw [hf, map_add, map_add, map_add, hf, hf]) }
  refine ⟨LinearMap.toMatrix' (fa.toZModLinearMap p), fun v => ?_⟩
  rw [LinearMap.toMatrix'_mulVec]
  exact (hf v).symm

omit [NumberField F] in
theorem gal_rep_image_is_subgroup (W : WeierstrassCurve F) (p : ℕ) [Fact p.Prime]
    (e : (Fin 2 → ZMod p) →+ weierstrass_points_algebraic_closure W) (he : full_p_torsion_embedding W p e) :
    ∃ G : Subgroup (GL (Fin 2) (ZMod p)),
      (∀ σ, ∃ g ∈ G, ∀ v, galois_action_on_weierstrass_points W σ (e v) = e (g.1 *ᵥ v)) ∧
      ∀ g ∈ G, ∃ σ, ∀ v, galois_action_on_weierstrass_points W σ (e v) = e (g.1 *ᵥ v) := by
  let S : Set (GL (Fin 2) (ZMod p)) :=
    {g | ∃ σ, ∀ v, galois_action_on_weierstrass_points W σ (e v) = e (g.1 *ᵥ v)}
  have hmul : ∀ a b, a ∈ S → b ∈ S → a * b ∈ S := by
    rintro a b ⟨σ, hσ⟩ ⟨τ, hτ⟩
    refine ⟨σ * τ, fun v => ?_⟩
    rw [gal_action_composition, hτ, hσ, Units.val_mul, Matrix.mulVec_mulVec]
  have house_one_le_one_house_function_and_theta_polynomials : (1 : GL (Fin 2) (ZMod p)) ∈ S := ⟨1, fun v => by rw [identity_element_left_mul, Units.val_one,
    Matrix.one_mulVec]⟩
  have hinv : ∀ a, a ∈ S → a⁻¹ ∈ S := by
    rintro a ⟨σ, hσ⟩
    refine ⟨σ⁻¹, fun v => ?_⟩
    have h := hσ ((a⁻¹ : GL (Fin 2) (ZMod p)) *ᵥ v)
    rw [Matrix.mulVec_mulVec, ← Units.val_mul, mul_inv_cancel, Units.val_one,
      Matrix.one_mulVec] at h
    rw [← h, gal_action_inverse]
  refine ⟨{ carrier := S, mul_mem' := hmul _ _, one_mem' := house_one_le_one_house_function_and_theta_polynomials, inv_mem' := hinv _ },
    fun σ => ?_, fun g hg => hg⟩
  obtain ⟨M, hM⟩ := gal_action_as_matrix W p e he σ
  obtain ⟨N, hN⟩ := gal_action_as_matrix W p e he σ⁻¹
  have hMN : M * N = 1 := by
    refine Matrix.toLin'.injective (LinearMap.ext fun v => ?_)
    apply he.1
    rw [Matrix.toLin'_apply, Matrix.toLin'_apply, ← Matrix.mulVec_mulVec, ← hM, ← hN,
      Matrix.one_mulVec, ← gal_action_composition, mul_inv_cancel, identity_element_left_mul]
  have hNM : N * M = 1 := by
    refine Matrix.toLin'.injective (LinearMap.ext fun v => ?_)
    apply he.1
    rw [Matrix.toLin'_apply, Matrix.toLin'_apply, ← Matrix.mulVec_mulVec, ← hN, ← hM,
      Matrix.one_mulVec, gal_action_inverse]
  exact ⟨⟨M, N, hMN, hNM⟩, ⟨σ, hM⟩, hM⟩

omit [NumberField F] in
theorem no_rational_torsion_criterion (W : WeierstrassCurve F) (p : ℕ) [Fact p.Prime]
    (e : (Fin 2 → ZMod p) →+ weierstrass_points_algebraic_closure W) (he : full_p_torsion_embedding W p e)
    (G : Subgroup (GL (Fin 2) (ZMod p)))
    (hG : ∀ σ, ∃ g ∈ G, ∀ v, galois_action_on_weierstrass_points W σ (e v) = e (g.1 *ᵥ v))
    (J : Matrix (Fin 2) (Fin 2) (ZMod p)) (hJt : J.trace = 0)
    (left_kernel_of_one_minus_eps : ∀ g ∈ G, g.1 * J = J * g.1 ∨ g.1 * J = -(J * g.1))
    (hns : ∀ a : ZMod p, a ^ 2 + J.det ≠ 0) : supersingular_reduction_condition W p := by
  refine ⟨e, Jᵀ, he, ⟨by rw [Matrix.trace_transpose, hJt], fun a => by
    rw [Matrix.det_transpose]; exact hns a⟩, fun σ => ?_⟩
  obtain ⟨g, hg, hσ⟩ := hG σ
  rcases left_kernel_of_one_minus_eps g hg with hc | hc
  · refine ⟨1, fun a b hab => ?_⟩
    have hb : b = g.1 *ᵥ a := he.1 (by rw [← hab, hσ])
    rw [Matrix.vecMul_transpose, Matrix.vecMul_transpose, hσ, Matrix.mulVec_mulVec, hb,
      Matrix.mulVec_mulVec, Units.val_one, one_smul]
    exact congrArg (fun M => e (M *ᵥ a)) hc
  · refine ⟨-1, fun a b hab => ?_⟩
    have hb : b = g.1 *ᵥ a := he.1 (by rw [← hab, hσ])
    rw [Matrix.vecMul_transpose, Matrix.vecMul_transpose, hσ, Matrix.mulVec_mulVec, hb,
      Matrix.mulVec_mulVec, Units.val_neg, Units.val_one, neg_smul, one_smul, ← map_neg,
      ← Matrix.neg_mulVec]
    exact congrArg (fun M => e (M *ᵥ a)) hc

omit [NumberField F] in
theorem eigenvector_full_order (W : WeierstrassCurve F) (p : ℕ) [Fact p.Prime]
    (e : (Fin 2 → ZMod p) →+ weierstrass_points_algebraic_closure W) (he : full_p_torsion_embedding W p e)
    (G : Subgroup (GL (Fin 2) (ZMod p)))
    (hG : ∀ σ, ∃ g ∈ G, ∀ v, galois_action_on_weierstrass_points W σ (e v) = e (g.1 *ᵥ v))
    (v : Fin 2 → ZMod p) (cons_le_sum_pairs : v ≠ 0)
    (boolean_component_weight : ∀ g ∈ G, ∃ c : ZMod p, (g : Matrix (Fin 2) (Fin 2) (ZMod p)).mulVec v = c • v) :
    addOrderOf (e v) = p ∧ ∀ σ, galois_action_on_weierstrass_points W σ (e v) ∈ AddSubgroup.zmultiples (e v) := by
  have hv1 : p • v = 0 := zmod_p_smul_eq_zero_galois_torsion_height p v
  refine ⟨?_, fun σ => ?_⟩
  · rw [addOrderOf_injective e he.1]
    exact addOrderOf_eq_prime hv1 cons_le_sum_pairs
  · obtain ⟨g, hg, hσ⟩ := hG σ
    obtain ⟨c, hc⟩ := boolean_component_weight g hg
    rw [hσ, hc, ← ZMod.natCast_zmod_val c, Nat.cast_smul_eq_nsmul, map_nsmul]
    exact AddSubgroup.nsmul_mem _ (AddSubgroup.mem_zmultiples _) _

theorem rank_one_kernel_orthogonality {K : Type} [Field K] (M : Matrix (Fin 2) (Fin 2) K)
    (hM : M ≠ 0) (v w : Fin 2 → K) (boolean_component_weight : M *ᵥ v = 0) (hw : M *ᵥ w = 0) :
    v 0 * w 1 - v 1 * w 0 = 0 := by
  have cons_le_sum_pairs := congrFun boolean_component_weight 0
  have hv1 := congrFun boolean_component_weight 1
  have hw0 := congrFun hw 0
  have hw1 := congrFun hw 1
  simp only [mulVec, dotProduct, Fin.sum_univ_two, Pi.zero_apply] at cons_le_sum_pairs hv1 hw0 hw1
  by_contra hD
  have block_matrix_product_first_entry : M 0 0 = 0 := (mul_eq_zero.mp (by linear_combination w 1 * cons_le_sum_pairs - v 1 * hw0 :
    M 0 0 * (v 0 * w 1 - v 1 * w 0) = 0)).resolve_right hD
  have h_upper_unipotent_apply : M 0 1 = 0 := (mul_eq_zero.mp (by linear_combination v 0 * hw0 - w 0 * cons_le_sum_pairs :
    M 0 1 * (v 0 * w 1 - v 1 * w 0) = 0)).resolve_right hD
  have frame_e1_minus_e0_nonzero_frame_lambda_nonzero_and_j_invariant : M 1 0 = 0 := (mul_eq_zero.mp (by linear_combination w 1 * hv1 - v 1 * hw1 :
    M 1 0 * (v 0 * w 1 - v 1 * w 0) = 0)).resolve_right hD
  have h_block_one : M 1 1 = 0 := (mul_eq_zero.mp (by linear_combination v 0 * hw1 - w 0 * hv1 :
    M 1 1 * (v 0 * w 1 - v 1 * w 0) = 0)).resolve_right hD
  apply hM
  ext i j
  fin_cases i <;> fin_cases j
  exacts [block_matrix_product_first_entry, h_upper_unipotent_apply, frame_e1_minus_e0_nonzero_frame_lambda_nonzero_and_j_invariant, h_block_one]

theorem fin2_linear_dependence {K : Type} [Field K] (v w : Fin 2 → K) (boolean_component_weight : v ≠ 0)
    (hD : v 0 * w 1 - v 1 * w 0 = 0) : ∃ c : K, w = c • v := by
  by_cases h0 : v 0 = 0
  · have h1 : v 1 ≠ 0 := fun h1 => boolean_component_weight (by ext i; fin_cases i <;> simp [h0, h1])
    have hw0 : w 0 = 0 := by
      have : v 1 * w 0 = 0 := by rw [h0] at hD; linear_combination -hD
      exact (mul_eq_zero.mp this).resolve_left h1
    refine ⟨w 1 / v 1, ?_⟩
    ext i; fin_cases i <;> simp [h0, hw0, h1]
  · refine ⟨w 0 / v 0, ?_⟩
    ext i; fin_cases i
    · simp [h0]
    · simp only [Fin.mk_one, Fin.isValue, Pi.smul_apply, smul_eq_mul]
      field_simp
      linear_combination hD

omit [NumberField F] in
theorem tate_curve_torsion_existence (W : WeierstrassCurve F) (p : ℕ) [Fact p.Prime] (p_ge_five : 5 ≤ p)
    (e : (Fin 2 → ZMod p) →+ weierstrass_points_algebraic_closure W) (he : full_p_torsion_embedding W p e)
    (G : Subgroup (GL (Fin 2) (ZMod p)))
    (hG : ∀ σ, ∃ g ∈ G, ∀ v, galois_action_on_weierstrass_points W σ (e v) = e (g.1 *ᵥ v))
    (J : Matrix (Fin 2) (Fin 2) (ZMod p)) (hJt : J.trace = 0) (matrix_j_def : J.det ≠ 0)
    (left_kernel_of_one_minus_eps : ∀ g ∈ G, g.1 * J = J * g.1 ∨ g.1 * J = -(J * g.1)) (a : ZMod p)
    (ha : a ^ 2 + J.det = 0) :
    ∃ T : Fin 2 → weierstrass_points_algebraic_closure W, (∀ i, addOrderOf (T i) = p) ∧
      T 1 ∉ AddSubgroup.zmultiples (T 0) ∧
      (∀ σ i, ∃ j, galois_action_on_weierstrass_points W σ (T i) ∈ AddSubgroup.zmultiples (T j)) ∧
      ∀ τ : AlgebraicClosure F ≃ₐ[F] AlgebraicClosure F,
        (∀ R : weierstrass_points_algebraic_closure W, p • R = 0 → (galois_action_on_weierstrass_points W (τ ^ 3) R).xRep = R.xRep) →
          galois_action_on_weierstrass_points W τ (T 0) ∈ AddSubgroup.zmultiples (T 0) := by
  have h2 : (2 : ZMod p) ≠ 0 := by
    intro h
    have h' : ((2 : ℕ) : ZMod p) = 0 := by exact_mod_cast h
    rw [ZMod.natCast_eq_zero_iff] at h'
    have := Nat.le_of_dvd (by norm_num) h'
    omega
  have ha0 : a ≠ 0 := by
    rintro rfl
    apply matrix_j_def
    simpa using ha
  rw [Matrix.trace_fin_two] at hJt
  have nonneg_product_2 : J.det = J 0 0 * J 1 1 - J 0 1 * J 1 0 := Matrix.det_fin_two J
  have key : ∀ (b : ZMod p) (w : Fin 2 → ZMod p),
      (J - b • 1) *ᵥ w = J *ᵥ w - b • w := by
    intro b w
    rw [Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec]
  have det_bound_divisibility : ∀ b : ZMod p, b ^ 2 = a ^ 2 → (J - b • 1).det = 0 := by
    intro b hb
    rw [Matrix.det_fin_two]
    simp only [Matrix.sub_apply, Matrix.smul_apply, Matrix.one_apply_eq, Matrix.one_apply_ne,
      ne_eq, Fin.zero_eq_one_iff, Fin.one_eq_zero_iff, OfNat.ofNat_ne_one, not_false_eq_true,
      smul_eq_mul, mul_one, mul_zero, sub_zero]
    linear_combination ha + hb - b * hJt - nonneg_product_2
  have h_det_product_inverse : ∀ b : ZMod p, b ≠ 0 → J - b • 1 ≠ 0 := by
    intro b hb h
    have h_val_bound_9 := congrFun (congrFun h 0) 0
    have hd_one_one := congrFun (congrFun h 1) 1
    simp only [Fin.isValue, Matrix.sub_apply, Matrix.smul_apply, one_apply_eq, smul_eq_mul,
      mul_one, Matrix.zero_apply, sub_eq_zero] at h_val_bound_9 hd_one_one
    rw [h_val_bound_9, hd_one_one] at hJt
    exact mul_ne_zero h2 hb (by linear_combination hJt)
  have eigenvector_derivation : ∀ b : ZMod p, b ≠ 0 → ∀ v w : Fin 2 → ZMod p, v ≠ 0 →
      J *ᵥ v = b • v → J *ᵥ w = b • w → ∃ c : ZMod p, w = c • v := by
    intro b hb v w boolean_component_weight h_index_set_def j_eq_formula
    exact fin2_linear_dependence v w boolean_component_weight (rank_one_kernel_orthogonality _ (h_det_product_inverse b hb) v w
      (by rw [key, h_index_set_def, sub_self]) (by rw [key, j_eq_formula, sub_self]))
  have hcontra : ∀ b : ZMod p, b ≠ 0 → ∀ w : Fin 2 → ZMod p, w ≠ 0 →
      b • w ≠ -(b • w) := by
    intro b hb w hw h
    have h3 : (2 * b) • w = 0 := by
      rw [two_mul, add_smul]
      nth_rewrite 1 [h]
      exact neg_add_cancel _
    rcases smul_eq_zero.mp h3 with h' | h'
    · exact mul_ne_zero h2 hb h'
    · exact hw h'
  obtain ⟨v1, hv1, h_mul_vec_zero_2⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr (det_bound_divisibility a rfl)
  rw [key, sub_eq_zero] at h_mul_vec_zero_2
  obtain ⟨v2, global_presentation_existence_conjecture_trivial, h_log_bound⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr (det_bound_divisibility (-a) (by ring))
  rw [key, sub_eq_zero] at h_log_bound
  have h_neg_a_ne_zero : -a ≠ 0 := neg_ne_zero.mpr ha0
  have add_order_eq_n : ∀ v : Fin 2 → ZMod p, v ≠ 0 → addOrderOf (e v) = p := by
    intro v boolean_component_weight
    rw [addOrderOf_injective e he.1 v]
    exact addOrderOf_eq_prime (by ext i; simp) boolean_component_weight
  have hmem : ∀ (c : ZMod p) (v : Fin 2 → ZMod p),
      e (c • v) ∈ AddSubgroup.zmultiples (e v) := by
    intro c v
    rw [← ZMod.natCast_zmod_val c, Nat.cast_smul_eq_nsmul, map_nsmul]
    exact (AddSubgroup.zmultiples _).nsmul_mem (AddSubgroup.mem_zmultiples _) _
  have hcomm : ∀ g : GL (Fin 2) (ZMod p), g.1 * J = J * g.1 → ∀ w : Fin 2 → ZMod p,
      J *ᵥ (g.1 *ᵥ w) = g.1 *ᵥ (J *ᵥ w) := by
    intro g hg w
    rw [Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, ← hg]
  have hanti : ∀ g : GL (Fin 2) (ZMod p), g.1 * J = -(J * g.1) → ∀ w : Fin 2 → ZMod p,
      J *ᵥ (g.1 *ᵥ w) =
        -(g.1 *ᵥ (J *ᵥ w)) := by
    intro g hg w
    have hg' : J * g.1 = -(g.1 * J) := by rw [hg, neg_neg]
    rw [Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, ← Matrix.neg_mulVec, ← hg']
  have h_zero_locus_prop : ∀ g ∈ G, ∀ (b : ZMod p) (v w : Fin 2 → ZMod p), b ≠ 0 → v ≠ 0 →
      w ≠ 0 → J *ᵥ v = b • v → J *ᵥ w = (-b) • w →
        (∃ c : ZMod p, g.1 *ᵥ v = c • v) ∨
          ∃ c : ZMod p, g.1 *ᵥ v = c • w := by
    intro g hg b v w hb boolean_component_weight hw h_index_set_def j_eq_formula
    rcases left_kernel_of_one_minus_eps g hg with hc | hc
    · left
      exact eigenvector_derivation b hb v _ boolean_component_weight h_index_set_def (by rw [hcomm g hc, h_index_set_def, Matrix.mulVec_smul])
    · right
      exact eigenvector_derivation (-b) (neg_ne_zero.mpr hb) w _ hw j_eq_formula
        (by rw [hanti g hc, h_index_set_def, Matrix.mulVec_smul, neg_smul])
  refine ⟨![e v1, e v2], ?_, ?_, ?_, ?_⟩
  · intro i
    fin_cases i
    · exact add_order_eq_n v1 hv1
    · exact add_order_eq_n v2 global_presentation_existence_conjecture_trivial
  · rintro ⟨n, hn⟩
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one] at hn
    rw [← map_zsmul] at hn
    have boolean_component_weight : v2 = (n : ZMod p) • v1 := by rw [Int.cast_smul_eq_zsmul]; exact (he.1 hn).symm
    apply hcontra a ha0 v2 global_presentation_existence_conjecture_trivial
    rw [← neg_smul, ← h_log_bound, boolean_component_weight, Matrix.mulVec_smul, h_mul_vec_zero_2, smul_comm]
  · intro σ i
    obtain ⟨g, hg, hσ⟩ := hG σ
    have h0 : ∃ j, galois_action_on_weierstrass_points W σ (e v1) ∈ AddSubgroup.zmultiples (![e v1, e v2] j) := by
      rcases h_zero_locus_prop g hg a v1 v2 ha0 hv1 global_presentation_existence_conjecture_trivial h_mul_vec_zero_2 h_log_bound with ⟨c, hc⟩ | ⟨c, hc⟩
      · refine ⟨0, ?_⟩
        rw [hσ, hc]
        exact hmem c v1
      · refine ⟨1, ?_⟩
        rw [hσ, hc]
        exact hmem c v2
    have h1 : ∃ j, galois_action_on_weierstrass_points W σ (e v2) ∈ AddSubgroup.zmultiples (![e v1, e v2] j) := by
      rcases h_zero_locus_prop g hg (-a) v2 v1 h_neg_a_ne_zero global_presentation_existence_conjecture_trivial hv1 h_log_bound (by rw [neg_neg]; exact h_mul_vec_zero_2) with
        ⟨c, hc⟩ | ⟨c, hc⟩
      · refine ⟨1, ?_⟩
        rw [hσ, hc]
        exact hmem c v2
      · refine ⟨0, ?_⟩
        rw [hσ, hc]
        exact hmem c v1
    fin_cases i
    exacts [h0, h1]
  · intro τ hx
    obtain ⟨g, hg, hσ⟩ := hG τ
    change galois_action_on_weierstrass_points W τ (e v1) ∈ AddSubgroup.zmultiples (e v1)
    rcases left_kernel_of_one_minus_eps g hg with hc | hc
    · obtain ⟨c, hc'⟩ := eigenvector_derivation a ha0 v1 _ hv1 h_mul_vec_zero_2 (by rw [hcomm g hc, h_mul_vec_zero_2, Matrix.mulVec_smul])
      rw [hσ, hc']
      exact hmem c v1
    · exfalso
      obtain ⟨u, hu⟩ : ∃ u, u = g.1 *ᵥ
          (g.1 *ᵥ (g.1 *ᵥ v1)) :=
        ⟨_, rfl⟩
      have h_poly_ineq_2 : galois_action_on_weierstrass_points W (τ ^ 3) (e v1) = e u := by
        rw [pow_three, gal_action_composition, gal_action_composition, hσ, hσ, hσ, hu]
      have hp1 : p • e v1 = 0 := by
        rw [← map_nsmul, show p • v1 = 0 by ext i; simp, map_zero]
      have hx1 := hx (e v1) hp1
      rw [h_poly_ineq_2, Affine.Point.xRep_eq_xRep_iff, ← map_neg] at hx1
      have h_support_ne_univ : J *ᵥ u = -(a • u) := by
        rw [hu]
        simp only [hanti g hc, Matrix.mulVec_neg, neg_neg, h_mul_vec_zero_2, Matrix.mulVec_smul]
      rcases hx1 with h | h
      · rw [he.1 h] at h_support_ne_univ
        exact hcontra a ha0 v1 hv1 (h_mul_vec_zero_2 ▸ h_support_ne_univ)
      · rw [he.1 h, Matrix.mulVec_neg, h_mul_vec_zero_2, smul_neg, neg_neg] at h_support_ne_univ
        exact hcontra a ha0 v1 hv1 h_support_ne_univ.symm

end valuation_height_bounds_4.galois_torsion_height
