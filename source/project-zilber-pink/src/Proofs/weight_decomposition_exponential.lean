import Mathlib
import Proofs.nonarchimedean_matrix_bounds

set_option autoImplicit false
noncomputable section
namespace almost_complex_lattice_automorphic.weight_decomposition_proximity
open Matrix

section section_irreducible
variable {n : ℕ} {L : structure_alt_jac n} {K : Type} [Field K] [CharZero K]

theorem eigenvector_characterization_weight_decomposition_proximity {h y : vec_2 n K} {i : ℤ} : y ∈ wt L h i ↔ ad L K h *ᵥ y = (i : K) • y :=
  Module.End.mem_eigenspace_iff

theorem weight_mul_mem_weight {h y z : vec_2 n K} {i j : ℤ} (hy : y ∈ wt L h i) (hz : z ∈ wt L h j) :
    ad L K z *ᵥ y ∈ wt L h (j + i) := by
  rw [eigenvector_characterization_weight_decomposition_proximity] at hy hz ⊢
  rw [almost_complex_lattice_automorphic.L.twisted_discriminant, hz, hy, almost_complex_lattice_automorphic.L.ad_smul_linear_bilinear_symplectic_bounds, Matrix.smul_mulVec, Matrix.mulVec_smul, Int.cast_add, add_smul]

theorem weight_zero_outside_range {h y : vec_2 n K} {c : ℕ} {i : ℤ} (one_point_weighted_sum_probabilistic_independence_bounds : bounded_representation_data L c h) (hi : i ∉ Set.Icc (-c : ℤ) c)
    (hy : y ∈ wt L h i) : y = 0 := by
  have hd : Disjoint (wt L h i) (⨆ j ∈ Set.Icc (-c : ℤ) c, wt L h j) := by
    have hle : (⨆ j ∈ Set.Icc (-c : ℤ) c, wt L h j) ≤
        ⨆ μ ∈ {μ : K | μ ≠ (i : K)}, Module.End.eigenspace (ad L K h).mulVecLin μ := by
      refine iSup₂_le fun j hj => ?_
      have kernel_nonzero : (j : K) ≠ (i : K) := fun e => hi ((Int.cast_injective e) ▸ hj)
      exact le_iSup₂_of_le (f := fun μ (_ : μ ∈ {μ : K | μ ≠ (i : K)}) =>
        Module.End.eigenspace (ad L K h).mulVecLin μ) (j : K) kernel_nonzero le_rfl
    exact ((Module.End.eigenspaces_iSupIndep _).disjoint_biSup (x := (i : K))
      (y := {μ : K | μ ≠ (i : K)}) (by simp)).mono_right hle
  have hb : wt L h i = ⊥ := by
    have := hd
    unfold bounded_representation_data at one_point_weighted_sum_probabilistic_independence_bounds
    rw [one_point_weighted_sum_probabilistic_independence_bounds, disjoint_top] at this
    exact this
  rw [hb] at hy
  exact (Submodule.mem_bot K).1 hy

theorem eq_on_weight_components {h : vec_2 n K} {c : ℕ} (one_point_weighted_sum_probabilistic_independence_bounds : bounded_representation_data L c h) {A B : sq_matrix n K}
    (hAB : ∀ i ∈ Set.Icc (-c : ℤ) c, ∀ y ∈ wt L h i, A *ᵥ y = B *ᵥ y) : A = B := by
  have hk : ⊤ ≤ LinearMap.ker (A.mulVecLin - B.mulVecLin) := by
    unfold bounded_representation_data at one_point_weighted_sum_probabilistic_independence_bounds
    rw [← one_point_weighted_sum_probabilistic_independence_bounds]
    exact iSup₂_le fun i hi y hy => by simp [sub_eq_zero, hAB i hi y hy]
  refine Matrix.toLin'.injective (LinearMap.ext fun v => ?_)
  have := hk (Submodule.mem_top (x := v))
  simpa [sub_eq_zero] using this

def exp_truncated (A : sq_matrix n K) (c : K) : sq_matrix n K := 1 + c • A + (2⁻¹ : K) • (c • A) ^ 2

theorem exp_truncated_action (A : sq_matrix n K) (c : K) (v : vec_2 n K) :
    exp_truncated A c *ᵥ v = v + c • (A *ᵥ v) + (2⁻¹ * c ^ 2) • (A *ᵥ A *ᵥ v) := by
  rw [exp_truncated, smul_pow, add_mulVec, add_mulVec, one_mulVec, Matrix.smul_mulVec, Matrix.smul_mulVec,
    Matrix.smul_mulVec, pow_two A, ← mulVec_mulVec, smul_smul]

theorem exp_nilpotent_cubic {A : sq_matrix n K} (h3 : A ^ 3 = 0) (c : K) : IsNilpotent.exp (c • A) = exp_truncated A c := by
  have h_g3_fixed : (c • A) ^ 3 = 0 := by rw [smul_pow, h3, smul_zero]
  have hq : ∀ M : sq_matrix n K, (2⁻¹ : ℚ) • M = (2⁻¹ : K) • M := fun M => by
    ext i j; simp [Rat.smul_def]
  rw [IsNilpotent.exp_eq_sum h_g3_fixed, exp_truncated]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, pow_zero, pow_one, Nat.factorial_zero,
    Nat.factorial_one, Nat.factorial_two, Nat.cast_one, Nat.cast_ofNat, inv_one, one_smul, hq]

theorem exp_truncated_fixes_kernel {A : sq_matrix n K} {u : vec_2 n K} (h : A *ᵥ u = 0) (c : K) : exp_truncated A c *ᵥ u = u := by
  rw [exp_truncated_action, h, mulVec_zero, smul_zero, smul_zero, add_zero, add_zero]

theorem exp_truncated_right_kernel {A Q : sq_matrix n K} (h : A * Q = 0) (c : K) : exp_truncated A c * Q = Q := by
  simp only [exp_truncated, add_mul, one_mul, smul_mul_assoc, smul_pow, pow_two, mul_assoc, h, mul_zero, smul_zero,
    add_zero]

theorem commute_exp_truncated {P A : sq_matrix n K} (h : Commute P A) (c : K) : Commute P (exp_truncated A c) := by
  unfold exp_truncated
  exact ((Commute.one_right _).add_right (h.smul_right c)).add_right (((h.smul_right c).pow_right 2).smul_right _)

section str
variable {X Y : sq_matrix n K} {u0 u1 double_submodule_via_product : vec_2 n K}

theorem exp_truncated_action_3step_nilpotent (h0 : X *ᵥ u0 = 0) (h1 : X *ᵥ u1 = (2 : K) • u0) (h2 : X *ᵥ double_submodule_via_product = (2 : K) • u1) (c a b d : K) :
    exp_truncated X c *ᵥ (a • u0 + b • u1 + d • double_submodule_via_product) = (a + 2 * c * b + 2 * c ^ 2 * d) • u0 + (b + 2 * c * d) • u1 + d • double_submodule_via_product := by
  rw [exp_truncated_action]
  simp only [mulVec_add, mulVec_smul, h0, h1, h2, smul_zero, zero_add, add_zero]
  module

theorem exp_truncated_action_3step_up (h0 : Y *ᵥ u0 = u1) (h1 : Y *ᵥ u1 = double_submodule_via_product) (h2 : Y *ᵥ double_submodule_via_product = 0) (c a b d : K) :
    exp_truncated Y c *ᵥ (a • u0 + b • u1 + d • double_submodule_via_product) = a • u0 + (b + c * a) • u1 + (d + c * b + 2⁻¹ * c ^ 2 * a) • double_submodule_via_product := by
  rw [exp_truncated_action]
  simp only [mulVec_add, mulVec_smul, h0, h1, h2, smul_zero, zero_add, add_zero]
  module

theorem exp_truncated_action_2step_down (h0 : X *ᵥ u0 = 0) (h1 : X *ᵥ u1 = u0) (c a b : K) :
    exp_truncated X c *ᵥ (a • u0 + b • u1) = (a + c * b) • u0 + b • u1 := by
  rw [exp_truncated_action]
  simp only [mulVec_add, mulVec_smul, h0, h1, smul_zero, zero_add, add_zero]
  module

theorem exp_truncated_action_2step_up (h0 : Y *ᵥ u0 = u1) (h1 : Y *ᵥ u1 = 0) (c a b : K) :
    exp_truncated Y c *ᵥ (a • u0 + b • u1) = a • u0 + (b + c * a) • u1 := by
  rw [exp_truncated_action]
  simp only [mulVec_add, mulVec_smul, h0, h1, smul_zero, zero_add, add_zero]
  module

def sl2weyl_element (X Y : sq_matrix n K) (μ : K) : sq_matrix n K :=
  exp_truncated X μ * exp_truncated Y (-μ⁻¹) * exp_truncated X μ * exp_truncated X (-1) * exp_truncated Y 1 * exp_truncated X (-1)

theorem weyl_element_action_3step (h_log_height_nonneg_3 : X *ᵥ u0 = 0) (hX1 : X *ᵥ u1 = (2 : K) • u0) (hX2 : X *ᵥ double_submodule_via_product = (2 : K) • u1)
    (log_height_nonneg_2 : Y *ᵥ u0 = u1) (h_r_bound_le_qy : Y *ᵥ u1 = double_submodule_via_product) (h_bound_plus_kappa : Y *ᵥ double_submodule_via_product = 0) {μ : K} (hμ : μ ≠ 0) (a b d : K) :
    sl2weyl_element X Y μ *ᵥ (a • u0 + b • u1 + d • double_submodule_via_product) = (μ ^ 2 * a) • u0 + b • u1 + (μ⁻¹ ^ 2 * d) • double_submodule_via_product := by
  simp only [sl2weyl_element, ← mulVec_mulVec, exp_truncated_action_3step_nilpotent h_log_height_nonneg_3 hX1 hX2, exp_truncated_action_3step_up log_height_nonneg_2 h_r_bound_le_qy h_bound_plus_kappa]
  match_scalars <;> field_simp <;> ring

theorem weyl_element_action_2step (h_log_height_nonneg_3 : X *ᵥ u0 = 0) (hX1 : X *ᵥ u1 = u0) (log_height_nonneg_2 : Y *ᵥ u0 = u1) (h_r_bound_le_qy : Y *ᵥ u1 = 0)
    {μ : K} (hμ : μ ≠ 0) (a b : K) :
    sl2weyl_element X Y μ *ᵥ (a • u0 + b • u1) = (μ * a) • u0 + (μ⁻¹ * b) • u1 := by
  simp only [sl2weyl_element, ← mulVec_mulVec, exp_truncated_action_2step_down h_log_height_nonneg_3 hX1, exp_truncated_action_2step_up log_height_nonneg_2 h_r_bound_le_qy]
  match_scalars <;> field_simp <;> ring

theorem sl2_commutator_e_f_action_on_joint_kernel {u : vec_2 n K} (hX : X *ᵥ u = 0) (hY : Y *ᵥ u = 0) (μ : K) : sl2weyl_element X Y μ *ᵥ u = u := by
  simp only [sl2weyl_element, ← mulVec_mulVec, exp_truncated_fixes_kernel hX, exp_truncated_fixes_kernel hY]
end str

section three_way_shifted_sum
variable {x E F : vec_2 n K} (one_point_weighted_sum_probabilistic_independence_bounds : bounded_representation_data L 2 x) (hE : E ∈ wt L x 2) (hF : F ∈ wt L x (-2))
  (hEF : ad L K E *ᵥ F = x)

include hEF in
theorem sl2_ad_efe_identity (v : vec_2 n K) :
    ad L K E *ᵥ ad L K F *ᵥ v = ad L K F *ᵥ ad L K E *ᵥ v + ad L K x *ᵥ v := by
  rw [almost_complex_lattice_automorphic.L.twisted_discriminant, hEF, add_comm]

include one_point_weighted_sum_probabilistic_independence_bounds in
theorem weight_gt_two_is_zero {y : vec_2 n K} {i : ℤ} (hi : 2 < i ∨ i < -2) (hy : y ∈ wt L x i) : y = 0 :=
  weight_zero_outside_range one_point_weighted_sum_probabilistic_independence_bounds (fun h => by obtain ⟨h1, h2⟩ := h; push_cast at h1 h2; omega) hy

include one_point_weighted_sum_probabilistic_independence_bounds hE in
theorem ad_e_cubed_is_zero : ad L K E ^ 3 = 0 := eq_on_weight_components one_point_weighted_sum_probabilistic_independence_bounds fun i hi y hy => by
  obtain ⟨h1, h2⟩ := hi
  push_cast at h1
  rw [zero_mulVec, pow_three, ← mulVec_mulVec, ← mulVec_mulVec]
  exact weight_gt_two_is_zero one_point_weighted_sum_probabilistic_independence_bounds (i := 2 + (2 + (2 + i))) (by omega) (weight_mul_mem_weight (weight_mul_mem_weight (weight_mul_mem_weight hy hE) hE) hE)

include one_point_weighted_sum_probabilistic_independence_bounds hF in
theorem ad_f_cubed_is_zero : ad L K F ^ 3 = 0 := eq_on_weight_components one_point_weighted_sum_probabilistic_independence_bounds fun i hi y hy => by
  obtain ⟨h1, h2⟩ := hi
  push_cast at h2
  rw [zero_mulVec, pow_three, ← mulVec_mulVec, ← mulVec_mulVec]
  exact weight_gt_two_is_zero one_point_weighted_sum_probabilistic_independence_bounds (i := -2 + (-2 + (-2 + i))) (by omega) (weight_mul_mem_weight (weight_mul_mem_weight (weight_mul_mem_weight hy hF) hF) hF)

include one_point_weighted_sum_probabilistic_independence_bounds hE hF hEF in
theorem weight_two_sl2_relations {u : vec_2 n K} (hu : u ∈ wt L x 2) : ad L K E *ᵥ u = 0 ∧ ad L K E *ᵥ ad L K F *ᵥ u = (2 : K) • u ∧
    ad L K E *ᵥ ad L K F *ᵥ ad L K F *ᵥ u = (2 : K) • ad L K F *ᵥ u ∧ ad L K F *ᵥ ad L K F *ᵥ ad L K F *ᵥ u = 0 := by
  have a : ad L K E *ᵥ u = 0 := weight_gt_two_is_zero one_point_weighted_sum_probabilistic_independence_bounds (i := 2 + 2) (by norm_num) (weight_mul_mem_weight hu hE)
  have b : ad L K E *ᵥ ad L K F *ᵥ u = (2 : K) • u := by
    rw [sl2_ad_efe_identity hEF, a, mulVec_zero, zero_add, eigenvector_characterization_weight_decomposition_proximity.1 hu]; norm_num
  refine ⟨a, b, ?_, weight_gt_two_is_zero one_point_weighted_sum_probabilistic_independence_bounds (i := -2 + (-2 + (-2 + 2))) (by norm_num)
    (weight_mul_mem_weight (weight_mul_mem_weight (weight_mul_mem_weight hu hF) hF) hF)⟩
  rw [sl2_ad_efe_identity hEF, b, mulVec_smul, eigenvector_characterization_weight_decomposition_proximity.1 (weight_mul_mem_weight hu hF)]; norm_num

include one_point_weighted_sum_probabilistic_independence_bounds hE hF hEF in
theorem weight_one_sl2_relations {u : vec_2 n K} (hu : u ∈ wt L x 1) : ad L K E *ᵥ u = 0 ∧ ad L K E *ᵥ ad L K F *ᵥ u = u ∧
    ad L K F *ᵥ ad L K F *ᵥ u = 0 := by
  have a : ad L K E *ᵥ u = 0 := weight_gt_two_is_zero one_point_weighted_sum_probabilistic_independence_bounds (i := 2 + 1) (by norm_num) (weight_mul_mem_weight hu hE)
  refine ⟨a, ?_, weight_gt_two_is_zero one_point_weighted_sum_probabilistic_independence_bounds (i := -2 + (-2 + 1)) (by norm_num) (weight_mul_mem_weight (weight_mul_mem_weight hu hF) hF)⟩
  rw [sl2_ad_efe_identity hEF, a, mulVec_zero, zero_add, eigenvector_characterization_weight_decomposition_proximity.1 hu, Int.cast_one, one_smul]

include one_point_weighted_sum_probabilistic_independence_bounds hF hEF in
theorem weight_minus_two_e_killed_implies_zero {z : vec_2 n K} (hz : z ∈ wt L x (-2)) (h_xc_apply : ad L K E *ᵥ z = 0) : z = 0 := by
  have h0 : ad L K F *ᵥ z = 0 := weight_gt_two_is_zero one_point_weighted_sum_probabilistic_independence_bounds (i := -2 + -2) (by norm_num) (weight_mul_mem_weight hz hF)
  have h := sl2_ad_efe_identity hEF z
  rw [h0, mulVec_zero, h_xc_apply, mulVec_zero, zero_add, eigenvector_characterization_weight_decomposition_proximity.1 hz] at h
  have h' := h.symm
  rw [smul_eq_zero] at h'
  exact h'.resolve_left (by norm_num)

include one_point_weighted_sum_probabilistic_independence_bounds hE hF hEF in
theorem commutator_e_f_eigenvalue {μ : K} (hμ : μ ≠ 0) {i : ℤ} (hi : i ∈ Set.Icc (-((2 : ℕ) : ℤ)) ((2 : ℕ) : ℤ)) {y : vec_2 n K}
    (hy : y ∈ wt L x i) : sl2weyl_element (ad L K E) (ad L K F) μ *ᵥ y = μ ^ i • y := by
  obtain ⟨h1, h2⟩ := hi
  push_cast at h1 h2
  interval_cases i
  ·
    have pair_weight_measure_pos : ad L K F *ᵥ y = 0 := weight_gt_two_is_zero one_point_weighted_sum_probabilistic_independence_bounds (i := -2 + -2) (by norm_num) (weight_mul_mem_weight hy hF)
    have e1 : ad L K F *ᵥ ad L K E *ᵥ y = (2 : K) • y := by
      have h := sl2_ad_efe_identity hEF y
      rw [pair_weight_measure_pos, mulVec_zero, eigenvector_characterization_weight_decomposition_proximity.1 hy] at h
      have h3 := h.symm
      simp only [Int.cast_neg, Int.cast_ofNat, neg_smul, add_neg_eq_zero] at h3
      exact h3
    have hw : ad L K E *ᵥ y ∈ wt L x 0 := by simpa using weight_mul_mem_weight hy hE
    have e2 : ad L K F *ᵥ ad L K E *ᵥ ad L K E *ᵥ y = (2 : K) • ad L K E *ᵥ y := by
      have h := sl2_ad_efe_identity hEF (ad L K E *ᵥ y)
      rw [e1, eigenvector_characterization_weight_decomposition_proximity.1 hw, Int.cast_zero, zero_smul, add_zero, mulVec_smul] at h
      exact h.symm
    obtain ⟨u, hu⟩ : ∃ u, u = (4⁻¹ : K) • ad L K E *ᵥ ad L K E *ᵥ y := ⟨_, rfl⟩
    have hu2 : u ∈ wt L x 2 := by
      rw [hu]; exact Submodule.smul_mem _ _ (by simpa using weight_mul_mem_weight (weight_mul_mem_weight hy hE) hE)
    have h_y_le_u_sq : ad L K F *ᵥ ad L K F *ᵥ u = y := by
      rw [hu, mulVec_smul, mulVec_smul, e2, mulVec_smul, e1, smul_smul, smul_smul]; norm_num
    obtain ⟨a, b, c, d⟩ := weight_two_sl2_relations one_point_weighted_sum_probabilistic_independence_bounds hE hF hEF hu2
    have := weyl_element_action_3step a b c rfl rfl d hμ 0 0 1
    simp only [zero_smul, zero_add, one_smul, mul_one, mul_zero, h_y_le_u_sq] at this
    rw [this]; simp [_root_.zpow_neg, _root_.inv_pow]
  ·
    have pair_weight_measure_pos : ad L K F *ᵥ y = 0 := weight_gt_two_is_zero one_point_weighted_sum_probabilistic_independence_bounds (i := -2 + -1) (by norm_num) (weight_mul_mem_weight hy hF)
    have hu1 : ad L K E *ᵥ y ∈ wt L x 1 := by simpa using weight_mul_mem_weight hy hE
    have h_y_le_u_sq : ad L K F *ᵥ ad L K E *ᵥ y = y := by
      have h := sl2_ad_efe_identity hEF y
      rw [pair_weight_measure_pos, mulVec_zero, eigenvector_characterization_weight_decomposition_proximity.1 hy] at h
      have h3 := h.symm
      simp only [Int.cast_neg, Int.cast_one, neg_smul, one_smul, add_neg_eq_zero] at h3
      exact h3
    obtain ⟨a, b, c⟩ := weight_one_sl2_relations one_point_weighted_sum_probabilistic_independence_bounds hE hF hEF hu1
    have := weyl_element_action_2step a b rfl c hμ 0 1
    simp only [zero_smul, zero_add, one_smul, mul_one, mul_zero, h_y_le_u_sq] at this
    rw [this, _root_.zpow_neg_one]
  ·
    have hu2 : (2⁻¹ : K) • ad L K E *ᵥ y ∈ wt L x 2 := Submodule.smul_mem _ _ (by simpa using weight_mul_mem_weight hy hE)
    obtain ⟨u, hu⟩ : ∃ u, u = (2⁻¹ : K) • ad L K E *ᵥ y := ⟨_, rfl⟩
    rw [← hu] at hu2
    obtain ⟨a, b, c, d⟩ := weight_two_sl2_relations one_point_weighted_sum_probabilistic_independence_bounds hE hF hEF hu2
    obtain ⟨r, hr⟩ : ∃ r, r = y - ad L K F *ᵥ u := ⟨_, rfl⟩
    have hr0 : r ∈ wt L x 0 := by
      rw [hr]; exact sub_mem hy (by simpa using weight_mul_mem_weight hu2 hF)
    have x_le_shift : ad L K E *ᵥ r = 0 := by
      rw [hr, mulVec_sub, b, hu, smul_smul]; norm_num
    have h_exp_neg_small_2 : ad L K F *ᵥ r = 0 := by
      refine weight_minus_two_e_killed_implies_zero one_point_weighted_sum_probabilistic_independence_bounds hF hEF (by simpa using weight_mul_mem_weight hr0 hF) ?_
      rw [sl2_ad_efe_identity hEF, x_le_shift, mulVec_zero, eigenvector_characterization_weight_decomposition_proximity.1 hr0, Int.cast_zero, zero_smul, add_zero]
    have h_directed : y = ad L K F *ᵥ u + r := by rw [hr]; abel
    have := weyl_element_action_3step a b c rfl rfl d hμ 0 1 0
    simp only [zero_smul, zero_add, add_zero, one_smul, mul_zero] at this
    rw [h_directed, mulVec_add, this, sl2_commutator_e_f_action_on_joint_kernel x_le_shift h_exp_neg_small_2, _root_.zpow_zero, one_smul]
  ·
    obtain ⟨a, b, c⟩ := weight_one_sl2_relations one_point_weighted_sum_probabilistic_independence_bounds hE hF hEF hy
    have := weyl_element_action_2step a b rfl c hμ 1 0
    simp only [zero_smul, add_zero, one_smul, mul_one, mul_zero] at this
    rw [this, _root_.zpow_one]
  ·
    obtain ⟨a, b, c, d⟩ := weight_two_sl2_relations one_point_weighted_sum_probabilistic_independence_bounds hE hF hEF hy
    have := weyl_element_action_3step a b c rfl rfl d hμ 1 0 0
    simp only [zero_smul, add_zero, one_smul, mul_one, mul_zero] at this
    rw [this]; norm_num
end three_way_shifted_sum

theorem ad_e_mul_z_eq_ad_e {E : vec_2 n K} {Z : sq_matrix n K} (hz : Z ∈ exists_commute L K) (h_z_bounded : Z *ᵥ E = E) :
    ad L K E * Z = ad L K E := by
  refine Matrix.toLin'.injective (LinearMap.ext fun v => ?_)
  simp only [Matrix.toLin'_apply, ← mulVec_mulVec]
  have h1 : ad L K E * Z = Z * ad L K E := (hz E).symm
  have h2 : ad L K E *ᵥ v = Z *ᵥ ad L K E *ᵥ v := by
    calc ad L K E *ᵥ v = -(ad L K v *ᵥ E) := almost_complex_lattice_automorphic.L.ad_antisymmetric_simultaneous_diagonalization_lie E v
      _ = -(ad L K v *ᵥ Z *ᵥ E) := by rw [h_z_bounded]
      _ = -(Z *ᵥ ad L K v *ᵥ E) := by rw [mulVec_mulVec, ← hz v, ← mulVec_mulVec]
      _ = Z *ᵥ ad L K E *ᵥ v := by rw [almost_complex_lattice_automorphic.L.ad_antisymmetric_simultaneous_diagonalization_lie E v, mulVec_neg]
  rw [mulVec_mulVec, h1, ← mulVec_mulVec, ← h2]
end section_irreducible

theorem main_result_instance_one (surjectivity_onto_X : unipotent_surjection_statement) : inversion_conjugacy := by
  intro c
  obtain ⟨C, hC⟩ := surjectivity_onto_X c
  refine ⟨0, fun _ _ => ⟨0, ?_⟩⟩
  intro n L l _inst a β B δ w t d hB
  obtain ⟨h_unipotent_radical_subgroup, -, hex⟩ := hC n L ℚ_[l] (p_adic_val l) (l ^ β) d.ok.1
  have ty := d.ty.1
  obtain ⟨-, implies_euclidean_plane, zmod_two_2, hEF, -⟩ := ty.two hB
  obtain ⟨-, hZ2, -, span_eps_eq_span_h, h_f_prop⟩ := ty.level_c_preservation
  have hl : (l : ℚ_[l]) ≠ 0 := Nat.cast_ne_zero.2 (Fact.out : l.Prime).ne_zero
  obtain ⟨μ, h_mu_def_2⟩ : ∃ μ : ℚ_[l], μ = (l : ℚ_[l]) ^ a := ⟨_, rfl⟩
  have hμ : μ ≠ 0 := by rw [h_mu_def_2]; exact pow_ne_zero _ hl
  have lie_adjugation_intertwining := ad_e_cubed_is_zero hZ2 implies_euclidean_plane
  have uniform_scaling_bound := ad_f_cubed_is_zero hZ2 zmod_two_2
  have mem_pow_mul_E : ∀ c : ℚ_[l], ∃ g : GL (Fin n) ℚ_[l], g.1 = exp_truncated (ad L ℚ_[l] d.E) c ∧ root_system_parameters L (c • d.E) g := fun c => by
    have hn : IsNilpotent (ad L ℚ_[l] (c • d.E)) := ⟨3, by rw [almost_complex_lattice_automorphic.L.ad_smul_linear_bilinear_symplectic_bounds, smul_pow, lie_adjugation_intertwining, smul_zero]⟩
    obtain ⟨g, hg, -⟩ := hex _ hn
    exact ⟨g, by rw [hg.2, almost_complex_lattice_automorphic.L.ad_smul_linear_bilinear_symplectic_bounds, exp_nilpotent_cubic lie_adjugation_intertwining], hg⟩
  have isomorphism_property_F : ∀ c : ℚ_[l], ∃ g : GL (Fin n) ℚ_[l], g.1 = exp_truncated (ad L ℚ_[l] d.F) c ∧ root_system_parameters L (c • d.F) g := fun c => by
    have hn : IsNilpotent (ad L ℚ_[l] (c • d.F)) := ⟨3, by rw [almost_complex_lattice_automorphic.L.ad_smul_linear_bilinear_symplectic_bounds, smul_pow, uniform_scaling_bound, smul_zero]⟩
    obtain ⟨g, hg, -⟩ := hex _ hn
    exact ⟨g, by rw [hg.2, almost_complex_lattice_automorphic.L.ad_smul_linear_bilinear_symplectic_bounds, exp_nilpotent_cubic uniform_scaling_bound], hg⟩
  choose reindexed_eq_2 h_next_n_formula using mem_pow_mul_E
  choose cone_instance kaehler_diff_rank_snd using isomorphism_property_F
  have modular_function_lifted_from_index : ∀ c, (reindexed_eq_2 c).1 = exp_truncated (ad L ℚ_[l] d.E) c := fun c => (h_next_n_formula c).1
  have fiber_measure_def : ∀ c, (cone_instance c).1 = exp_truncated (ad L ℚ_[l] d.F) c := fun c => (kaehler_diff_rank_snd c).1
  have E_in_algebra : ∀ c, reindexed_eq_2 c ∈ unipotent_radical_subgroup L ℚ_[l] := fun c => Subgroup.subset_closure ⟨_, (h_next_n_formula c).2⟩
  have mF : ∀ c, cone_instance c ∈ unipotent_radical_subgroup L ℚ_[l] := fun c => Subgroup.subset_closure ⟨_, (kaehler_diff_rank_snd c).2⟩
  have hT : d.t₀ = reindexed_eq_2 μ * cone_instance (-μ⁻¹) * reindexed_eq_2 μ * reindexed_eq_2 (-1) * cone_instance 1 * reindexed_eq_2 (-1) := by
    refine Units.ext ?_
    simp only [Units.val_mul, modular_function_lifted_from_index, fiber_measure_def]
    refine eq_on_weight_components hZ2 fun i hi y hy => ?_
    rw [d.tt.2.2 i y hy]
    change _ = sl2weyl_element (ad L _ d.E) (ad L _ d.F) μ *ᵥ y
    rw [commutator_e_f_eigenvalue hZ2 implies_euclidean_plane zmod_two_2 hEF hμ hi hy, h_mu_def_2, ← _root_.zpow_natCast, ← _root_.zpow_mul]
  have first_component_8 : t ∈ unipotent_radical_subgroup L ℚ_[l] := by
    rw [d.tt.2.1 hB, hT]
    exact mul_mem (mul_mem (mul_mem (mul_mem (mul_mem (E_in_algebra _) (mF _)) (E_in_algebra _)) (E_in_algebra _)) (mF _)) (E_in_algebra _)
  obtain ⟨s, hs⟩ : ∃ s, s = reindexed_eq_2 1 * cone_instance (-1) * reindexed_eq_2 1 := ⟨_, rfl⟩
  have hsG : s ∈ G L ℚ_[l] := h_unipotent_radical_subgroup (by rw [hs]; exact mul_mem (mul_mem (E_in_algebra _) (mF _)) (E_in_algebra _))
  have h_symmetry_swap : s.1 = exp_truncated (ad L ℚ_[l] d.E) 1 * exp_truncated (ad L ℚ_[l] d.F) (-1) * exp_truncated (ad L ℚ_[l] d.E) 1 := by
    rw [hs]; simp only [Units.val_mul, modular_function_lifted_from_index, fiber_measure_def]
  have exponent_bound_2 : ad L ℚ_[l] d.E *ᵥ d.x = -((2 : ℚ_[l]) • d.E) := by
    rw [almost_complex_lattice_automorphic.L.ad_antisymmetric_simultaneous_diagonalization_lie, eigenvector_characterization_weight_decomposition_proximity.1 implies_euclidean_plane]; norm_num
  have hXE : ad L ℚ_[l] d.E *ᵥ d.E = 0 := almost_complex_lattice_automorphic.L.ad_self_zero _
  have h_cone_fibration : ad L ℚ_[l] d.F *ᵥ d.x = (2 : ℚ_[l]) • d.F := by
    rw [almost_complex_lattice_automorphic.L.ad_antisymmetric_simultaneous_diagonalization_lie, eigenvector_characterization_weight_decomposition_proximity.1 zmod_two_2]; norm_num
  have hYE : ad L ℚ_[l] d.F *ᵥ d.E = -d.x := by rw [almost_complex_lattice_automorphic.L.ad_antisymmetric_simultaneous_diagonalization_lie, hEF]
  have shift_invariance_2 : ad L ℚ_[l] d.F *ᵥ d.F = 0 := almost_complex_lattice_automorphic.L.ad_self_zero _
  have hsx : s.1 *ᵥ d.x = -d.x := by
    have s1 : exp_truncated (ad L ℚ_[l] d.E) 1 *ᵥ d.x = d.x - (2 : ℚ_[l]) • d.E := by
      rw [exp_truncated_action]; simp only [exponent_bound_2, hXE, mulVec_neg, mulVec_smul, smul_zero, neg_zero]; module
    have s2 : exp_truncated (ad L ℚ_[l] d.F) (-1) *ᵥ (d.x - (2 : ℚ_[l]) • d.E) = -d.x - (2 : ℚ_[l]) • d.E := by
      rw [exp_truncated_action]; simp only [mulVec_sub, mulVec_add, mulVec_neg, mulVec_smul, h_cone_fibration, hYE, shift_invariance_2, smul_zero]; module
    have cancellation_mod_three : exp_truncated (ad L ℚ_[l] d.E) 1 *ᵥ (-d.x - (2 : ℚ_[l]) • d.E) = -d.x := by
      rw [exp_truncated_action]; simp only [mulVec_sub, mulVec_neg, mulVec_smul, exponent_bound_2, hXE, smul_zero, neg_zero, sub_zero]; module
    rw [h_symmetry_swap, ← mulVec_mulVec, ← mulVec_mulVec, s1, s2, cancellation_mod_three]
  have hHs : almost_complex_lattice_automorphic.L.parabolic_automorphism_structure L s.1 := hsG.1.1
  have theta_series_eq : ∀ {i : ℤ} {y : vec_2 n ℚ_[l]}, y ∈ wt L d.x i → s.1 *ᵥ y ∈ wt L d.x (-i) := fun {i y} hy => by
    have e := congrArg (· *ᵥ y) (hHs d.x)
    simp only [← mulVec_mulVec, hsx, almost_complex_lattice_automorphic.L.ad_negation_simultaneous_diagonalization_lie, neg_mulVec, eigenvector_characterization_weight_decomposition_proximity.1 hy, mulVec_smul] at e
    rw [eigenvector_characterization_weight_decomposition_proximity, Int.cast_neg, neg_smul, e, neg_neg]
  have h_nonvanishing_result : ad L ℚ_[l] d.E *ᵥ d.h = 0 := by rw [almost_complex_lattice_automorphic.L.ad_antisymmetric_simultaneous_diagonalization_lie, eigenvector_characterization_weight_decomposition_proximity.1 span_eps_eq_span_h]; simp
  have h_log_height_4 : ad L ℚ_[l] d.F *ᵥ d.h = 0 := by rw [almost_complex_lattice_automorphic.L.ad_antisymmetric_simultaneous_diagonalization_lie, eigenvector_characterization_weight_decomposition_proximity.1 h_f_prop]; simp
  have h_approx_cond_3 : s.1 *ᵥ d.h = d.h := by
    rw [h_symmetry_swap, ← mulVec_mulVec, ← mulVec_mulVec, exp_truncated_fixes_kernel h_nonvanishing_result, exp_truncated_fixes_kernel h_log_height_4, exp_truncated_fixes_kernel h_nonvanishing_result]
  have fixes_image_member : s ∈ of_lb_and d.h := ⟨h_approx_cond_3, by
    change (s⁻¹).1 *ᵥ d.h = d.h
    conv_lhs => rw [← h_approx_cond_3]
    rw [mulVec_mulVec, Units.inv_mul, one_mulVec]⟩
  have h_e1_mul_e : d.e₁ *ᵥ d.E = d.E := by
    rw [← ty.mem.2.1, mulVec_mulVec, d.cut.2.2.1]
  have h_e1_mul_f_eq_f : d.e₁ *ᵥ d.F = d.F := by
    rw [← ty.mem.2.2.1, mulVec_mulVec, d.cut.2.2.1]
  have hXe : ad L ℚ_[l] d.E * (1 - d.e₁) = 0 := by
    rw [mul_sub, mul_one, ad_e_mul_z_eq_ad_e d.cut.1 h_e1_mul_e, sub_self]
  have tau_im_bound : ad L ℚ_[l] d.F * (1 - d.e₁) = 0 := by
    rw [mul_sub, mul_one, ad_e_mul_z_eq_ad_e d.cut.1 h_e1_mul_f_eq_f, sub_self]
  have h_scalar_eq : s.1 * (1 - d.e₁) = 1 - d.e₁ := by
    rw [h_symmetry_swap, mul_assoc, mul_assoc, exp_truncated_right_kernel hXe, exp_truncated_right_kernel tau_im_bound, exp_truncated_right_kernel hXe]
  have hsδ : s ∈ monotone_sub {δ.1} := (d.ww.2.2 s hsG).1 h_scalar_eq fixes_image_member
  have split_factor : almost_complex_lattice_automorphic.L.parabolic_automorphism_structure L w.1 := d.ww.1.1.1
  have pow_in_set : w.1 *ᵥ d.E = d.E := by rw [← ty.mem.2.1, mulVec_mulVec, d.ww.2.1]
  have h_aeval_eq_map : w.1 *ᵥ d.F = d.F := by rw [← ty.mem.2.2.1, mulVec_mulVec, d.ww.2.1]
  have as_ideal_in_x : Commute w.1 (ad L ℚ_[l] d.E) := by
    show w.1 * ad L ℚ_[l] d.E = ad L ℚ_[l] d.E * w.1
    rw [split_factor d.E, pow_in_set]
  have h_w_eq_ty : Commute w.1 (ad L ℚ_[l] d.F) := by
    show w.1 * ad L ℚ_[l] d.F = ad L ℚ_[l] d.F * w.1
    rw [split_factor d.F, h_aeval_eq_map]
  have hws : Commute w.1 s.1 := by
    rw [h_symmetry_swap]; exact ((commute_exp_truncated as_ideal_in_x 1).mul_right (commute_exp_truncated h_w_eq_ty (-1))).mul_right (commute_exp_truncated as_ideal_in_x 1)
  have h_s_companion : s ∈ monotone_sub {δ.1, w.1} := by
    obtain ⟨h1, h2⟩ := hsδ
    have h_coeff_eq_15 : (s : sq_matrix n ℚ_[l]) ∈ Submonoid.centralizer {δ.1} := h1
    have h2' : ((s⁻¹ : GL (Fin n) ℚ_[l]) : sq_matrix n ℚ_[l]) ∈ Submonoid.centralizer {δ.1} := h2
    refine ⟨show (s : sq_matrix n ℚ_[l]) ∈ Submonoid.centralizer {δ.1, w.1} from
      Submonoid.mem_centralizer_iff.2 fun g hg => ?_,
      show ((s⁻¹ : GL (Fin n) ℚ_[l]) : sq_matrix n ℚ_[l]) ∈ Submonoid.centralizer {δ.1, w.1} from
      Submonoid.mem_centralizer_iff.2 fun g hg => ?_⟩
    · rcases hg with rfl | rfl
      · exact Submonoid.mem_centralizer_iff.1 h_coeff_eq_15 _ (Set.mem_singleton _)
      · exact hws.eq
    · rcases hg with rfl | rfl
      · exact Submonoid.mem_centralizer_iff.1 h2' _ (Set.mem_singleton _)
      · exact hws.units_inv_right.eq
  refine ⟨first_component_8, s, ⟨hsG, h_s_companion⟩, ?_⟩
  rw [d.tt.2.1 hB, mul_inv_eq_iff_eq_mul, eq_inv_mul_iff_mul_eq]
  refine Units.ext ?_
  simp only [Units.val_mul]
  refine eq_on_weight_components hZ2 fun i _ y hy => ?_
  rw [← mulVec_mulVec, ← mulVec_mulVec, d.tt.2.2 i y hy, mulVec_smul, mulVec_smul, d.tt.2.2 (-i) _ (theta_series_eq hy),
    smul_smul, ← _root_.zpow_add₀ hl, show (a : ℤ) * i + a * -i = 0 by ring, _root_.zpow_zero, one_smul]

theorem main_result_instance_two (surjectivity_onto_X : unipotent_surjection_statement) : inversion_conjugacy := main_result_instance_one surjectivity_onto_X

end almost_complex_lattice_automorphic.weight_decomposition_proximity
