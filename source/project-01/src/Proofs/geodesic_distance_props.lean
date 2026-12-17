module

public import Proofs.flat_convexity_approximation

@[expose] public section

open Finset Filter Topology

namespace entropy_decomposition_determinant

namespace germ_geodesic_isometry
variable {P : Type}

theorem dist_zero_right_eq (F : valuation_class_entropy_decomposition_determinant_2 P) {x y : P} (h : F.d x y = 0) (w : P) : F.d x w = F.d y w := by
  have h1 := F.d_triangle_ineq x y w
  have h2 := F.d_triangle_ineq y x w
  rw [F.d_symm y x] at h2
  linarith

theorem dist_zero_left_eq (F : valuation_class_entropy_decomposition_determinant_2 P) {x y : P} (h : F.d x y = 0) (w : P) : F.d w x = F.d w y := by
  rw [F.d_symm w x, F.d_symm w y, dist_zero_right_eq F h]

theorem dist_sq_nonneg_implies_zero (F : valuation_class_entropy_decomposition_determinant_2 P) {x y : P} (h : F.d x y ^ 2 ≤ 0) : F.d x y = 0 :=
  pow_eq_zero_iff two_ne_zero |>.1 (le_antisymm h (sq_nonneg _))

theorem dist_le_of_sq_le_germ_geodesic_isometry (F : valuation_class_entropy_decomposition_determinant_2 P) {x y : P} {b : ℝ} (hb : 0 ≤ b) (h : F.d x y ^ 2 ≤ b ^ 2) : F.d x y ≤ b :=
  (pow_le_pow_iff_left₀ (F.d_nonneg_cone_color_count x y) hb two_ne_zero).1 h

theorem convex_combination_triangle_ineq_germ_geodesic_isometry_2 (F : valuation_class_entropy_decomposition_determinant_2 P) {x v c : P} {r : ℝ} (hr : r ∈ Set.Icc (0 : ℝ) 1) (h₁ : F.d x c = r * F.d x v)
    (h₂ : F.d c v = (1 - r) * F.d x v) (z : P) : F.d c z ≤ (1 - r) * F.d x z + r * F.d v z := by
  have h0 : 0 ≤ 1 - r := sub_nonneg.2 hr.2
  have derivation_valuation_transfer_from_hypotheses := F.count_ones hr h₁ h₂ z
  have t1 := F.d_triangle_ineq x v z
  have t2 := F.d_triangle_ineq v x z
  rw [F.d_symm v x] at t2
  have hsq : (F.d x z - F.d v z) ^ 2 ≤ F.d x v ^ 2 := sq_le_sq' (by linarith) (by linarith)
  have hmul := mul_le_mul_of_nonneg_left hsq (mul_nonneg hr.1 h0)
  refine dist_le_of_sq_le_germ_geodesic_isometry F (add_nonneg (mul_nonneg h0 (F.d_nonneg_cone_color_count ..)) (mul_nonneg hr.1 (F.d_nonneg_cone_color_count ..))) ?_
  nlinarith

variable (G : convex_space P)

theorem geodesic_left_distance (p q : P) {r : ℝ} (hr : r ∈ Set.Icc (0 : ℝ) 1) : G.d p (G.holds_commutation_under_algebra_map p q r) = r * G.d p q :=
  (G.d_convex_comb p q r hr).1

theorem geodesic_right_distance (p q : P) {r : ℝ} (hr : r ∈ Set.Icc (0 : ℝ) 1) : G.d (G.holds_commutation_under_algebra_map p q r) q = (1 - r) * G.d p q :=
  (G.d_convex_comb p q r hr).2

theorem geodesic_at_zero (p q : P) : G.d (G.holds_commutation_under_algebra_map p q 0) p = 0 := by
  rw [G.d_symm, geodesic_left_distance G p q ⟨le_rfl, zero_le_one⟩, zero_mul]

theorem geodesic_convexity_inequality_germ_geodesic_isometry (p q : P) {r : ℝ} (hr : r ∈ Set.Icc (0 : ℝ) 1) (z : P) :
    G.d (G.holds_commutation_under_algebra_map p q r) z ^ 2 ≤ (1 - r) * G.d p z ^ 2 + r * G.d q z ^ 2 - r * (1 - r) * G.d p q ^ 2 :=
  G.count_ones hr (geodesic_left_distance G p q hr) (geodesic_right_distance G p q hr) z

theorem geodesic_unique_characterization {p q c : P} {r : ℝ} (hr : r ∈ Set.Icc (0 : ℝ) 1) (h₁ : G.d p c ≤ r * G.d p q)
    (h₂ : G.d c q ≤ (1 - r) * G.d p q) : G.d c (G.holds_commutation_under_algebra_map p q r) = 0 := by
  have h0 : 0 ≤ 1 - r := sub_nonneg.2 hr.2
  have derivation_valuation_transfer_from_hypotheses := geodesic_convexity_inequality_germ_geodesic_isometry G p q hr c
  rw [G.d_symm q c] at derivation_valuation_transfer_from_hypotheses
  have s1 := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (G.d_nonneg_cone_color_count ..) h₁ 2) h0
  have s2 := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (G.d_nonneg_cone_color_count ..) h₂ 2) hr.1
  rw [G.d_symm]
  exact dist_sq_nonneg_implies_zero _ (by nlinarith)

theorem geodesic_param_distance (p q : P) {r s : ℝ} (hr : r ∈ Set.Icc (0 : ℝ) 1) (hs : s ∈ Set.Icc (0 : ℝ) 1) :
    G.d (G.holds_commutation_under_algebra_map p q r) (G.holds_commutation_under_algebra_map p q s) = |r - s| * G.d p q := by
  have hD := G.d_nonneg_cone_color_count p q
  refine le_antisymm (dist_le_of_sq_le_germ_geodesic_isometry _ (mul_nonneg (abs_nonneg _) hD) ?_) ?_
  · have derivation_valuation_transfer_from_hypotheses := geodesic_convexity_inequality_germ_geodesic_isometry G p q hr (G.holds_commutation_under_algebra_map p q s)
    rw [geodesic_left_distance G p q hs, G.d_symm q, geodesic_right_distance G p q hs] at derivation_valuation_transfer_from_hypotheses
    rw [mul_pow, sq_abs]
    linarith
  · have t1 := G.d_triangle_ineq p (G.holds_commutation_under_algebra_map p q r) (G.holds_commutation_under_algebra_map p q s)
    have t2 := G.d_triangle_ineq p (G.holds_commutation_under_algebra_map p q s) (G.holds_commutation_under_algebra_map p q r)
    rw [geodesic_left_distance G p q hs, geodesic_left_distance G p q hr] at t1 t2
    rw [G.d_symm (G.holds_commutation_under_algebra_map p q s)] at t2
    rw [← abs_of_nonneg hD, ← abs_mul, abs_le]
    constructor <;> linarith

theorem geodesic_lipschitz_right (p q q' : P) {r : ℝ} (hr : r ∈ Set.Icc (0 : ℝ) 1) :
    G.d (G.holds_commutation_under_algebra_map p q r) (G.holds_commutation_under_algebra_map p q' r) ≤ r * G.d q q' := by
  have h1 := geodesic_convexity_inequality_germ_geodesic_isometry G p q hr (G.holds_commutation_under_algebra_map p q' r)
  have h2 := mul_le_mul_of_nonneg_left (geodesic_convexity_inequality_germ_geodesic_isometry G p q' hr q) hr.1
  rw [geodesic_left_distance G p q' hr, G.d_symm q] at h1
  rw [G.d_symm q' q] at h2
  exact dist_le_of_sq_le_germ_geodesic_isometry _ (mul_nonneg hr.1 (G.d_nonneg_cone_color_count ..)) (by linarith)

theorem geodesic_lipschitz_left (p p' q : P) {r : ℝ} (hr : r ∈ Set.Icc (0 : ℝ) 1) :
    G.d (G.holds_commutation_under_algebra_map p q r) (G.holds_commutation_under_algebra_map p' q r) ≤ (1 - r) * G.d p p' := by
  have h0 : 0 ≤ 1 - r := sub_nonneg.2 hr.2
  have h1 := geodesic_convexity_inequality_germ_geodesic_isometry G p q hr (G.holds_commutation_under_algebra_map p' q r)
  have h2 := mul_le_mul_of_nonneg_left (geodesic_convexity_inequality_germ_geodesic_isometry G p' q hr p) h0
  rw [G.d_symm q, geodesic_right_distance G p' q hr, G.d_symm p] at h1
  rw [G.d_symm p' p, G.d_symm q p] at h2
  exact dist_le_of_sq_le_germ_geodesic_isometry _ (mul_nonneg h0 (G.d_nonneg_cone_color_count ..)) (by linarith)

theorem geodesic_joint_lipschitz (p q p' q' : P) {r : ℝ} (hr : r ∈ Set.Icc (0 : ℝ) 1) :
    G.d (G.holds_commutation_under_algebra_map p q r) (G.holds_commutation_under_algebra_map p' q' r) ≤ (1 - r) * G.d p p' + r * G.d q q' := by
  have t := G.d_triangle_ineq (G.holds_commutation_under_algebra_map p q r) (G.holds_commutation_under_algebra_map p q' r) (G.holds_commutation_under_algebra_map p' q' r)
  linarith [geodesic_lipschitz_right G p q q' hr, geodesic_lipschitz_left G p p' q' hr]

theorem geodesic_distance_convex_on_germ_geodesic_isometry_2 (a b q : P) : ConvexOn ℝ (Set.Icc (0 : ℝ) 1) fun s => G.d q (G.holds_commutation_under_algebra_map a b s) := by
  refine ⟨convex_Icc 0 1, fun s hs t ht α β hα hβ hsum => ?_⟩
  have hm : α • s + β • t ∈ Set.Icc (0 : ℝ) 1 := convex_Icc 0 1 hs ht hα hβ hsum
  obtain rfl : α = 1 - β := by linarith
  simp only [smul_eq_mul] at hm ⊢
  rw [G.d_symm q, G.d_symm q, G.d_symm q]
  refine convex_combination_triangle_ineq_germ_geodesic_isometry_2 _ ⟨hβ, by linarith⟩ ?_ ?_ q
  · rw [geodesic_param_distance G a b hs hm, geodesic_param_distance G a b hs ht, show s - ((1 - β) * s + β * t) = β * (s - t) by ring,
      abs_mul, abs_of_nonneg hβ, mul_assoc]
  · rw [geodesic_param_distance G a b hm ht, geodesic_param_distance G a b hs ht,
      show (1 - β) * s + β * t - t = (1 - β) * (s - t) by ring, abs_mul, abs_of_nonneg hα, mul_assoc]

theorem geodesic_distance_differentiable_germ_geodesic_isometry_2 (a b q : P) {r₀ r₁ : ℝ} (h0 : 0 ≤ r₀) (h : r₀ < r₁) (h1 : r₁ ≤ 1) :
    ∃ r ∈ Set.Ioo r₀ r₁, DifferentiableAt ℝ (fun s => G.d q (G.holds_commutation_under_algebra_map a b s)) r := by
  have hsub : Set.Ioo r₀ r₁ ⊆ Set.Icc (0 : ℝ) 1 := fun s hs => ⟨h0.trans hs.1.le, hs.2.le.trans h1⟩
  have hlip : LipschitzOnWith ⟨G.d a b, G.d_nonneg_cone_color_count a b⟩ (fun s => G.d q (G.holds_commutation_under_algebra_map a b s)) (Set.Ioo r₀ r₁) := by
    refine LipschitzOnWith.of_dist_le_mul fun s hs t ht => ?_
    have t1 := G.d_triangle_ineq q (G.holds_commutation_under_algebra_map a b s) (G.holds_commutation_under_algebra_map a b t)
    have t2 := G.d_triangle_ineq q (G.holds_commutation_under_algebra_map a b t) (G.holds_commutation_under_algebra_map a b s)
    rw [G.d_symm (G.holds_commutation_under_algebra_map a b t)] at t2
    rw [geodesic_param_distance G a b (hsub hs) (hsub ht), mul_comm] at t1 t2
    rw [Real.dist_eq, Real.dist_eq, abs_le]
    exact ⟨(by linarith : -(G.d a b * |s - t|) ≤ _), (by linarith : _ ≤ G.d a b * |s - t|)⟩
  have hpos : MeasureTheory.volume (Set.Ioo r₀ r₁) ≠ 0 := by simpa using h
  obtain ⟨r, hr, hd⟩ := MeasureTheory.Measure.exists_mem_of_measure_ne_zero_of_ae hpos
    (MeasureTheory.ae_restrict_of_ae hlip.ae_differentiableWithinAt_of_mem_real)
  exact ⟨r, hr, (hd hr).differentiableAt (Ioo_mem_nhds hr.1 hr.2)⟩

end germ_geodesic_isometry

end entropy_decomposition_determinant
