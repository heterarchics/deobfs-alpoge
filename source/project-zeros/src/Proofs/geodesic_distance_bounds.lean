module

public import Proofs.flat_convexity_interpolation

@[expose] public section

open Finset Filter Topology

namespace entropy_decomposition_determinant

namespace germ_geodesic_isometry
variable {P : Type}

theorem dist_zero_implies_equal (F : valuation_class_entropy_decomposition_determinant_3 P) {x y : P} (h : F.d x y = 0) (w : P) : F.d x w = F.d y w := by
  linarith [F.distance_triangle_inequality_entropy_valuation_growth x y w, F.distance_triangle_inequality_entropy_valuation_growth y x w, F.distance_symmetric_cone_color_count x y]

theorem dist_zero_left_eq (F : valuation_class_entropy_decomposition_determinant_3 P) {x y : P} (h : F.d x y = 0) (w : P) : F.d w x = F.d w y := by
  rw [F.distance_symmetric_cone_color_count w x, F.distance_symmetric_cone_color_count w y, dist_zero_implies_equal F h]

theorem dist_sq_le_implies_le (F : valuation_class_entropy_decomposition_determinant_3 P) {x y : P} {b : ℝ} (hb : 0 ≤ b) (h : F.d x y ^ 2 ≤ b ^ 2) :
    F.d x y ≤ b :=
  (pow_le_pow_iff_left₀ (F.d_is_nonneg x y) hb two_ne_zero).1 h

theorem convex_combination_triangle_ineq_germ_geodesic_isometry_3 (F : valuation_class_entropy_decomposition_determinant_3 P) {x v c : P} {r : ℝ} (hr : r ∈ Set.Icc (0 : ℝ) 1)
    (h₁ : F.d x c = r * F.d x v)
    (h₂ : F.d c v = (1 - r) * F.d x v) (z : P) : F.d c z ≤ (1 - r) * F.d x z + r * F.d v z := by
  have h1 := F.distance_triangle_inequality_entropy_valuation_growth x v z
  have h2 := F.distance_triangle_inequality_entropy_valuation_growth v x z
  have hab : (F.d x z - F.d v z) ^ 2 ≤ F.d x v ^ 2 := by
    nlinarith [F.distance_symmetric_cone_color_count v x, F.d_is_nonneg x v]
  have hr' : 0 ≤ 1 - r := sub_nonneg.2 hr.2
  refine dist_sq_le_implies_le F (by nlinarith [F.d_is_nonneg x z, F.d_is_nonneg v z, hr.1]) ?_
  nlinarith [F.count_ones hr h₁ h₂ z, mul_nonneg (mul_nonneg hr.1 hr') (sub_nonneg.2 hab)]

variable (G : convex_space P)

theorem interior_point_dist_from_p (p q : P) {r : ℝ} (hr : r ∈ Set.Icc (0 : ℝ) 1) :
    G.d p (G.convex_comb_preserved p q r) = r * G.d p q :=
  (G.d_convex_comb p q r hr).1

theorem interior_point_dist_to_q (p q : P) {r : ℝ} (hr : r ∈ Set.Icc (0 : ℝ) 1) :
    G.d (G.convex_comb_preserved p q r) q = (1 - r) * G.d p q :=
  (G.d_convex_comb p q r hr).2

theorem geodesic_zero_endpoint (p q : P) : G.d (G.convex_comb_preserved p q 0) p = 0 := by
  rw [G.distance_symmetric_cone_color_count, interior_point_dist_from_p G p q ⟨le_rfl, zero_le_one⟩, zero_mul]

theorem interior_point_squared_triangle (p q : P) {r : ℝ} (hr : r ∈ Set.Icc (0 : ℝ) 1) (z : P) :
    G.d (G.convex_comb_preserved p q r) z ^ 2 ≤
      (1 - r) * G.d p z ^ 2 + r * G.d q z ^ 2 - r * (1 - r) * G.d p q ^ 2 :=
  G.count_ones hr (interior_point_dist_from_p G p q hr) (interior_point_dist_to_q G p q hr) z

theorem geodesic_point_on_segment {p q c : P} {r : ℝ} (hr : r ∈ Set.Icc (0 : ℝ) 1)
    (h₁ : G.d p c ≤ r * G.d p q)
    (h₂ : G.d c q ≤ (1 - r) * G.d p q) : G.d c (G.convex_comb_preserved p q r) = 0 := by
  have hr' : 0 ≤ 1 - r := sub_nonneg.2 hr.2
  have s₁ := pow_le_pow_left₀ (G.d_is_nonneg p c) h₁ 2
  have s₂ := pow_le_pow_left₀ (G.d_is_nonneg c q) h₂ 2
  have h := interior_point_squared_triangle G p q hr c
  rw [G.distance_symmetric_cone_color_count q c] at h
  rw [G.distance_symmetric_cone_color_count]
  nlinarith [mul_le_mul_of_nonneg_left s₁ hr', mul_le_mul_of_nonneg_left s₂ hr.1,
    G.d_is_nonneg (G.convex_comb_preserved p q r) c]

theorem geodesic_distance_formula_germ_geodesic_isometry (p q : P) {r s : ℝ} (hr : r ∈ Set.Icc (0 : ℝ) 1)
    (hs : s ∈ Set.Icc (0 : ℝ) 1) :
    G.d (G.convex_comb_preserved p q r) (G.convex_comb_preserved p q s) = |r - s| * G.d p q := by
  have h := interior_point_squared_triangle G p q hr (G.convex_comb_preserved p q s)
  rw [interior_point_dist_from_p G p q hs, G.distance_symmetric_cone_color_count q, interior_point_dist_to_q G p q hs] at h
  refine le_antisymm (dist_sq_le_implies_le _ (mul_nonneg (abs_nonneg _) (G.d_is_nonneg p q)) ?_) ?_
  · rw [mul_pow, sq_abs]
    linarith
  · rw [← abs_of_nonneg (G.d_is_nonneg p q), ← abs_mul, sub_mul,
      ← interior_point_dist_from_p G p q hr, ← interior_point_dist_from_p G p q hs]
    have := G.distance_triangle_inequality_entropy_valuation_growth p (G.convex_comb_preserved p q s) (G.convex_comb_preserved p q r)
    have := G.distance_triangle_inequality_entropy_valuation_growth p (G.convex_comb_preserved p q r) (G.convex_comb_preserved p q s)
    have := G.distance_symmetric_cone_color_count (G.convex_comb_preserved p q s) (G.convex_comb_preserved p q r)
    exact abs_sub_le_iff.2 ⟨by linarith, by linarith⟩

theorem geodesic_lipschitz_in_q (p q q' : P) {r : ℝ} (hr : r ∈ Set.Icc (0 : ℝ) 1) :
    G.d (G.convex_comb_preserved p q r) (G.convex_comb_preserved p q' r) ≤ r * G.d q q' := by
  have h₁ := interior_point_squared_triangle G p q hr (G.convex_comb_preserved p q' r)
  have h₂ := interior_point_squared_triangle G p q' hr q
  rw [interior_point_dist_from_p G p q' hr, G.distance_symmetric_cone_color_count q] at h₁
  rw [G.distance_symmetric_cone_color_count q' q] at h₂
  refine dist_sq_le_implies_le _ (mul_nonneg hr.1 (G.d_is_nonneg q q')) ?_
  nlinarith [mul_le_mul_of_nonneg_left h₂ hr.1]

theorem geodesic_lipschitz_in_p (p p' q : P) {r : ℝ} (hr : r ∈ Set.Icc (0 : ℝ) 1) :
    G.d (G.convex_comb_preserved p q r) (G.convex_comb_preserved p' q r) ≤ (1 - r) * G.d p p' := by
  have hr' : 0 ≤ 1 - r := sub_nonneg.2 hr.2
  have h₁ := interior_point_squared_triangle G p q hr (G.convex_comb_preserved p' q r)
  have h₂ := interior_point_squared_triangle G p' q hr p
  rw [G.distance_symmetric_cone_color_count q, interior_point_dist_to_q G p' q hr, G.distance_symmetric_cone_color_count p] at h₁
  rw [G.distance_symmetric_cone_color_count p' p, G.distance_symmetric_cone_color_count q p] at h₂
  refine dist_sq_le_implies_le _ (mul_nonneg hr' (G.d_is_nonneg p p')) ?_
  nlinarith [mul_le_mul_of_nonneg_left h₂ hr']

theorem geodesic_lipschitz_both (p q p' q' : P) {r : ℝ} (hr : r ∈ Set.Icc (0 : ℝ) 1) :
    G.d (G.convex_comb_preserved p q r) (G.convex_comb_preserved p' q' r) ≤ (1 - r) * G.d p p' + r * G.d q q' := by
  linarith [G.distance_triangle_inequality_entropy_valuation_growth (G.convex_comb_preserved p q r) (G.convex_comb_preserved p q' r) (G.convex_comb_preserved p' q' r), geodesic_lipschitz_in_q G p q q' hr,
    geodesic_lipschitz_in_p G p p' q' hr]

theorem geodesic_distance_convexity (a b q : P) :
    ConvexOn ℝ (Set.Icc (0 : ℝ) 1) fun s => G.d q (G.convex_comb_preserved a b s) := by
  refine ⟨convex_Icc 0 1, fun x hx y hy α β hα hβ hαβ => ?_⟩
  have ht := convex_Icc (0 : ℝ) 1 hx hy hα hβ hαβ
  simp only [smul_eq_mul] at ht ⊢
  obtain rfl : α = 1 - β := by linarith
  have h := convex_combination_triangle_ineq_germ_geodesic_isometry_3 G.tovaluation_class_entropy_decomposition_determinant_3 (x := G.convex_comb_preserved a b x) (v := G.convex_comb_preserved a b y)
    (c := G.convex_comb_preserved a b ((1 - β) * x + β * y)) ⟨hβ, by linarith⟩ ?_ ?_ q
  · rwa [G.distance_symmetric_cone_color_count q, G.distance_symmetric_cone_color_count q, G.distance_symmetric_cone_color_count q]
  · rw [geodesic_distance_formula_germ_geodesic_isometry G a b hx ht, geodesic_distance_formula_germ_geodesic_isometry G a b hx hy,
      show x - ((1 - β) * x + β * y) = β * (x - y) by ring, abs_mul, abs_of_nonneg hβ, mul_assoc]
  · rw [geodesic_distance_formula_germ_geodesic_isometry G a b ht hy, geodesic_distance_formula_germ_geodesic_isometry G a b hx hy,
      show (1 - β) * x + β * y - y = (1 - β) * (x - y) by ring, abs_mul, abs_of_nonneg hα,
      mul_assoc]

theorem geodesic_distance_differentiable_germ_geodesic_isometry_3 (a b q : P) {r₀ r₁ : ℝ} (h0 : 0 ≤ r₀) (h : r₀ < r₁)
    (h1 : r₁ ≤ 1) :
    ∃ r ∈ Set.Ioo r₀ r₁, DifferentiableAt ℝ (fun s => G.d q (G.convex_comb_preserved a b s)) r := by
  have hI : Set.Ioo r₀ r₁ ⊆ Set.Icc (0 : ℝ) 1 := fun s hs => ⟨h0.trans hs.1.le, hs.2.le.trans h1⟩
  have hL : LipschitzOnWith ⟨G.d a b, G.d_is_nonneg a b⟩ (fun s => G.d q (G.convex_comb_preserved a b s))
      (Set.Ioo r₀ r₁) := by
    refine LipschitzOnWith.of_dist_le_mul fun s hs t ht => ?_
    rw [Real.dist_eq, Real.dist_eq]
    change _ ≤ G.d a b * |s - t|
    rw [mul_comm, ← geodesic_distance_formula_germ_geodesic_isometry G a b (hI hs) (hI ht)]
    have := G.distance_triangle_inequality_entropy_valuation_growth q (G.convex_comb_preserved a b t) (G.convex_comb_preserved a b s)
    have := G.distance_triangle_inequality_entropy_valuation_growth q (G.convex_comb_preserved a b s) (G.convex_comb_preserved a b t)
    have := G.distance_symmetric_cone_color_count (G.convex_comb_preserved a b t) (G.convex_comb_preserved a b s)
    exact abs_sub_le_iff.2 ⟨by linarith, by linarith⟩
  obtain ⟨r, hr, hd⟩ := MeasureTheory.Measure.exists_mem_of_measure_ne_zero_of_ae
    (by simp [h] : MeasureTheory.volume (Set.Ioo r₀ r₁) ≠ 0)
    ((MeasureTheory.ae_restrict_iff' measurableSet_Ioo).2 hL.ae_differentiableWithinAt_of_mem_real)
  exact ⟨r, hr, hd.differentiableAt (isOpen_Ioo.mem_nhds hr)⟩

end germ_geodesic_isometry

end entropy_decomposition_determinant
