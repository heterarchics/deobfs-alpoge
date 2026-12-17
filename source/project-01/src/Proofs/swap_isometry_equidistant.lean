module

public import Proofs.equivariant_matroid_morphism

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace entropy_decomposition_determinant.probabilistic_independence_bounds
open normed_smul_metric_space katet_metric_space

section Cone
variable {X Y : Type*} [MetricSpace X] [normed_smul_metric_space X] [katet_metric_space X] [MetricSpace Y] [normed_smul_metric_space Y] [katet_metric_space Y]
def swap_isometry_property (x : ℕ → X) : Prop :=
  ∀ i j, ∃ f : X → X, Isometry f ∧ (∀ (c : ℝ≥0) y, f (c • y) = c • f y) ∧ ∀ n, f (x n) = x (Equiv.swap i j n)
def transcendence_basis_from_generic (x : ℕ → X) : X := haveI : Nonempty X := ⟨0⟩; limUnder atTop (iterative_convex_combination x)
def partial_swap_sum (x : ℕ → X) : ℕ → X
  | 0 => 0
  | n + 1 => partial_swap_sum x n ⊞₂ x n
theorem partial_swap_sum_eq_alt (x : ℕ → X) (n : ℕ) : partial_swap_sum x n = partial_sum_in_set x n := by
  induction n with
  | zero => rfl
  | succ n ih => rw [partial_swap_sum, partial_sum_in_set, ih]
theorem partial_swap_sum_succ_formula (x : ℕ → X) (n : ℕ) : partial_swap_sum x (n + 1) = ((n : ℝ≥0) + 1) • iterative_convex_combination x n := by
  rw [cvg_seq_eq_scaled_cesaro, partial_swap_sum_eq_alt, smul_smul, mul_inv_cancel₀ (by positivity), one_smul]
theorem partial_swap_sum_norm_bound (x : ℕ → X) (n : ℕ) (ξ : X) : ∑ i ∈ Finset.range n, inner_product_def (x i) ξ ≤ inner_product_def (partial_swap_sum x n) ξ := by
  simpa only [partial_swap_sum_eq_alt, dist_symm_normed_cone_structure ξ] using norm_partial_sum_le_total ξ x n
variable {x : ℕ → X}

private structure equidistant_point_structure (x : ℕ → X) (p : X) : Prop where
  dist_eq : ∀ i, dist p (x i) = dist p (x 0)
  var : ∀ y r, (∀ᶠ i in atTop, dist y (x i) ≤ r) → dist y p ^ 2 + dist p (x 0) ^ 2 ≤ r ^ 2

omit [katet_metric_space X] in
private theorem homogeneous_isometry_fixes_zero {f : X → X} (hs : ∀ (c : ℝ≥0) y, f (c • y) = c • f y) : f 0 = 0 := by
  simpa using hs 0 0

omit [katet_metric_space X] in
theorem swap_isometry_property.F_variance_equals_norm (h : swap_isometry_property x) (i : ℕ) : hermitian_norm (x i) = hermitian_norm (x 0) := by
  obtain ⟨f, hf, hs, hx⟩ := h 0 i
  rw [hermitian_norm, hermitian_norm, ← hf.dist_eq (x 0), hx, homogeneous_isometry_fixes_zero hs, Equiv.swap_apply_left]

omit [normed_smul_metric_space X] [katet_metric_space X] in
private theorem swap_fixed_point_equidistant {f : X → X} (hf : Isometry f) {i j : ℕ} (hx : ∀ n, f (x n) = x (Equiv.swap i j n))
    {y : X} (hy : f y = y) : dist y (x i) = dist y (x j) := by
  rw [← hf.dist_eq y, hy, hx, Equiv.swap_apply_left]

private def d_minus (x : ℕ → X) (n : ℕ) : X :=
  haveI : Nonempty X := ⟨0⟩; choice_function_from_family (Finset.range (n + 1)) (fun _ => 1 / ((n : ℝ) + 1)) x

private theorem uniform_weights_sum_to_one_probabilistic_independence_bounds (n : ℕ) : ∑ _i ∈ Finset.range (n + 1), 1 / ((n : ℝ) + 1) = 1 := by
  rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, Nat.cast_succ, mul_one_div_cancel (by positivity)]

private theorem swap_isometry_property.centroid_eq_dist_to_first (h : swap_isometry_property x) {n i : ℕ} (hi : i ≤ n) :
    dist (d_minus x n) (x i) = dist (d_minus x n) (x 0) := by
  have : Nonempty X := ⟨0⟩
  obtain ⟨f, hf, -, hx⟩ := h i 0
  refine swap_fixed_point_equidistant hf hx ?_
  have pos : ∀ k ∈ Finset.range (n + 1), 0 ≤ 1 / ((n : ℝ) + 1) := fun _ _ => by positivity
  rw [d_minus, isometry_commutes_barycenter _ _ _ pos (uniform_weights_sum_to_one_probabilistic_independence_bounds n) hf]
  simp only [hx]
  refine barycenter_reindex _ _ _ pos (uniform_weights_sum_to_one_probabilistic_independence_bounds n) _ (Equiv.swap i 0) fun k => ?_
  rw [Equiv.swap_apply_def]
  split_ifs <;> simp only [Finset.mem_range] <;> omega

private theorem swap_isometry_property.centroid_squared_distance_bound (h : swap_isometry_property x) (n : ℕ) (y : X) : dist y (d_minus x n) ^ 2 + dist (d_minus x n) (x 0) ^ 2 ≤
    1 / ((n : ℝ) + 1) * ∑ i ∈ Finset.range (n + 1), dist y (x i) ^ 2 := by
  have : Nonempty X := ⟨0⟩
  have var : dist y (d_minus x n) ^ 2 + ∑ i ∈ Finset.range (n + 1), 1 / ((n : ℝ) + 1) * dist (d_minus x n) (x i) ^ 2 ≤ _ :=
    weighted_centroid_distance_inequality _ _ x (fun _ _ => by positivity) (uniform_weights_sum_to_one_probabilistic_independence_bounds n) y
  rw [Finset.sum_congr rfl fun i hi => by rw [h.centroid_eq_dist_to_first (Nat.lt_succ_iff.1 (Finset.mem_range.1 hi))],
    ← Finset.sum_mul, uniform_weights_sum_to_one_probabilistic_independence_bounds, one_mul, ← Finset.mul_sum] at var
  exact var

private theorem swap_isometry_property.centroid_bound_equidistant (h : swap_isometry_property x) (n : ℕ) {y : X} {r : ℝ} (hy : ∀ i ≤ n, dist y (x i) = r) :
    dist y (d_minus x n) ^ 2 + dist (d_minus x n) (x 0) ^ 2 ≤ r ^ 2 := by
  have var := h.centroid_squared_distance_bound n y
  rwa [Finset.sum_congr rfl fun i hi => by rw [hy i (Nat.lt_succ_iff.1 (Finset.mem_range.1 hi))], Finset.mul_sum,
    ← Finset.sum_mul, uniform_weights_sum_to_one_probabilistic_independence_bounds, one_mul] at var

private theorem swap_isometry_property.centroid_is_cauchy (h : swap_isometry_property x) : CauchySeq (d_minus x) := by
  have step : ∀ {n m}, n ≤ m →
      dist (d_minus x m) (d_minus x n) ^ 2 + dist (d_minus x n) (x 0) ^ 2 ≤ dist (d_minus x m) (x 0) ^ 2 :=
    fun hnm => h.centroid_bound_equidistant _ fun i hi => h.centroid_eq_dist_to_first (hi.trans hnm)
  have mono : Monotone fun n => dist (d_minus x n) (x 0) ^ 2 := fun n m hnm => by
    linarith [step hnm, sq_nonneg (dist (d_minus x m) (d_minus x n))]
  have bdd : BddAbove (Set.range fun n => dist (d_minus x n) (x 0) ^ 2) := by
    refine ⟨hermitian_norm (x 0) ^ 2, Set.forall_mem_range.2 fun n => ?_⟩
    have := h.centroid_bound_equidistant n (y := 0) fun i _ => (dist_comm _ _).trans (h.F_variance_equals_norm i)
    linarith [sq_nonneg (dist 0 (d_minus x n))]
  have cauchy_schwarz_pos_def := (tendsto_atTop_ciSup mono bdd).cauchySeq
  rw [Metric.cauchySeq_iff'] at cauchy_schwarz_pos_def ⊢
  intro ε hε
  obtain ⟨N, hN⟩ := cauchy_schwarz_pos_def (ε ^ 2) (by positivity)
  refine ⟨N, fun n hn => lt_of_pow_lt_pow_left₀ 2 hε.le ?_⟩
  linarith [step hn, (abs_lt.1 (hN n hn)).2]

private theorem swap_isometry_property.kernel_nonempty (h : swap_isometry_property x) : ∃ p, equidistant_point_structure x p := by
  obtain ⟨p, hp⟩ := cauchySeq_tendsto_of_complete h.centroid_is_cauchy
  refine ⟨p, fun i => ?_, fun y r hy => ?_⟩
  · refine tendsto_nhds_unique_of_eventuallyEq (hp.dist tendsto_const_nhds) (hp.dist tendsto_const_nhds) ?_
    filter_upwards [eventually_ge_atTop i] with n hn using h.centroid_eq_dist_to_first hn
  · have defect_at_b : Tendsto (fun i => max (dist y (x i) ^ 2) (r ^ 2)) atTop (𝓝 (r ^ 2)) := by
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [hy] with i hi using (max_eq_right (pow_le_pow_left₀ dist_nonneg hi 2)).symm
    refine le_of_tendsto_of_tendsto' (((tendsto_const_nhds.dist hp).pow 2).add ((hp.dist tendsto_const_nhds).pow 2))
      (defect_at_b.cesaro.comp (tendsto_add_atTop_nat 1)) fun n => (h.centroid_squared_distance_bound n y).trans ?_
    rw [Function.comp_apply, Nat.cast_succ, one_div]
    exact mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ => le_max_left _ _) (by positivity)

omit [normed_smul_metric_space X] [katet_metric_space X] in
private theorem equidistant_point_structure.chebyshev_center_uniqueness {p y : X} (hp : equidistant_point_structure x p)
    (hy : ∀ᶠ i in atTop, dist y (x i) ≤ dist p (x 0)) : y = p := by
  have := hp.var y _ hy
  exact dist_eq_zero.1 (pow_eq_zero_iff two_ne_zero |>.1 (le_antisymm (by linarith) (sq_nonneg _)))

omit [normed_smul_metric_space X] [katet_metric_space X] in
private theorem equidistant_point_structure.greedy_fix {p : X} (hp : equidistant_point_structure x p) {f : X → X} (hf : Isometry f)
    (hx : ∀ᶠ i in atTop, f (x i) = x i) : f p = p := by
  refine hp.chebyshev_center_uniqueness ?_
  filter_upwards [hx] with i hi
  rw [← hi, hf.dist_eq, hp.dist_eq]

private theorem swap_eventually_identity_probabilistic_independence_bounds_2 (i j : ℕ) : ∀ᶠ n in atTop, Equiv.swap i j n = n := by
  filter_upwards [eventually_gt_atTop i, eventually_gt_atTop j] with n hi hj
  exact Equiv.swap_apply_of_ne_of_ne hi.ne' hj.ne'

omit [katet_metric_space X] in
private theorem equidistant_point_structure.chebyshev_center_swap_inequality {p y : X} (hp : equidistant_point_structure x p) (h : swap_isometry_property x) {i : ℕ}
    (hy : ∀ᶠ j in atTop, ∀ f : X → X, Isometry f → (∀ (c : ℝ≥0) y, f (c • y) = c • f y) →
      (∀ n, f (x n) = x (Equiv.swap j i n)) → f y = y) :
    dist y p ^ 2 + dist p (x i) ^ 2 ≤ dist y (x i) ^ 2 := by
  rw [hp.dist_eq i]
  refine hp.var y _ (hy.mono fun j hj => ?_)
  obtain ⟨f, hf, hs, hx⟩ := h j i
  exact (swap_fixed_point_equidistant hf hx (hj f hf hs hx)).le

private theorem equidistant_point_structure.canonical_approx_convergence_bound {p : X} (hp : equidistant_point_structure x p) (h : swap_isometry_property x) (n : ℕ) :
    dist (iterative_convex_combination x n) p ^ 2 ≤ dist p (x 0) ^ 2 / (n + 1) := by
  refine iterative_map_distance_decay n (fun i _ => ((dist_comm _ _).trans (hp.dist_eq i)).le) fun i _ => hp.chebyshev_center_swap_inequality h ?_
  filter_upwards [eventually_gt_atTop i] with j hj f hf _ hx
  refine eq_of_dist_eq_zero (le_antisymm ?_ dist_nonneg)
  rw [iterative_map_commutes_with_isometry hf]
  refine iterative_map_lipschitz i fun k hk => ?_
  rw [hx, Equiv.swap_apply_of_ne_of_ne (by omega) (by omega), dist_self]

private theorem equidistant_point_structure.density_is_limit {p : X} (hp : equidistant_point_structure x p) (h : swap_isometry_property x) : Tendsto (iterative_convex_combination x) atTop (𝓝 p) := by
  have error_bound_expression_approximation_error_bounds_3_3 : Tendsto (fun n : ℕ => √(dist p (x 0) ^ 2 / (n + 1))) atTop (𝓝 0) := by
    simpa only [mul_one_div, mul_zero, Real.sqrt_zero] using
      (tendsto_one_div_add_atTop_nhds_zero_nat.const_mul (dist p (x 0) ^ 2)).sqrt
  exact tendsto_iff_dist_tendsto_zero.2
    (squeeze_zero (fun _ => dist_nonneg) (fun n => Real.le_sqrt_of_sq_le (hp.canonical_approx_convergence_bound h n)) error_bound_expression_approximation_error_bounds_3_3)

private theorem swap_isometry_property.chebyshev_center_exists_for (h : swap_isometry_property x) : equidistant_point_structure x (transcendence_basis_from_generic x) := by
  obtain ⟨p, hp⟩ := h.kernel_nonempty
  rwa [transcendence_basis_from_generic, (hp.density_is_limit h).limUnder_eq]

theorem swap_isometry_property.canonical_approx_convergence_bound (h : swap_isometry_property x) (n : ℕ) :
    dist (iterative_convex_combination x n) (transcendence_basis_from_generic x) ^ 2 ≤ dist (x 0) (transcendence_basis_from_generic x) ^ 2 / (n + 1) := by
  rw [dist_comm (x 0)]
  exact h.chebyshev_center_exists_for.canonical_approx_convergence_bound h n
theorem swap_isometry_property.density_is_limit (h : swap_isometry_property x) : Tendsto (iterative_convex_combination x) atTop (𝓝 (transcendence_basis_from_generic x)) := h.chebyshev_center_exists_for.density_is_limit h
theorem swap_isometry_property.canonical_center_isometry_fixed (h : swap_isometry_property x) {f : X → X} (hf : Isometry f) (hx : ∀ᶠ i in atTop, f (x i) = x i) :
    f (transcendence_basis_from_generic x) = transcendence_basis_from_generic x := h.chebyshev_center_exists_for.greedy_fix hf hx
theorem swap_isometry_property.canonical_center_swap_fixed (h : swap_isometry_property x) {f : X → X} (hf : Isometry f) {i j : ℕ}
    (hx : ∀ n, f (x n) = x (Equiv.swap i j n)) : f (transcendence_basis_from_generic x) = transcendence_basis_from_generic x :=
  h.canonical_center_isometry_fixed hf ((swap_eventually_identity_probabilistic_independence_bounds_2 i j).mono fun n hn => by rw [hx, hn])
theorem swap_isometry_property.norm_limit_eq_norm_first_term (h : swap_isometry_property x) (i : ℕ) : inner_product_def (x i) (transcendence_basis_from_generic x) = hermitian_norm (transcendence_basis_from_generic x) ^ 2 := by
  have upper_set : ∀ t : ℝ≥0, dist (t • transcendence_basis_from_generic x) (transcendence_basis_from_generic x) ^ 2 + dist (transcendence_basis_from_generic x) (x i) ^ 2 ≤ dist (t • transcendence_basis_from_generic x) (x i) ^ 2 := fun t =>
    h.chebyshev_center_exists_for.chebyshev_center_swap_inequality h (.of_forall fun j f hf hs hx => by rw [hs, h.canonical_center_swap_fixed hf hx])
  have h₀ := upper_set 0
  have h₂ := upper_set 2
  simp only [dist_sq_formula_geodesic_square_embedding, gauss_valuation_smul, bregman_smul_left, dist_self_eq_norm_sq, dist_symm_normed_cone_structure (transcendence_basis_from_generic x), NNReal.coe_zero, NNReal.coe_ofNat] at h₀ h₂
  linarith
theorem swap_isometry_property.dist_limit_sq_identity (h : swap_isometry_property x) (i : ℕ) : dist (x i) (transcendence_basis_from_generic x) ^ 2 = hermitian_norm (x 0) ^ 2 - hermitian_norm (transcendence_basis_from_generic x) ^ 2 := by
  rw [dist_sq_formula_geodesic_square_embedding, h.norm_limit_eq_norm_first_term, h.F_variance_equals_norm]; ring
theorem swap_isometry_property.norm_limit_le_norm_first_term (h : swap_isometry_property x) : hermitian_norm (transcendence_basis_from_generic x) ≤ hermitian_norm (x 0) :=
  le_of_sq_le_sq (by linarith [h.dist_limit_sq_identity 0, sq_nonneg (dist (x 0) (transcendence_basis_from_generic x))]) (sup_det_nonneg _)
theorem swap_isometry_property.limit_in_closed_set (h : swap_isometry_property x) {C : Set X} (hC : closed_convex_nonempty C) (hx : ∀ᶠ i in atTop, x i ∈ C) : transcendence_basis_from_generic x ∈ C := by
  have : proj C (transcendence_basis_from_generic x) = transcendence_basis_from_generic x := by
    refine h.chebyshev_center_exists_for.chebyshev_center_uniqueness (hx.mono fun i hi => ?_)
    have := (proj_lipschitz_one_convex_geometry_busemann hC).dist_le_mul (transcendence_basis_from_generic x) (x i)
    rwa [proj_of_mem_eq_self hC hi, NNReal.coe_one, one_mul, h.chebyshev_center_exists_for.dist_eq] at this
  exact this ▸ proj_mem hC _
theorem closed_halfspace_ball {ξ : X} {t : ℝ} (ne : ∃ z, t ≤ inner_product_def z ξ) : closed_convex_nonempty {z | t ≤ inner_product_def z ξ} := by
  refine ⟨isClosed_le continuous_const (inner_continuous_normed_cone_structure_2.comp (Continuous.prodMk_left ξ)), fun y hy z hz s hs => ?_, ne⟩
  have := bregman_is_convex_function ξ y z s hs
  simp only [Set.mem_ofPred_eq, dist_symm_normed_cone_structure _ ξ] at hy hz ⊢
  nlinarith [hs.1, hs.2]
theorem swap_isometry_property.limit_preserves_ball_bound (h : swap_isometry_property x) {ξ : X} {t : ℝ} (ht : ∀ᶠ i in atTop, t ≤ inner_product_def (x i) ξ) : t ≤ inner_product_def (transcendence_basis_from_generic x) ξ :=
  h.limit_in_closed_set (closed_halfspace_ball (ht.exists.elim fun i hi => ⟨x i, hi⟩)) ht
theorem swap_isometry_property.subsequence_limit_invariant (h : swap_isometry_property x) (ι : ℕ ↪ ℕ) : swap_isometry_property (x ∘ ι) ∧ transcendence_basis_from_generic (x ∘ ι) = transcendence_basis_from_generic x := by
  have h' : swap_isometry_property (x ∘ ι) := fun i j => (h (ι i) (ι j)).imp fun f ⟨hf, hs, hx⟩ =>
    ⟨hf, hs, fun n => by rw [Function.comp_apply, hx, ι.injective.swap_apply, Function.comp_apply]⟩
  have const : ∀ i, dist (transcendence_basis_from_generic (x ∘ ι)) (x i) = dist (transcendence_basis_from_generic (x ∘ ι)) (x (ι 0)) := fun i => by
    obtain ⟨f, hf, -, hx⟩ := h i (ι 0)
    refine swap_fixed_point_equidistant hf hx (h'.canonical_center_isometry_fixed hf ?_)
    filter_upwards [ι.injective.nat_tendsto_atTop.eventually (swap_eventually_identity_probabilistic_independence_bounds_2 i (ι 0))] with n hn
    rw [Function.comp_apply, hx, hn]
  refine ⟨h', h.chebyshev_center_exists_for.chebyshev_center_uniqueness (.of_forall fun i => ?_)⟩
  have := h'.chebyshev_center_exists_for.var (transcendence_basis_from_generic x) _ (.of_forall fun k => (h.chebyshev_center_exists_for.dist_eq (ι k)).le)
  rw [const]
  exact le_of_sq_le_sq (le_trans (le_add_of_nonneg_left (sq_nonneg _)) this) dist_nonneg
theorem swap_isometry_property.isometry_commutes_with_limit (h : swap_isometry_property x) {f : X → Y} (hf : Isometry f) : f (transcendence_basis_from_generic x) = transcendence_basis_from_generic (f ∘ x) := by
  have lim : Tendsto (iterative_convex_combination (f ∘ x)) atTop (𝓝 (f (transcendence_basis_from_generic x))) :=
    ((hf.continuous.tendsto _).comp h.density_is_limit).congr fun n => iterative_map_commutes_with_isometry hf x n
  exact lim.limUnder_eq.symm
theorem sublinear_norm_implies_nonpositive {ξ : X} {C t : ℝ} (h : ∀ n, hermitian_norm (partial_swap_sum x n) ^ 2 ≤ C * n) (ht : ∀ i, t ≤ inner_product_def (x i) ξ) :
    t ≤ 0 := by
  refine le_of_not_gt fun pos => ?_
  obtain ⟨n, hn⟩ := exists_nat_gt (max (C * hermitian_norm ξ ^ 2 / t ^ 2) 0)
  have n0 : (0 : ℝ) < n := (le_max_right _ _).trans_lt hn
  have sigma_tendsto_at_top : C * hermitian_norm ξ ^ 2 < n * t ^ 2 := (div_lt_iff₀ (by positivity)).1 ((le_max_left _ _).trans_lt hn)
  have low : n * t ≤ hermitian_norm (partial_swap_sum x n) * hermitian_norm ξ := by
    have := Finset.card_nsmul_le_sum (Finset.range n) _ t fun i _ => ht i
    rw [Finset.card_range, nsmul_eq_mul] at this
    exact this.trans ((partial_swap_sum_norm_bound x n ξ).trans ((le_abs_self _).trans (inner_le_norm_mul_norm_normed_cone_structure_2 _ _)))
  have sq := pow_le_pow_left₀ (by positivity) low 2
  have := mul_le_mul_of_nonneg_right (h n) (sq_nonneg (hermitian_norm ξ))
  nlinarith [mul_lt_mul_of_pos_left sigma_tendsto_at_top n0]

private theorem swap_isometry_property.scaled_limit_addition (h : swap_isometry_property x) (r : ℝ≥0) :
    swap_isometry_property (fun i => r • transcendence_basis_from_generic x ⊞₂ x i) ∧ transcendence_basis_from_generic (fun i => r • transcendence_basis_from_generic x ⊞₂ x i) = (r + 1) • transcendence_basis_from_generic x := by
  have h' : swap_isometry_property fun i => r • transcendence_basis_from_generic x ⊞₂ x i := fun i j => (h i j).imp fun f ⟨hf, hs, hx⟩ =>
    ⟨hf, hs, fun n => by rw [isometry_preserves_midpoint hf.lipschitzWith hs (hf.dist_eq _ _), hs, h.canonical_center_swap_fixed hf hx, hx]⟩
  refine ⟨h', ?_⟩
  obtain ⟨q, hq⟩ : ∃ q, q = transcendence_basis_from_generic fun i => r • transcendence_basis_from_generic x ⊞₂ x i := ⟨_, rfl⟩
  have split : ∀ y : X, (r + 1) • y = r • y ⊞₂ y := fun y => by rw [← midpoint_smul_add, one_smul]
  have of_target : ∀ i, dist q (r • transcendence_basis_from_generic x ⊞₂ x i) ≤ dist (transcendence_basis_from_generic x) (x 0) := fun i => by
    have := h'.chebyshev_center_exists_for.var ((r + 1) • transcendence_basis_from_generic x) (dist (transcendence_basis_from_generic x) (x 0)) (.of_forall fun k => by
      simpa only [split, dist_self, zero_add, h.chebyshev_center_exists_for.dist_eq k] using shift_isometry (r • transcendence_basis_from_generic x) (transcendence_basis_from_generic x) (r • transcendence_basis_from_generic x) (x k))
    rw [← h'.chebyshev_center_exists_for.dist_eq i, ← hq] at this
    exact le_of_sq_le_sq (le_trans (le_add_of_nonneg_left (sq_nonneg _)) this) dist_nonneg
  have ne : r + 1 ≠ 0 := by positivity
  have back : (r + 1)⁻¹ • q = transcendence_basis_from_generic x := by
    refine h.chebyshev_center_exists_for.chebyshev_center_uniqueness (.of_forall fun i => ?_)
    refine le_of_mul_le_mul_left (a := ((r + 1 : ℝ≥0) : ℝ)) ?_ (by positivity)
    have h₁ := shift_isometry (r • transcendence_basis_from_generic x) (x i) (r • x i) (x i)
    rw [dist_self, normed_smul_metric_space.dist_smul_eq_smul_dist_normed_cone_structure, h.chebyshev_center_exists_for.dist_eq i, ← split] at h₁
    have h₂ := dist_triangle q (r • transcendence_basis_from_generic x ⊞₂ x i) ((r + 1) • x i)
    rw [← normed_smul_metric_space.dist_smul_eq_smul_dist_normed_cone_structure, smul_inv_smul₀ ne]
    push_cast
    linarith [of_target i]
  rw [← hq, ← back, smul_inv_smul₀ ne]

private theorem dist_scaled_addition (b y : X) (r : ℝ≥0) : inner_product_def b (r • b ⊞₂ y) = r * hermitian_norm b ^ 2 + inner_product_def b y := by
  obtain rfl | ne := eq_or_ne r 0
  · simp
  have e : inner_product_def (r • b) (r • b ⊞₂ y) = hermitian_norm (r • b) ^ 2 + inner_product_def (r • b) y := by
    rw [inner_product_def, norm_add_sq_2, dist_self_add_eq_norm]; ring
  rw [bregman_smul_left, bregman_smul_left, gauss_valuation_smul] at e
  exact mul_left_cancel₀ (NNReal.coe_ne_zero.2 ne) (by linarith)

private theorem swap_isometry_property.symmetry_limit_inequality (h : swap_isometry_property x) {n : ℕ} {y : X}
    (hy : ∀ᶠ j in atTop, ∀ f : X → X, Isometry f → (∀ (c : ℝ≥0) y, f (c • y) = c • f y) →
      (∀ k, f (x k) = x (Equiv.swap j n k)) → f y = y) (r : ℝ≥0) :
    hermitian_norm (x n) ^ 2 + hermitian_norm y ^ 2 - 2 * inner_product_def y (transcendence_basis_from_generic x) ≤ dist (r • transcendence_basis_from_generic x ⊞₂ x n) (r • transcendence_basis_from_generic x ⊞₂ y) ^ 2 := by
  obtain ⟨h', e⟩ := h.scaled_limit_addition r
  have le : inner_product_def (r • transcendence_basis_from_generic x ⊞₂ x n) (r • transcendence_basis_from_generic x ⊞₂ y) ≤ inner_product_def ((r + 1) • transcendence_basis_from_generic x) (r • transcendence_basis_from_generic x ⊞₂ y) := by
    refine e ▸ h'.limit_preserves_ball_bound (hy.mono fun j hj => ?_)
    obtain ⟨f, hf, hs, hx⟩ := h j n
    have box : ∀ z, f (r • transcendence_basis_from_generic x ⊞₂ z) = r • transcendence_basis_from_generic x ⊞₂ f z := fun z => by
      rw [isometry_preserves_midpoint hf.lipschitzWith hs (hf.dist_eq _ _), hs, h.canonical_center_swap_fixed hf hx]
    rw [← inner_preserved_by_isometry_normed_cone_structure hf (homogeneous_isometry_fixes_zero hs) (r • transcendence_basis_from_generic x ⊞₂ x j), box, box, hj f hf hs hx, hx, Equiv.swap_apply_left]
  rw [bregman_smul_left, dist_scaled_addition] at le
  rw [dist_sq_formula_geodesic_square_embedding, norm_add_sq_2, norm_add_sq_2, bregman_smul_left, bregman_smul_left, gauss_valuation_smul, dist_symm_normed_cone_structure _ (x n), h.norm_limit_eq_norm_first_term, dist_symm_normed_cone_structure y]
  push_cast at le
  linarith

omit [normed_smul_metric_space X] [normed_smul_metric_space Y] in
private theorem midpoint_1_lipschitz_inequality {c : X → Y} (hc : LipschitzWith 1 c) (u v : X) :
    dist (c (mid u v)) (mid (c u) (c v)) ^ 2 ≤ (dist u v ^ 2 - dist (c u) (c v) ^ 2) / 4 := by
  have pair_of_fin2 : (1 / 2 : ℝ) ∈ Set.Icc (0 : ℝ) 1 := by norm_num
  have h₁ := hc.dist_le_mul (mid u v) u
  have h₂ := hc.dist_le_mul (mid u v) v
  rw [NNReal.coe_one, one_mul, dist_comm (mid u v), mid, geodesic_dist_from_start u v pair_of_fin2] at h₁
  rw [NNReal.coe_one, one_mul, mid, geodesic_dist_to_end u v pair_of_fin2] at h₂
  have h₃ := pow_le_pow_left₀ dist_nonneg h₁ 2
  have h₄ := pow_le_pow_left₀ dist_nonneg h₂ 2
  have := midpoint_distance_inequality_convex_geometry_busemann (c u) (c v) (c (holds_commutation_under_algebra_map u v (1 / 2)))
  rw [mid] at ⊢
  linarith

section sieve_parameter_conditions
variable {n n' y z : X} (o : n ⊞₂ n' = 0) (hy : sieve_parameter_conditions n n' y) (hz : sieve_parameter_conditions n n' z)
include o hy
private theorem collinear_n_n_prime (a : ℝ≥0) : sieve_parameter_conditions n n' (y ⊞₂ a • n) := hy.box o ((zero_mem_congruence_set o).smul a)
private theorem collinear_simplify (a t : ℝ≥0) : y ⊞₂ a • n ⊞₂ (a + t) • n' = y ⊞₂ t • n' := by
  have o' : n' ⊞₂ n = 0 := (add2_comm _ _).trans o
  rw [← (sieve_parameter_conditions.congruence_set_smul_combine o' (collinear_n_n_prime o hy a).symm a t).1, sieve_parameter_conditions.map_gl_mul_inv (dist_zero_scalar_mul o a) (hy.subrelation_scalar_mult a)]
include hz
private theorem collinear_reassociate (a t : ℝ≥0) : (y ⊞₂ a • n) ⊞₂ (z ⊞₂ t • n) = (y ⊞₂ z) ⊞₂ (a + t) • n := by
  rw [← sieve_parameter_conditions.shift_assoc (dist_zero_scalar_mul o t) ((collinear_n_n_prime o hy a).subrelation_scalar_mult t) (hz.subrelation_scalar_mult t), add2_comm _ z,
    ← sieve_parameter_conditions.shift_assoc (dist_zero_scalar_mul o a) (hz.subrelation_scalar_mult a) (hy.subrelation_scalar_mult a), add2_comm z, (sieve_parameter_conditions.congruence_set_smul_combine o (hy.box o hz) a t).1]
end sieve_parameter_conditions

private structure busemann_retraction_structure (c : X → Y) (b : X) (b' : Y) : Prop where
  realized_L_lipschitz : LipschitzWith 1 c
  smul : ∀ (a : ℝ≥0) y, c (a • y) = a • c y
  F_variance_equals_norm : ∀ y, hermitian_norm (c y) = hermitian_norm y
  H_dominates_image : c b ⊞₂ b' = 0
  par : ∀ y, sieve_parameter_conditions (c b) b' (c y)
  up_n_eq_low_iff : ∀ y, inner_product_def (c y) (c b) = inner_product_def y b
  dist_eq : ∀ y z, Tendsto (fun r : ℝ≥0 => dist (r • b ⊞₂ y) (r • b ⊞₂ z)) atTop (𝓝 (dist (c y) (c z)))

namespace busemann_retraction_structure
variable {c : X → Y} {b : X} {b' : Y}
private theorem f_h_orthogonality_nonzero_coeff (hc : busemann_retraction_structure c b b') : b' ⊞₂ c b = 0 := (add2_comm _ _).trans hc.H_dominates_image
private theorem busemann_retraction_commutes_translation (hc : busemann_retraction_structure c b b') (y : X) (r : ℝ≥0) : c (y ⊞₂ r • b) = c y ⊞₂ r • c b := by
  rw [isometry_preserves_midpoint hc.realized_L_lipschitz hc.smul, hc.smul]
  rw [← sq_eq_sq₀ dist_nonneg dist_nonneg, dist_sq_formula_geodesic_square_embedding, dist_sq_formula_geodesic_square_embedding, hc.F_variance_equals_norm, hc.F_variance_equals_norm, hc.smul, bregman_smul_right,
    bregman_smul_right, hc.up_n_eq_low_iff]
private theorem box2_op_continuous (hc : busemann_retraction_structure c b b') (y z : X) : Tendsto (fun r : ℝ≥0 =>
    dist (c ((y ⊞₂ r • b) ⊞₂ (z ⊞₂ r • b))) ((c y ⊞₂ c z) ⊞₂ (r + r) • c b)) atTop (𝓝 0) := by
  have lim : Tendsto (fun r : ℝ≥0 => √(dist (r • b ⊞₂ y) (r • b ⊞₂ z) ^ 2 - dist (c y) (c z) ^ 2)) atTop (𝓝 0) := by
    have := (((hc.dist_eq y z).pow 2).sub_const (dist (c y) (c z) ^ 2)).sqrt
    rwa [_root_.sub_self, Real.sqrt_zero] at this
  refine squeeze_zero (fun _ => dist_nonneg) (fun r => Real.le_sqrt_of_sq_le ?_) lim
  have := midpoint_1_lipschitz_inequality hc.realized_L_lipschitz (y ⊞₂ r • b) (z ⊞₂ r • b)
  rw [hc.busemann_retraction_commutes_translation, hc.busemann_retraction_commutes_translation, sieve_parameter_conditions.shift_isometry (dist_zero_scalar_mul hc.H_dominates_image r) ((hc.par y).subrelation_scalar_mult r) ((hc.par z).subrelation_scalar_mult r)]
    at this
  rw [← collinear_reassociate hc.H_dominates_image (hc.par y) (hc.par z), add2_comm _ y, add2_comm _ z]
  change dist (c ((2 : ℝ≥0) • mid _ _)) ((2 : ℝ≥0) • mid _ _) ^ 2 ≤ _
  rw [hc.smul, normed_smul_metric_space.dist_smul_eq_smul_dist_normed_cone_structure, mul_pow, NNReal.coe_ofNat]
  linarith
private theorem busemann_retraction_closure_closed_under_add (hc : busemann_retraction_structure c b b') {𝒦 : Set X} (hb : ∀ r : ℝ≥0, r • b ∈ 𝒦)
    (box : ∀ y ∈ 𝒦, ∀ z ∈ 𝒦, y ⊞₂ z ∈ 𝒦) {u v : Y}
    (hu : u ∈ closure {w | ∃ y ∈ 𝒦, ∃ t : ℝ≥0, w = c y ⊞₂ t • b'})
    (ratio_le_sum_cross : v ∈ closure {w | ∃ y ∈ 𝒦, ∃ t : ℝ≥0, w = c y ⊞₂ t • b'}) :
    u ⊞₂ v ∈ closure {w | ∃ y ∈ 𝒦, ∃ t : ℝ≥0, w = c y ⊞₂ t • b'} := by
  rw [← closure_closure]
  refine map_mem_closure₂ (f := normed_smul_metric_space.box) infop_continuous hu ratio_le_sum_cross ?_
  rintro _ ⟨y, hy, s, rfl⟩ _ ⟨z, hz, t, rfl⟩
  have lim : Tendsto (fun r : ℝ≥0 => c ((y ⊞₂ r • b) ⊞₂ (z ⊞₂ r • b)) ⊞₂ (r + r + (s + t)) • b') atTop
      (𝓝 ((c y ⊞₂ s • b') ⊞₂ (c z ⊞₂ t • b'))) := by
    refine tendsto_iff_dist_tendsto_zero.2 (squeeze_zero (fun _ => dist_nonneg) (fun r => ?_) (hc.box2_op_continuous y z))
    rw [collinear_reassociate hc.f_h_orthogonality_nonzero_coeff (hc.par y).symm (hc.par z).symm,
      ← collinear_simplify hc.H_dominates_image ((hc.par y).box hc.H_dominates_image (hc.par z)) (r + r)]
    exact (shift_isometry _ _ _ _).trans_eq (by rw [dist_self, add_zero])
  exact mem_closure_of_tendsto lim
    (.of_forall fun r => ⟨_, box _ (box _ hy _ (hb r)) _ (box _ hz _ (hb r)), _, rfl⟩)
end busemann_retraction_structure

private theorem swap_isometry_property.busemann_retraction_cesaro_mean_nonpos (h : swap_isometry_property x) {c : X → Y} {b' : Y} (hc : busemann_retraction_structure c (transcendence_basis_from_generic x) b') (n : ℕ) :
    inner_product_def (partial_swap_sum (fun i => c (x i) ⊞₂ b') n) (c (x n) ⊞₂ b') ≤ 0 := by
  let 𝒦 : Set X := {y | ∀ f : X → X, Isometry f → (∀ (c : ℝ≥0) y, f (c • y) = c • f y) → f (transcendence_basis_from_generic x) = transcendence_basis_from_generic x →
    (∀ i < n, f (x i) = x i) → f y = y}
  have upper_set : ∀ r : ℝ≥0, r • transcendence_basis_from_generic x ∈ 𝒦 := fun r f _ hs hb _ => by rw [hs, hb]
  have box : ∀ y ∈ 𝒦, ∀ z ∈ 𝒦, y ⊞₂ z ∈ 𝒦 := fun y hy z hz f hf hs hb hx => by
    rw [isometry_preserves_midpoint hf.lipschitzWith hs (hf.dist_eq _ _), hy f hf hs hb hx, hz f hf hs hb hx]
  have mem : ∀ m ≤ n, partial_swap_sum (fun i => c (x i) ⊞₂ b') m ∈ closure {w | ∃ y ∈ 𝒦, ∃ t : ℝ≥0, w = c y ⊞₂ t • b'} := by
    intro m hm
    induction m with
    | zero => exact subset_closure ⟨_, upper_set 0, 0, by rw [hc.smul]; simp [partial_swap_sum]⟩
    | succ m ih =>
      exact hc.busemann_retraction_closure_closed_under_add upper_set box (ih (by omega))
        (subset_closure ⟨x m, fun f _ _ _ hx => hx m hm, 1, by rw [one_smul]⟩)
  refine closure_minimal (t := {w | inner_product_def w (c (x n) ⊞₂ b') ≤ 0}) ?_
    (isClosed_le (inner_continuous_normed_cone_structure_2.comp (Continuous.prodMk_left _)) continuous_const) (mem n le_rfl)
  rintro _ ⟨y, hy, t, rfl⟩
  have var : hermitian_norm (x n) ^ 2 + hermitian_norm y ^ 2 - 2 * inner_product_def y (transcendence_basis_from_generic x) ≤ dist (c (x n)) (c y) ^ 2 := by
    refine ge_of_tendsto' ((hc.dist_eq (x n) y).pow 2) (h.symmetry_limit_inequality ?_)
    filter_upwards [eventually_ge_atTop n] with j hj f hf hs hx
    refine hy f hf hs (h.canonical_center_swap_fixed hf hx) fun i hi => ?_
    rw [hx, Equiv.swap_apply_of_ne_of_ne (by omega) (by omega)]
  have next : sieve_parameter_conditions b' (c (transcendence_basis_from_generic x)) (c (x n) ⊞₂ b') := (hc.par _).symm.box hc.f_h_orthogonality_nonzero_coeff (zero_mem_congruence_set hc.f_h_orthogonality_nonzero_coeff)
  have level : inner_product_def (c (x n) ⊞₂ b') b' = 0 := by
    have h₁ := hc.par (x n)
    rw [sieve_parameter_conditions, hc.up_n_eq_low_iff, h.norm_limit_eq_norm_first_term] at h₁
    rw [dist_symm_normed_cone_structure, sieve_parameter_conditions.norm_add_distrib hc.f_h_orthogonality_nonzero_coeff (hc.par _).symm (zero_mem_congruence_set hc.f_h_orthogonality_nonzero_coeff), dist_self_eq_norm_sq, (dist_zero_characterization hc.H_dominates_image).1, hc.F_variance_equals_norm,
      dist_symm_normed_cone_structure]
    linarith
  have h₂ := hc.par y
  rw [sieve_parameter_conditions, hc.up_n_eq_low_iff] at h₂
  rw [dist_sq_formula_geodesic_square_embedding, hc.F_variance_equals_norm, hc.F_variance_equals_norm, dist_symm_normed_cone_structure (c _)] at var
  rw [Set.mem_ofPred_eq, dist_symm_normed_cone_structure, sieve_parameter_conditions.inner_add_le_right (dist_zero_scalar_mul hc.f_h_orthogonality_nonzero_coeff t) ((hc.par y).symm.subrelation_scalar_mult t) (next.subrelation_scalar_mult t),
    bregman_smul_right, level, dist_symm_normed_cone_structure, sieve_parameter_conditions.inner_add_le_right hc.f_h_orthogonality_nonzero_coeff (hc.par _).symm (hc.par y).symm]
  linarith

private theorem swap_isometry_property.busemann_retraction_cesaro_mean_bound (h : swap_isometry_property x) {c : X → Y} {b' : Y} (hc : busemann_retraction_structure c (transcendence_basis_from_generic x) b') (n : ℕ) :
    hermitian_norm (partial_swap_sum (fun i => c (x i) ⊞₂ b') n) ^ 2 ≤ n * dist (x 0) (transcendence_basis_from_generic x) ^ 2 := by
  induction n with
  | zero => simp [partial_swap_sum]
  | succ n ih =>
    have one : hermitian_norm (c (x n) ⊞₂ b') ^ 2 = dist (x 0) (transcendence_basis_from_generic x) ^ 2 := by
      have h₁ := hc.par (x n)
      rw [sieve_parameter_conditions, hc.up_n_eq_low_iff, h.norm_limit_eq_norm_first_term] at h₁
      rw [norm_add_sq_2, (dist_zero_characterization hc.H_dominates_image).1, hc.F_variance_equals_norm, hc.F_variance_equals_norm, h.F_variance_equals_norm, h.dist_limit_sq_identity]
      linarith
    rw [partial_swap_sum, norm_add_sq_2, one]
    push_cast
    linarith [h.busemann_retraction_cesaro_mean_nonpos hc n]
end Cone
variable {K : Type} [Field K] {M N : finite_strict_complete_distance.{0} K}
theorem mirror_set_is_sublattice {n n' : M.F} (h : step_function_structure_entropy_decomposition_determinant.is_orthogonal_pair n n') : closed_convex_nonempty {z | step_function_structure_entropy_decomposition_determinant.good_matrix_predicate n n' z} := by
  simpa only [h.step_decomposition_iff, sieve_parameter_conditions] using congruence_set_compact h
theorem modular_function_halfspace_nonempty (u : M.F) : closed_convex_nonempty {z | 0 ≤ inner_product_def z u} := closed_halfspace_ball ⟨0, (inner_zero_right_normed_cone_structure_2 u).ge⟩
theorem swap_isometry_property.busemann_cesaro_bound_abstract {H : ℕ → M.F} (h : swap_isometry_property H) {c : finite_strict_complete_distance.submodule_morphism M N} {b' : N.F} (hc : finite_strict_complete_distance.isometric_submodule_morphism c (transcendence_basis_from_generic H) b')
    (n : ℕ) : hermitian_norm (partial_swap_sum (fun i => c.to_module_map (H i) ⊞₂ b') n) ^ 2 ≤ n * dist (H 0) (transcendence_basis_from_generic H) ^ 2 :=
  h.busemann_retraction_cesaro_mean_bound ⟨map_is_lipschitz_one_probabilistic_independence_bounds c, d_map_smul c, map_preserves_norm_probabilistic_independence_bounds_3 c, hc.H_dominates_image, fun y => (hc.H_dominates_image.step_decomposition_iff _).1 (hc.lift_preserves y),
    hc.up_n_eq_low_iff, hc.dist_eq⟩ n

end entropy_decomposition_determinant.probabilistic_independence_bounds
