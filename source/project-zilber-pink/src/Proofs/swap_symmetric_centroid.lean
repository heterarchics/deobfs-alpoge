module

public import Proofs.equivariant_matroid_action

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace entropy_decomposition_determinant.probabilistic_independence_bounds
open normed_smul_metric_space katet_metric_space

section Cone
variable {X Y : Type*} [MetricSpace X] [normed_smul_metric_space X] [katet_metric_space X] [MetricSpace Y] [normed_smul_metric_space Y]
  [katet_metric_space Y]
def swap_symmetric_sequence (x : ℕ → X) : Prop :=
  ∀ i j, ∃ f : X → X, Isometry f ∧ (∀ (c : ℝ≥0) y, f (c • y) = c • f y) ∧
    ∀ n, f (x n) = x (Equiv.swap i j n)
def swap_limit (x : ℕ → X) : X := haveI : Nonempty X := ⟨0⟩; limUnder atTop (iterative_convex_combination x)
def partial_swap_sum (x : ℕ → X) : ℕ → X
  | 0 => 0
  | n + 1 => partial_swap_sum x n ⊞₂ x n
theorem centroid_eq_average (x : ℕ → X) (n : ℕ) : partial_swap_sum x n = average_in_convex_set x n := by
  induction n with
  | zero => rfl
  | succ n ih => exact congrArg (· ⊞₂ x n) ih
theorem centroid_recursive_step (x : ℕ → X) (n : ℕ) :
    partial_swap_sum x (n + 1) = ((n : ℝ≥0) + 1) • iterative_convex_combination x n := by
  rw [centroid_eq_average, avg_eq_smul_midpoint, smul_smul, mul_inv_cancel₀ (by positivity), one_smul]
theorem sum_dist_le_centroid_dist (x : ℕ → X) (n : ℕ) (ξ : X) :
    ∑ i ∈ Finset.range n, fin_sum_inclusion (x i) ξ ≤ fin_sum_inclusion (partial_swap_sum x n) ξ := by
  simpa only [hermitian_trace_form_symmetric ξ, centroid_eq_average] using sum_dist_le_dist_midpoint ξ x n
variable {x : ℕ → X}

private structure equidistant_point_structure (x : ℕ → X) (p : X) : Prop where
  dist_eq : ∀ i, dist p (x i) = dist p (x 0)
  var : ∀ y r, (∀ᶠ i in atTop, dist y (x i) ≤ r) → dist y p ^ 2 + dist p (x 0) ^ 2 ≤ r ^ 2

omit [katet_metric_space X] in
private theorem homothetic_isometry_fixes_origin {f : X → X} (hs : ∀ (c : ℝ≥0) y, f (c • y) = c • f y) :
    f 0 = 0 := by
  simpa using hs 0 0
omit [katet_metric_space X] in
theorem swap_symmetric_sequence.eq_norm_x (h : swap_symmetric_sequence x) (i : ℕ) : p_adic_norm_formula (x i) = p_adic_norm_formula (x 0) := by
  obtain ⟨f, hf, hs, hx⟩ := h 0 i
  simpa [p_adic_norm_formula, hx, homothetic_isometry_fixes_origin hs] using hf.dist_eq (x 0) 0
omit [normed_smul_metric_space X] [katet_metric_space X] in
private theorem fixed_point_equal_distances {f : X → X} (hf : Isometry f) {i j : ℕ}
    (hx : ∀ n, f (x n) = x (Equiv.swap i j n))
    {y : X} (hy : f y = y) : dist y (x i) = dist y (x j) := by
  simpa [hy, hx] using (hf.dist_eq y (x i)).symm
private def conjugate_tau (x : ℕ → X) (n : ℕ) : X :=
  haveI : Nonempty X := ⟨0⟩; choice_function_from_family (Finset.range (n + 1)) (fun _ => 1 / ((n : ℝ) + 1)) x

private theorem uniform_sum_one (n : ℕ) : ∑ _i ∈ Finset.range (n + 1), 1 / ((n : ℝ) + 1) = 1 := by
  rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]; push_cast; field_simp
private theorem swap_symmetric_sequence.centroid_equal_dist_to_all (h : swap_symmetric_sequence x) {n i : ℕ} (hi : i ≤ n) :
    dist (conjugate_tau x n) (x i) = dist (conjugate_tau x n) (x 0) := by
  obtain ⟨f, hf, hs, hx⟩ := h i 0
  refine fixed_point_equal_distances hf hx ?_
  haveI : Nonempty X := ⟨0⟩
  have w : ∀ k ∈ Finset.range (n + 1), (0 : ℝ) ≤ 1 / ((n : ℝ) + 1) := fun _ _ => by positivity
  rw [conjugate_tau, barycenter_isometry_commutes _ _ _ w (uniform_sum_one n) hf]
  simp only [hx]
  exact barycenter_reindex_invariance _ _ x w (uniform_sum_one n) _ (Equiv.swap i 0) fun k => by
    simp only [Finset.mem_range, Equiv.swap_apply_def]; split_ifs <;> omega
private theorem swap_symmetric_sequence.centroid_distance_squared_bound (h : swap_symmetric_sequence x) (n : ℕ) (y : X) :
    dist y (conjugate_tau x n) ^ 2 + dist (conjugate_tau x n) (x 0) ^ 2 ≤
    1 / ((n : ℝ) + 1) * ∑ i ∈ Finset.range (n + 1), dist y (x i) ^ 2 := by
  haveI : Nonempty X := ⟨0⟩
  have hs : dist y (conjugate_tau x n) ^ 2 +
      ∑ i ∈ Finset.range (n + 1), 1 / ((n : ℝ) + 1) * dist (conjugate_tau x n) (x i) ^ 2 ≤ _ :=
    weighted_barycenter_optimality _ _ x (fun _ _ => by positivity) (uniform_sum_one n) y
  rw [Finset.sum_congr rfl fun i hi => congrArg (fun d => 1 / ((n : ℝ) + 1) * d ^ 2)
    (h.centroid_equal_dist_to_all (Nat.lt_succ_iff.1 (Finset.mem_range.1 hi))), ← Finset.sum_mul, uniform_sum_one,
    one_mul] at hs
  rwa [Finset.mul_sum]
private theorem swap_symmetric_sequence.centroid_bound_under_equal_distances (h : swap_symmetric_sequence x) (n : ℕ) {y : X} {r : ℝ}
    (hy : ∀ i ≤ n, dist y (x i) = r) :
    dist y (conjugate_tau x n) ^ 2 + dist (conjugate_tau x n) (x 0) ^ 2 ≤ r ^ 2 := by
  have := h.centroid_distance_squared_bound n y
  rw [Finset.sum_congr rfl fun i hi =>
    congrArg (· ^ 2) (hy i (Nat.lt_succ_iff.1 (Finset.mem_range.1 hi))), Finset.sum_const,
    Finset.card_range, nsmul_eq_mul] at this
  convert this using 1; push_cast; field_simp
private theorem swap_symmetric_sequence.cauchy_seq_of_bounded (h : swap_symmetric_sequence x) : CauchySeq (conjugate_tau x) := by
  have key : ∀ n m, n ≤ m →
      dist (conjugate_tau x m) (conjugate_tau x n) ^ 2 + dist (conjugate_tau x n) (x 0) ^ 2 ≤ dist (conjugate_tau x m) (x 0) ^ 2 :=
    fun n m hnm => h.centroid_bound_under_equal_distances n fun i hi => h.centroid_equal_dist_to_all (hi.trans hnm)
  have hbdd : BddAbove (Set.range fun n => dist (conjugate_tau x n) (x 0) ^ 2) :=
    ⟨p_adic_norm_formula (x 0) ^ 2, by
      rintro _ ⟨n, rfl⟩
      have := h.centroid_bound_under_equal_distances n (y := 0) fun i _ => (dist_comm _ _).trans (h.eq_norm_x i)
      nlinarith [sq_nonneg (dist 0 (conjugate_tau x n))]⟩
  have ht := tendsto_atTop_ciSup (monotone_nat_of_le_succ fun n => by
    nlinarith [key n (n + 1) n.le_succ]) hbdd
  refine Metric.cauchySeq_iff'.2 fun ε hε => ?_
  obtain ⟨N, hN⟩ := Metric.tendsto_atTop.1 ht (ε ^ 2) (by positivity)
  refine ⟨N, fun n hn => ?_⟩
  have := key N n hn
  have := le_ciSup hbdd n
  have h2 := hN N le_rfl
  rw [Real.dist_eq, abs_lt] at h2
  exact lt_of_pow_lt_pow_left₀ 2 hε.le (by linarith)
private theorem swap_symmetric_sequence.exists_minimizing_point (h : swap_symmetric_sequence x) : ∃ p, equidistant_point_structure x p := by
  obtain ⟨p, hp⟩ := cauchySeq_tendsto_of_complete h.cauchy_seq_of_bounded
  refine ⟨p, fun i => tendsto_nhds_unique (hp.dist tendsto_const_nhds)
    ((hp.dist tendsto_const_nhds).congr' ?_), fun y r hy => ?_⟩
  · filter_upwards [eventually_ge_atTop i] with n hn using (h.centroid_equal_dist_to_all hn).symm
  obtain ⟨N, hN⟩ := eventually_atTop.1 hy
  have hu : Tendsto (fun i => if i < N then dist y (x i) ^ 2 else r ^ 2) atTop (𝓝 (r ^ 2)) :=
    tendsto_const_nhds.congr' (eventually_atTop.2 ⟨N, fun i hi => by simp [not_lt.2 hi]⟩)
  refine le_of_tendsto_of_tendsto
    (((tendsto_const_nhds.dist hp).pow 2).add ((hp.dist tendsto_const_nhds).pow 2))
    (hu.cesaro.comp (tendsto_add_atTop_nat 1)) (.of_forall fun n => (h.centroid_distance_squared_bound n y).trans ?_)
  simp only [Function.comp_apply, Nat.cast_succ, one_div]
  gcongr with i
  split_ifs with hi
  · rfl
  · exact pow_le_pow_left₀ dist_nonneg (hN i (not_lt.1 hi)) 2
omit [normed_smul_metric_space X] [katet_metric_space X] in
private theorem equidistant_point_structure.minimizing_point_unique {p y : X} (hp : equidistant_point_structure x p)
    (hy : ∀ᶠ i in atTop, dist y (x i) ≤ dist p (x 0)) : y = p := by
  have := hp.var y _ hy
  exact dist_le_zero.1 (by nlinarith [@dist_nonneg _ _ y p])
omit [normed_smul_metric_space X] [katet_metric_space X] in
private theorem equidistant_point_structure.group_action_fixes_z {p : X} (hp : equidistant_point_structure x p) {f : X → X} (hf : Isometry f)
    (hx : ∀ᶠ i in atTop, f (x i) = x i) : f p = p :=
  hp.minimizing_point_unique (hx.mono fun i hi => by rw [← hi, hf.dist_eq, hp.dist_eq])
private theorem equidistant_point_structure.iterate_converges_rate {p : X} (hp : equidistant_point_structure x p) (h : swap_symmetric_sequence x) (n : ℕ) :
    dist (iterative_convex_combination x n) p ^ 2 ≤ dist p (x 0) ^ 2 / (n + 1) := by
  refine midpoint_convergence_bound n (fun i _ => by rw [dist_comm, hp.dist_eq]) fun i _ => ?_
  rw [hp.dist_eq]
  refine hp.var _ _ ((eventually_gt_atTop (i + 1)).mono fun j hj => ?_)
  obtain ⟨f, hf, hs, hx⟩ := h j (i + 1)
  refine (fixed_point_equal_distances hf hx ?_).le
  rw [isometry_commutes_with_midpoint hf]
  exact dist_le_zero.1 (midpoint_distance_bound_convex_geometry_busemann (r := 0) i fun k hk => by
    simp [hx, Equiv.swap_apply_of_ne_of_ne (show k ≠ j by omega) (show k ≠ i + 1 by omega)])
private theorem equidistant_point_structure.limit_converges_to_c {p : X} (hp : equidistant_point_structure x p) (h : swap_symmetric_sequence x) :
    Tendsto (iterative_convex_combination x) atTop (𝓝 p) := by
  have := (squeeze_zero (fun n => sq_nonneg _) (fun n => (hp.iterate_converges_rate h n).trans_eq
    (div_eq_mul_one_div _ _)) (by
      simpa using tendsto_one_div_add_atTop_nhds_zero_nat.const_mul (dist p (x 0) ^ 2))).sqrt
  exact tendsto_iff_dist_tendsto_zero.2 (by simpa [Real.sqrt_sq dist_nonneg] using this)
private theorem swap_symmetric_sequence.chebyshev_center_is_minimizer (h : swap_symmetric_sequence x) : equidistant_point_structure x (swap_limit x) := by
  obtain ⟨p, hp⟩ := h.exists_minimizing_point
  rwa [show swap_limit x = p from (hp.limit_converges_to_c h).limUnder_eq]
theorem swap_symmetric_sequence.iterate_converges_rate (h : swap_symmetric_sequence x) (n : ℕ) :
    dist (iterative_convex_combination x n) (swap_limit x) ^ 2 ≤ dist (x 0) (swap_limit x) ^ 2 / (n + 1) := by
  rw [dist_comm (x 0)]; exact h.chebyshev_center_is_minimizer.iterate_converges_rate h n
theorem swap_symmetric_sequence.limit_converges_to_c (h : swap_symmetric_sequence x) : Tendsto (iterative_convex_combination x) atTop (𝓝 (swap_limit x)) :=
  h.chebyshev_center_is_minimizer.limit_converges_to_c h
theorem swap_symmetric_sequence.isometry_fixes_chebyshev_center (h : swap_symmetric_sequence x) {f : X → X} (hf : Isometry f)
    (hx : ∀ᶠ i in atTop, f (x i) = x i) :
    f (swap_limit x) = swap_limit x :=
  h.chebyshev_center_is_minimizer.group_action_fixes_z hf hx
theorem swap_symmetric_sequence.swap_fixes_chebyshev_center (h : swap_symmetric_sequence x) {f : X → X} (hf : Isometry f) {i j : ℕ}
    (hx : ∀ n, f (x n) = x (Equiv.swap i j n)) : f (swap_limit x) = swap_limit x :=
  h.isometry_fixes_chebyshev_center hf ((eventually_gt_atTop (i + j)).mono fun n hn => by
    rw [hx, Equiv.swap_apply_of_ne_of_ne (by omega) (by omega)])
theorem swap_symmetric_sequence.bregman_identity_at_center (h : swap_symmetric_sequence x) (i : ℕ) : fin_sum_inclusion (x i) (swap_limit x) = p_adic_norm_formula (swap_limit x) ^ 2 := by
  have key : ∀ a : ℝ≥0, dist (a • swap_limit x) (swap_limit x) ^ 2 + dist (swap_limit x) (x 0) ^ 2 ≤
      dist (a • swap_limit x) (x 0) ^ 2 := fun a =>
    h.chebyshev_center_is_minimizer.var _ _ (.of_forall fun k => by
      obtain ⟨f, hf, hs, hx⟩ := h 0 k
      exact (fixed_point_equal_distances hf hx (by rw [hs, h.swap_fixes_chebyshev_center hf hx])).ge)
  have e : fin_sum_inclusion (x i) (swap_limit x) = fin_sum_inclusion (x 0) (swap_limit x) := by
    simp only [fin_sum_inclusion, h.eq_norm_x i, dist_comm (x i), h.chebyshev_center_is_minimizer.dist_eq i, dist_comm (x 0)]
  have kappa_injective := key 0
  have matrix_left_inverse := key 2
  simp only [dist_sq_expansion_normed_cone_structure, norm_smul_nnreal, inner_smul_left_nnreal, norm_sq_eq_sq_norm, normed_smul_metric_space.zero_smul_eq_zero_normed_cone_structure_3, norm_zero_normed_cone_structure_3,
    zero_cone_shift_subtraction_properties] at kappa_injective matrix_left_inverse
  rw [e, hermitian_trace_form_symmetric]
  push_cast at kappa_injective matrix_left_inverse
  ring_nf at kappa_injective matrix_left_inverse ⊢
  linarith
theorem swap_symmetric_sequence.dist_sq_decomposition_probabilistic_independence_bounds (h : swap_symmetric_sequence x) (i : ℕ) :
    dist (x i) (swap_limit x) ^ 2 = p_adic_norm_formula (x 0) ^ 2 - p_adic_norm_formula (swap_limit x) ^ 2 := by
  rw [dist_sq_expansion_normed_cone_structure, h.bregman_identity_at_center i, h.eq_norm_x i]; ring
theorem swap_symmetric_sequence.center_norm_le_initial (h : swap_symmetric_sequence x) : p_adic_norm_formula (swap_limit x) ≤ p_adic_norm_formula (x 0) := by
  nlinarith [h.dist_sq_decomposition_probabilistic_independence_bounds 0, sq_nonneg (dist (x 0) (swap_limit x)), norm_nonneg_normed_cone_structure_3 (swap_limit x), norm_nonneg_normed_cone_structure_3 (x 0)]
theorem swap_symmetric_sequence.center_in_closed_convex_set (h : swap_symmetric_sequence x) {C : Set X} (hC : closed_convex_nonempty C) (hx : ∀ᶠ i in atTop, x i ∈ C) :
    swap_limit x ∈ C := by
  have hq := proj_decomposition hC (swap_limit x)
  rw [← h.chebyshev_center_is_minimizer.minimizing_point_unique (y := proj C (swap_limit x)) (hx.mono fun i hi => by
    rw [← h.chebyshev_center_is_minimizer.dist_eq i]
    nlinarith [hq.2 _ hi, sq_nonneg (dist (swap_limit x) (proj C (swap_limit x))),
      @dist_nonneg _ _ (proj C (swap_limit x)) (x i), @dist_nonneg _ _ (swap_limit x) (x i)])]
  exact hq.1
theorem sublevel_set_is_convex {ξ : X} {t : ℝ} (ne : ∃ z, t ≤ fin_sum_inclusion z ξ) : closed_convex_nonempty {z | t ≤ fin_sum_inclusion z ξ} := by
  refine ⟨isClosed_le continuous_const (by unfold fin_sum_inclusion p_adic_norm_formula; fun_prop), fun u hu v boolean_component_weight s hs => ?_, ne⟩
  have := bregman_is_convex_function ξ u v s hs
  simp only [Set.mem_setOf_eq, hermitian_trace_form_symmetric _ ξ] at hu boolean_component_weight ⊢
  nlinarith [mul_nonneg (sub_nonneg.2 hs.2) (sub_nonneg.2 hu), mul_nonneg hs.1 (sub_nonneg.2 boolean_component_weight)]
theorem swap_symmetric_sequence.limit_lower_bound_eventually (h : swap_symmetric_sequence x) {ξ : X} {t : ℝ} (ht : ∀ᶠ i in atTop, t ≤ fin_sum_inclusion (x i) ξ) :
    t ≤ fin_sum_inclusion (swap_limit x) ξ :=
  h.center_in_closed_convex_set (sublevel_set_is_convex (let ⟨i, hi⟩ := ht.exists; ⟨x i, hi⟩)) ht
theorem swap_symmetric_sequence.limit_invariant_under_embedding (h : swap_symmetric_sequence x) (ι : ℕ ↪ ℕ) : swap_symmetric_sequence (x ∘ ι) ∧ swap_limit (x ∘ ι) = swap_limit x := by
  have h' : swap_symmetric_sequence (x ∘ ι) := fun i j => (h (ι i) (ι j)).imp fun f ⟨hf, hs, hx⟩ =>
    ⟨hf, hs, fun n => by simp [hx, ι.injective.map_swap]⟩
  refine ⟨h', ?_⟩
  have hι := ι.injective.nat_tendsto_atTop
  have v1 := h'.chebyshev_center_is_minimizer.var (swap_limit x) _ (.of_forall fun i => (h.chebyshev_center_is_minimizer.dist_eq (ι i)).le)
  have v2 := h.chebyshev_center_is_minimizer.var (swap_limit (x ∘ ι)) _ (.of_forall fun j => by
    obtain ⟨f, hf, hs, hx⟩ := h j (ι 0)
    refine (fixed_point_equal_distances hf hx (h'.chebyshev_center_is_minimizer.group_action_fixes_z hf ?_)).le
    filter_upwards [hι.eventually_gt_atTop j, hι.eventually_gt_atTop (ι 0)] with n h1 h2
    simp only [Function.comp_apply, hx, Equiv.swap_apply_of_ne_of_ne h1.ne' h2.ne'])
  simp only [Function.comp_apply, dist_comm (swap_limit x)] at v1 v2
  exact dist_le_zero.1 (by nlinarith [@dist_nonneg _ _ (swap_limit (x ∘ ι)) (swap_limit x)])
theorem swap_symmetric_sequence.limit_commutes_with_isometry (h : swap_symmetric_sequence x) {f : X → Y} (hf : Isometry f) : f (swap_limit x) = swap_limit (f ∘ x) :=
  (((hf.continuous.tendsto _).comp h.limit_converges_to_c).congr fun n => isometry_commutes_with_midpoint hf x n).limUnder_eq.symm
theorem nonpositive_limit_under_growth_bound {ξ : X} {C t : ℝ} (h : ∀ n, p_adic_norm_formula (partial_swap_sum x n) ^ 2 ≤ C * n)
    (ht : ∀ i, t ≤ fin_sum_inclusion (x i) ξ) :
    t ≤ 0 := by
  by_contra! hpos
  obtain ⟨n, hn⟩ := exists_nat_gt (C * p_adic_norm_formula ξ ^ 2 / t ^ 2)
  have h2 : ∑ i ∈ Finset.range (n + 1), t ≤ _ := Finset.sum_le_sum fun i _ => ht i
  have h3 := abs_le.1 (inner_le_norm_mul_norm_normed_cone_structure_3 (partial_swap_sum x (n + 1)) ξ)
  have h4 := h (n + 1)
  rw [div_lt_iff₀ (by positivity)] at hn
  simp at h2 h4
  nlinarith [mul_self_le_mul_self (by positivity) (h2.trans (sum_dist_le_centroid_dist x (n + 1) ξ)),
    sq_le_sq' h3.1 h3.2, mul_le_mul_of_nonneg_right h4 (sq_nonneg (p_adic_norm_formula ξ)),
    mul_lt_mul_of_pos_left hn (by positivity : (0 : ℝ) < n + 1)]

private theorem swap_symmetric_sequence.limit_of_scaled_geodesic_sum (h : swap_symmetric_sequence x) (r : ℝ≥0) {y : ℕ → X}
    (hyi : ∀ i, y i = r • swap_limit x ⊞₂ x i) : swap_symmetric_sequence y ∧ swap_limit y = (r + 1) • swap_limit x := by
  have hy : swap_symmetric_sequence y := fun i j => (h i j).imp fun f ⟨hf, hs, hx⟩ => ⟨hf, hs, fun n => by
    rw [hyi, hyi, isometry_preserves_midpoint_sum hf.lipschitz hs (hf.dist_eq _ _), hs, h.swap_fixes_chebyshev_center hf hx, hx]⟩
  refine ⟨hy, ?_⟩
  have two : ∀ z : X, (r + 1) • z = r • z ⊞₂ z := fun z => by rw [← op_smul_add, one_smul]
  have ne : (r + 1 : ℝ≥0) ≠ 0 := by positivity
  have v := hy.chebyshev_center_is_minimizer.var ((r + 1) • swap_limit x) (dist (swap_limit x) (x 0)) (.of_forall fun k => by
    rw [two, hyi]
    exact (shift_preserves_distance_orthogonal_shift_algebra _ _ _ _).trans_eq (by rw [dist_self, zero_add, h.chebyshev_center_is_minimizer.dist_eq]))
  have n0 : dist (swap_limit y) (y 0) ≤ dist (swap_limit x) (x 0) := by
    nlinarith [sq_nonneg (dist ((r + 1) • swap_limit x) (swap_limit y)), @dist_nonneg _ _ (swap_limit y) (y 0),
      @dist_nonneg _ _ (swap_limit x) (x 0)]
  have back : (r + 1)⁻¹ • swap_limit y = swap_limit x := h.chebyshev_center_is_minimizer.minimizing_point_unique (.of_forall fun i => by
    refine le_of_mul_le_mul_left ?_ (by positivity : (0 : ℝ) < (r + 1 : ℝ≥0))
    rw [← normed_smul_metric_space.dist_smul_nnreal, smul_inv_smul₀ ne]
    have e2 := shift_preserves_distance_orthogonal_shift_algebra (r • swap_limit x) (x i) (r • x i) (x i)
    rw [← two, dist_self, add_zero, normed_smul_metric_space.dist_smul_nnreal, h.chebyshev_center_is_minimizer.dist_eq, ← hyi] at e2
    push_cast
    linarith [dist_triangle (swap_limit y) (y i) ((r + 1) • x i), hy.chebyshev_center_is_minimizer.dist_eq i])
  rw [← back, smul_inv_smul₀ ne]
private theorem quadratic_form_scaling_identity_multilinear_form_constructions (b y : X) (r : ℝ≥0) : fin_sum_inclusion b (r • b ⊞₂ y) = r * p_adic_norm_formula b ^ 2 + fin_sum_inclusion b y := by
  have l := additive_pairing b (r • b) y
  have u1 := additive_pairing (r • b ⊞₂ y) (r • b) y
  have double_submodule_via_product := additive_pairing y (r • b) y
  rw [norm_sq_eq_sq_norm, norm_sq_expansion, norm_smul_nnreal, inner_smul_left_nnreal, inner_smul_right_normed_cone_structure, hermitian_trace_form_symmetric (r • b ⊞₂ y) b,
    hermitian_trace_form_symmetric (r • b ⊞₂ y) y] at u1
  rw [inner_smul_right_normed_cone_structure, norm_sq_eq_sq_norm, hermitian_trace_form_symmetric y b] at double_submodule_via_product
  rw [inner_smul_right_normed_cone_structure, norm_sq_eq_sq_norm] at l
  rcases eq_zero_or_pos r with h0 | hpos
  · subst h0; simp
  · nlinarith [NNReal.coe_pos.2 hpos]
private theorem dist_scaled_geodesic_identity (b u : X) (r : ℝ≥0) :
    dist (r • b ⊞₂ u) ((r + 1) • b) ^ 2 = p_adic_norm_formula u ^ 2 + p_adic_norm_formula b ^ 2 - 2 * fin_sum_inclusion b u := by
  rw [dist_sq_expansion_normed_cone_structure, norm_sq_expansion, norm_smul_nnreal, norm_smul_nnreal, inner_smul_left_nnreal, inner_smul_right_normed_cone_structure,
    hermitian_trace_form_symmetric (r • b ⊞₂ u), quadratic_form_scaling_identity_multilinear_form_constructions]
  push_cast; ring
private theorem swap_symmetric_sequence.symmetry_implies_distance_inequality (h : swap_symmetric_sequence x) {n : ℕ} {y : X}
    (hy : ∀ᶠ j in atTop, ∀ f : X → X, Isometry f → (∀ (c : ℝ≥0) y, f (c • y) = c • f y) →
      (∀ k, f (x k) = x (Equiv.swap j n k)) → f y = y) (r : ℝ≥0) :
    p_adic_norm_formula (x n) ^ 2 + p_adic_norm_formula y ^ 2 - 2 * fin_sum_inclusion y (swap_limit x) ≤
      dist (r • swap_limit x ⊞₂ x n) (r • swap_limit x ⊞₂ y) ^ 2 := by
  obtain ⟨hY, hq⟩ := h.limit_of_scaled_geodesic_sum r (y := fun i => r • swap_limit x ⊞₂ x i) fun _ => rfl
  have v := (hq ▸ hY.chebyshev_center_is_minimizer).var (r • swap_limit x ⊞₂ y) _ (hy.mono fun j hj => by
    obtain ⟨f, hf, hs, hx⟩ := h j n
    simpa [isometry_preserves_midpoint_sum hf.lipschitz hs (hf.dist_eq _ _), hs, h.swap_fixes_chebyshev_center hf hx, hj f hf hs hx, hx] using
      (hf.dist_eq (r • swap_limit x ⊞₂ y) (r • swap_limit x ⊞₂ x n)).le)
  beta_reduce at v
  rw [dist_comm ((r + 1) • swap_limit x), dist_scaled_geodesic_identity, dist_scaled_geodesic_identity] at v
  rw [dist_comm (r • swap_limit x ⊞₂ x n), h.eq_norm_x n, hermitian_trace_form_symmetric y]
  linarith [hermitian_trace_form_symmetric (x 0) (swap_limit x), h.bregman_identity_at_center 0]
omit [normed_smul_metric_space X] [normed_smul_metric_space Y] in
private theorem midpoint_inequality_lipschitz {c : X → Y} (hc : LipschitzWith 1 c) (u v : X) :
    dist (c (mid u v)) (mid (c u) (c v)) ^ 2 ≤ (dist u v ^ 2 - dist (c u) (c v) ^ 2) / 4 := by
  have ht : (1 / 2 : ℝ) ∈ Set.Icc (0 : ℝ) 1 := by norm_num
  have hm : dist u (mid u v) = 1 / 2 * dist u v := geodesic_distance_property u v ht
  have hm' : dist (mid u v) v = (1 - 1 / 2) * dist u v := geodesic_dist_to_endpoint u v ht
  have hu := hc.dist_le_mul (mid u v) u
  have boolean_component_weight := hc.dist_le_mul (mid u v) v
  rw [dist_comm (mid u v) u, NNReal.coe_one, one_mul, hm] at hu
  rw [NNReal.coe_one, one_mul, hm'] at boolean_component_weight
  nlinarith [midpoint_distance_upper_bound_convex_geometry_busemann (c u) (c v) (c (mid u v)), @dist_nonneg _ _ (c (mid u v)) (c u),
    @dist_nonneg _ _ (c (mid u v)) (c v), @dist_nonneg _ _ u v]
section valid_params_probabilistic_independence_bounds
variable {n n' y z : X} (o : n ⊞₂ n' = 0) (hy : valid_params_probabilistic_independence_bounds n n' y) (hz : valid_params_probabilistic_independence_bounds n n' z)
include o hy
private theorem parallel_from_geodesic_sum (a : ℝ≥0) : valid_params_probabilistic_independence_bounds n n' (y ⊞₂ a • n) :=
  valid_params_probabilistic_independence_bounds.box o hy ((zero_mem_congruence_set_proved o).smul a)
private theorem geodesic_sum_cancellation (a t : ℝ≥0) : y ⊞₂ a • n ⊞₂ (a + t) • n' = y ⊞₂ t • n' := by
  rw [← (valid_params_probabilistic_independence_bounds.scalar_multiple_compatibility ((op_commutativity _ _).trans o) (parallel_from_geodesic_sum o hy a).symm a t).1,
    valid_params_probabilistic_independence_bounds.of_stab (antipodal_smul o a) (hy.relation_smul_left a)]
include hz
private theorem geodesic_sum_reassociation (a t : ℝ≥0) :
    (y ⊞₂ a • n) ⊞₂ (z ⊞₂ t • n) = (y ⊞₂ z) ⊞₂ (a + t) • n := by
  rw [← valid_params_probabilistic_independence_bounds.shift_associativity (antipodal_smul o t) ((parallel_from_geodesic_sum o hy a).relation_smul_left t) (hz.relation_smul_left t),
    op_commutativity (y ⊞₂ a • n) z, ← valid_params_probabilistic_independence_bounds.shift_associativity (antipodal_smul o a) (hz.relation_smul_left a) (hy.relation_smul_left a),
    op_commutativity z y, (valid_params_probabilistic_independence_bounds.scalar_multiple_compatibility o (valid_params_probabilistic_independence_bounds.box o hy hz) a t).1]
end valid_params_probabilistic_independence_bounds

private structure asymptotic_isometry_structure (c : X → Y) (b : X) (b' : Y) : Prop where
  minimizer_stability : LipschitzWith 1 c
  smul : ∀ (a : ℝ≥0) y, c (a • y) = a • c y
  eq_norm_x : ∀ y, p_adic_norm_formula (c y) = p_adic_norm_formula y
  weight_inverse_exists : c b ⊞₂ b' = 0
  par : ∀ y, valid_params_probabilistic_independence_bounds (c b) b' (c y)
  invariant_2 : ∀ y, fin_sum_inclusion (c y) (c b) = fin_sum_inclusion y b
  dist_eq : ∀ y z, Tendsto (fun r : ℝ≥0 => dist (r • b ⊞₂ y) (r • b ⊞₂ z)) atTop
    (𝓝 (dist (c y) (c z)))

namespace asymptotic_isometry_structure
variable {c : X → Y} {b : X} {b' : Y}
private theorem F_H_compatibility (hc : asymptotic_isometry_structure c b b') : b' ⊞₂ c b = 0 :=
  (op_commutativity _ _).trans hc.weight_inverse_exists
private theorem asymptotic_isometry_preserves_geodesic_sum (hc : asymptotic_isometry_structure c b b') (y : X) (r : ℝ≥0) :
    c (y ⊞₂ r • b) = c y ⊞₂ r • c b := by
  rw [isometry_preserves_midpoint_sum hc.minimizer_stability hc.smul ((sq_eq_sq₀ dist_nonneg dist_nonneg).1 (by
    rw [dist_sq_expansion_normed_cone_structure, dist_sq_expansion_normed_cone_structure, hc.eq_norm_x, hc.eq_norm_x, hc.smul, inner_smul_right_normed_cone_structure, inner_smul_right_normed_cone_structure,
      hc.invariant_2])), hc.smul]
private theorem op_box_continuous (hc : asymptotic_isometry_structure c b b') (y z : X) : Tendsto (fun r : ℝ≥0 =>
    dist (c ((y ⊞₂ r • b) ⊞₂ (z ⊞₂ r • b))) ((c y ⊞₂ c z) ⊞₂ (r + r) • c b)) atTop (𝓝 0) := by
  have lim := ((hc.dist_eq y z).pow 2).sub_const (dist (c y) (c z) ^ 2)
  rw [sub_self] at lim
  refine squeeze_zero (fun _ => dist_nonneg) (fun r => (le_abs_self _).trans (Real.abs_le_sqrt
    (y := dist (r • b ⊞₂ y) (r • b ⊞₂ z) ^ 2 - dist (c y) (c z) ^ 2) ?_))
    (by simpa using lim.sqrt)
  have m := midpoint_inequality_lipschitz hc.minimizer_stability (y ⊞₂ r • b) (z ⊞₂ r • b)
  rw [hc.asymptotic_isometry_preserves_geodesic_sum, hc.asymptotic_isometry_preserves_geodesic_sum, valid_params_probabilistic_independence_bounds.shift_preserves_distance_orthogonal_shift_algebra (antipodal_smul hc.weight_inverse_exists r) ((hc.par y).relation_smul_left r)
    ((hc.par z).relation_smul_left r), ← hc.asymptotic_isometry_preserves_geodesic_sum, ← hc.asymptotic_isometry_preserves_geodesic_sum] at m
  rw [← geodesic_sum_reassociation hc.weight_inverse_exists (hc.par y) (hc.par z), ← hc.asymptotic_isometry_preserves_geodesic_sum, ← hc.asymptotic_isometry_preserves_geodesic_sum,
    op_commutativity (r • b) y, op_commutativity (r • b) z]
  show dist (c ((2 : ℝ≥0) • mid _ _)) ((2 : ℝ≥0) • mid _ _) ^ 2 ≤ _
  rw [hc.smul, normed_smul_metric_space.dist_smul_nnreal]
  push_cast
  nlinarith [m]
private theorem closure_closed_under_add (hc : asymptotic_isometry_structure c b b') {𝒦 : Set X} (hb : ∀ r : ℝ≥0, r • b ∈ 𝒦)
    (box : ∀ y ∈ 𝒦, ∀ z ∈ 𝒦, y ⊞₂ z ∈ 𝒦) {u v : Y}
    (hu : u ∈ closure {w | ∃ y ∈ 𝒦, ∃ t : ℝ≥0, w = c y ⊞₂ t • b'})
    (boolean_component_weight : v ∈ closure {w | ∃ y ∈ 𝒦, ∃ t : ℝ≥0, w = c y ⊞₂ t • b'}) :
    u ⊞₂ v ∈ closure {w | ∃ y ∈ 𝒦, ∃ t : ℝ≥0, w = c y ⊞₂ t • b'} := by
  rw [← isClosed_closure.closure_eq]
  refine map_mem_closure₂ op_continuous hu boolean_component_weight ?_
  rintro _ ⟨y, hy, t, rfl⟩ _ ⟨z, hz, s, rfl⟩
  rw [geodesic_sum_reassociation hc.F_H_compatibility (hc.par y).symm (hc.par z).symm]
  refine mem_closure_of_tendsto
    (f := fun r : ℝ≥0 => c ((y ⊞₂ r • b) ⊞₂ (z ⊞₂ r • b)) ⊞₂ (r + r + (t + s)) • b')
    (b := atTop) (tendsto_iff_dist_tendsto_zero.2 (squeeze_zero (fun _ => dist_nonneg) (fun r => ?_)
      (hc.op_box_continuous y z)))
    (.of_forall fun r => ⟨_, box _ (box _ hy _ (hb r)) _ (box _ hz _ (hb r)), _, rfl⟩)
  rw [← geodesic_sum_cancellation hc.weight_inverse_exists (valid_params_probabilistic_independence_bounds.box hc.weight_inverse_exists (hc.par y) (hc.par z)) (r + r) (t + s)]
  exact (shift_preserves_distance_orthogonal_shift_algebra _ _ _ _).trans_eq (by rw [dist_self, add_zero])
end asymptotic_isometry_structure

private theorem swap_symmetric_sequence.partial_sum_shifted_nonpositive (h : swap_symmetric_sequence x) {c : X → Y} {b' : Y}
    (hc : asymptotic_isometry_structure c (swap_limit x) b') (n : ℕ) :
    fin_sum_inclusion (partial_swap_sum (fun i => c (x i) ⊞₂ b') n) (c (x n) ⊞₂ b') ≤ 0 := by
  obtain ⟨𝒦, mem⟩ : ∃ 𝒦 : Set X, ∀ y, y ∈ 𝒦 ↔ ∀ᶠ j in atTop, ∀ f : X → X, Isometry f →
      (∀ (a : ℝ≥0) y, f (a • y) = a • f y) → (∀ k, f (x k) = x (Equiv.swap j n k)) → f y = y :=
    ⟨setOf _, fun _ => Iff.rfl⟩
  have height_product_bound_height_invariance_and_dependence : ∀ y ∈ 𝒦, ∀ z ∈ 𝒦, y ⊞₂ z ∈ 𝒦 := fun y hy z hz =>
    (mem _).2 ((((mem y).1 hy).and ((mem z).1 hz)).mono fun j hj f hf hs hx => by
      rw [isometry_preserves_midpoint_sum hf.lipschitz hs (hf.dist_eq _ _), hj.1 f hf hs hx, hj.2 f hf hs hx])
  refine closure_minimal (t := {w | fin_sum_inclusion w (c (x n) ⊞₂ b') ≤ 0}) ?_
    (isClosed_le (by unfold fin_sum_inclusion p_adic_norm_formula; fun_prop) continuous_const)
    ((fun m hm => ?_ : ∀ m ≤ n, partial_swap_sum (fun i => c (x i) ⊞₂ b') m ∈
      closure {w | ∃ y ∈ 𝒦, ∃ t : ℝ≥0, w = c y ⊞₂ t • b'}) n le_rfl)
  · rintro _ ⟨y, hy, t, rfl⟩
    have lim := ge_of_tendsto' ((hc.dist_eq (x n) y).pow 2) (h.symmetry_implies_distance_inequality ((mem y).1 hy))
    rw [dist_sq_expansion_normed_cone_structure, hc.eq_norm_x, hc.eq_norm_x] at lim
    show fin_sum_inclusion _ _ ≤ 0
    rw [valid_params_probabilistic_independence_bounds.additive_pairing hc.F_H_compatibility (hc.par (x n)).symm (parallel_from_geodesic_sum hc.F_H_compatibility (hc.par y).symm t),
      hermitian_trace_form_symmetric _ (c (x n)), valid_params_probabilistic_independence_bounds.additive_pairing (antipodal_smul hc.F_H_compatibility t) ((hc.par y).symm.relation_smul_left t)
        ((hc.par (x n)).symm.relation_smul_left t),
      hermitian_trace_form_symmetric _ b', valid_params_probabilistic_independence_bounds.additive_pairing (antipodal_smul hc.F_H_compatibility t) ((hc.par y).symm.relation_smul_left t)
        ((zero_mem_congruence_set_proved hc.F_H_compatibility).relation_smul_left t)]
    simp only [inner_smul_right_normed_cone_structure, norm_sq_eq_sq_norm, (antipodal_properties hc.weight_inverse_exists).1, hc.eq_norm_x, hermitian_trace_form_symmetric b' (c y),
      eq_neg_of_add_eq_zero_right (hc.par y), eq_neg_of_add_eq_zero_right (hc.par (x n)), hc.invariant_2,
      h.bregman_identity_at_center]
    linarith
  induction m with
  | zero => exact subset_closure ⟨0, (mem _).2 (.of_forall fun j f _ hs _ => homothetic_isometry_fixes_origin hs),
      0, by simpa [partial_swap_sum] using (hc.smul 0 0).symm⟩
  | succ m ih =>
    refine hc.closure_closed_under_add (fun r => (mem _).2 (.of_forall fun j f hf hs hx => by
      rw [hs, h.swap_fixes_chebyshev_center hf hx])) height_product_bound_height_invariance_and_dependence (ih (by omega)) (subset_closure ⟨x m, (mem _).2 ?_, 1, by
        rw [one_smul]⟩)
    filter_upwards [eventually_gt_atTop n] with j hj f hf hs hx
    rw [hx, Equiv.swap_apply_of_ne_of_ne (by omega) (by omega)]
private theorem swap_symmetric_sequence.partial_sum_squared_bound (h : swap_symmetric_sequence x) {c : X → Y} {b' : Y}
    (hc : asymptotic_isometry_structure c (swap_limit x) b') (n : ℕ) :
    p_adic_norm_formula (partial_swap_sum (fun i => c (x i) ⊞₂ b') n) ^ 2 ≤ n * dist (x 0) (swap_limit x) ^ 2 := by
  induction n with
  | zero => simp [partial_swap_sum]
  | succ n ih =>
    have pu := hc.par (x n)
    unfold valid_params_probabilistic_independence_bounds at pu
    rw [hc.invariant_2, h.bregman_identity_at_center] at pu
    show p_adic_norm_formula (partial_swap_sum (fun i => c (x i) ⊞₂ b') n ⊞₂ (c (x n) ⊞₂ b')) ^ 2 ≤ _
    rw [norm_sq_expansion, norm_sq_expansion, hc.eq_norm_x, (antipodal_properties hc.weight_inverse_exists).1, hc.eq_norm_x, h.dist_sq_decomposition_probabilistic_independence_bounds 0,
      h.eq_norm_x n]
    push_cast
    rw [h.dist_sq_decomposition_probabilistic_independence_bounds 0] at ih
    linarith [h.partial_sum_shifted_nonpositive hc n]
end Cone
variable {K : Type} [Field K] {M N : finite_strict_complete_distance.{0} K}
theorem halfspace_nonempty {n n' : M.F} (h : step_function_structure_entropy_decomposition_determinant.is_orthogonal_pair n n') : closed_convex_nonempty {z | step_function_structure_entropy_decomposition_determinant.good_matrix_predicate n n' z} :=
  h.halfspace_nonempty
theorem halfspace_nonneg_nonempty (u : M.F) : closed_convex_nonempty {z | 0 ≤ fin_sum_inclusion z u} :=
  sublevel_set_is_convex ⟨0, by simp⟩
theorem swap_symmetric_sequence.partial_sum_squared_bound_module {H : ℕ → M.F} (h : swap_symmetric_sequence H) {c : finite_strict_complete_distance.chain_transfer_class M N} {b' : N.F}
    (hc : finite_strict_complete_distance.asymptotic_cone_structure c (swap_limit H) b')
    (n : ℕ) : p_adic_norm_formula (partial_swap_sum (fun i => c.to_module_map (H i) ⊞₂ b') n) ^ 2 ≤ n * dist (H 0) (swap_limit H) ^ 2 :=
  h.partial_sum_squared_bound ⟨c.determinant_lipschitz_one, c.equivariant_map_smul, c.determinant_preserves_norm, hc.weight_inverse_exists,
    fun y => hc.weight_inverse_exists.witness_equivalence_under_condition.1 (hc.transitive_via y), hc.invariant_2, hc.dist_eq⟩ n
end entropy_decomposition_determinant.probabilistic_independence_bounds
