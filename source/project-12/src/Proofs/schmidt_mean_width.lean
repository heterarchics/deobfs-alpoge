module

public import Proofs.empty_module
public import Proofs.support_function_mean_width
import Proofs.support_function_geometry

@[expose] public section

open Finset Filter Topology
noncomputable section
namespace entropy_decomposition_determinant.indexed_norm_entropy_fiber
open Flat (eval_subst_valuation)
variable {V V' : Type} [Fintype V] [Fintype V']

theorem schmidt_bound_equals_mean_width_of_range (y : V → euclidean_plane) : eval_subst_valuation y = mean_width (Set.range y) := by
  simp only [eval_subst_valuation, mean_width, support_function_geometry.support_of_range_formula]

theorem diameter_add_decomposition (y : V → euclidean_plane) : half_mean_width_upper y + half_mean_width_lower y = eval_subst_valuation y := by
  have hc := support_function_geometry.support_of_range_continuous y
  rw [schmidt_bound_equals_mean_width_of_range, half_mean_width_upper, half_mean_width_lower, mean_width, ← add_div,
    intervalIntegral.integral_add_adjacent_intervals (hc.intervalIntegrable _ _) (hc.intervalIntegrable _ _)]

section sets
variable {K K' : Set euclidean_plane}

theorem bounded_set_map_continuous (hK : Bornology.IsBounded K) : Continuous (support_function_set K) := support_function_geometry.bounded_set_map_continuous hK

theorem diameter_singleton_zero (p : euclidean_plane) : mean_width {p} = 0 := by
  simp only [mean_width, support_function_geometry.support_function_singleton, support_function_geometry.sin_cos_integral_full_period_zero, zero_div]

private theorem diameter_empty_zero : mean_width ∅ = 0 := by simp [mean_width, support_function_geometry.support_function_empty_set]

private theorem diameter_monotone_nonempty (h : K ⊆ K') (kernel_nonzero_3 : K.Nonempty) (hK' : Bornology.IsBounded K') :
    mean_width K ≤ mean_width K' := by
  simpa using support_function_geometry.width_perturbation_bound (hK'.subset h) hK' 0 0 fun θ => by
    simpa [support_function_geometry.zero_support_function_geometry] using support_function_geometry.support_function_monotone_in_set h kernel_nonzero_3 hK' θ

theorem diameter_nonneg_indexed_norm_entropy_fiber (hK : Bornology.IsBounded K) : 0 ≤ mean_width K := by
  rcases K.eq_empty_or_nonempty with rfl | ⟨p, hp⟩
  · exact diameter_empty_zero.ge
  · exact diameter_singleton_zero p ▸ diameter_monotone_nonempty (Set.singleton_subset_iff.2 hp) (Set.singleton_nonempty p) hK

theorem diameter_monotone (h : K ⊆ K') (hK' : Bornology.IsBounded K') : mean_width K ≤ mean_width K' := by
  rcases K.eq_empty_or_nonempty with rfl | kernel_nonzero_3
  · exact diameter_empty_zero ▸ diameter_nonneg_indexed_norm_entropy_fiber hK'
  · exact diameter_monotone_nonempty h kernel_nonzero_3 hK'

theorem diameter_convex_hull_eq (hK : Bornology.IsBounded K) : mean_width (convexHull ℝ K) = mean_width K := by
  rw [mean_width, mean_width, support_function_geometry.support_of_convex_hull_eq_support hK]

private theorem diameter_two_points (p q : euclidean_plane) : mean_width (Set.range ![p, q]) = dist p q := by
  simp only [mean_width, support_function_geometry.support_of_pair, support_function_geometry.max_sin_cos_integral_full_period]
  ring

theorem dist_le_diameter_indexed_norm_entropy_fiber_2 (hK : Bornology.IsBounded K) {p q : euclidean_plane} (hp : p ∈ K) (hq : q ∈ K) : dist p q ≤ mean_width K := by
  rw [← diameter_two_points]
  refine diameter_monotone ?_ hK
  rintro _ ⟨i, rfl⟩
  fin_cases i
  exacts [hp, hq]

open Pointwise in
theorem diameter_minkowski_sum (hK : Bornology.IsBounded K) (hK' : Bornology.IsBounded K') (h : K.Nonempty) (h' : K'.Nonempty) :
    mean_width (K + K') = mean_width K + mean_width K' := by
  simp only [mean_width, support_function_geometry.support_function_additive hK hK' h h']
  rw [intervalIntegral.integral_add ((bounded_set_map_continuous hK).intervalIntegrable _ _)
    ((bounded_set_map_continuous hK').intervalIntegrable _ _), add_div]

open Pointwise in
theorem diameter_smul_indexed_norm_entropy_fiber_2 (hK : Bornology.IsBounded K) {t : ℝ} (ht : 0 ≤ t) : mean_width (t • K) = t * mean_width K := by
  have _ := hK
  simp only [mean_width, support_function_geometry.support_function_homogeneous K ht, intervalIntegral.integral_const_mul, mul_div_assoc]

theorem diameter_approx_bound_indexed_norm_entropy_fiber_2 (hK' : Bornology.IsBounded K') {δ : ℝ} (hδ : 0 ≤ δ) (h : ∀ p ∈ K, ∃ q ∈ K', dist p q ≤ δ) :
    mean_width K ≤ mean_width K' + Real.pi * δ := by
  rcases K.eq_empty_or_nonempty with rfl | kernel_nonzero_3
  · exact diameter_empty_zero ▸ add_nonneg (diameter_nonneg_indexed_norm_entropy_fiber hK') (mul_nonneg Real.pi_pos.le hδ)
  have hK : Bornology.IsBounded K := (hK'.cthickening (δ := δ)).subset fun p hp =>
    let ⟨q, hq, hpq⟩ := h p hp
    Metric.mem_cthickening_of_dist_le p q δ K' hq hpq
  refine support_function_geometry.width_perturbation_bound hK hK' 0 δ fun θ => support_function_geometry.support_function_upper_least kernel_nonzero_3 fun p hp => ?_
  obtain ⟨q, hq, hpq⟩ := h p hp
  rw [support_function_geometry.zero_support_function_geometry]
  linarith [support_function_geometry.support_function_lipschitz_in_point_support_function_geometry_2 θ p q, support_function_geometry.support_function_le_support_function_upper hK' hq θ]

theorem diameter_finite_set_approx (hK : Bornology.IsBounded K) (kernel_nonzero_3 : K.Nonempty) {ε : ℝ} (hε : 0 < ε) :
    ∃ S : Finset euclidean_plane, S.Nonempty ∧ (S : Set euclidean_plane) ⊆ K ∧ mean_width K - ε ≤ mean_width S := by
  have product_valuation_bound_relation_valuation_construction : TotallyBounded K := hK.isCompact_closure.totallyBounded.subset subset_closure
  have hδ : 0 < ε / Real.pi := div_pos hε Real.pi_pos
  obtain ⟨S, hSK, hfin, hcover⟩ := Metric.finite_approx_of_totallyBounded product_valuation_bound_relation_valuation_construction _ hδ
  have box_extension_bound : ∀ p ∈ K, ∃ q ∈ S, dist p q ≤ ε / Real.pi := fun p hp => by
    obtain ⟨q, hq, hpq⟩ := Set.mem_iUnion₂.1 (hcover hp)
    exact ⟨q, hq, (Metric.mem_ball.1 hpq).le⟩
  lift S to Finset euclidean_plane using hfin
  obtain ⟨p, hp⟩ := kernel_nonzero_3
  obtain ⟨q, hq, -⟩ := box_extension_bound p hp
  refine ⟨S, ⟨q, hq⟩, hSK, ?_⟩
  have h := diameter_approx_bound_indexed_norm_entropy_fiber_2 S.finite_toSet.isBounded hδ.le box_extension_bound
  rw [mul_div_cancel₀ _ Real.pi_ne_zero] at h
  linarith

end sets

theorem nonneg_indexed_norm_entropy_fiber_2 (y : V → euclidean_plane) : 0 ≤ eval_subst_valuation y := schmidt_bound_equals_mean_width_of_range y ▸ diameter_nonneg_indexed_norm_entropy_fiber (support_function_geometry.range_is_bounded y)

theorem convex_hull_monotone_indexed_norm_entropy_fiber_2 (y : V → euclidean_plane) (y' : V' → euclidean_plane) (h : ∀ v, y v ∈ convexHull ℝ (Set.range y')) :
    eval_subst_valuation y ≤ eval_subst_valuation y' := by
  rw [schmidt_bound_equals_mean_width_of_range, schmidt_bound_equals_mean_width_of_range, ← diameter_convex_hull_eq (support_function_geometry.range_is_bounded y')]
  exact diameter_monotone (Set.range_subset_iff.2 h) (isBounded_convexHull.2 (support_function_geometry.range_is_bounded y'))

theorem length_range_invariant (y : V → euclidean_plane) (y' : V' → euclidean_plane) (h : Set.range y = Set.range y') : eval_subst_valuation y = eval_subst_valuation y' := by
  rw [schmidt_bound_equals_mean_width_of_range, schmidt_bound_equals_mean_width_of_range, h]

theorem length_scaling (y : V → euclidean_plane) {t : ℝ} (ht : 0 ≤ t) : eval_subst_valuation (fun v => t • y v) = t * eval_subst_valuation y := by
  rw [schmidt_bound_equals_mean_width_of_range, schmidt_bound_equals_mean_width_of_range, ← diameter_smul_indexed_norm_entropy_fiber_2 (support_function_geometry.range_is_bounded y) ht, Set.smul_set_range]

theorem length_translation_invariant (y : V → euclidean_plane) (c : euclidean_plane) : eval_subst_valuation (fun v => y v + c) = eval_subst_valuation y := by
  rcases isEmpty_or_nonempty V with hV | hV
  · exact length_range_invariant _ _ (by rw [Set.range_eq_empty, Set.range_eq_empty])
  simp only [schmidt_bound_equals_mean_width_of_range, mean_width, support_function_geometry.support_of_range_translation]
  rw [intervalIntegral.integral_add ((support_function_geometry.support_of_range_continuous y).intervalIntegrable _ _)
    ((support_function_geometry.support_function_continuous_in_theta c).intervalIntegrable _ _), support_function_geometry.sin_cos_integral_full_period_zero, add_zero]

theorem length_constant_map_zero (p : euclidean_plane) : eval_subst_valuation (fun _ : V => p) = 0 := by
  refine le_antisymm ?_ (nonneg_indexed_norm_entropy_fiber_2 _)
  rw [schmidt_bound_equals_mean_width_of_range, ← diameter_singleton_zero p]
  exact diameter_monotone Set.range_const_subset Bornology.isBounded_singleton

theorem length_perturbation_bound (y y' : V → euclidean_plane) {δ : ℝ} (hδ : 0 ≤ δ) (h : ∀ v, dist (y v) (y' v) ≤ δ) :
    eval_subst_valuation y ≤ eval_subst_valuation y' + Real.pi * δ := by
  rw [schmidt_bound_equals_mean_width_of_range, schmidt_bound_equals_mean_width_of_range]
  refine diameter_approx_bound_indexed_norm_entropy_fiber_2 (support_function_geometry.range_is_bounded y') hδ ?_
  rintro _ ⟨v, rfl⟩
  exact ⟨y' v, ⟨v, rfl⟩, h v⟩

theorem length_two_points (p q : euclidean_plane) : eval_subst_valuation ![p, q] = dist p q := by rw [schmidt_bound_equals_mean_width_of_range, diameter_two_points]

theorem length_three_points (p q r : euclidean_plane) : eval_subst_valuation ![p, q, r] = (dist p q + dist q r + dist r p) / 2 := by
  have hint : ∀ d : euclidean_plane, IntervalIntegrable (fun θ => |support_function_theta θ d|) MeasureTheory.volume 0 (0 + Real.pi) :=
    fun d => (support_function_geometry.support_function_continuous_in_theta d).abs.intervalIntegrable _ _
  have h := support_function_geometry.width_via_support_function_symmetric (support_function_geometry.range_is_bounded ![p, q, r])
  simp only [support_function_geometry.width_three_points_identity] at h
  rw [intervalIntegral.integral_div, intervalIntegral.integral_add ((hint _).add (hint _)) (hint _),
    intervalIntegral.integral_add (hint _) (hint _), support_function_geometry.abs_sin_cos_integral_half_period, support_function_geometry.abs_sin_cos_integral_half_period,
    support_function_geometry.abs_sin_cos_integral_half_period] at h
  rw [schmidt_bound_equals_mean_width_of_range, dist_eq_norm, dist_eq_norm, dist_eq_norm]
  linarith

private theorem dist_formula_2d (a b c d : ℝ) : dist (!₂[a, b] : euclidean_plane) !₂[c, d] = √((d - b) ^ 2 + (a - c) ^ 2) := by
  rw [dist_eq_norm, support_function_geometry.norm_eq_sqrt_sum_sq]
  congr 1
  simp; ring

theorem length_trapezoid_tour {a a' c c' L : ℝ} (ha : a ≤ a') (hc : c ≤ c') (hL : 0 ≤ L) :
    eval_subst_valuation ![!₂[a, 0], !₂[a', 0], !₂[c, L], !₂[c', L]] =
      ((a' - a) + (c' - c) + √(L ^ 2 + (a - c) ^ 2) + √(L ^ 2 + (a' - c') ^ 2)) / 2 := by
  have _ := hL
  have hπ := Real.pi_pos
  have h := support_function_geometry.width_via_support_function_halves (support_function_geometry.range_is_bounded ![!₂[a, 0], !₂[a', 0], !₂[c, L], !₂[c', L]]) (-(Real.pi / 2))
  rw [support_function_geometry.integral_congr_on_interval (by linarith) fun θ hθ => support_function_geometry.width_four_points_cos_nonneg_support_function_geometry_2 (L := L) ha hc
      (Real.cos_nonneg_of_mem_Icc ⟨hθ.1, by linarith [hθ.2]⟩),
    support_function_geometry.integral_congr_on_interval (by linarith) fun θ hθ => support_function_geometry.width_four_points_cos_nonpos_support_function_geometry_2 (L := L) ha hc
      (Real.cos_nonpos_of_pi_div_two_le_of_le (by linarith [hθ.1]) (by linarith [hθ.2])),
    support_function_geometry.max_sin_cos_integral_half_period, support_function_geometry.max_sin_cos_integral_half_period, dist_formula_2d, dist_formula_2d, Real.sin_add_pi, Real.cos_add_pi] at h
  simp only [Real.sin_neg, Real.cos_neg, Real.sin_pi_div_two, Real.cos_pi_div_two, sub_zero,
    Matrix.cons_val_zero] at h
  rw [schmidt_bound_equals_mean_width_of_range]
  linarith

theorem sqrt_bound_approximation {L x : ℝ} (hL : 0 < L) :
    L + x ^ 2 / (2 * L) - x ^ 4 / (8 * L ^ 3) ≤ √(L ^ 2 + x ^ 2) ∧ √(L ^ 2 + x ^ 2) ≤ L + x ^ 2 / (2 * L) := by
  obtain ⟨s, hs⟩ : ∃ s, √(L ^ 2 + x ^ 2) = L + s := ⟨√(L ^ 2 + x ^ 2) - L, by ring⟩
  have hs0 : 0 ≤ s := by
    have : L ≤ √(L ^ 2 + x ^ 2) := Real.le_sqrt_of_sq_le (by linarith [sq_nonneg x])
    linarith
  have hx : x ^ 2 = 2 * L * s + s ^ 2 := by
    have := Real.sq_sqrt (by positivity : 0 ≤ L ^ 2 + x ^ 2)
    rw [hs] at this
    linarith
  have log_height_division_bound : x ^ 2 / (2 * L) = s + s ^ 2 / (2 * L) := by rw [hx]; field_simp
  have h_prod_bound : 0 ≤ s ^ 2 / (2 * L) := by positivity
  have h_house_bound : x ^ 4 / (8 * L ^ 3) = (x ^ 2 / (2 * L)) ^ 2 / (2 * L) := by field_simp; ring
  have hsq : s ^ 2 / (2 * L) ≤ (x ^ 2 / (2 * L)) ^ 2 / (2 * L) := by
    gcongr
    linarith
  rw [hs, h_house_bound]
  constructor <;> linarith

theorem max_x_component_bound (k : V → euclidean_plane) (i : V) : k i 1 ≤ half_mean_width_upper k := by
  have h := support_function_geometry.integral_mono_on_interval Real.pi_pos.le (support_function_geometry.support_function_continuous_in_theta (k i)) (support_function_geometry.support_of_range_continuous k)
    fun θ _ => support_function_geometry.support_le_sup_of_range k i θ
  rw [support_function_geometry.sin_cos_integral_half_period] at h
  unfold half_mean_width_upper
  linarith

theorem max_neg_x_component_bound (k : V → euclidean_plane) (i : V) : -k i 1 ≤ half_mean_width_lower k := by
  have h := support_function_geometry.integral_mono_on_interval (a := Real.pi) (b := 2 * Real.pi) (by linarith [Real.pi_pos])
    (support_function_geometry.support_function_continuous_in_theta (k i)) (support_function_geometry.support_of_range_continuous k) fun θ _ => support_function_geometry.support_le_sup_of_range k i θ
  rw [support_function_geometry.sin_cos_integral_second_half_period] at h
  unfold half_mean_width_lower
  linarith

theorem translation_indexed_norm_entropy_fiber [Nonempty V] (k : V → euclidean_plane) (c : euclidean_plane) : half_mean_width_upper (fun v => k v + c) = half_mean_width_upper k + c 1 := by
  simp only [half_mean_width_upper, support_function_geometry.support_of_range_translation]
  rw [intervalIntegral.integral_add ((support_function_geometry.support_of_range_continuous k).intervalIntegrable _ _)
    ((support_function_geometry.support_function_continuous_in_theta c).intervalIntegrable _ _), support_function_geometry.sin_cos_integral_half_period]
  ring

theorem length_sum_elim_formula (k : V → euclidean_plane) {a a' d : ℝ} (h : ∀ i, a ≤ k i 0 ∧ k i 0 ≤ a' ∧ -d ≤ k i 1) (ha : ∃ i, k i 0 = a)
    (ha' : ∃ i, k i 0 = a') :
    eval_subst_valuation (Sum.elim k ![!₂[a, -d], !₂[a', -d]]) = half_mean_width_upper k + d + (a' - a) / 2 := by
  have hπ := Real.pi_pos
  have h_idempotent_3 : a ≤ a' := (h ha.choose).1.trans (h ha.choose).2.1
  have bound_monotone_exponent : half_mean_width_upper (Sum.elim k ![!₂[a, -d], !₂[a', -d]]) = half_mean_width_upper k := by
    rw [half_mean_width_upper, half_mean_width_upper, support_function_geometry.integral_congr_on_interval hπ.le fun θ hθ => support_function_geometry.support_expansion_lower_bound_invariant k (fun i => (h i).2.2) ha ha'
      (Real.sin_nonneg_of_mem_Icc hθ)]
  have ideal_restriction_norm_bound : half_mean_width_lower (Sum.elim k ![!₂[a, -d], !₂[a', -d]]) = d + (a' - a) / 2 := by
    have s_in_open_unit_ball : ∀ θ ∈ Set.Icc Real.pi (Real.pi + Real.pi), Real.sin θ ≤ 0 := fun θ hθ => by
      have := Real.sin_nonneg_of_nonneg_of_le_pi (x := θ - Real.pi) (by linarith [hθ.1]) (by linarith [hθ.2])
      rwa [Real.sin_sub_pi, neg_nonneg] at this
    rw [half_mean_width_lower, two_mul Real.pi, support_function_geometry.integral_congr_on_interval (by linarith) fun θ hθ => support_function_geometry.support_expansion_upper_bound_formula k h (s_in_open_unit_ball θ hθ),
      support_function_geometry.max_sin_cos_integral_half_period, dist_formula_2d, sub_self, zero_pow two_ne_zero, zero_add, Real.sqrt_sq_eq_abs,
      abs_of_nonpos (sub_nonpos.2 h_idempotent_3)]
    simp; ring
  rw [← diameter_add_decomposition, bound_monotone_exponent, ideal_restriction_norm_bound, add_assoc]

theorem length_lower_bound_perturbed (base : V → euclidean_plane) (k : V' → euclidean_plane) {ϖ Y H δ : ℝ} (hH : 0 < H) (hϖ : 0 ≤ ϖ) (hY : 0 ≤ Y)
    (hb : ∀ v, base v 1 = 0 ∧ -ϖ ≤ base v 0 ∧ base v 0 ≤ Y) (h0 : ∃ i, k i = 0)
    (hk : ∀ i, k i 0 ≤ 0 ∧ ‖k i‖ ≤ δ) :
    eval_subst_valuation (fun o : Option V => o.elim !₂[0, H] base) + half_mean_width_upper k - δ * (Y / H) ^ 2 - δ * (ϖ / H) ≤
      eval_subst_valuation (Sum.elim base fun i => !₂[0, H] + k i) := by
  have kernel_nonzero_3 : Nonempty V' := ⟨h0.choose⟩
  have hδ : 0 ≤ δ := (norm_nonneg _).trans (hk h0.choose).2
  have hπ := Real.pi_div_two_pos
  have hmono := support_function_geometry.option_elim_support_le_sum_elim base k !₂[0, H] h0
  set A : Option V → euclidean_plane := fun o => o.elim !₂[0, H] base with hA
  set B : V ⊕ V' → euclidean_plane := Sum.elim base fun i => !₂[0, H] + k i with hB
  set f : ℝ → ℝ := fun θ => support_function_set (Set.range B) θ - support_function_set (Set.range A) θ - support_function_set (Set.range k) θ with hf
  have hermitian_matrix_eq := support_function_geometry.support_of_range_continuous A
  have h_nonvanishing_3 := support_function_geometry.support_of_range_continuous B
  have h_pair_elim := support_function_geometry.support_of_range_continuous k
  have hcf : Continuous f := (h_nonvanishing_3.fun_sub hermitian_matrix_eq).fun_sub h_pair_elim
  set φ := min (Y / H) (Real.pi / 2) with hφ
  set ψ := min (ϖ / H) (Real.pi / 2) with hψ
  have phi_bound : 0 ≤ φ := le_min (div_nonneg hY hH.le) hπ.le
  have psi_zero_eq : 0 ≤ ψ := le_min (div_nonneg hϖ hH.le) hπ.le
  have hφ1 : φ ≤ Y / H := min_le_left _ _
  have h_cont_diff_local_inverse : ψ ≤ ϖ / H := min_le_left _ _
  have hφ2 : φ ≤ Real.pi / 2 := min_le_right _ _
  have h_cont_diff_at : ψ ≤ Real.pi / 2 := min_le_right _ _
  have h_integral_lower_bound := support_function_geometry.integral_lower_bound_by_constant (c := -(δ * (Y / H))) phi_bound hcf fun θ hθ => by
    linarith [hmono θ, support_function_geometry.support_bounded_by_delta_times_s hk hθ.1 (hθ.2.trans hφ1) (hθ.2.trans hφ2)]
  have analytic_lift_with_order_preservation := support_function_geometry.integral_lower_bound_by_constant (a := φ) (b := Real.pi - ψ) (c := 0) (by linarith) hcf fun θ hθ => by
    linarith [support_function_geometry.option_elim_plus_k_support_le_sum_elim base k !₂[0, H] fun v => support_function_geometry.support_point_on_axis_le_vertical hH hϖ hY (hb v) hθ.1 hθ.2]
  have h_integral_lower_bound_2 := support_function_geometry.integral_lower_bound_by_constant (a := Real.pi - ψ) (b := Real.pi) (c := -δ) (by linarith) hcf fun θ _ => by
    linarith [hmono θ, support_function_geometry.support_bounded_by_norm (fun i => (hk i).2) θ]
  have hsum : ∫ θ in (0 : ℝ)..Real.pi, f θ = 2 * (half_mean_width_upper B - half_mean_width_upper A - half_mean_width_upper k) := by
    rw [intervalIntegral.integral_sub ((h_nonvanishing_3.fun_sub hermitian_matrix_eq).intervalIntegrable _ _) (h_pair_elim.intervalIntegrable _ _),
      intervalIntegral.integral_sub (h_nonvanishing_3.intervalIntegrable _ _) (hermitian_matrix_eq.intervalIntegrable _ _), half_mean_width_upper, half_mean_width_upper, half_mean_width_upper]
    ring
  rw [← intervalIntegral.integral_add_adjacent_intervals (hcf.intervalIntegrable 0 φ) (hcf.intervalIntegrable _ _),
    ← intervalIntegral.integral_add_adjacent_intervals (hcf.intervalIntegrable φ (Real.pi - ψ))
      (hcf.intervalIntegrable _ _)] at hsum
  have ideal_restriction_norm_bound : half_mean_width_lower A ≤ half_mean_width_lower B :=
    div_le_div_of_nonneg_right (support_function_geometry.integral_mono_on_interval (by linarith) hermitian_matrix_eq h_nonvanishing_3 fun θ _ => hmono θ) zero_le_two
  have e1 : φ * (δ * (Y / H)) ≤ Y / H * (δ * (Y / H)) :=
    mul_le_mul_of_nonneg_right hφ1 (mul_nonneg hδ (phi_bound.trans hφ1))
  have e2 : ψ * δ ≤ ϖ / H * δ := mul_le_mul_of_nonneg_right h_cont_diff_local_inverse hδ
  have ratio_bilinear_derivation_difference : 0 ≤ φ * (δ * (Y / H)) := mul_nonneg phi_bound (mul_nonneg hδ (phi_bound.trans hφ1))
  have bounded_rational_projection_from_linear_map : 0 ≤ ψ * δ := mul_nonneg psi_zero_eq hδ
  rw [← diameter_add_decomposition, ← diameter_add_decomposition]
  linarith

theorem length_option_elim_difference (y : V → euclidean_plane) {u v : V} {H : ℝ} (hu : y u = 0) (boolean_component_weight : y v = !₂[0, H])
    (hy : ∀ w, 0 ≤ y w 0 ∧ 0 ≤ y w 1 ∧ y w 1 ≤ H) (b : euclidean_plane) (hb : b 0 ≤ 0 ∧ 0 ≤ b 1 ∧ b 1 ≤ H) :
    eval_subst_valuation (fun o : Option V => o.elim b y) - eval_subst_valuation y = eval_subst_valuation ![0, !₂[0, H], b] - H := by
  have h_edge_surj : eval_subst_valuation ![0, !₂[0, H]] = H := by
    rw [length_two_points, dist_zero_left, support_function_geometry.norm_eq_sqrt_sum_sq]
    simpa using Real.sqrt_sq (hb.2.1.trans hb.2.2)
  have h := support_function_geometry.option_elim_support_difference_equals_three_point y hu boolean_component_weight hy b hb
  conv_rhs => enter [2]; rw [← h_edge_surj]
  simp only [schmidt_bound_equals_mean_width_of_range]
  exact le_antisymm
    (support_function_geometry.width_difference_monotone (support_function_geometry.range_is_bounded _) (support_function_geometry.range_is_bounded _) (support_function_geometry.range_is_bounded _)
      (support_function_geometry.range_is_bounded _) fun θ => (h θ).le)
    (support_function_geometry.width_difference_monotone (support_function_geometry.range_is_bounded _) (support_function_geometry.range_is_bounded _) (support_function_geometry.range_is_bounded _)
      (support_function_geometry.range_is_bounded _) fun θ => (h θ).ge)

theorem flat_reflection_exists_indexed_norm_entropy_fiber_2 (F : Flat) (h : F.diophantine_approximation_main_5) : ∃ G : Flat, G.diophantine_approximation_main_5 ∧
    ∀ x : valuation_data_entropy_decomposition_determinant_3 euclidean_plane, G.val x = F.val { x with y := fun v => !₂[x.y v 0, -x.y v 1] } := by
  let σ : euclidean_plane → euclidean_plane := fun p => !₂[p 0, -p 1]
  have hdist : ∀ p q, dist (σ p) (σ q) = dist p q := fun p q => by
    rw [dist_formula_2d, dist_eq_norm, support_function_geometry.norm_eq_sqrt_sum_sq, PiLp.sub_apply, PiLp.sub_apply]
    congr 1
    ring
  have aeval_scaling_homogeneous_norm_and_integral_dependence : ∀ (t : ℝ) p, σ (t • p) = t • σ p := fun t p => by
    ext i
    fin_cases i <;> simp [σ]
  refine ⟨⟨F.tovaluation_class_entropy_decomposition_determinant_2.reindex_T σ, fun p q => by rw [valuation_class_entropy_decomposition_determinant_2.map_d_valuation, F.dist_eq_2, hdist]⟩, fun x t ht => ?_, fun _ => rfl⟩
  have hx := h { x with y := fun v => σ (x.y v) } t ht
  simp only [← aeval_scaling_homogeneous_norm_and_integral_dependence] at hx
  exact hx

end entropy_decomposition_determinant.indexed_norm_entropy_fiber
