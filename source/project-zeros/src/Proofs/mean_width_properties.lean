module

public import Proofs.empty_module_3
public import Proofs.support_function_mean_width
import Proofs.support_function_width

@[expose] public section

open Finset Filter Topology
noncomputable section
namespace entropy_decomposition_determinant.indexed_norm_entropy_fiber
open Flat (eval_subst_valuation)
open support_function_geometry hiding support_function_of_set_continuous
variable {V V' : Type} [Fintype V] [Fintype V']

theorem eq_range (y : V → euclidean_plane) : eval_subst_valuation y = mean_width (Set.range y) := by
  simp only [Flat.eval_subst_valuation, mean_width, support_function_range_formula]

section sets
variable {K K' : Set euclidean_plane}

theorem support_function_of_set_continuous (hK : Bornology.IsBounded K) : Continuous (support_function_set K) :=
  support_function_geometry.support_function_of_set_continuous hK

theorem singleton_zero_2 (p : euclidean_plane) : mean_width {p} = 0 := by
  simp only [mean_width, support_function_of_singleton, sin_cos_integral_full_period_zero, zero_div]

private theorem empty_zero_indexed_norm_entropy_fiber : mean_width ∅ = 0 := by simp [mean_width, support_function_empty_set]

private theorem mono_nonempty (h : K ⊆ K') (kernel_nonzero_2 : K.Nonempty)
    (hK' : Bornology.IsBounded K') : mean_width K ≤ mean_width K' := by
  simpa using support_function_bound_by_translation (hK'.subset h) hK' 0 0 fun θ => by
    simpa [support_function_at_zero] using support_function_of_set_monotone h kernel_nonzero_2 hK' θ

theorem nonneg_indexed_norm_entropy_fiber_3 (hK : Bornology.IsBounded K) : 0 ≤ mean_width K := by
  rcases K.eq_empty_or_nonempty with rfl | ⟨p, hp⟩
  · exact empty_zero_indexed_norm_entropy_fiber.ge
  · exact (singleton_zero_2 p).ge.trans (mono_nonempty (by simpa using hp) ⟨p, rfl⟩ hK)

theorem mono_indexed_norm_entropy_fiber_3 (h : K ⊆ K') (hK' : Bornology.IsBounded K') : mean_width K ≤ mean_width K' := by
  rcases K.eq_empty_or_nonempty with rfl | kernel_nonzero_2
  · exact empty_zero_indexed_norm_entropy_fiber.le.trans (nonneg_indexed_norm_entropy_fiber_3 hK')
  · exact mono_nonempty h kernel_nonzero_2 hK'

theorem convex_hull_eq (hK : Bornology.IsBounded K) : mean_width (convexHull ℝ K) = mean_width K := by
  rw [mean_width, mean_width, support_function_convexHull hK]

private theorem diameter_of_pair (p q : euclidean_plane) : mean_width (Set.range ![p, q]) = dist p q := by
  simp only [mean_width, support_function_pair, integral_max_two_sinusoids_full_period]; ring

theorem dist_le_diameter_indexed_norm_entropy_fiber_3 (hK : Bornology.IsBounded K) {p q : euclidean_plane} (hp : p ∈ K) (hq : q ∈ K) :
    dist p q ≤ mean_width K := by
  rw [← diameter_of_pair]
  exact mono_indexed_norm_entropy_fiber_3 (Set.range_subset_iff.2 fun i => by fin_cases i <;> simpa) hK

open Pointwise in
theorem diameter_add_add (hK : Bornology.IsBounded K) (hK' : Bornology.IsBounded K') (h : K.Nonempty)
    (h' : K'.Nonempty) : mean_width (K + K') = mean_width K + mean_width K' := by
  simp only [mean_width, support_function_add hK hK' h h']
  rw [intervalIntegral.integral_add ((support_function_of_set_continuous hK).intervalIntegrable _ _)
    ((support_function_of_set_continuous hK').intervalIntegrable _ _), add_div]

open Pointwise in
theorem diameter_smul_indexed_norm_entropy_fiber_3 (hK : Bornology.IsBounded K) {t : ℝ} (ht : 0 ≤ t) : mean_width (t • K) = t * mean_width K := by
  simp only [mean_width, support_function_smul K ht, intervalIntegral.integral_const_mul]; ring

theorem diameter_approx_bound_indexed_norm_entropy_fiber_3 (hK' : Bornology.IsBounded K') {δ : ℝ} (hδ : 0 ≤ δ)
    (h : ∀ p ∈ K, ∃ q ∈ K', dist p q ≤ δ) : mean_width K ≤ mean_width K' + Real.pi * δ := by
  rcases K.eq_empty_or_nonempty with rfl | kernel_nonzero_2
  · rw [empty_zero_indexed_norm_entropy_fiber]; exact add_nonneg (nonneg_indexed_norm_entropy_fiber_3 hK') (mul_nonneg Real.pi_pos.le hδ)
  have hK : Bornology.IsBounded K := hK'.cthickening.subset fun p hp =>
    let ⟨q, hq, hd⟩ := h p hp; Metric.mem_cthickening_of_dist_le p q δ K' hq hd
  refine support_function_bound_by_translation hK hK' 0 δ fun θ => support_function_of_set_least_upper_bound kernel_nonzero_2 fun p hp => ?_
  obtain ⟨q, hq, hd⟩ := h p hp
  linarith [support_function_lipschitz_in_point_support_function_geometry_3 θ p q, support_function_le_support_function_of_set hK' hq θ, support_function_at_zero θ]

theorem diameter_finite_approximation (hK : Bornology.IsBounded K) (kernel_nonzero_2 : K.Nonempty) {ε : ℝ} (hε : 0 < ε) :
    ∃ S : Finset euclidean_plane, S.Nonempty ∧ (S : Set euclidean_plane) ⊆ K ∧ mean_width K - ε ≤ mean_width S := by
  obtain ⟨t, weighted_sum_bound_sieve_approximation_implications, htf, hcov⟩ := Metric.finite_approx_of_totallyBounded
    (hK.isCompact_closure.totallyBounded.subset subset_closure) (ε / Real.pi) (by positivity)
  have Z_satisfies_relation : ∀ p ∈ K, ∃ q ∈ (htf.toFinset : Set euclidean_plane), dist p q ≤ ε / Real.pi := fun p hp => by
    obtain ⟨q, hq, hpq⟩ := Set.mem_iUnion₂.1 (hcov hp)
    exact ⟨q, by simpa using hq, (Metric.mem_ball.1 hpq).le⟩
  obtain ⟨p, hp⟩ := kernel_nonzero_2
  refine ⟨htf.toFinset, ?_, by simpa using weighted_sum_bound_sieve_approximation_implications, ?_⟩
  · obtain ⟨q, hq, -⟩ := Z_satisfies_relation p hp
    exact ⟨q, by simpa using hq⟩
  · have := diameter_approx_bound_indexed_norm_entropy_fiber_3 (Finset.finite_toSet _).isBounded (by positivity) Z_satisfies_relation
    have e : Real.pi * (ε / Real.pi) = ε := by field_simp
    linarith

end sets

theorem perimeter_plus_area_equals_mean_sup_projection (y : V → euclidean_plane) : half_mean_width_upper y + half_mean_width_lower y = eval_subst_valuation y := by
  rw [eq_range, mean_width, half_mean_width_upper, half_mean_width_lower, ← add_div, intervalIntegral.integral_add_adjacent_intervals] <;>
    exact (support_of_range_continuous y).intervalIntegrable _ _

theorem nonneg_indexed_norm_entropy_fiber_4 (y : V → euclidean_plane) : 0 ≤ eval_subst_valuation y := by
  rw [eq_range]; exact nonneg_indexed_norm_entropy_fiber_3 (range_isBounded y)

theorem convex_hull_monotone_indexed_norm_entropy_fiber_3 (y : V → euclidean_plane) (y' : V' → euclidean_plane)
    (h : ∀ v, y v ∈ convexHull ℝ (Set.range y')) : eval_subst_valuation y ≤ eval_subst_valuation y' := by
  rw [eq_range, eq_range, ← convex_hull_eq (range_isBounded y')]
  exact mono_indexed_norm_entropy_fiber_3 (Set.range_subset_iff.2 h) (isBounded_convexHull.2 (range_isBounded y'))

theorem range_eq_2 (y : V → euclidean_plane) (y' : V' → euclidean_plane) (h : Set.range y = Set.range y') :
    eval_subst_valuation y = eval_subst_valuation y' := by
  rw [eq_range, eq_range, h]

theorem smul_indexed_norm_entropy_fiber (y : V → euclidean_plane) {t : ℝ} (ht : 0 ≤ t) : eval_subst_valuation (fun v => t • y v) = t * eval_subst_valuation y := by
  rw [eq_range, eq_range, ← diameter_smul_indexed_norm_entropy_fiber_3 (range_isBounded y) ht, Set.smul_set_range]

theorem translation_invariant_indexed_norm_entropy_fiber (y : V → euclidean_plane) (c : euclidean_plane) : eval_subst_valuation (fun v => y v + c) = eval_subst_valuation y := by
  cases isEmpty_or_nonempty V
  · exact congrArg eval_subst_valuation (funext fun v => isEmptyElim v)
  rw [eq_range, eq_range, mean_width, mean_width]
  simp only [support_function_range_translate]
  rw [intervalIntegral.integral_add ((support_of_range_continuous y).intervalIntegrable _ _)
    ((support_function_continuous_in_theta c).intervalIntegrable _ _), sin_cos_integral_full_period_zero, add_zero]

theorem constant_zero_indexed_norm_entropy_fiber (p : euclidean_plane) : eval_subst_valuation (fun _ : V => p) = 0 := by
  cases isEmpty_or_nonempty V
  · rw [eq_range, Set.range_eq_empty, empty_zero_indexed_norm_entropy_fiber]
  · rw [eq_range, Set.range_const, singleton_zero_2]

theorem approx_bound_indexed_norm_entropy_fiber (y y' : V → euclidean_plane) {δ : ℝ} (hδ : 0 ≤ δ) (h : ∀ v, dist (y v) (y' v) ≤ δ) :
    eval_subst_valuation y ≤ eval_subst_valuation y' + Real.pi * δ := by
  rw [eq_range, eq_range]
  exact diameter_approx_bound_indexed_norm_entropy_fiber_3 (range_isBounded y') hδ (by rintro _ ⟨v, rfl⟩; exact ⟨y' v, ⟨v, rfl⟩, h v⟩)

theorem length_two_points (p q : euclidean_plane) : eval_subst_valuation ![p, q] = dist p q := by rw [eq_range, diameter_of_pair]

theorem triangle_x (p q r : euclidean_plane) : eval_subst_valuation ![p, q, r] = (dist p q + dist q r + dist r p) / 2 := by
  have hc : ∀ d, Continuous fun θ => |support_function_theta θ d| := fun d => (support_function_continuous_in_theta d).abs
  have h2 := support_function_folded_integral (range_isBounded ![p, q, r])
  simp only [width_triangle_sum_formula] at h2
  rw [intervalIntegral.integral_div, intervalIntegral.integral_add, intervalIntegral.integral_add,
    integral_abs_sinusoid_over_half_period, integral_abs_sinusoid_over_half_period, integral_abs_sinusoid_over_half_period] at h2
  · rw [eq_range, dist_eq_norm, dist_eq_norm, dist_eq_norm]; linarith
  all_goals first
    | exact ((hc _).add (hc _)).intervalIntegrable _ _
    | exact (hc _).intervalIntegrable _ _

private theorem dist_2d_points (a b c d : ℝ) :
    dist (!₂[a, b] : euclidean_plane) !₂[c, d] = √((d - b) ^ 2 + (a - c) ^ 2) := by
  rw [dist_eq_norm, norm_eq_sqrt_sum_sq]; congr 1; simp; ring

theorem perimeter_trapezoid_formula {a a' c c' L : ℝ} (ha : a ≤ a') (hc : c ≤ c') (hL : 0 ≤ L) :
    eval_subst_valuation ![!₂[a, 0], !₂[a', 0], !₂[c, L], !₂[c', L]] =
      ((a' - a) + (c' - c) + √(L ^ 2 + (a - c) ^ 2) + √(L ^ 2 + (a' - c') ^ 2)) / 2 := by
  have h2 := support_function_decomposition_two_halves (range_isBounded ![!₂[a, 0], !₂[a', 0], !₂[c, L], !₂[c', L]])
    (-(Real.pi / 2))
  rw [integral_congruence (b := -(Real.pi / 2) + Real.pi) (by linarith [Real.pi_pos])
      fun θ hθ => width_four_points_cos_nonneg_support_function_geometry_3 ha hc
        (Real.cos_nonneg_of_mem_Icc ⟨hθ.1, by linarith [hθ.2]⟩),
    integral_congruence (b := -(Real.pi / 2) + Real.pi + Real.pi) (by linarith [Real.pi_pos])
      fun θ hθ => width_four_points_cos_nonpos_support_function_geometry_3 ha hc
        (Real.cos_nonpos_of_pi_div_two_le_of_le (by linarith [hθ.1]) (by linarith [hθ.2])),
    integral_max_two_sinusoids_over_half_period, integral_max_two_sinusoids_over_half_period, dist_2d_points, dist_2d_points,
    show -(Real.pi / 2) + Real.pi = Real.pi / 2 by ring] at h2
  rw [eq_range]; simp at h2 ⊢; linarith

theorem sqrt_upper_lower_bounds {L x : ℝ} (hL : 0 < L) :
    L + x ^ 2 / (2 * L) - x ^ 4 / (8 * L ^ 3) ≤ √(L ^ 2 + x ^ 2) ∧
      √(L ^ 2 + x ^ 2) ≤ L + x ^ 2 / (2 * L) := by
  set r := √(L ^ 2 + x ^ 2)
  have hsq : r ^ 2 = L ^ 2 + x ^ 2 := Real.sq_sqrt (by positivity)
  have hs : 0 ≤ r - L := by nlinarith [Real.sqrt_nonneg (L ^ 2 + x ^ 2), sq_nonneg x]
  have hx : x ^ 2 = 2 * L * (r - L) + (r - L) ^ 2 := by linear_combination -hsq
  constructor
  · have e : x ^ 2 / (2 * L) - x ^ 4 / (8 * L ^ 3) =
        (r - L) - (r - L) ^ 3 / (2 * L ^ 2) - (r - L) ^ 4 / (8 * L ^ 3) := by
      rw [show x ^ 4 = (x ^ 2) ^ 2 by ring, hx]; field_simp; ring
    have : 0 ≤ (r - L) ^ 3 / (2 * L ^ 2) := by positivity
    have : 0 ≤ (r - L) ^ 4 / (8 * L ^ 3) := by positivity
    linarith
  · have : r - L ≤ x ^ 2 / (2 * L) := by
      rw [le_div_iff₀ (by positivity), hx]; nlinarith [sq_nonneg (r - L)]
    linarith

theorem max_component_ge_first_coord (k : V → euclidean_plane) (i : V) : k i 1 ≤ half_mean_width_upper k := by
  have := integral_monotonicity_support_function_geometry Real.pi_pos.le (support_function_continuous_in_theta (k i)) (support_of_range_continuous k)
    fun θ _ => support_function_ge_support_point k i θ
  rw [integral_sin_component_over_zero_to_pi] at this
  rw [half_mean_width_upper]; linarith

theorem max_neg_component_ge_neg_coord (k : V → euclidean_plane) (i : V) : -k i 1 ≤ half_mean_width_lower k := by
  have := integral_monotonicity_support_function_geometry (a := Real.pi) (b := 2 * Real.pi) (by linarith [Real.pi_pos])
    (support_function_continuous_in_theta (k i))
    (support_of_range_continuous k) fun θ _ => support_function_ge_support_point k i θ
  rw [integral_sin_component_over_pi_to_two_pi] at this
  rw [half_mean_width_lower]; linarith

theorem max_shift_by_constant [Nonempty V] (k : V → euclidean_plane) (c : euclidean_plane) :
    half_mean_width_upper (fun v => k v + c) = half_mean_width_upper k + c 1 := by
  simp only [half_mean_width_upper, support_function_range_translate]
  rw [intervalIntegral.integral_add ((support_of_range_continuous k).intervalIntegrable _ _)
    ((support_function_continuous_in_theta c).intervalIntegrable _ _), integral_sin_component_over_zero_to_pi]; ring

theorem perimeter_bounded_below_by_max_and_span (k : V → euclidean_plane) {a a' d : ℝ} (h : ∀ i, a ≤ k i 0 ∧ k i 0 ≤ a' ∧ -d ≤ k i 1)
    (ha : ∃ i, k i 0 = a) (ha' : ∃ i, k i 0 = a') :
    eval_subst_valuation (Sum.elim k ![!₂[a, -d], !₂[a', -d]]) = half_mean_width_upper k + d + (a' - a) / 2 := by
  obtain ⟨i, hi⟩ := ha
  have h_idempotent_9 : a ≤ a' := hi ▸ (h i).2.1
  have bound_monotone_exponent : half_mean_width_upper (Sum.elim k ![!₂[a, -d], !₂[a', -d]]) = half_mean_width_upper k := by
    rw [half_mean_width_upper, half_mean_width_upper, integral_congruence Real.pi_pos.le fun θ hθ => width_add_bottom_points_no_change k
      (fun i => (h i).2.2) ⟨i, hi⟩ ha' (Real.sin_nonneg_of_nonneg_of_le_pi hθ.1 hθ.2)]
  have ideal_restriction_norm_bound : half_mean_width_lower (Sum.elim k ![!₂[a, -d], !₂[a', -d]]) = d + (a' - a) / 2 := by
    rw [half_mean_width_lower, integral_congruence (a := Real.pi) (b := 2 * Real.pi) (by linarith [Real.pi_pos])
      fun θ hθ => width_add_bottom_points_sin_nonpos k h (by
        have := Real.sin_nonneg_of_nonneg_of_le_pi (sub_nonneg.2 hθ.1) (by linarith [hθ.2])
        rw [Real.sin_sub_pi] at this; linarith),
      two_mul, integral_max_two_sinusoids_over_half_period, dist_2d_points]
    simp [Real.sqrt_sq_eq_abs, abs_of_nonpos (sub_nonpos.2 h_idempotent_9)]; ring
  rw [← perimeter_plus_area_equals_mean_sup_projection, bound_monotone_exponent, ideal_restriction_norm_bound]; ring

theorem perimeter_perturbation_lower_bound (base : V → euclidean_plane) (k : V' → euclidean_plane) {ϖ Y H δ : ℝ} (hH : 0 < H) (hϖ : 0 ≤ ϖ)
    (hY : 0 ≤ Y) (hb : ∀ v, base v 1 = 0 ∧ -ϖ ≤ base v 0 ∧ base v 0 ≤ Y) (h0 : ∃ i, k i = 0)
    (hk : ∀ i, k i 0 ≤ 0 ∧ ‖k i‖ ≤ δ) :
    eval_subst_valuation (fun o : Option V => o.elim !₂[0, H] base) + half_mean_width_upper k - δ * (Y / H) ^ 2 - δ * (ϖ / H) ≤
      eval_subst_valuation (Sum.elim base fun i => !₂[0, H] + k i) := by
  obtain ⟨i0, kernel_preservation_bounded_height_polynomials_and_eigenform_exi⟩ := h0
  have : Nonempty V' := ⟨i0⟩
  have hδ : 0 ≤ δ := (norm_nonneg _).trans (kernel_preservation_bounded_height_polynomials_and_eigenform_exi ▸ (hk i0).2)
  set A := fun o : Option V => o.elim !₂[0, H] base
  set B := Sum.elim base fun i => !₂[0, H] + k i
  set φ := min (Y / H) (Real.pi / 2)
  set ψ := min (ϖ / H) (Real.pi / 2)
  have hφ : 0 ≤ φ := le_min (by positivity) (by positivity)
  have hψ : 0 ≤ ψ := le_min (by positivity) (by positivity)
  have hφψ : φ ≤ Real.pi - ψ := by
    linarith [min_le_right (Y / H) (Real.pi / 2), min_le_right (ϖ / H) (Real.pi / 2)]
  have mono := width_option_le_sum_elim base k !₂[0, H] ⟨i0, kernel_preservation_bounded_height_polynomials_and_eigenform_exi⟩
  let f θ := support_function_set (Set.range B) θ - support_function_set (Set.range A) θ - support_function_set (Set.range k) θ
  have hf : Continuous f := ((support_of_range_continuous B).sub (support_of_range_continuous A)).sub
    (support_of_range_continuous k)
  have i_two_ge_one := integral_lower_bound_by_constant hφ hf fun θ hθ => show -(δ * (Y / H)) ≤ f θ by
    linarith [mono θ, width_bounded_by_delta_times_s hk hθ.1 (hθ.2.trans (min_le_left _ _))
      (hθ.2.trans (min_le_right _ _))]
  have alpha_plus_three_le_two_pow_i_two := integral_lower_bound_by_constant hφψ hf fun θ hθ => show 0 ≤ f θ by
    linarith [width_option_plus_k_le_sum_elim base k !₂[0, H] (θ := θ) fun v =>
      projection_bounded_by_vertical_segment hH hϖ hY (hb v) hθ.1 hθ.2]
  have index_type_d_lower_bound_one := integral_lower_bound_by_constant (by linarith : Real.pi - ψ ≤ Real.pi) hf fun θ _ =>
    show -δ ≤ f θ by linarith [mono θ, width_bounded_by_norm (fun i => (hk i).2) θ]
  have hi : ∀ a b, IntervalIntegrable f MeasureTheory.volume a b := fun a b =>
    hf.intervalIntegrable a b
  have total : ∫ θ in (0)..Real.pi, f θ = 2 * (half_mean_width_upper B - half_mean_width_upper A - half_mean_width_upper k) := by
    simp only [f, half_mean_width_upper]
    rw [intervalIntegral.integral_sub, intervalIntegral.integral_sub] <;> first
      | exact (support_of_range_continuous _).intervalIntegrable _ _
      | exact ((support_of_range_continuous _).sub (support_of_range_continuous _)).intervalIntegrable _ _
      | ring
  rw [← intervalIntegral.integral_add_adjacent_intervals (hi 0 φ) (hi φ Real.pi),
    ← intervalIntegral.integral_add_adjacent_intervals (hi φ (Real.pi - ψ)) (hi _ Real.pi)] at total
  have low : half_mean_width_lower A ≤ half_mean_width_lower B := by
    rw [half_mean_width_lower, half_mean_width_lower]; gcongr
    exact integral_monotonicity_support_function_geometry (by linarith [Real.pi_pos]) (support_of_range_continuous A)
      (support_of_range_continuous B) fun θ _ => mono θ
  have e1 : φ * (δ * (Y / H)) ≤ δ * (Y / H) ^ 2 := by
    nlinarith [min_le_left (Y / H) (Real.pi / 2), mul_nonneg hδ (div_nonneg hY hH.le)]
  have e2 : ψ * δ ≤ δ * (ϖ / H) := by nlinarith [min_le_left (ϖ / H) (Real.pi / 2)]
  rw [← perimeter_plus_area_equals_mean_sup_projection A, ← perimeter_plus_area_equals_mean_sup_projection B]
  nlinarith

theorem perimeter_option_elim_identity (y : V → euclidean_plane) {u v : V} {H : ℝ} (hu : y u = 0) (boolean_component_weight : y v = !₂[0, H])
    (hy : ∀ w, 0 ≤ y w 0 ∧ 0 ≤ y w 1 ∧ y w 1 ≤ H) (b : euclidean_plane) (hb : b 0 ≤ 0 ∧ 0 ≤ b 1 ∧ b 1 ≤ H) :
    eval_subst_valuation (fun o : Option V => o.elim b y) - eval_subst_valuation y = eval_subst_valuation ![0, !₂[0, H], b] - H := by
  have e := width_option_elim_reduction y hu boolean_component_weight hy b hb
  have key := le_antisymm
    (support_function_difference_monotone (range_isBounded _) (range_isBounded _) (range_isBounded _)
      (range_isBounded _) fun θ => (e θ).le)
    (support_function_difference_monotone (range_isBounded _) (range_isBounded _) (range_isBounded _)
      (range_isBounded _) fun θ => (e θ).ge)
  have hH : 0 ≤ H := by simpa [boolean_component_weight] using (hy v).2.1
  have hE : eval_subst_valuation ![(0 : euclidean_plane), !₂[0, H]] = H := by
    rw [length_two_points, dist_comm, dist_zero_right, norm_eq_sqrt_sum_sq]; simp [Real.sqrt_sq hH]
  rw [eq_range, eq_range, eq_range, key, ← eq_range ![(0 : euclidean_plane), !₂[0, H]], hE]

theorem flat_reflection_exists_indexed_norm_entropy_fiber_3 (F : Flat) (h : F.diophantine_approximation_main_4) : ∃ G : Flat, G.diophantine_approximation_main_4 ∧
    ∀ x : valuation_data_entropy_decomposition_determinant_3 euclidean_plane, G.val x = F.val { x with y := fun v => !₂[x.y v 0, -x.y v 1] } := by
  let r : euclidean_plane → euclidean_plane := fun p => !₂[p 0, -p 1]
  have hr : ∀ p q, dist (r p) (r q) = dist p q := fun p q => by
    rw [dist_2d_points, dist_eq_norm, norm_eq_sqrt_sum_sq]; congr 1; simp; ring
  have hs : ∀ (t : ℝ) (p : euclidean_plane), r (t • p) = t • r p := fun t p => by
    ext i; fin_cases i <;> simp [r]
  refine ⟨⟨F.tovaluation_class_entropy_decomposition_determinant_3.preimage_2 r, fun p q => by rw [valuation_class_entropy_decomposition_determinant_3.pullback_distance_simp, F.dist_eq_3, hr]⟩, fun x t ht => ?_,
    fun x => rfl⟩
  change F.val _ = t * F.val _
  simp only [Function.comp_def, hs]
  exact h { x with y := fun v => r (x.y v) } t ht

end entropy_decomposition_determinant.indexed_norm_entropy_fiber
