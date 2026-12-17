module

public import Proofs.empty_module_placeholder_3

@[expose] public section

open Filter Topology

open scoped NNReal BigOperators

noncomputable section

namespace entropy_decomposition_determinant.probabilistic_independence_bounds.kernel_distance_bounds
open normed_smul_metric_space katet_metric_space
section Space
variable {X : Type} [MetricSpace X] [katet_metric_space X]
theorem proj_closure_in_closed_set_renaming_fixed_point_projection_3 {D L : Set X} (hC : closed_convex_nonempty (closure D)) (hL : IsClosed L) (u : X)
    (h : ∀ y ∈ D, ∃ y' ∈ D, y' ∈ L ∧ dist u y' ≤ dist u y) : proj (closure D) u ∈ L := by
  set q := proj (closure D) u
  have hq := proj_decomposition hC u
  rw [← hL.closure_eq, Metric.mem_closure_iff]; intro ε hε
  have hn : {z | dist u z ^ 2 < dist u q ^ 2 + ε ^ 2} ∈ 𝓝 q :=
    (isOpen_lt ((continuous_const.dist continuous_id).pow 2) continuous_const).mem_nhds
      (lt_add_of_pos_right _ (pow_pos hε 2))
  obtain ⟨y, hy, h_approx_growth⟩ := mem_closure_iff_nhds.1 hq.1 _ hn
  obtain ⟨y', h_field_estimate, y_exists_3, hle⟩ := h y h_approx_growth
  refine ⟨y', y_exists_3, lt_of_pow_lt_pow_left₀ 2 hε.le ?_⟩
  have hy2 : dist u y ^ 2 < dist u q ^ 2 + ε ^ 2 := hy
  linarith [hq.2 y' (subset_closure h_field_estimate), pow_le_pow_left₀ dist_nonneg hle 2]
end Space
variable {X : Type} [MetricSpace X] [normed_smul_metric_space X] [katet_metric_space X]
theorem proj_norm_identity_renaming_fixed_point_projection_3 {K : Set X} (h : closed_convex_nonempty K) (hs : ∀ (a : ℝ≥0), ∀ x ∈ K, a • x ∈ K) (z : X) :
    dist z (proj K z) ^ 2 = p_adic_norm_formula z ^ 2 - p_adic_norm_formula (proj K z) ^ 2 := by
  linarith [dist_sq_expansion_normed_cone_structure z (proj K z), (proj_norm_and_minimizer h hs z).1]
theorem cone_list_foldr_in_cone {K : Set X} (h0 : (0 : X) ∈ K) (hb : ∀ x ∈ K, ∀ y ∈ K, x ⊞₂ y ∈ K) {l : List X}
    (hl : ∀ x ∈ l, x ∈ K) : l.foldr (· ⊞₂ ·) 0 ∈ K := by
  induction l with
  | nil => exact h0
  | cons a t ih => exact hb a (hl a (by simp)) _ (ih fun x hx => hl x (by simp [hx]))
private theorem inner_product_distributes_over_foldr {K : Set X} (h : convex_hull_like_set K) {z : X} (hz : z ∈ K) :
    ∀ {l : List X}, (∀ x ∈ l, x ∈ K) → fin_sum_inclusion z (l.foldr (· ⊞₂ ·) 0) = (l.map (fin_sum_inclusion z)).sum
  | [], _ => by simp
  | a :: t, hl => by
    have ht : ∀ x ∈ t, x ∈ K := fun x hx => hl x (by simp [hx])
    rw [List.foldr_cons, h.add _ (hl a (by simp)) _ (cone_list_foldr_in_cone h.zero h.box ht) _ hz,
      inner_product_distributes_over_foldr h hz ht, List.map_cons, List.sum_cons]
theorem foldr_perm_invariant {K : Set X} (h : convex_hull_like_set K) {l l' : List X} (e : l.Perm l')
    (hl : ∀ x ∈ l, x ∈ K) : l.foldr (· ⊞₂ ·) 0 = l'.foldr (· ⊞₂ ·) 0 := by
  have hl' : ∀ x ∈ l', x ∈ K := fun x hx => hl x (e.mem_iff.2 hx)
  set a := l.foldr (· ⊞₂ ·) 0; set b := l'.foldr (· ⊞₂ ·) 0
  have hs : ∀ z ∈ K, fin_sum_inclusion z a = fin_sum_inclusion z b := fun z hz => by
    rw [inner_product_distributes_over_foldr h hz hl, inner_product_distributes_over_foldr h hz hl', (e.map _).sum_eq]
  have ha := hs a (cone_list_foldr_in_cone h.zero h.box hl); have hb := hs b (cone_list_foldr_in_cone h.zero h.box hl')
  simp only [fin_sum_inclusion, dist_self, dist_comm b a] at ha hb
  exact dist_eq_zero.1 (pow_eq_zero_iff two_ne_zero |>.1 (by linarith))
def approximable_by_cones (x : ℕ → X) (p : X) : Prop := ∀ N i, ∃ K : Set X, closed_convex_nonempty K ∧
  (∀ (a : ℝ≥0), ∀ y ∈ K, a • y ∈ K) ∧ (∀ j ≤ N, j ≠ i → x j ∈ K) ∧ proj K (x i) = p
variable {x : ℕ → X} {p : X} {r : ℝ}
theorem approximable_by_cones.limit_is_lipschitz (h : approximable_by_cones x p) (hr : ∀ i, p_adic_norm_formula (x i) ≤ r) (i : ℕ) : dist (x i) p ≤ r := by
  obtain ⟨K, hK, hs, -, hp⟩ := h i i
  have h' := hp ▸ proj_norm_identity_renaming_fixed_point_projection_3 hK hs (x i)
  nlinarith [hr i, sq_nonneg (p_adic_norm_formula p), dist_nonneg (x := x i) (y := p), norm_nonneg_normed_cone_structure_3 (x i)]
theorem approximable_by_cones.step_mean (h : approximable_by_cones x p) (hr : ∀ i, p_adic_norm_formula (x i) ≤ r) (n : ℕ) :
    dist (iterative_convex_combination x n) p ^ 2 ≤ r ^ 2 / (n + 1) := by
  refine midpoint_convergence_bound n (fun i _ => h.limit_is_lipschitz hr i) fun i _ => ?_
  obtain ⟨K, hK, -, hmem, hp⟩ := h (i + 1) (i + 1)
  have h' := hp ▸ (proj_decomposition hK (x (i + 1))).2 _
    (midpoint_stays_in_convex_set (n := i) hK.convex fun j hj => hmem j (by omega) (by omega))
  simp only [dist_comm] at h' ⊢
  linarith
variable [Nonempty X]
private abbrev uniform_average_renaming_fixed_point_projection (N : ℕ) (y : ℕ → X) : X :=
  choice_function_from_family (Finset.range (N + 1)) (fun _ => 1 / (N + 1 : ℝ)) y
private theorem approximable_by_cones.complementary_pairing_vanishes (h : approximable_by_cones x p) (hr : ∀ i, p_adic_norm_formula (x i) ≤ r) (N : ℕ) {i : ℕ} (hi : i ≤ N)
    (w_is_grade_zero : ∀ j ∈ Finset.range (N + 1), (0 : ℝ) ≤ 1 / (N + 1 : ℝ))
    (w_of_EE_identity : ∑ _j ∈ Finset.range (N + 1), 1 / (N + 1 : ℝ) = 1) :
    fin_sum_inclusion (x i) (uniform_average_renaming_fixed_point_projection N x) ≤ fin_sum_inclusion p (uniform_average_renaming_fixed_point_projection N x) + r ^ 2 / (N + 1) := by
  obtain ⟨K, hK, hs, hmem, e⟩ := h N i
  have hy := weighted_barycenter_in_convex_set _ _ (Function.update x i p) w_is_grade_zero w_of_EE_identity hK fun j hj => by
    by_cases hji : j = i
    · subst hji; simpa [← e] using proj_mem hK (x j)
    · simpa [hji] using hmem j (by simp at hj; omega) hji
  have hd := barycenter_lipschitz_convex_geometry_busemann _ _ x w_is_grade_zero w_of_EE_identity (Function.update x i p)
  rw [Finset.sum_eq_single i (fun j _ hj => by simp [hj]) (by simp; omega),
    Function.update_self] at hd
  have hpi := e ▸ (proj_norm_and_minimizer hK hs (x i)).2 _ hy
  have hm := mul_le_mul (h.limit_is_lipschitz hr i) (hd.trans (mul_le_mul_of_nonneg_left (h.limit_is_lipschitz hr i)
    (by positivity))) dist_nonneg ((norm_nonneg_normed_cone_structure_3 _).trans (hr 0))
  have : r * (1 / (N + 1) * r) = r ^ 2 / (N + 1) := by ring
  linarith [inner_mixed_difference_bound (x i) p (uniform_average_renaming_fixed_point_projection N x) (uniform_average_renaming_fixed_point_projection N (Function.update x i p))]
theorem approximable_by_cones.uniform_avg_squared_distance_bound (h : approximable_by_cones x p) (hr : ∀ i, p_adic_norm_formula (x i) ≤ r) (N : ℕ) :
    dist (choice_function_from_family (Finset.range (N + 1)) (fun _ => 1 / (N + 1 : ℝ)) x) p ^ 2 ≤
      2 * r ^ 2 / (N + 1) := by
  have w_is_grade_zero : ∀ j ∈ Finset.range (N + 1), (0 : ℝ) ≤ 1 / (N + 1 : ℝ) := fun _ _ => by positivity
  have w_of_EE_identity : ∑ _j ∈ Finset.range (N + 1), 1 / (N + 1 : ℝ) = 1 := by simp; field_simp
  obtain ⟨lo, hb⟩ := weighted_barycenter_properties _ _ x w_is_grade_zero w_of_EE_identity
  set β := choice_function_from_family (Finset.range (N + 1)) (fun _ => 1 / (N + 1 : ℝ)) x
  have avg : ∀ c : ℝ, ∑ _i ∈ Finset.range (N + 1), 1 / (N + 1 : ℝ) * c = c := fun c => by
    rw [← Finset.sum_mul, w_of_EE_identity, one_mul]
  have up : p_adic_norm_formula β ^ 2 ≤ fin_sum_inclusion p β + r ^ 2 / (N + 1) := hb ▸ avg (fin_sum_inclusion p β + _) ▸ Finset.sum_le_sum
    fun i hi => mul_le_mul_of_nonneg_left (h.complementary_pairing_vanishes hr N (by simp at hi; omega) w_is_grade_zero w_of_EE_identity) (w_is_grade_zero i hi)
  have down : p_adic_norm_formula p ^ 2 ≤ fin_sum_inclusion β p := le_trans (le_of_eq (avg (p_adic_norm_formula p ^ 2) ▸ Finset.sum_congr rfl
    fun i _ => by obtain ⟨K, hK, hs, -, e⟩ := h N i; rw [← e, (proj_norm_and_minimizer hK hs (x i)).1])) (lo p)
  have norm_inv_two_real_le_one : 0 ≤ r ^ 2 / (N + 1) := by positivity
  rw [dist_sq_expansion_normed_cone_structure, hermitian_trace_form_symmetric p β] at *
  linarith [show 2 * r ^ 2 / (N + 1) = 2 * (r ^ 2 / (N + 1)) by ring]
theorem approximable_by_cones.uniform_avg_tendsto_limit (h : approximable_by_cones x p) (hr : ∀ i, p_adic_norm_formula (x i) ≤ r) :
    Tendsto (fun N : ℕ => choice_function_from_family (Finset.range (N + 1)) (fun _ => 1 / (N + 1 : ℝ)) x) atTop
      (𝓝 p) := by
  refine tendsto_iff_dist_tendsto_zero.2 (squeeze_zero (fun _ => dist_nonneg)
    (fun N => Real.le_sqrt_of_sq_le (h.uniform_avg_squared_distance_bound hr N)) ?_)
  have := ((tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).const_mul (2 * r ^ 2)).sqrt
  simpa [div_eq_mul_inv] using this
end entropy_decomposition_determinant.probabilistic_independence_bounds.kernel_distance_bounds
