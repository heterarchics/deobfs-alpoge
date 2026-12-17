module

public import Proofs.empty_module_placeholder_2

@[expose] public section

open Filter Topology
open scoped NNReal BigOperators
noncomputable section
namespace entropy_decomposition_determinant.probabilistic_independence_bounds.kernel_distance_bounds
open normed_smul_metric_space katet_metric_space

section Space
variable {X : Type} [MetricSpace X] [katet_metric_space X]

theorem proj_closure_in_closed_set_renaming_fixed_point_projection_2 {D L : Set X} (hC : closed_convex_nonempty (closure D)) (hL : IsClosed L) (u : X)
    (h : ∀ y ∈ D, ∃ y' ∈ D, y' ∈ L ∧ dist u y' ≤ dist u y) : proj (closure D) u ∈ L := by
  obtain ⟨hp, angle⟩ := proj_decomposition hC u
  set p := proj (closure D) u
  obtain ⟨y, hy, lim⟩ := mem_closure_iff_seq_limit.1 hp
  choose y' hD hL' of_target using fun n => h (y n) (hy n)
  have small : Tendsto (fun n => √(dist u (y n) ^ 2 - dist u p ^ 2)) atTop (𝓝 0) := by
    have := (((tendsto_const_nhds (x := u)).dist lim).pow 2).sub_const (dist u p ^ 2) |>.sqrt
    simpa using this
  refine hL.mem_of_tendsto (tendsto_iff_dist_tendsto_zero.2 (squeeze_zero (fun _ => dist_nonneg) ?_ small))
    (.of_forall hL')
  intro n
  refine Real.le_sqrt_of_sq_le ?_
  have h₁ := angle _ (subset_closure (hD n))
  have h₂ := pow_le_pow_left₀ dist_nonneg (of_target n) 2
  rw [dist_comm (y' n)]
  linarith
end Space

variable {X : Type} [MetricSpace X] [normed_smul_metric_space X] [katet_metric_space X]

theorem proj_norm_identity_renaming_fixed_point_projection_2 {K : Set X} (h : closed_convex_nonempty K) (hs : ∀ (a : ℝ≥0), ∀ x ∈ K, a • x ∈ K) (z : X) :
    dist z (proj K z) ^ 2 = norm_from_origin z ^ 2 - norm_from_origin (proj K z) ^ 2 := by
  rw [dist_sq_formula_geodesic_square_embedding, (projection_minimizes_distance_normed_cone_structure h hs z).1]; ring

theorem foldr_in_convex_cone_renaming_fixed_point_projection_2 {K : Set X} (h0 : (0 : X) ∈ K) (hb : ∀ x ∈ K, ∀ y ∈ K, x ⊞₂ y ∈ K) {l : List X}
    (hl : ∀ x ∈ l, x ∈ K) : l.foldr (· ⊞₂ ·) 0 ∈ K := by
  induction l with
  | nil => exact h0
  | cons a l ih => exact hb _ (hl a (by simp)) _ (ih fun x hx => hl x (by simp [hx]))

theorem fold_perm_invariance {K : Set X} (h : convex_hull_like_set K) {l l' : List X} (e : l.Perm l') (hl : ∀ x ∈ l, x ∈ K) :
    l.foldr (· ⊞₂ ·) 0 = l'.foldr (· ⊞₂ ·) 0 := by
  induction e with
  | nil => rfl
  | cons a _ ih => simp only [List.foldr_cons, ih fun x hx => hl x (by simp [hx])]
  | swap a b l =>
    have ha := hl a (by simp)
    have hb := hl b (by simp)
    have hr := foldr_in_convex_cone_renaming_fixed_point_projection_2 h.zero h.box fun x (hx : x ∈ l) => hl x (by simp [hx])
    simp only [List.foldr_cons]
    rw [← h.shift_assoc hb ha hr, ← h.shift_assoc ha hb hr, add2_comm a b]
  | trans e₁ _ ih₁ ih₂ => exact (ih₁ hl).trans (ih₂ fun x hx => hl x (e₁.mem_iff.2 hx))

def eventually_proj_converges (x : ℕ → X) (p : X) : Prop := ∀ N i, ∃ K : Set X, closed_convex_nonempty K ∧ (∀ (a : ℝ≥0), ∀ y ∈ K, a • y ∈ K) ∧
  (∀ j ≤ N, j ≠ i → x j ∈ K) ∧ proj K (x i) = p

variable {x : ℕ → X} {p : X} {r : ℝ}

theorem eventually_proj_converges.tree_dist_le_step_dist (h : eventually_proj_converges x p) (hr : ∀ i, norm_from_origin (x i) ≤ r) (i : ℕ) : dist (x i) p ≤ r := by
  obtain ⟨K, hK, hs, -, e⟩ := h 0 i
  obtain ⟨y, hy⟩ := hK.ne
  exact e ▸ (proj_le_any_point_in_set hK (x i) (by simpa using hs 0 y hy)).trans (hr i)

theorem eventually_proj_converges.step_mean (h : eventually_proj_converges x p) (hr : ∀ i, norm_from_origin (x i) ≤ r) (n : ℕ) :
    dist (iterative_convex_combination x n) p ^ 2 ≤ r ^ 2 / (n + 1) := by
  refine iterative_map_distance_decay n (fun i _ => h.tree_dist_le_step_dist hr i) fun i _ => ?_
  obtain ⟨K, hK, -, hx, e⟩ := h i (i + 1)
  have := (proj_decomposition hK (x (i + 1))).2 _ (iterative_map_stays_in_set hK.convex i fun j hj => hx j hj (by omega))
  rw [e] at this
  rw [dist_comm _ p, dist_comm p (x _), dist_comm _ (x _)]
  linarith

variable [Nonempty X]

private theorem auxiliary_triple_bound_identity (N : ℕ) : (∀ i ∈ Finset.range (N + 1), (0 : ℝ) ≤ 1 / (N + 1 : ℝ)) ∧
    ∑ _i ∈ Finset.range (N + 1), 1 / (N + 1 : ℝ) = 1 :=
  ⟨fun _ _ => by positivity, by simp; field_simp⟩

private theorem eventually_proj_converges.pointwise_bound_via_average (h : eventually_proj_converges x p) (hr : ∀ i, norm_from_origin (x i) ≤ r) (N : ℕ) {i : ℕ} (hi : i ≤ N) :
    inner_product_form (x i) (choice_function_from_family (Finset.range (N + 1)) (fun _ => 1 / (N + 1 : ℝ)) x) ≤
      inner_product_form p (choice_function_from_family (Finset.range (N + 1)) (fun _ => 1 / (N + 1 : ℝ)) x) + 2 * r ^ 2 / (N + 1) := by
  obtain ⟨w₀, w₁⟩ := auxiliary_triple_bound_identity N
  obtain ⟨K, hK, hs, hx, e⟩ := h N i
  have hp : p ∈ K := e ▸ proj_mem hK _
  set β := choice_function_from_family (Finset.range (N + 1)) (fun _ => 1 / (N + 1 : ℝ)) x
  set β' := choice_function_from_family (Finset.range (N + 1)) (fun _ => 1 / (N + 1 : ℝ)) (Function.update x i p)
  have mem : β' ∈ K := weighted_barycenter_in_convex_set _ _ _ w₀ w₁ hK fun j hj => by
    by_cases hji : j = i
    · simpa [hji] using hp
    · simpa [hji] using hx j (by simpa [Nat.lt_succ_iff] using hj) hji
  have of_target : dist β β' ≤ r / (N + 1) := by
    refine (barycenter_distance_bound_convex_geometry_busemann _ _ _ w₀ w₁ _).trans ?_
    rw [Finset.sum_eq_single i (fun j _ hji => by simp [hji]) (by simp; omega), Function.update_self, mul_comm,
      mul_one_div]
    gcongr
    exact h.tree_dist_le_step_dist hr i
  have valuation_power_of_uniformizer : norm_from_origin p ≤ r := by
    have h₁ := proj_norm_identity_renaming_fixed_point_projection_2 hK hs (x i)
    rw [e] at h₁
    exact (le_of_sq_le_sq (by nlinarith [sq_nonneg (dist (x i) p)]) (norm_nonneg_normed_cone_structure_2 _)).trans (hr i)
  have r₀ : 0 ≤ r := (norm_nonneg_normed_cone_structure_2 _).trans valuation_power_of_uniformizer
  have h₁ := (projection_minimizes_distance_normed_cone_structure hK hs (x i)).2 _ mem
  have h₂ := (bregman_one_sided_lipschitz (x i) β β').trans (mul_le_mul (hr i) of_target dist_nonneg r₀)
  have h₃ := (bregman_one_sided_lipschitz p β' β).trans (mul_le_mul valuation_power_of_uniformizer (dist_comm β β' ▸ of_target) dist_nonneg r₀)
  rw [e] at h₁
  have : 2 * r ^ 2 / (N + 1) = r * (r / (N + 1)) + r * (r / (N + 1)) := by ring
  linarith

theorem eventually_proj_converges.avg_squared_distance_bound (h : eventually_proj_converges x p) (hr : ∀ i, norm_from_origin (x i) ≤ r) (N : ℕ) :
    dist (choice_function_from_family (Finset.range (N + 1)) (fun _ => 1 / (N + 1 : ℝ)) x) p ^ 2 ≤ 2 * r ^ 2 / (N + 1) := by
  obtain ⟨w₀, w₁⟩ := auxiliary_triple_bound_identity N
  obtain ⟨low, self⟩ := weighted_average_projection_bound _ _ x w₀ w₁
  have const : ∀ c : ℝ, ∑ _i ∈ Finset.range (N + 1), 1 / (N + 1 : ℝ) * c = c := fun c => by
    rw [← Finset.sum_mul, w₁, one_mul]
  set β := choice_function_from_family (Finset.range (N + 1)) (fun _ => 1 / (N + 1 : ℝ)) x
  have h₁ : norm_from_origin β ^ 2 ≤ inner_product_form p β + 2 * r ^ 2 / (N + 1) := by
    rw [← self, ← const (inner_product_form p β + _)]
    exact Finset.sum_le_sum fun i hi => mul_le_mul_of_nonneg_left
      (h.pointwise_bound_via_average hr N (by simpa [Nat.lt_succ_iff] using hi)) (w₀ i hi)
  have h₂ : norm_from_origin p ^ 2 ≤ inner_product_form β p := by
    refine le_trans (le_of_eq ?_) (low p)
    rw [← const (norm_from_origin p ^ 2)]
    refine Finset.sum_congr rfl fun i _ => ?_
    obtain ⟨K, hK, hs, -, e⟩ := h N i
    rw [← e, (projection_minimizes_distance_normed_cone_structure hK hs (x i)).1]
  rw [dist_sq_formula_geodesic_square_embedding, dist_symm_normed_cone_structure p β] at *
  linarith

theorem eventually_proj_converges.avg_converges_to_center (h : eventually_proj_converges x p) (hr : ∀ i, norm_from_origin (x i) ≤ r) :
    Tendsto (fun N : ℕ => choice_function_from_family (Finset.range (N + 1)) (fun _ => 1 / (N + 1 : ℝ)) x) atTop (𝓝 p) := by
  have small : Tendsto (fun N : ℕ => √(2 * r ^ 2 / (N + 1))) atTop (𝓝 0) := by
    have := ((tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).const_mul (2 * r ^ 2)).sqrt
    simpa [div_eq_mul_inv] using this
  exact tendsto_iff_dist_tendsto_zero.2
    (squeeze_zero (fun _ => dist_nonneg) (fun N => Real.le_sqrt_of_sq_le (h.avg_squared_distance_bound hr N)) small)

end entropy_decomposition_determinant.probabilistic_independence_bounds.kernel_distance_bounds
