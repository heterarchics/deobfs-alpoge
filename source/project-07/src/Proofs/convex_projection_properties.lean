module

public import Proofs.convex_projection_barycenter

@[expose] public section

open Filter Topology
open scoped BigOperators
noncomputable section
namespace entropy_decomposition_determinant.katet_metric_space.projection_barycenter_convexity
variable {X : Type*} [MetricSpace X] [katet_metric_space X]

theorem proj_pythagorean_inequality {K : Set X} (h : closed_convex_nonempty K) (x : X) :
    proj K x ∈ K ∧ ∀ y ∈ K, dist x (proj K x) ^ 2 + dist (proj K x) y ^ 2 ≤ dist x y ^ 2 :=
  (projection_exists K x).choose_spec h

theorem proj_mem {K : Set X} (h : closed_convex_nonempty K) (x : X) : proj K x ∈ K := (proj_pythagorean_inequality h x).1

theorem proj_le_any_point_in_set {K : Set X} (h : closed_convex_nonempty K) (x : X) {y : X} (hy : y ∈ K) : dist x (proj K x) ≤ dist x y := by
  refine (pow_le_pow_iff_left₀ dist_nonneg dist_nonneg two_ne_zero).1 ?_
  linarith [(proj_pythagorean_inequality h x).2 y hy, sq_nonneg (dist (proj K x) y)]

omit [katet_metric_space X] in
theorem dist_sq_nonneg_eq_zero_projection_barycenter_convexity_2 {x y : X} (h : dist x y ^ 2 ≤ 0) : x = y :=
  eq_of_dist_eq_zero (pow_eq_zero_iff two_ne_zero |>.1 (le_antisymm h (sq_nonneg _)))

theorem proj_uniqueness {K : Set X} (h : closed_convex_nonempty K) {x p : X} (hp : p ∈ K) (hd : dist x p ≤ dist x (proj K x)) :
    p = proj K x := by
  refine (dist_sq_nonneg_eq_zero_projection_barycenter_convexity_2 ?_).symm
  linarith [(proj_pythagorean_inequality h x).2 p hp, pow_le_pow_left₀ dist_nonneg hd 2]

theorem proj_of_mem_eq_self {K : Set X} (h : closed_convex_nonempty K) {x : X} (hx : x ∈ K) : proj K x = x :=
  (proj_uniqueness h hx (by rw [dist_self]; exact dist_nonneg)).symm

theorem proj_subset_compat {K K' : Set X} (h : closed_convex_nonempty K) (h' : closed_convex_nonempty K') (hs : K ⊆ K') {x : X}
    (hx : proj K' x ∈ K) : proj K x = proj K' x :=
  (proj_uniqueness h hx (proj_le_any_point_in_set h' x (hs (proj_mem h x)))).symm

theorem isometry_image_convex {Y : Type*} [MetricSpace Y] [katet_metric_space Y] {f : X → Y} (hf : Isometry f) {K : Set X}
    (h : closed_convex_nonempty K) : closed_convex_nonempty (f '' K) := by
  refine ⟨hf.isClosedEmbedding.isClosedMap K h.closed, ?_, h.ne.image f⟩
  rintro _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩ t ht
  exact ⟨is_isometric_embedding_convex_comb x y t, h.convex x hx y hy t ht, isometry_preserves_geodesic_convex_geometry_busemann hf x y ht⟩

theorem isometry_commutes_proj {Y : Type*} [MetricSpace Y] [katet_metric_space Y] {f : X → Y} (hf : Isometry f) {K : Set X}
    (h : closed_convex_nonempty K) (x : X) : f (proj K x) = proj (f '' K) (f x) := by
  have h' := isometry_image_convex hf h
  refine proj_uniqueness h' ⟨_, proj_mem h x, rfl⟩ ?_
  obtain ⟨y, hy, hy'⟩ := proj_mem h' (f x)
  rw [← hy', hf.dist_eq, hf.dist_eq]
  exact proj_le_any_point_in_set h x hy

theorem sq_le_mul_imp_le_projection_barycenter_convexity {d r : ℝ} (hr : 0 ≤ r) (h : 2 * d ^ 2 ≤ 2 * d * r) : d ≤ r := by
  by_contra hlt
  have hlt := not_le.1 hlt
  nlinarith

theorem proj_lipschitz_one_convex_geometry_busemann {K : Set X} (h : closed_convex_nonempty K) : LipschitzWith 1 (proj K) := by
  refine LipschitzWith.mk_one fun x y => sq_le_mul_imp_le_projection_barycenter_convexity dist_nonneg ?_
  have h₁ := (proj_pythagorean_inequality h x).2 _ (proj_mem h y)
  have h₂ := (proj_pythagorean_inequality h y).2 _ (proj_mem h x)
  have h₃ := product_upper_set x y (proj K x) (proj K y)
  rw [dist_comm (proj K y) (proj K x)] at h₂
  linarith

section Limits
variable {ι : Type*} [SemilatticeSup ι] [Nonempty ι]

theorem cauchy_convergence_criterion {p : ι → X} {a : ι → ℝ} {l : ℝ} (ha : Tendsto a atTop (𝓝 l))
    (h : ∀ N n, N ≤ n → dist (p n) (p N) ^ 2 ≤ |a n - a N|) : ∃ q, Tendsto p atTop (𝓝 q) := by
  refine cauchySeq_tendsto_of_complete (Metric.cauchySeq_iff'.2 fun ε hε => ?_)
  obtain ⟨N, hN⟩ := Metric.cauchySeq_iff'.1 ha.cauchySeq (ε ^ 2) (by positivity)
  refine ⟨N, fun n hn => (pow_lt_pow_iff_left₀ dist_nonneg hε.le two_ne_zero).1 ?_⟩
  exact (h N n hn).trans_lt (by simpa [Real.dist_eq] using hN n hn)

theorem nested_proj_convergence {K : ι → Set X} (h : ∀ n, closed_convex_nonempty (K n)) (hK : Antitone K) {x : X} {r : ℝ}
    (hr : ∀ n, dist x (proj (K n) x) ≤ r) :
    ∃ q ∈ ⋂ n, K n, dist x q ≤ r ∧ Tendsto (fun n => proj (K n) x) atTop (𝓝 q) := by
  have hspec : ∀ N n, N ≤ n → dist x (proj (K N) x) ^ 2 + dist (proj (K N) x) (proj (K n) x) ^ 2 ≤
      dist x (proj (K n) x) ^ 2 := fun N n hn => (proj_pythagorean_inequality (h N) x).2 _ (hK hn (proj_mem (h n) x))
  have hmono : Monotone fun n => dist x (proj (K n) x) ^ 2 := fun N n hn =>
    le_trans (le_add_of_nonneg_right (sq_nonneg _)) (hspec N n hn)
  have hbdd : BddAbove (Set.range fun n => dist x (proj (K n) x) ^ 2) :=
    ⟨r ^ 2, by rintro _ ⟨n, rfl⟩; exact pow_le_pow_left₀ dist_nonneg (hr n) 2⟩
  obtain ⟨q, hq⟩ := cauchy_convergence_criterion (p := fun n => proj (K n) x) (tendsto_atTop_ciSup hmono hbdd)
    fun N n hn => le_trans (by rw [dist_comm]; linarith [hspec N n hn]) (le_abs_self _)
  refine ⟨q, Set.mem_iInter.2 fun N => ?_, le_of_tendsto' (tendsto_const_nhds.dist hq) hr, hq⟩
  exact (h N).closed.mem_of_tendsto hq (eventually_atTop.2 ⟨N, fun n hn => hK hn (proj_mem (h n) x)⟩)

theorem proj_tendsto_intersection {K : ι → Set X} (h : ∀ n, closed_convex_nonempty (K n)) (hK : Antitone K)
    (ne : (⋂ n, K n).Nonempty) (x : X) :
    Tendsto (fun n => proj (K n) x) atTop (𝓝 (proj (⋂ n, K n) x)) := by
  have hc := closed_convex_nonempty.convex_iInter_x h ne
  obtain ⟨q, hq, hd, ht⟩ := nested_proj_convergence h hK (x := x) (r := dist x (proj (⋂ n, K n) x))
    fun n => proj_le_any_point_in_set (h n) x (Set.mem_iInter.1 (proj_mem hc x) n)
  rwa [← proj_uniqueness hc hq hd]

theorem property_h_preserved_under_closure_of_monotone_union {K : ι → Set X} (h : ∀ n, closed_convex_nonempty (K n)) (hK : Monotone K) :
    closed_convex_nonempty (closure (⋃ n, K n)) := by
  refine ⟨isClosed_closure, convex_set.convex_closure fun y hy z hz t ht => ?_, Set.Nonempty.closure ?_⟩
  · obtain ⟨n, hn⟩ := Set.mem_iUnion.1 hy
    obtain ⟨k, hk⟩ := Set.mem_iUnion.1 hz
    exact Set.mem_iUnion.2 ⟨n ⊔ k, (h _).convex y (hK le_sup_left hn) z (hK le_sup_right hk) t ht⟩
  · obtain ⟨n⟩ := ‹Nonempty ι›
    exact (h n).ne.mono (Set.subset_iUnion K n)

theorem proj_tendsto_union_closure {K : ι → Set X} (h : ∀ n, closed_convex_nonempty (K n)) (hK : Monotone K) (x : X) :
    Tendsto (fun n => proj (K n) x) atTop (𝓝 (proj (closure (⋃ n, K n)) x)) := by
  have hc := property_h_preserved_under_closure_of_monotone_union h hK
  have hspec : ∀ N n, N ≤ n → dist x (proj (K n) x) ^ 2 + dist (proj (K n) x) (proj (K N) x) ^ 2 ≤
      dist x (proj (K N) x) ^ 2 := fun N n hn => (proj_pythagorean_inequality (h n) x).2 _ (hK hn (proj_mem (h N) x))
  have hanti : Antitone fun n => dist x (proj (K n) x) ^ 2 := fun N n hn =>
    le_trans (le_add_of_nonneg_right (sq_nonneg _)) (hspec N n hn)
  have hbdd : BddBelow (Set.range fun n => dist x (proj (K n) x) ^ 2) :=
    ⟨0, by rintro _ ⟨n, rfl⟩; exact sq_nonneg _⟩
  obtain ⟨q, hq⟩ := cauchy_convergence_criterion (p := fun n => proj (K n) x) (tendsto_atTop_ciInf hanti hbdd)
    fun N n hn => le_trans (by linarith [hspec N n hn]) (neg_le_abs _)
  have h_q_eval_y_in_k : q ∈ closure (⋃ n, K n) :=
    mem_closure_of_tendsto hq (.of_forall fun n => Set.mem_iUnion.2 ⟨n, proj_mem (h n) x⟩)
  have box_extension_bound : (⋃ n, K n) ⊆ {y | dist x q ≤ dist x y} := fun y hy => by
    obtain ⟨N, hN⟩ := Set.mem_iUnion.1 hy
    exact le_of_tendsto (tendsto_const_nhds.dist hq)
      (eventually_atTop.2 ⟨N, fun n hn => proj_le_any_point_in_set (h n) x (hK hn hN)⟩)
  have nonvanishing_persists_on_closed_ball_valuation_transfer_conjugat : IsClosed {y | dist x q ≤ dist x y} := isClosed_le continuous_const (by fun_prop)
  rwa [← proj_uniqueness hc h_q_eval_y_in_k (closure_minimal box_extension_bound nonvanishing_persists_on_closed_ball_valuation_transfer_conjugat (proj_mem hc x))]

end Limits

end entropy_decomposition_determinant.katet_metric_space.projection_barycenter_convexity
