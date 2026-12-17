module

public import Proofs.convex_projection_geometry

@[expose] public section

open Filter Topology
open scoped BigOperators
noncomputable section
namespace entropy_decomposition_determinant.katet_metric_space.projection_barycenter_convexity
variable {X : Type*} [MetricSpace X] [katet_metric_space X]

theorem proj_pythagorean_inequality {K : Set X} (h : closed_convex_nonempty K) (x : X) :
    proj K x ∈ K ∧ ∀ y ∈ K, dist x (proj K x) ^ 2 + dist (proj K x) y ^ 2 ≤ dist x y ^ 2 :=
  (exists_pi_witness K x).choose_spec h

theorem proj_mem {K : Set X} (h : closed_convex_nonempty K) (x : X) : proj K x ∈ K := (proj_pythagorean_inequality h x).1

theorem proj_minimizes_distance_convex_geometry_busemann {K : Set X} (h : closed_convex_nonempty K) (x : X) {y : X} (hy : y ∈ K) :
    dist x (proj K x) ≤ dist x y := by
  have := (proj_pythagorean_inequality h x).2 y hy
  exact (pow_le_pow_iff_left₀ dist_nonneg dist_nonneg two_ne_zero).1
    (by nlinarith [sq_nonneg (dist (proj K x) y)])

omit [katet_metric_space X] in
theorem dist_sq_nonneg_eq_zero_projection_barycenter_convexity_3 {x y : X} (h : dist x y ^ 2 ≤ 0) : x = y :=
  dist_le_zero.1 (by nlinarith [dist_nonneg (x := x) (y := y)])

theorem proj_unique_by_distance {K : Set X} (h : closed_convex_nonempty K) {x p : X} (hp : p ∈ K)
    (hd : dist x p ≤ dist x (proj K x)) :
    p = proj K x := by
  have h1 := (proj_pythagorean_inequality h x).2 p hp
  have h2 := pow_le_pow_left₀ dist_nonneg hd 2
  exact (dist_sq_nonneg_eq_zero_projection_barycenter_convexity_3 (by linarith)).symm

theorem proj_of_mem_eq_self {K : Set X} (h : closed_convex_nonempty K) {x : X} (hx : x ∈ K) : proj K x = x :=
  (proj_unique_by_distance h hx (by rw [dist_self]; exact dist_nonneg)).symm

theorem proj_subset_compat {K K' : Set X} (h : closed_convex_nonempty K) (h' : closed_convex_nonempty K') (hs : K ⊆ K') {x : X}
    (hx : proj K' x ∈ K) : proj K x = proj K' x :=
  (proj_unique_by_distance h hx (proj_minimizes_distance_convex_geometry_busemann h' x (hs (proj_mem h x)))).symm

theorem isometry_preserves_convexity {Y : Type*} [MetricSpace Y] [katet_metric_space Y] {f : X → Y} (hf : Isometry f)
    {K : Set X} (h : closed_convex_nonempty K) : closed_convex_nonempty (f '' K) := by
  refine ⟨hf.isClosedEmbedding.isClosedMap K h.closed, ?_, h.ne.image f⟩
  rintro _ ⟨a, ha, rfl⟩ _ ⟨b, hb, rfl⟩ t ht
  rw [← geodesic_commutes_with_isometry hf a b ht]
  exact ⟨_, h.convex a ha b hb t ht, rfl⟩

theorem isometry_commutes_with_projection_convex_geometry_busemann {Y : Type*} [MetricSpace Y] [katet_metric_space Y] {f : X → Y} (hf : Isometry f)
    {K : Set X} (h : closed_convex_nonempty K) (x : X) : f (proj K x) = proj (f '' K) (f x) := by
  obtain ⟨z, hz, hfz⟩ := proj_mem (isometry_preserves_convexity hf h) (f x)
  refine proj_unique_by_distance (isometry_preserves_convexity hf h) (Set.mem_image_of_mem f (proj_mem h x)) ?_
  rw [← hfz, hf.dist_eq, hf.dist_eq]
  exact proj_minimizes_distance_convex_geometry_busemann h x hz

theorem le_of_sq_le_mul {d r : ℝ} (hr : 0 ≤ r) (h : 2 * d ^ 2 ≤ 2 * d * r) : d ≤ r := by
  nlinarith

theorem proj_is_lipschitz_one {K : Set X} (h : closed_convex_nonempty K) : LipschitzWith 1 (proj K) := by
  refine LipschitzWith.of_dist_le_mul fun x y => ?_
  have h1 := (proj_pythagorean_inequality h x).2 _ (proj_mem h y)
  have h2 := (proj_pythagorean_inequality h y).2 _ (proj_mem h x)
  have h3 := product_upper_set x y (proj K x) (proj K y)
  rw [dist_comm (proj K y) (proj K x)] at h2
  rw [NNReal.coe_one, one_mul]
  exact le_of_sq_le_mul dist_nonneg (by linarith)

section Limits
variable {ι : Type*} [SemilatticeSup ι] [Nonempty ι]

theorem cauchy_seq_convergence_criterion {p : ι → X} {a : ι → ℝ} {l : ℝ} (ha : Tendsto a atTop (𝓝 l))
    (h : ∀ N n, N ≤ n → dist (p n) (p N) ^ 2 ≤ |a n - a N|) :
    ∃ q, Tendsto p atTop (𝓝 q) := by
  refine cauchySeq_tendsto_of_complete (Metric.cauchySeq_iff'.2 fun ε hε => ?_)
  obtain ⟨N, hN⟩ := Metric.cauchySeq_iff'.1 ha.cauchySeq (ε ^ 2) (by positivity)
  refine ⟨N, fun n hn => lt_of_pow_lt_pow_left₀ 2 hε.le ?_⟩
  calc dist (p n) (p N) ^ 2 ≤ |a n - a N| := h N n hn
    _ < ε ^ 2 := by simpa [Real.dist_eq] using hN n hn

theorem antitone_proj_intersection_convergence {K : ι → Set X} (h : ∀ n, closed_convex_nonempty (K n)) (hK : Antitone K)
    {x : X} {r : ℝ} (hr : ∀ n, dist x (proj (K n) x) ≤ r) :
    ∃ q ∈ ⋂ n, K n, dist x q ≤ r ∧ Tendsto (fun n => proj (K n) x) atTop (𝓝 q) := by
  have hmem : ∀ N n, N ≤ n → proj (K n) x ∈ K N := fun N n hn => hK hn (proj_mem (h n) x)
  have hmono : Monotone fun n => dist x (proj (K n) x) ^ 2 := fun N n hn =>
    pow_le_pow_left₀ dist_nonneg (proj_minimizes_distance_convex_geometry_busemann (h N) x (hmem N n hn)) 2
  have hbdd : BddAbove (Set.range fun n => dist x (proj (K n) x) ^ 2) :=
    ⟨r ^ 2, by rintro _ ⟨n, rfl⟩; exact pow_le_pow_left₀ dist_nonneg (hr n) 2⟩
  obtain ⟨q, hq⟩ := cauchy_seq_convergence_criterion (tendsto_atTop_ciSup hmono hbdd) fun N n hn => by
    have := (proj_pythagorean_inequality (h N) x).2 _ (hmem N n hn)
    show dist (proj (K n) x) (proj (K N) x) ^ 2 ≤
      |dist x (proj (K n) x) ^ 2 - dist x (proj (K N) x) ^ 2|
    rw [dist_comm (proj (K n) x)]
    exact le_trans (by linarith) (le_abs_self _)
  refine ⟨q, Set.mem_iInter.2 fun N => (h N).closed.mem_of_tendsto hq
    (eventually_atTop.2 ⟨N, fun n hn => hmem N n hn⟩), ?_, hq⟩
  exact le_of_tendsto (tendsto_const_nhds.dist hq) (Eventually.of_forall hr)

theorem proj_antitone_tendsto {K : ι → Set X} (h : ∀ n, closed_convex_nonempty (K n)) (hK : Antitone K)
    (ne : (⋂ n, K n).Nonempty) (x : X) :
    Tendsto (fun n => proj (K n) x) atTop (𝓝 (proj (⋂ n, K n) x)) := by
  have hc := closed_convex_nonempty.convex_set_iInter h ne
  obtain ⟨q, hq, hd, hlim⟩ := antitone_proj_intersection_convergence h hK (x := x)
    fun n => proj_minimizes_distance_convex_geometry_busemann (h n) x (Set.mem_iInter.1 (proj_mem hc x) n)
  rwa [← proj_unique_by_distance hc hq hd]

theorem monotone_union_closure_convex {K : ι → Set X} (h : ∀ n, closed_convex_nonempty (K n)) (hK : Monotone K) :
    closed_convex_nonempty (closure (⋃ n, K n)) := by
  refine ⟨isClosed_closure, convex_set.convex_closure ?_, ?_⟩
  · rintro a ha b hb t ht
    obtain ⟨i, hi⟩ := Set.mem_iUnion.1 ha
    obtain ⟨j, hj⟩ := Set.mem_iUnion.1 hb
    exact Set.mem_iUnion.2
      ⟨i ⊔ j, (h _).convex a (hK le_sup_left hi) b (hK le_sup_right hj) t ht⟩
  · obtain ⟨i⟩ := ‹Nonempty ι›
    exact ((h i).ne.mono (Set.subset_iUnion K i)).mono subset_closure

theorem proj_monotone_tendsto {K : ι → Set X} (h : ∀ n, closed_convex_nonempty (K n)) (hK : Monotone K) (x : X) :
    Tendsto (fun n => proj (K n) x) atTop (𝓝 (proj (closure (⋃ n, K n)) x)) := by
  have hc := monotone_union_closure_convex h hK
  rw [Metric.tendsto_atTop]
  intro ε hε
  have hU : IsOpen {z : X | dist x z ^ 2 <
      dist x (proj (closure (⋃ n, K n)) x) ^ 2 + ε ^ 2} :=
    isOpen_lt ((continuous_const.dist continuous_id).pow 2) continuous_const
  obtain ⟨z, h_mem_u, hz⟩ := mem_closure_iff.1 (proj_mem hc x) _ hU
    (lt_add_of_pos_right _ (pow_pos hε 2))
  obtain ⟨m, hm⟩ := Set.mem_iUnion.1 hz
  refine ⟨m, fun n hn => ?_⟩
  have h1 := pow_le_pow_left₀ dist_nonneg (proj_minimizes_distance_convex_geometry_busemann (h n) x (hK hn hm)) 2
  have h2 := (proj_pythagorean_inequality hc x).2 _ (subset_closure (Set.mem_iUnion.2 ⟨n, proj_mem (h n) x⟩))
  have h3 : dist x z ^ 2 < dist x (proj (closure (⋃ n, K n)) x) ^ 2 + ε ^ 2 := h_mem_u
  rw [dist_comm]
  exact lt_of_pow_lt_pow_left₀ 2 hε.le (by linarith)

end Limits

end entropy_decomposition_determinant.katet_metric_space.projection_barycenter_convexity
