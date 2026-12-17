module

public import Proofs.geodesic_convexity_inequality

@[expose] public section

open Filter Topology
open scoped BigOperators
noncomputable section
namespace entropy_decomposition_determinant.katet_metric_space.projection_barycenter_convexity
variable {X : Type*} [MetricSpace X] [katet_metric_space X]

def strong_convexity (f : X → ℝ) : Prop := ∀ x y, ∀ t ∈ Set.Icc (0:ℝ) 1,
  f (convex_comb_preserved x y t) ≤ (1 - t) * f x + t * f y - t * (1 - t) * dist x y ^ 2

theorem strong_convexity.strongly_convex_minimizer_strong_inequality {K : Set X} (hK : convex_set K) {f : X → ℝ} (hf : strong_convexity f) {p : X}
    (hp : p ∈ K) (exists_orthogonal_nilpotent_element : ∀ y ∈ K, f p ≤ f y) {y : X} (hy : y ∈ K) :
    f p + dist p y ^ 2 ≤ f y := by
  have hc : Tendsto (fun t : ℝ => f p + (1 - t) * dist p y ^ 2) (𝓝[>] 0) (𝓝 (f p + dist p y ^ 2)) :=
    by simpa using ((by fun_prop : Continuous fun t : ℝ => f p + (1 - t) * dist p y ^ 2).tendsto
      0).mono_left nhdsWithin_le_nhds
  refine le_of_tendsto hc ?_
  filter_upwards [Ioc_mem_nhdsGT zero_lt_one] with t ht
  have hI := Set.Ioc_subset_Icc_self ht
  nlinarith [exists_orthogonal_nilpotent_element _ (hK p hp y hy t hI), hf p y t hI, ht.1]

theorem strong_convexity.limit_is_lipschitz {K : Set X} (hK : convex_set K) {f : X → ℝ} (hf : strong_convexity f) {m ε : ℝ}
    (hε : 0 ≤ ε) (hm : ∀ y ∈ K, m ≤ f y) {y z : X} (hy : y ∈ K) (hz : z ∈ K)
    (hfy : f y ≤ m + ε ^ 2) (hfz : f z ≤ m + ε ^ 2) : dist y z ≤ 2 * ε := by
  have h12 : (1 / 2 : ℝ) ∈ Set.Icc (0:ℝ) 1 := by norm_num
  nlinarith [hm _ (hK y hy z hz _ h12), hf y z _ h12, dist_nonneg (x := y) (y := z)]

theorem strong_convexity.strongly_convex_min_exists {K : Set X} (hK : closed_convex_nonempty K) {f : X → ℝ} (hf : strong_convexity f)
    (hl : ∀ c, IsClosed {y | f y ≤ c}) (h0 : ∀ y, 0 ≤ f y) : ∃ p ∈ K, ∀ y ∈ K, f p ≤ f y := by
  set m := sInf (f '' K)
  have hbdd : BddBelow (f '' K) := ⟨0, by rintro _ ⟨y, -, rfl⟩; exact h0 y⟩
  have ideal_restriction_norm_bound : ∀ y ∈ K, m ≤ f y := fun y hy => csInf_le hbdd (Set.mem_image_of_mem f hy)
  obtain ⟨u, hanti, hlim, hmem⟩ := exists_seq_tendsto_sInf (hK.ne.image f) hbdd
  choose y y_hyp hyf using hmem
  have hs : ∀ N, m + √(u N - m) ^ 2 = u N := fun N => by
    rw [Real.sq_sqrt (by rw [← hyf]; linarith [ideal_restriction_norm_bound _ (y_hyp N)])]; ring
  have cauchy_seq_f_zero : CauchySeq y := by
    refine cauchySeq_of_le_tendsto_0 (fun N => 2 * √(u N - m)) (fun a b N ha hb => ?_) ?_
    · exact hf.limit_is_lipschitz hK.convex (Real.sqrt_nonneg _) ideal_restriction_norm_bound (y_hyp a) (y_hyp b)
        (by rw [hs, hyf]; exact hanti ha) (by rw [hs, hyf]; exact hanti hb)
    · simpa [m] using ((hlim.sub_const m).sqrt).const_mul 2
  obtain ⟨p, hp⟩ := cauchySeq_tendsto_of_complete cauchy_seq_f_zero
  have hpf : ∀ N, f p ≤ u N := fun N => (hl _).mem_of_tendsto hp
    (eventually_atTop.2 ⟨N, fun k hk => (hyf k).le.trans (hanti hk)⟩)
  exact ⟨p, hK.closed.mem_of_tendsto hp (.of_forall y_hyp),
    fun z hz => (ge_of_tendsto' hlim hpf).trans (ideal_restriction_norm_bound z hz)⟩

theorem strong_convexity.chain_has_minimum {K : Set X} (hK : closed_convex_nonempty K) {f : X → ℝ} (hf : strong_convexity f)
    (hl : ∀ c, IsClosed {y | f y ≤ c}) (h0 : ∀ y, 0 ≤ f y) :
    ∃ p ∈ K, ∀ y ∈ K, f p + dist p y ^ 2 ≤ f y := by
  obtain ⟨p, hp, exists_orthogonal_nilpotent_element⟩ := hf.strongly_convex_min_exists hK hl h0
  exact ⟨p, hp, fun y hy => hf.strongly_convex_minimizer_strong_inequality hK.convex hp exists_orthogonal_nilpotent_element hy⟩

theorem exists_pi_witness (K : Set X) (x : X) : ∃ p : X, closed_convex_nonempty K →
    p ∈ K ∧ ∀ y ∈ K, dist x p ^ 2 + dist p y ^ 2 ≤ dist x y ^ 2 := by
  by_cases hK : closed_convex_nonempty K
  · obtain ⟨p, hp, h⟩ := strong_convexity.chain_has_minimum hK (f := fun z => dist x z ^ 2)
      (fun y z t ht => convex_combination_distance_bound_convex_geometry_busemann_2 y z x ht) (fun c => isClosed_le (by fun_prop) continuous_const)
      fun _ => by positivity
    exact ⟨p, fun _ => ⟨hp, h⟩⟩
  · exact ⟨x, fun h => absurd h hK⟩

theorem weighted_sum_of_squared_distances_is_strongly_convex_projection_barycenter_convexity_3 {ι : Type*} (s : Finset ι) (w : ι → ℝ) (x : ι → X) (h0 : ∀ i ∈ s, 0 ≤ w i)
    (h1 : ∑ i ∈ s, w i = 1) : strong_convexity fun z => ∑ i ∈ s, w i * dist z (x i) ^ 2 := by
  intro y z t ht
  calc ∑ i ∈ s, w i * dist (convex_comb_preserved y z t) (x i) ^ 2
      ≤ ∑ i ∈ s, w i * ((1 - t) * dist y (x i) ^ 2 + t * dist z (x i) ^ 2
        - t * (1 - t) * dist y z ^ 2) := Finset.sum_le_sum fun i hi =>
          mul_le_mul_of_nonneg_left (by simpa only [dist_comm (x i)] using convex_combination_distance_bound_convex_geometry_busemann_2 y z (x i) ht)
            (h0 i hi)
    _ = _ := by
      simp only [mul_sub, mul_add, Finset.sum_sub_distrib, Finset.sum_add_distrib,
        mul_left_comm (w _), ← Finset.mul_sum, ← Finset.sum_mul, h1, one_mul]

theorem unit_ball_convex_cover {ι : Type*} (s : Finset ι) (w : ι → ℝ) (x : ι → X) [Nonempty X] : ∃ b : X,
    (∀ i ∈ s, 0 ≤ w i) → ∑ i ∈ s, w i = 1 → ∀ z,
      dist z b ^ 2 + ∑ i ∈ s, w i * dist b (x i) ^ 2 ≤ ∑ i ∈ s, w i * dist z (x i) ^ 2 := by
  by_cases hw : (∀ i ∈ s, 0 ≤ w i) ∧ ∑ i ∈ s, w i = 1
  · obtain ⟨b, -, hb⟩ := (weighted_sum_of_squared_distances_is_strongly_convex_projection_barycenter_convexity_3 s w x hw.1 hw.2).chain_has_minimum closed_convex_nonempty.convex_set_univ
      (fun c => isClosed_le (by fun_prop) continuous_const)
      fun y => Finset.sum_nonneg fun i hi => mul_nonneg (hw.1 i hi) (by positivity)
    refine ⟨b, fun _ _ z => ?_⟩
    have h := hb z trivial
    simp only [dist_comm b z] at h
    linarith
  · exact ⟨Classical.arbitrary X, fun h1 h2 => absurd ⟨h1, h2⟩ hw⟩

end entropy_decomposition_determinant.katet_metric_space.projection_barycenter_convexity
