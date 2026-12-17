module

public import Proofs.geodesic_segment_properties

@[expose] public section

open Filter Topology Set
namespace entropy_decomposition_determinant.katet_metric_space.geodesic_segment_properties
variable {X : Type*} [MetricSpace X]

section
variable [katet_metric_space X]

theorem separable_closure_preserved {K : Set X} (h : convex_set K) : convex_set (closure K) := by
  intro a ha b hb t ht
  obtain ⟨x, hx, hxa⟩ := mem_closure_iff_seq_limit.1 ha
  obtain ⟨y, hy, hyb⟩ := mem_closure_iff_seq_limit.1 hb
  exact mem_closure_iff_seq_limit.2 ⟨fun n => is_isometric_embedding_convex_comb (x n) (y n) t, fun n => h _ (hx n) _ (hy n) t ht,
    geodesic_tendsto hxa hyb tendsto_const_nhds (fun _ => ht) ht⟩

theorem isometry_range_totally_bounded {Y : Type*} [MetricSpace Y] [katet_metric_space Y] [Nonempty X] {f : X → Y} (hf : Isometry f) :
    closed_convex_nonempty (range f) := by
  refine ⟨hf.isClosedEmbedding.isClosed_range, ?_, range_nonempty f⟩
  rintro _ ⟨x, rfl⟩ _ ⟨y, rfl⟩ t ht
  exact ⟨is_isometric_embedding_convex_comb x y t, isometry_preserves_geodesics hf.lipschitzWith (hf.dist_eq x y) ht⟩

theorem totally_bounded_implies_complete_space_instance {K : Set X} (h : closed_convex_nonempty K) : katet_metric_space K where
  toCompleteSpace := h.closed.completeSpace_coe
  triangle_ineq_2 x y := ⟨⟨mid (x : X) y, h.convex _ x.2 _ y.2 _ half_in_unit_interval_inner_product_identities_3⟩, fun z => midpoint_distance_inequality_convex_geometry_busemann (x : X) y z⟩

end

theorem midpoint_cauchy_sequence {x y m : ℕ → X} {a b : X} (hx : Tendsto x atTop (𝓝 a)) (hy : Tendsto y atTop (𝓝 b))
    (hm : ∀ n, between_geodesic_inequality (x n) (y n) (1 / 2) (m n)) : CauchySeq m := by
  rw [cauchySeq_iff_tendsto_dist_atTop_0]
  have p₁ : Tendsto (Prod.fst : ℕ × ℕ → ℕ) atTop atTop := by
    rw [← prod_atTop_atTop_eq]
    exact tendsto_fst
  have p₂ : Tendsto (Prod.snd : ℕ × ℕ → ℕ) atTop atTop := by
    rw [← prod_atTop_atTop_eq]
    exact tendsto_snd
  have d₁ := (hx.dist hy).comp p₁
  have d₂ := (hx.dist hy).comp p₂
  have hlim := ((((((d₁.div_const 2).add ((hx.comp p₁).dist (hx.comp p₂))).pow 2).add
    (((d₁.div_const 2).add ((hy.comp p₁).dist (hy.comp p₂))).pow 2)).div_const 2).sub
    ((d₂.pow 2).div_const 4)).sqrt
  rw [dist_self, dist_self, show ((dist a b / 2 + 0) ^ 2 + (dist a b / 2 + 0) ^ 2) / 2 - dist a b ^ 2 / 4 = 0 by ring,
    Real.sqrt_zero] at hlim
  refine squeeze_zero (fun _ => dist_nonneg) (fun n => Real.le_sqrt_of_sq_le ?_) hlim
  have h₁ : dist (m n.1) (x n.2) ≤ dist (x n.1) (y n.1) / 2 + dist (x n.1) (x n.2) := by
    linarith [(hm n.1).between_distance_bound half_in_unit_interval_inner_product_identities_3, dist_triangle_left (m n.1) (x n.2) (x n.1)]
  have h₂ : dist (m n.1) (y n.2) ≤ dist (x n.1) (y n.1) / 2 + dist (y n.1) (y n.2) := by
    linarith [(hm n.1).segment_dist_to_y_le half_in_unit_interval_inner_product_identities_3, dist_triangle (m n.1) (y n.1) (y n.2)]
  simp only [Function.comp]
  linarith [hm n.2 (m n.1), pow_le_pow_left₀ dist_nonneg h₁ 2, pow_le_pow_left₀ dist_nonneg h₂ 2]

theorem dense_approximation_implies_geodesic [CompleteSpace X] {D : Set X} (hD : Dense D) (h : ∀ x ∈ D, ∀ y ∈ D, ∃ m, ∀ z ∈ D,
    dist z m ^ 2 ≤ (dist z x ^ 2 + dist z y ^ 2) / 2 - dist x y ^ 2 / 4) : katet_metric_space X := by
  refine ⟨fun a b => ?_⟩
  obtain ⟨x, hx, hxa⟩ := mem_closure_iff_seq_limit.1 (hD a)
  obtain ⟨y, hy, hyb⟩ := mem_closure_iff_seq_limit.1 (hD b)
  choose m hm using fun n => h _ (hx n) _ (hy n)
  have hm' : ∀ n z, dist z (m n) ^ 2 ≤ (dist z (x n) ^ 2 + dist z (y n) ^ 2) / 2 - dist (x n) (y n) ^ 2 / 4 :=
    fun n z => hD.induction (hm n) (isClosed_le (by fun_prop) (by fun_prop)) z
  obtain ⟨c, hc⟩ := cauchySeq_tendsto_of_complete
    (midpoint_cauchy_sequence (m := m) hxa hyb fun n z => by linarith [hm' n z])
  refine ⟨c, fun z => le_of_tendsto_of_tendsto' ((tendsto_const_nhds.dist hc).pow 2) ?_ fun n => hm' n z⟩
  exact ((((tendsto_const_nhds.dist hxa).pow 2).add ((tendsto_const_nhds.dist hyb).pow 2)).div_const 2).sub
    (((hxa.dist hyb).pow 2).div_const 4)

theorem inner_product_space_is {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E] :
    katet_metric_space E := ⟨fun x y => ⟨midpoint ℝ x y, fun z => by
  linarith [EuclideanGeometry.dist_sq_add_dist_sq_eq_two_mul_dist_midpoint_sq_add_half_dist_sq z x y]⟩⟩

end entropy_decomposition_determinant.katet_metric_space.geodesic_segment_properties
