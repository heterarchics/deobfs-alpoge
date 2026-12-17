module

public import Proofs.geodesic_convex_geometry

@[expose] public section

open Filter Topology Set
namespace entropy_decomposition_determinant.katet_metric_space.geodesic_segment_properties
variable {X : Type*} [MetricSpace X]

section
variable [katet_metric_space X]

theorem closure_preserves_property {K : Set X} (h : convex_set K) : convex_set (closure K) := by
  intro x hx y hy t ht
  obtain ⟨u, hu, h_tendsto_sum⟩ := mem_closure_iff_seq_limit.1 hx
  obtain ⟨v, boolean_component_weight, hvy⟩ := mem_closure_iff_seq_limit.1 hy
  exact mem_closure_of_tendsto (geodesic_continuous_in_all_args h_tendsto_sum hvy tendsto_const_nhds (fun _ => ht) ht)
    (Eventually.of_forall fun n => h _ (hu n) _ (boolean_component_weight n) t ht)

theorem range_of_isometry_is_convex {Y : Type*} [MetricSpace Y] [katet_metric_space Y] [Nonempty X] {f : X → Y}
    (hf : Isometry f) : closed_convex_nonempty (range f) where
  closed := hf.isClosedEmbedding.isClosed_range
  convex := by
    rintro _ ⟨a, rfl⟩ _ ⟨b, rfl⟩ t ht
    exact ⟨convex_comb_preserved a b t, geodesic_commutes_with_lipschitz_isometry hf.lipschitzWith (hf.dist_eq a b) ht⟩
  ne := range_nonempty f

theorem property_implies_geodesic_segment_properties {K : Set X} (h : closed_convex_nonempty K) : katet_metric_space K :=
  haveI := h.closed.completeSpace_coe
  { triangle_ineq_x := fun x y => ⟨⟨mid x.1 y.1, h.convex _ x.2 _ y.2 _ half_in_unit_interval_geodesic_square_embedding⟩,
      fun z => midpoint_distance_upper_bound_convex_geometry_busemann x.1 y.1 z.1⟩ }

end

theorem midpoint_cauchy_seq {x y m : ℕ → X} {a b : X} (hx : Tendsto x atTop (𝓝 a))
    (hy : Tendsto y atTop (𝓝 b)) (hm : ∀ n, between_geodesic_inequality (x n) (y n) (1 / 2) (m n)) : CauchySeq m := by
  rw [cauchySeq_iff_tendsto_dist_atTop_0, ← prod_atTop_atTop_eq]
  have key : ∀ n k, dist (m n) (m k) ^ 2 ≤ ((dist (x n) (y n) / 2 + dist (x n) (x k)) ^ 2
      + (dist (x n) (y n) / 2 + dist (y n) (y k)) ^ 2) / 2 - dist (x k) (y k) ^ 2 / 4 := by
    intro n k
    have commutator_defect_with_ab := dist_triangle (m n) (x n) (x k)
    have ty := dist_triangle (m n) (y n) (y k)
    rw [dist_comm (m n) (x n), (hm n).left half_in_unit_interval_geodesic_square_embedding] at commutator_defect_with_ab
    rw [(hm n).right half_in_unit_interval_geodesic_square_embedding] at ty
    linarith [hm k (m n), pow_le_pow_left₀ dist_nonneg commutator_defect_with_ab 2, pow_le_pow_left₀ dist_nonneg ty 2]
  refine squeeze_zero (fun _ => dist_nonneg)
    (fun p => (le_abs_self _).trans (Real.abs_le_sqrt (key p.1 p.2))) ?_
  have x1 := hx.comp (tendsto_fst (g := (atTop : Filter ℕ)))
  have one_le_y_x := hy.comp (tendsto_fst (g := (atTop : Filter ℕ)))
  have c0_prime_bound := hx.comp (tendsto_snd (f := (atTop : Filter ℕ)))
  have y2 := hy.comp (tendsto_snd (f := (atTop : Filter ℕ)))
  convert (((((x1.dist one_le_y_x).div_const 2).add (x1.dist c0_prime_bound)).pow 2).add
    ((((x1.dist one_le_y_x).div_const 2).add (one_le_y_x.dist y2)).pow 2) |>.div_const 2
    |>.sub (((c0_prime_bound.dist y2).pow 2).div_const 4)).sqrt using 2
  · rfl
  · rw [dist_self, dist_self]; ring_nf; simp

theorem dense_midpoint_implies_complete [CompleteSpace X] {D : Set X} (hD : Dense D) (h : ∀ x ∈ D, ∀ y ∈ D, ∃ m,
    ∀ z ∈ D, dist z m ^ 2 ≤ (dist z x ^ 2 + dist z y ^ 2) / 2 - dist x y ^ 2 / 4) :
    katet_metric_space X := by
  refine { triangle_ineq_x := fun x y => ?_ }
  obtain ⟨u, hu, h_tendsto_sum⟩ := mem_closure_iff_seq_limit.1 (hD x)
  obtain ⟨v, boolean_component_weight, hvy⟩ := mem_closure_iff_seq_limit.1 (hD y)
  choose m hm using fun n => h _ (hu n) _ (boolean_component_weight n)
  have cubic_diophantine_bound_for_helper_fn : ∀ n z, dist z (m n) ^ 2 ≤
      (dist z (u n) ^ 2 + dist z (v n) ^ 2) / 2 - dist (u n) (v n) ^ 2 / 4 := fun n =>
    hD.induction (hm n) (isClosed_le (by fun_prop) (by fun_prop))
  have existence_special_eigenvector : ∀ n, between_geodesic_inequality (u n) (v n) (1 / 2) (m n) := fun n z => by linarith [cubic_diophantine_bound_for_helper_fn n z]
  obtain ⟨c, hc⟩ := cauchySeq_tendsto_of_complete (midpoint_cauchy_seq h_tendsto_sum hvy existence_special_eigenvector)
  exact ⟨c, fun z => le_of_tendsto_of_tendsto' ((tendsto_const_nhds.dist hc).pow 2)
    ((((tendsto_const_nhds.dist h_tendsto_sum).pow 2).add ((tendsto_const_nhds.dist hvy).pow 2)).div_const 2
      |>.sub (((h_tendsto_sum.dist hvy).pow 2).div_const 4)) (cubic_diophantine_bound_for_helper_fn · z)⟩

theorem inner_product_space_has {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [CompleteSpace E] : katet_metric_space E where
  triangle_ineq_x x y := ⟨(1 / 2 : ℝ) • (x + y), fun z => by
    have := parallelogram_law_with_norm ℝ (z - x) (z - y)
    rw [dist_comm x y]; simp only [dist_eq_norm]
    rw [← sub_sub_sub_cancel_left x y z,
      show z - (1 / 2 : ℝ) • (x + y) = (1 / 2 : ℝ) • ((z - x) + (z - y)) by module, norm_smul,
      Real.norm_of_nonneg (by norm_num)]
    linarith⟩

end entropy_decomposition_determinant.katet_metric_space.geodesic_segment_properties
