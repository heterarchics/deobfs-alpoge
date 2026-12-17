import Proofs.implication_chain_framework

noncomputable section

namespace bounded_height_framework.height_bound_conjectures_2.main_implication_framework

open main_multivariable_approximation (second_derivative_axioms cauchy_integral_torus bochner_inequality_with_compensation cauchy_riemann_approximation)

namespace convex_partition_smooth

open MeasureTheory Metric Set Filter Topology
open scoped ContDiff Manifold
open main_multivariable_approximation (complex_vector_main_multivariable_approximation)

theorem rank_bound_induction (n : ℕ) (B : Set (complex_vector_main_multivariable_approximation n)) (τ : complex_vector_main_multivariable_approximation n → ℝ) (hB : IsOpen B)
    (hτ : smooth_bump_function B τ) : ∃ (k : ℕ) (O : Fin k → Set (complex_vector_main_multivariable_approximation n)) (t : Fin k → complex_vector_main_multivariable_approximation n → ℝ),
    (∀ i, IsOpen (O i) ∧ Convex ℝ (O i) ∧ O i ⊆ B ∧ smooth_bump_function (O i) (t i)) ∧ τ = ∑ i, t i := by
  obtain ⟨hs, hc, hsub, hnn⟩ := hτ
  have hr : ∀ x ∈ tsupport τ, ∃ r > 0, ball x r ⊆ B :=
    fun x hx => Metric.isOpen_iff.1 hB x (hsub hx)
  choose! r hr0 h_ih_result_2 using hr
  obtain ⟨s, hsK, hcov⟩ := (hc : IsCompact (tsupport τ)).elim_nhds_subcover
    (fun x => ball x (r x)) (fun x hx => ball_mem_nhds x (hr0 x hx))
  let e := s.equivFin
  let c : Fin s.card → complex_vector_main_multivariable_approximation n := fun i => (e.symm i : complex_vector_main_multivariable_approximation n)
  have h_alg_map_in_e : ∀ i, c i ∈ tsupport τ := fun i => hsK _ (e.symm i).2
  let O : Fin s.card → Set (complex_vector_main_multivariable_approximation n) := fun i => ball (c i) (r (c i))
  have hcover : tsupport τ ⊆ ⋃ i, O i := by
    intro x hx
    obtain ⟨y, hy, hxy⟩ := mem_iUnion₂.1 (hcov hx)
    refine mem_iUnion.2 ⟨e ⟨y, hy⟩, ?_⟩
    simpa [O, c] using hxy
  obtain ⟨f, hf⟩ := SmoothPartitionOfUnity.exists_isSubordinate 𝓘(ℝ, complex_vector_main_multivariable_approximation n)
    (isClosed_tsupport τ) O (fun i => isOpen_ball) hcover
  refine ⟨s.card, O, fun i x => f i x * τ x, fun i => ⟨isOpen_ball, convex_ball _ _,
    h_ih_result_2 _ (h_alg_map_in_e i), ?_, ?_, ?_, ?_⟩, ?_⟩
  · exact (contMDiff_iff_contDiff.1 (f i).contMDiff).mul hs
  · exact hc.mul_left
  · exact tsupport_mul_subset_left.trans (hf i)
  · exact fun x => mul_nonneg (f.nonneg i x) (hnn x)
  · funext x
    rw [Finset.sum_apply]
    by_cases hx : x ∈ tsupport τ
    · have h1 := f.sum_eq_one hx
      rw [finsum_eq_sum_of_fintype] at h1
      rw [← Finset.sum_mul, h1, one_mul]
    · have h0 : τ x = 0 := image_eq_zero_of_notMem_tsupport hx
      simp [h0]

end convex_partition_smooth

theorem convex_partition_smooth : smooth_partition_of_unity_order_weight_and_properties_2 := by
  intro n B τ hB hτ
  exact bounded_height_framework.height_bound_conjectures_2.main_implication_framework.convex_partition_smooth.rank_bound_induction n B τ hB hτ

end bounded_height_framework.height_bound_conjectures_2.main_implication_framework
