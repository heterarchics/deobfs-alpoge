module

public import Proofs.quadratic_form_optimality

@[expose] public section

open MeasureTheory Filter Topology Polynomial
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace entropy_decomposition_determinant
open normed_smul_metric_space katet_metric_space
namespace matrix_step_filtration_foundations
namespace frobenius_approximation_convergence
variable {K : Type} [Field K] [Infinite K] {Λ : chain_threshold_structure K} {M : finite_strict_complete_distance.{0} K}

theorem evaluation_lipschitz_bound_evaluation_continuity_cauchy_convergence (s : OnePoint K) (z z' : M.F) (ξ index_map_x : martingale_type_via_monotone_linear_growth Λ M) :
    martingale_type_via_monotone_linear_growth.congruence_bound s z ξ - martingale_type_via_monotone_linear_growth.congruence_bound s z' index_map_x ≤ dist z z' * hermitian_norm ξ + hermitian_norm z' * dist ξ index_map_x := by
  linarith [martingale_type_via_monotone_linear_growth.difference_bound_sqrt ξ s z z', martingale_type_via_monotone_linear_growth.lipschitz_bound_evaluation_continuity_lipschitz ξ index_map_x s z']

theorem ergodic_avg_limit_c {α : Type*} {l : Filter α} (s : OnePoint K) {z : α → M.F} {y : M.F} {ξ : α → martingale_type_via_monotone_linear_growth Λ M}
    {η : martingale_type_via_monotone_linear_growth Λ M} (hz : Tendsto z l (𝓝 y)) (hξ : Tendsto ξ l (𝓝 η)) :
    Tendsto (fun i => martingale_type_via_monotone_linear_growth.congruence_bound s (z i) (ξ i)) l (𝓝 (martingale_type_via_monotone_linear_growth.congruence_bound s y η)) := by
  have up : Tendsto (fun i => martingale_type_via_monotone_linear_growth.congruence_bound s y η + (dist (z i) y * hermitian_norm (ξ i) + hermitian_norm y * dist (ξ i) η)) l
      (𝓝 (martingale_type_via_monotone_linear_growth.congruence_bound s y η + (dist y y * hermitian_norm η + hermitian_norm y * dist η η))) := by
    unfold hermitian_norm
    exact (((hz.dist tendsto_const_nhds).mul (hξ.dist tendsto_const_nhds)).add
      ((hξ.dist tendsto_const_nhds).const_mul _)).const_add _
  have low : Tendsto (fun i => martingale_type_via_monotone_linear_growth.congruence_bound s y η - (dist y (z i) * hermitian_norm η + hermitian_norm (z i) * dist η (ξ i))) l
      (𝓝 (martingale_type_via_monotone_linear_growth.congruence_bound s y η - (dist y y * hermitian_norm η + hermitian_norm y * dist η η))) := by
    unfold hermitian_norm
    exact (((tendsto_const_nhds.dist hz).mul_const _).add
      ((hz.dist tendsto_const_nhds).mul (tendsto_const_nhds.dist hξ))).const_sub _
  simp only [dist_self, zero_mul, mul_zero, add_zero, sub_zero] at up low
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le low up
    (fun i => by linarith [evaluation_lipschitz_bound_evaluation_continuity_cauchy_convergence s y (z i) η (ξ i)]) fun i => by linarith [evaluation_lipschitz_bound_evaluation_continuity_cauchy_convergence s (z i) y (ξ i) η]

theorem inner_product_tendsto {α X : Type*} [MetricSpace X] [normed_smul_metric_space X] {l : Filter α} {x y : α → X} {a b : X}
    (hx : Tendsto x l (𝓝 a)) (hy : Tendsto y l (𝓝 b)) : Tendsto (fun i => inner_product_def (x i) (y i)) l (𝓝 (inner_product_def a b)) := by
  unfold inner_product_def hermitian_norm
  exact ((((hx.dist tendsto_const_nhds).pow 2).add ((hy.dist tendsto_const_nhds).pow 2)).sub
    ((hx.dist hy).pow 2)).div_const 2

variable {N : Finset (OnePoint K)} {z : ℕ → OnePoint K → M.F} {y : OnePoint K → M.F} {h : ℕ → martingale_type_via_monotone_linear_growth Λ M}

theorem cauchy_seq_of_pointwise_convergence (H : ∀ n, martingale_type_via_monotone_linear_growth.quadratic_form_optimality_structure N (z n) (h n)) (hz : ∀ v ∈ N, Tendsto (z · v) atTop (𝓝 (y v))) :
    CauchySeq h := by
  have sum : Tendsto (fun m : ℕ × ℕ => ∑ v ∈ N, dist (z m.1 v) (z m.2 v)) atTop (𝓝 (∑ v ∈ N, dist (y v) (y v))) :=
    tendsto_finsetSum N fun v ratio_le_sum_cross =>
      ((hz v ratio_le_sum_cross).comp (prod_atTop_atTop_eq (α := ℕ) (β := ℕ) ▸ tendsto_fst)).dist
        ((hz v ratio_le_sum_cross).comp (prod_atTop_atTop_eq (α := ℕ) (β := ℕ) ▸ tendsto_snd))
  simp only [dist_self, Finset.sum_const_zero] at sum
  exact cauchySeq_iff_tendsto_dist_atTop_0.2
    (squeeze_zero (fun _ => dist_nonneg) (fun m => (H m.1).tree_dist_le_step_dist (H m.2)) sum)

theorem limit_preserves_relation_evaluation_continuity_cauchy_convergence_2 (H : ∀ n, martingale_type_via_monotone_linear_growth.quadratic_form_optimality_structure N (z n) (h n)) (hz : ∀ v ∈ N, Tendsto (z · v) atTop (𝓝 (y v)))
    {g : martingale_type_via_monotone_linear_growth Λ M} (hg : Tendsto h atTop (𝓝 g)) : martingale_type_via_monotone_linear_growth.quadratic_form_optimality_structure N y g := by
  have le : ∀ ξ : martingale_type_via_monotone_linear_growth Λ M, ξ.martingale_integrable → martingale_type_via_monotone_linear_growth.filtered_ring_structure_witt_verschiebung_filtration N y ξ ≤ inner_product_def ξ g := fun ξ hξ =>
    le_of_tendsto_of_tendsto' ((tendsto_finsetSum N fun v ratio_le_sum_cross =>
      ergodic_avg_limit_c v (hz v ratio_le_sum_cross) tendsto_const_nhds).sub_const ξ.bound_sum_involving_T6) (inner_product_tendsto tendsto_const_nhds hg)
      fun n => (H n).le ξ hξ
  have dg : Tendsto (fun n => (h n).bound_sum_involving_T6) atTop (𝓝 (∑ v ∈ N, martingale_type_via_monotone_linear_growth.congruence_bound v (y v) g - inner_product_def g g)) := by
    refine ((tendsto_finsetSum N fun v ratio_le_sum_cross => ergodic_avg_limit_c v (hz v ratio_le_sum_cross) hg).sub (inner_product_tendsto hg hg)).congr fun n => ?_
    have := (H n).eq
    rw [martingale_type_via_monotone_linear_growth.filtered_ring_structure_witt_verschiebung_filtration] at this
    rw [dist_self_eq_norm_sq]
    linarith
  have Dg : Tendsto (fun n => (h n).matrix_entries_are_polynomials_of_bounded_degree) atTop (𝓝 (ENNReal.ofReal (∑ v ∈ N, martingale_type_via_monotone_linear_growth.congruence_bound v (y v) g - inner_product_def g g))) :=
    (ENNReal.tendsto_ofReal dg).congr fun n => ENNReal.ofReal_toReal (H n).fin
  have rank_lower_semi_continuous := (g.liminf_lower_semi_continuous h hg).trans_eq Dg.liminf_eq
  have fin : g.martingale_integrable := ne_top_of_le_ne_top ENNReal.ofReal_ne_top rank_lower_semi_continuous
  have val_le_from_approximation : g.bound_sum_involving_T6 ≤ ∑ v ∈ N, martingale_type_via_monotone_linear_growth.congruence_bound v (y v) g - inner_product_def g g :=
    ENNReal.toReal_le_of_le_ofReal (ge_of_tendsto' dg fun n => ENNReal.toReal_nonneg) rank_lower_semi_continuous
  refine ⟨fin, le, le_antisymm ((le g fin).trans_eq (dist_self_eq_norm_sq g)) ?_⟩
  rw [martingale_type_via_monotone_linear_growth.filtered_ring_structure_witt_verschiebung_filtration, ← dist_self_eq_norm_sq]
  linarith

omit [Infinite K] in
theorem up_succ_decomposition_evaluation_continuity_cauchy_convergence (f : ℕ) (s : OnePoint K) : Λ.up (f + 1) s = Λ.up f (Λ.up 1 s) := by
  cases s <;> rfl

omit [Infinite K] in
theorem scale_zero_id (s : OnePoint K) : Λ.up 0 s = s := by
  cases s <;> rfl

omit [Infinite K] in
theorem Q_succ_recurrence (f : ℕ) : Λ.Q (f + 1) = Λ.q * Λ.Q f := by simp [chain_threshold_structure.Q, pow_succ']

omit [Infinite K] in
theorem lambda_map_injective (f : ℕ) : Function.Injective (Λ.exists_root_extending_independent_tuple f) := Function.LeftInverse.injective (Λ.up_down_id_one_point f)

theorem iterate_commutes_with_up_evaluation_continuity_cauchy_convergence (f : ℕ) (ξ : martingale_type_via_monotone_linear_growth Λ M) (s : OnePoint K) : (martingale_type_via_monotone_linear_growth.iterated_frobenius^[f] ξ).ef s = ξ.ef (Λ.up f s) := by
  induction f generalizing s with
  | zero => rw [scale_zero_id, Function.iterate_zero_apply]
  | succ f ih => rw [Function.iterate_succ_apply', martingale_type_via_monotone_linear_growth.projection_up_shift, ih, up_succ_decomposition_evaluation_continuity_cauchy_convergence f]

theorem iterate_map_and_pairing_preservation (f : ℕ) (ξ η : martingale_type_via_monotone_linear_growth Λ M) (s : OnePoint K) (x : M.F) :
    inner_product_def (martingale_type_via_monotone_linear_growth.iterated_frobenius^[f] ξ) (martingale_type_via_monotone_linear_growth.iterated_frobenius^[f] η) = inner_product_def ξ η ∧ (martingale_type_via_monotone_linear_growth.iterated_frobenius^[f] ξ).matrix_entries_are_polynomials_of_bounded_degree = Λ.Q f * ξ.matrix_entries_are_polynomials_of_bounded_degree ∧
      martingale_type_via_monotone_linear_growth.congruence_bound s (Λ.Q f • x) (martingale_type_via_monotone_linear_growth.iterated_frobenius^[f] ξ) = Λ.Q f * martingale_type_via_monotone_linear_growth.congruence_bound (Λ.up f s) x ξ := by
  induction f generalizing s with
  | zero => simp [chain_threshold_structure.Q, scale_zero_id]
  | succ f ih =>
    obtain ⟨h₁, h₂, h₃⟩ := martingale_type_via_monotone_linear_growth.scaling_invariance_of_pair (martingale_type_via_monotone_linear_growth.iterated_frobenius^[f] ξ) (martingale_type_via_monotone_linear_growth.iterated_frobenius^[f] η) s (Λ.Q f • x)
    obtain ⟨k₁, k₂, k₃⟩ := ih (Λ.up 1 s)
    simp only [Function.iterate_succ_apply', Q_succ_recurrence, mul_smul, up_succ_decomposition_evaluation_continuity_cauchy_convergence f]
    rw [h₁, h₂, h₃, k₁, k₂, k₃]
    push_cast
    exact ⟨rfl, (mul_assoc ..).symm, (mul_assoc ..).symm⟩

variable [DecidableEq (OnePoint K)]

theorem sum_decomposition_at_inserted_point {s : OnePoint K} (hs : s ∉ N) {y' : OnePoint K → M.F} (e : ∀ v ∈ N, y' v = y v) (ξ : martingale_type_via_monotone_linear_growth Λ M) :
    martingale_type_via_monotone_linear_growth.filtered_ring_structure_witt_verschiebung_filtration (insert s N) y' ξ = martingale_type_via_monotone_linear_growth.congruence_bound s (y' s) ξ + martingale_type_via_monotone_linear_growth.filtered_ring_structure_witt_verschiebung_filtration N y ξ := by
  rw [martingale_type_via_monotone_linear_growth.filtered_ring_structure_witt_verschiebung_filtration, martingale_type_via_monotone_linear_growth.filtered_ring_structure_witt_verschiebung_filtration, Finset.sum_insert hs, Finset.sum_congr rfl fun v ratio_le_sum_cross => congrArg (martingale_type_via_monotone_linear_growth.congruence_bound v · ξ) (e v ratio_le_sum_cross),
    add_sub_assoc]

theorem sum_image_scaling_identity (f : ℕ) (N : Finset (OnePoint K)) (y : OnePoint K → M.F) (ξ : martingale_type_via_monotone_linear_growth Λ M) :
    martingale_type_via_monotone_linear_growth.filtered_ring_structure_witt_verschiebung_filtration (N.image (Λ.exists_root_extending_independent_tuple f)) (fun v => Λ.Q f • y (Λ.up f v)) (martingale_type_via_monotone_linear_growth.iterated_frobenius^[f] ξ) = Λ.Q f * martingale_type_via_monotone_linear_growth.filtered_ring_structure_witt_verschiebung_filtration N y ξ := by
  have con := fun s x => (iterate_map_and_pairing_preservation f ξ ξ s x).2.2
  simp only [martingale_type_via_monotone_linear_growth.filtered_ring_structure_witt_verschiebung_filtration, martingale_type_via_monotone_linear_growth.bound_sum_involving_T6, (iterate_map_and_pairing_preservation f ξ ξ OnePoint.infty 0).2.1, con, ENNReal.toReal_mul,
    ENNReal.coe_toReal, Finset.sum_image (lambda_map_injective f).injOn, chain_threshold_structure.up_down_id_one_point, mul_sub, Finset.mul_sum]

theorem descent_of_divisibility_under_iteration (f : ℕ) {g : martingale_type_via_monotone_linear_growth Λ M}
    (H : martingale_type_via_monotone_linear_growth.quadratic_form_optimality_structure (N.image (Λ.exists_root_extending_independent_tuple f)) (fun v => Λ.Q f • y (Λ.up f v)) (Λ.Q f • martingale_type_via_monotone_linear_growth.iterated_frobenius^[f] g)) :
    martingale_type_via_monotone_linear_growth.quadratic_form_optimality_structure N y g := by
  have Q : (0 : ℝ) < Λ.Q f := Λ.q_positive f
  have spec := fun ξ η : martingale_type_via_monotone_linear_growth Λ M => iterate_map_and_pairing_preservation f ξ η OnePoint.infty 0
  have fin : ∀ ξ : martingale_type_via_monotone_linear_growth Λ M, (martingale_type_via_monotone_linear_growth.iterated_frobenius^[f] ξ).martingale_integrable ↔ ξ.martingale_integrable := fun ξ => by
    simp [martingale_type_via_monotone_linear_growth.martingale_integrable, (spec ξ ξ).2.1, ENNReal.mul_eq_top, (Λ.q_positive f).ne']
  refine ⟨(fin g).1 ?_, fun ξ hξ => ?_, ?_⟩
  · simpa [← mul_smul, (Λ.q_positive f).ne'] using H.fin.smul (Λ.Q f)⁻¹
  · have := H.le _ ((fin ξ).2 hξ)
    rw [sum_image_scaling_identity, bregman_smul_right, (spec ξ g).1] at this
    exact le_of_mul_le_mul_left this Q
  · have := H.eq
    rw [martingale_type_via_monotone_linear_growth.quadratic_form_homogeneity, sum_image_scaling_identity, ← dist_self_eq_norm_sq, smul_distance_invariant, (spec g g).1, dist_self_eq_norm_sq, mul_assoc] at this
    exact mul_left_cancel₀ Q.ne' (mul_left_cancel₀ Q.ne' this)

end frobenius_approximation_convergence
end matrix_step_filtration_foundations
end entropy_decomposition_determinant
