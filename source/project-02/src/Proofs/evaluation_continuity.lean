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

theorem evaluation_lipschitz_bound_evaluation_continuity_cauchy_convergence (s : OnePoint K) (z z' : M.F) (ξ index_map_2 : transcendental_extension_transcendental_valuation_approximation_2 Λ M) :
    transcendental_extension_transcendental_valuation_approximation_2.congruence_bound s z ξ - transcendental_extension_transcendental_valuation_approximation_2.congruence_bound s z' index_map_2 ≤ dist z z' * norm_from_origin ξ + norm_from_origin z' * dist ξ index_map_2 := by
  linarith [transcendental_extension_transcendental_valuation_approximation_2.difference_bound_sqrt ξ s z z', transcendental_extension_transcendental_valuation_approximation_2.lipschitz_bound_evaluation_continuity_lipschitz ξ index_map_2 s z']

theorem ergodic_avg_limit_c {α : Type*} {l : Filter α} (s : OnePoint K) {z : α → M.F} {y : M.F} {ξ : α → transcendental_extension_transcendental_valuation_approximation_2 Λ M}
    {η : transcendental_extension_transcendental_valuation_approximation_2 Λ M} (hz : Tendsto z l (𝓝 y)) (hξ : Tendsto ξ l (𝓝 η)) :
    Tendsto (fun i => transcendental_extension_transcendental_valuation_approximation_2.congruence_bound s (z i) (ξ i)) l (𝓝 (transcendental_extension_transcendental_valuation_approximation_2.congruence_bound s y η)) := by
  have up : Tendsto (fun i => transcendental_extension_transcendental_valuation_approximation_2.congruence_bound s y η + (dist (z i) y * norm_from_origin (ξ i) + norm_from_origin y * dist (ξ i) η)) l
      (𝓝 (transcendental_extension_transcendental_valuation_approximation_2.congruence_bound s y η + (dist y y * norm_from_origin η + norm_from_origin y * dist η η))) := by
    unfold norm_from_origin
    exact (((hz.dist tendsto_const_nhds).mul (hξ.dist tendsto_const_nhds)).add
      ((hξ.dist tendsto_const_nhds).const_mul _)).const_add _
  have low : Tendsto (fun i => transcendental_extension_transcendental_valuation_approximation_2.congruence_bound s y η - (dist y (z i) * norm_from_origin η + norm_from_origin (z i) * dist η (ξ i))) l
      (𝓝 (transcendental_extension_transcendental_valuation_approximation_2.congruence_bound s y η - (dist y y * norm_from_origin η + norm_from_origin y * dist η η))) := by
    unfold norm_from_origin
    exact (((tendsto_const_nhds.dist hz).mul_const _).add
      ((hz.dist tendsto_const_nhds).mul (tendsto_const_nhds.dist hξ))).const_sub _
  simp only [dist_self, zero_mul, mul_zero, add_zero, sub_zero] at up low
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le low up
    (fun i => by linarith [evaluation_lipschitz_bound_evaluation_continuity_cauchy_convergence s y (z i) η (ξ i)]) fun i => by linarith [evaluation_lipschitz_bound_evaluation_continuity_cauchy_convergence s (z i) y (ξ i) η]

theorem inner_product_tendsto {α X : Type*} [MetricSpace X] [normed_smul_metric_space X] {l : Filter α} {x y : α → X} {a b : X}
    (hx : Tendsto x l (𝓝 a)) (hy : Tendsto y l (𝓝 b)) : Tendsto (fun i => inner_product_form (x i) (y i)) l (𝓝 (inner_product_form a b)) := by
  unfold inner_product_form norm_from_origin
  exact ((((hx.dist tendsto_const_nhds).pow 2).add ((hy.dist tendsto_const_nhds).pow 2)).sub
    ((hx.dist hy).pow 2)).div_const 2

variable {N : Finset (OnePoint K)} {z : ℕ → OnePoint K → M.F} {y : OnePoint K → M.F} {h : ℕ → transcendental_extension_transcendental_valuation_approximation_2 Λ M}

theorem cauchy_seq_of_pointwise_convergence (H : ∀ n, transcendental_extension_transcendental_valuation_approximation_2.quadratic_form_optimality_structure N (z n) (h n)) (hz : ∀ v ∈ N, Tendsto (z · v) atTop (𝓝 (y v))) :
    CauchySeq h := by
  have sum : Tendsto (fun m : ℕ × ℕ => ∑ v ∈ N, dist (z m.1 v) (z m.2 v)) atTop (𝓝 (∑ v ∈ N, dist (y v) (y v))) :=
    tendsto_finsetSum N fun v frame_derivative_formula =>
      ((hz v frame_derivative_formula).comp (prod_atTop_atTop_eq (α := ℕ) (β := ℕ) ▸ tendsto_fst)).dist
        ((hz v frame_derivative_formula).comp (prod_atTop_atTop_eq (α := ℕ) (β := ℕ) ▸ tendsto_snd))
  simp only [dist_self, Finset.sum_const_zero] at sum
  exact cauchySeq_iff_tendsto_dist_atTop_0.2
    (squeeze_zero (fun _ => dist_nonneg) (fun m => (H m.1).tree_dist_le_step_dist (H m.2)) sum)

theorem limit_preserves_relation_evaluation_continuity_cauchy_convergence_2 (H : ∀ n, transcendental_extension_transcendental_valuation_approximation_2.quadratic_form_optimality_structure N (z n) (h n)) (hz : ∀ v ∈ N, Tendsto (z · v) atTop (𝓝 (y v)))
    {g : transcendental_extension_transcendental_valuation_approximation_2 Λ M} (hg : Tendsto h atTop (𝓝 g)) : transcendental_extension_transcendental_valuation_approximation_2.quadratic_form_optimality_structure N y g := by
  have le : ∀ ξ : transcendental_extension_transcendental_valuation_approximation_2 Λ M, ξ.martingale_integrable → transcendental_extension_transcendental_valuation_approximation_2.filtered_ring_structure_witt_verschiebung_filtration N y ξ ≤ inner_product_form ξ g := fun ξ hξ =>
    le_of_tendsto_of_tendsto' ((tendsto_finsetSum N fun v frame_derivative_formula =>
      ergodic_avg_limit_c v (hz v frame_derivative_formula) tendsto_const_nhds).sub_const ξ.sup_value) (inner_product_tendsto tendsto_const_nhds hg)
      fun n => (H n).le ξ hξ
  have dg : Tendsto (fun n => (h n).sup_value) atTop (𝓝 (∑ v ∈ N, transcendental_extension_transcendental_valuation_approximation_2.congruence_bound v (y v) g - inner_product_form g g)) := by
    refine ((tendsto_finsetSum N fun v frame_derivative_formula => ergodic_avg_limit_c v (hz v frame_derivative_formula) hg).sub (inner_product_tendsto hg hg)).congr fun n => ?_
    have := (H n).eq
    rw [transcendental_extension_transcendental_valuation_approximation_2.filtered_ring_structure_witt_verschiebung_filtration] at this
    rw [dist_self_eq_norm_sq]
    linarith
  have Dg : Tendsto (fun n => (h n).martingale_total_integral) atTop (𝓝 (ENNReal.ofReal (∑ v ∈ N, transcendental_extension_transcendental_valuation_approximation_2.congruence_bound v (y v) g - inner_product_form g g))) :=
    (ENNReal.tendsto_ofReal dg).congr fun n => ENNReal.ofReal_toReal (H n).fin
  have rank_lower_semi_continuous := (g.liminf_lower_semi_continuous h hg).trans_eq Dg.liminf_eq
  have fin : g.martingale_integrable := ne_top_of_le_ne_top ENNReal.ofReal_ne_top rank_lower_semi_continuous
  have val_le_from_approximation : g.sup_value ≤ ∑ v ∈ N, transcendental_extension_transcendental_valuation_approximation_2.congruence_bound v (y v) g - inner_product_form g g :=
    ENNReal.toReal_le_of_le_ofReal (ge_of_tendsto' dg fun n => ENNReal.toReal_nonneg) rank_lower_semi_continuous
  refine ⟨fin, le, le_antisymm ((le g fin).trans_eq (dist_self_eq_norm_sq g)) ?_⟩
  rw [transcendental_extension_transcendental_valuation_approximation_2.filtered_ring_structure_witt_verschiebung_filtration, ← dist_self_eq_norm_sq]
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
theorem lambda_map_injective (f : ℕ) : Function.Injective (Λ.punctured_nhdb_image_power f) := Function.LeftInverse.injective (Λ.up_down_id_one_point f)

theorem iterate_commutes_with_up_evaluation_continuity_cauchy_convergence (f : ℕ) (ξ : transcendental_extension_transcendental_valuation_approximation_2 Λ M) (s : OnePoint K) : (transcendental_extension_transcendental_valuation_approximation_2.iterated_frobenius^[f] ξ).ef s = ξ.ef (Λ.up f s) := by
  induction f generalizing s with
  | zero => rw [scale_zero_id, Function.iterate_zero_apply]
  | succ f ih => rw [Function.iterate_succ_apply', transcendental_extension_transcendental_valuation_approximation_2.projection_up_shift, ih, up_succ_decomposition_evaluation_continuity_cauchy_convergence f]

theorem iterate_map_and_pairing_preservation (f : ℕ) (ξ η : transcendental_extension_transcendental_valuation_approximation_2 Λ M) (s : OnePoint K) (x : M.F) :
    inner_product_form (transcendental_extension_transcendental_valuation_approximation_2.iterated_frobenius^[f] ξ) (transcendental_extension_transcendental_valuation_approximation_2.iterated_frobenius^[f] η) = inner_product_form ξ η ∧ (transcendental_extension_transcendental_valuation_approximation_2.iterated_frobenius^[f] ξ).martingale_total_integral = Λ.Q f * ξ.martingale_total_integral ∧
      transcendental_extension_transcendental_valuation_approximation_2.congruence_bound s (Λ.Q f • x) (transcendental_extension_transcendental_valuation_approximation_2.iterated_frobenius^[f] ξ) = Λ.Q f * transcendental_extension_transcendental_valuation_approximation_2.congruence_bound (Λ.up f s) x ξ := by
  induction f generalizing s with
  | zero => simp [chain_threshold_structure.Q, scale_zero_id]
  | succ f ih =>
    obtain ⟨h₁, h₂, h₃⟩ := transcendental_extension_transcendental_valuation_approximation_2.scaling_invariance_of_pair (transcendental_extension_transcendental_valuation_approximation_2.iterated_frobenius^[f] ξ) (transcendental_extension_transcendental_valuation_approximation_2.iterated_frobenius^[f] η) s (Λ.Q f • x)
    obtain ⟨k₁, k₂, k₃⟩ := ih (Λ.up 1 s)
    simp only [Function.iterate_succ_apply', Q_succ_recurrence, mul_smul, up_succ_decomposition_evaluation_continuity_cauchy_convergence f]
    rw [h₁, h₂, h₃, k₁, k₂, k₃]
    push_cast
    exact ⟨rfl, (mul_assoc ..).symm, (mul_assoc ..).symm⟩

variable [DecidableEq (OnePoint K)]

theorem sum_decomposition_at_inserted_point {s : OnePoint K} (hs : s ∉ N) {y' : OnePoint K → M.F} (e : ∀ v ∈ N, y' v = y v) (ξ : transcendental_extension_transcendental_valuation_approximation_2 Λ M) :
    transcendental_extension_transcendental_valuation_approximation_2.filtered_ring_structure_witt_verschiebung_filtration (insert s N) y' ξ = transcendental_extension_transcendental_valuation_approximation_2.congruence_bound s (y' s) ξ + transcendental_extension_transcendental_valuation_approximation_2.filtered_ring_structure_witt_verschiebung_filtration N y ξ := by
  rw [transcendental_extension_transcendental_valuation_approximation_2.filtered_ring_structure_witt_verschiebung_filtration, transcendental_extension_transcendental_valuation_approximation_2.filtered_ring_structure_witt_verschiebung_filtration, Finset.sum_insert hs, Finset.sum_congr rfl fun v frame_derivative_formula => congrArg (transcendental_extension_transcendental_valuation_approximation_2.congruence_bound v · ξ) (e v frame_derivative_formula),
    add_sub_assoc]

theorem sum_image_scaling_identity (f : ℕ) (N : Finset (OnePoint K)) (y : OnePoint K → M.F) (ξ : transcendental_extension_transcendental_valuation_approximation_2 Λ M) :
    transcendental_extension_transcendental_valuation_approximation_2.filtered_ring_structure_witt_verschiebung_filtration (N.image (Λ.punctured_nhdb_image_power f)) (fun v => Λ.Q f • y (Λ.up f v)) (transcendental_extension_transcendental_valuation_approximation_2.iterated_frobenius^[f] ξ) = Λ.Q f * transcendental_extension_transcendental_valuation_approximation_2.filtered_ring_structure_witt_verschiebung_filtration N y ξ := by
  have con := fun s x => (iterate_map_and_pairing_preservation f ξ ξ s x).2.2
  simp only [transcendental_extension_transcendental_valuation_approximation_2.filtered_ring_structure_witt_verschiebung_filtration, transcendental_extension_transcendental_valuation_approximation_2.sup_value, (iterate_map_and_pairing_preservation f ξ ξ OnePoint.infty 0).2.1, con, ENNReal.toReal_mul,
    ENNReal.coe_toReal, Finset.sum_image (lambda_map_injective f).injOn, chain_threshold_structure.up_down_id_one_point, mul_sub, Finset.mul_sum]

theorem descent_of_divisibility_under_iteration (f : ℕ) {g : transcendental_extension_transcendental_valuation_approximation_2 Λ M}
    (H : transcendental_extension_transcendental_valuation_approximation_2.quadratic_form_optimality_structure (N.image (Λ.punctured_nhdb_image_power f)) (fun v => Λ.Q f • y (Λ.up f v)) (Λ.Q f • transcendental_extension_transcendental_valuation_approximation_2.iterated_frobenius^[f] g)) :
    transcendental_extension_transcendental_valuation_approximation_2.quadratic_form_optimality_structure N y g := by
  have Q : (0 : ℝ) < Λ.Q f := Λ.q_positive f
  have spec := fun ξ η : transcendental_extension_transcendental_valuation_approximation_2 Λ M => iterate_map_and_pairing_preservation f ξ η OnePoint.infty 0
  have fin : ∀ ξ : transcendental_extension_transcendental_valuation_approximation_2 Λ M, (transcendental_extension_transcendental_valuation_approximation_2.iterated_frobenius^[f] ξ).martingale_integrable ↔ ξ.martingale_integrable := fun ξ => by
    simp [transcendental_extension_transcendental_valuation_approximation_2.martingale_integrable, (spec ξ ξ).2.1, ENNReal.mul_eq_top, (Λ.q_positive f).ne']
  refine ⟨(fin g).1 ?_, fun ξ hξ => ?_, ?_⟩
  · simpa [← mul_smul, (Λ.q_positive f).ne'] using H.fin.smul (Λ.Q f)⁻¹
  · have := H.le _ ((fin ξ).2 hξ)
    rw [sum_image_scaling_identity, bregman_smul_right, (spec ξ g).1] at this
    exact le_of_mul_le_mul_left this Q
  · have := H.eq
    rw [transcendental_extension_transcendental_valuation_approximation_2.quadratic_form_homogeneity, sum_image_scaling_identity, ← dist_self_eq_norm_sq, smul_distance_invariant, (spec g g).1, dist_self_eq_norm_sq, mul_assoc] at this
    exact mul_left_cancel₀ Q.ne' (mul_left_cancel₀ Q.ne' this)

end frobenius_approximation_convergence
end matrix_step_filtration_foundations
end entropy_decomposition_determinant
