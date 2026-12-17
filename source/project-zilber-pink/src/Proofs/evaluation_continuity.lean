module
public import Proofs.quadratic_form_energy_3

@[expose] public section

open MeasureTheory Filter Topology Polynomial
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace entropy_decomposition_determinant
open normed_smul_metric_space katet_metric_space
namespace matrix_step_filtration_foundations
namespace frobenius_approximation_convergence
variable {K : Type} [Field K] [Infinite K] {Λ : chain_threshold_structure K} {M : finite_strict_complete_distance.{0} K}

theorem evaluation_lipschitz (s : OnePoint K) (z z' : M.F) (ξ index_map_2 : martingale_type_via_monotone_linear_growth Λ M) :
    martingale_type_via_monotone_linear_growth.derivation_image s z ξ - martingale_type_via_monotone_linear_growth.derivation_image s z' index_map_2 ≤ dist z z' * p_adic_norm_formula ξ + p_adic_norm_formula z' * dist ξ index_map_2 := by
  have h₁ := martingale_type_via_monotone_linear_growth.sup_norm_lipschitz_z ξ s z z'
  have h₂ := martingale_type_via_monotone_linear_growth.eval_lipschitz_bound_evaluation_continuity_lipschitz ξ index_map_2 s z'
  linarith

theorem evaluation_tendsto {α : Type*} {l : Filter α} (s : OnePoint K) {z : α → M.F} {y : M.F} {ξ : α → martingale_type_via_monotone_linear_growth Λ M}
    {η : martingale_type_via_monotone_linear_growth Λ M} (hz : Tendsto z l (𝓝 y)) (hξ : Tendsto ξ l (𝓝 η)) :
    Tendsto (fun i => martingale_type_via_monotone_linear_growth.derivation_image s (z i) (ξ i)) l (𝓝 (martingale_type_via_monotone_linear_growth.derivation_image s y η)) := by
  have mk_derivative_from_leibniz : Tendsto (fun i => dist (z i) y) l (𝓝 0) := tendsto_iff_dist_tendsto_zero.1 hz
  have pairing_eq_f_zero : Tendsto (fun i => dist (ξ i) η) l (𝓝 0) := tendsto_iff_dist_tendsto_zero.1 hξ
  have nz : Tendsto (fun i => p_adic_norm_formula (z i)) l (𝓝 (p_adic_norm_formula y)) := hz.dist tendsto_const_nhds
  have h_norm_sq_3 : Tendsto (fun i => p_adic_norm_formula (ξ i)) l (𝓝 (p_adic_norm_formula η)) := hξ.dist tendsto_const_nhds
  have hb : Tendsto (fun i => dist (z i) y * (p_adic_norm_formula (ξ i) + p_adic_norm_formula η) + (p_adic_norm_formula (z i) + p_adic_norm_formula y) * dist (ξ i) η) l
      (𝓝 0) := by
    simpa using (mk_derivative_from_leibniz.mul (h_norm_sq_3.add tendsto_const_nhds)).add ((nz.add tendsto_const_nhds).mul pairing_eq_f_zero)
  refine tendsto_iff_dist_tendsto_zero.2 (squeeze_zero (fun _ => dist_nonneg) (fun i => ?_) hb)
  have a := evaluation_lipschitz s (z i) y (ξ i) η
  have b := evaluation_lipschitz s y (z i) η (ξ i)
  rw [dist_comm y, dist_comm η] at b
  have := norm_nonneg_normed_cone_structure_3 (ξ i)
  have := norm_nonneg_normed_cone_structure_3 η
  have := norm_nonneg_normed_cone_structure_3 (z i)
  have := norm_nonneg_normed_cone_structure_3 y
  have := dist_nonneg (x := z i) (y := y)
  have := dist_nonneg (x := ξ i) (y := η)
  rw [Real.dist_eq, abs_le]
  constructor <;> nlinarith

theorem binary_op_continuous {α X : Type*} [MetricSpace X] [normed_smul_metric_space X] {l : Filter α} {x y : α → X} {a b : X}
    (hx : Tendsto x l (𝓝 a)) (hy : Tendsto y l (𝓝 b)) : Tendsto (fun i => fin_sum_inclusion (x i) (y i)) l (𝓝 (fin_sum_inclusion a b)) :=
      by
  unfold fin_sum_inclusion p_adic_norm_formula
  exact ((((hx.dist tendsto_const_nhds).pow 2).add ((hy.dist tendsto_const_nhds).pow 2)).sub
    ((hx.dist hy).pow 2)).div_const 2

variable {N : Finset (OnePoint K)} {z : ℕ → OnePoint K → M.F} {y : OnePoint K → M.F} {h : ℕ → martingale_type_via_monotone_linear_growth Λ M}

theorem cauchy_seq_of_pointwise (H : ∀ n, martingale_type_via_monotone_linear_growth.quadratic_form_optimality_structure N (z n) (h n)) (hz : ∀ v ∈ N, Tendsto (z · v) atTop (𝓝 (y v))) :
    CauchySeq h := by
  set F : ℕ → ℝ := fun n => ∑ v ∈ N, dist (z n v) (y v)
  have hF : Tendsto F atTop (𝓝 0) := by
    simpa using tendsto_finsetSum N fun v boolean_component_weight => tendsto_iff_dist_tendsto_zero.1 (hz v boolean_component_weight)
  refine Metric.cauchySeq_iff'.2 fun ε hε => ?_
  obtain ⟨n₀, hn₀⟩ := eventually_atTop.1 (hF.eventually (gt_mem_nhds (half_pos hε)))
  refine ⟨n₀, fun n hn => ?_⟩
  have hd : dist (h n) (h n₀) ≤ F n + F n₀ := by
    refine ((H n).limit_is_lipschitz (H n₀)).trans ?_
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_le_sum fun v _ => (dist_triangle _ _ _).trans (by rw [dist_comm (y v)])
  linarith [hn₀ n hn, hn₀ n₀ le_rfl]

theorem limit_preserves_relation_evaluation_continuity_cauchy_convergence_3 (H : ∀ n, martingale_type_via_monotone_linear_growth.quadratic_form_optimality_structure N (z n) (h n)) (hz : ∀ v ∈ N, Tendsto (z · v) atTop (𝓝 (y v)))
    {g : martingale_type_via_monotone_linear_growth Λ M} (hg : Tendsto h atTop (𝓝 g)) : martingale_type_via_monotone_linear_growth.quadratic_form_optimality_structure N y g := by
  have hle : ∀ ξ : martingale_type_via_monotone_linear_growth Λ M, ξ.martingale_integrable → martingale_type_via_monotone_linear_growth.filtered_ring_structure_witt_verschiebung_filtration N y ξ ≤ fin_sum_inclusion ξ g := fun ξ hξ =>
    le_of_tendsto_of_tendsto'
      ((tendsto_finsetSum N fun v boolean_component_weight => evaluation_tendsto v (hz v boolean_component_weight) tendsto_const_nhds).sub_const ξ.digit_weighted_with_piecewise_gamma)
      (binary_op_continuous tendsto_const_nhds hg) fun n => (H n).le ξ hξ
  set L := ∑ v ∈ N, martingale_type_via_monotone_linear_growth.derivation_image v (y v) g - p_adic_norm_formula g ^ 2
  have eigenvalue_equation_for_P_e : Tendsto (fun n => (h n).digit_weighted_with_piecewise_gamma) atTop (𝓝 L) := by
    refine ((tendsto_finsetSum N fun v boolean_component_weight => evaluation_tendsto v (hz v boolean_component_weight) hg).sub
      ((hg.dist tendsto_const_nhds).pow 2)).congr fun n => ?_
    have := (H n).eq
    unfold martingale_type_via_monotone_linear_growth.filtered_ring_structure_witt_verschiebung_filtration p_adic_norm_formula at this
    linarith
  have hL : 0 ≤ L := ge_of_tendsto' eigenvalue_equation_for_P_e fun n => ENNReal.toReal_nonneg
  have hD : Tendsto (fun n => (h n).cyclic_vector_property_cartan_subalgebra_spectral) atTop (𝓝 (ENNReal.ofReal L)) :=
    (ENNReal.tendsto_ofReal eigenvalue_equation_for_P_e).congr fun n => ENNReal.ofReal_toReal (H n).fin
  have g_in_closure : g.cyclic_vector_property_cartan_subalgebra_spectral ≤ ENNReal.ofReal L := (martingale_type_via_monotone_linear_growth.liminf_lower_semi_continuity g h hg).trans_eq hD.liminf_eq
  have fin : g.martingale_integrable := ne_top_of_le_ne_top ENNReal.ofReal_ne_top g_in_closure
  have hgd : g.digit_weighted_with_piecewise_gamma ≤ L := ENNReal.toReal_le_of_le_ofReal hL g_in_closure
  refine ⟨fin, hle, le_antisymm ((hle g fin).trans_eq (norm_sq_eq_sq_norm g)) ?_⟩
  delta martingale_type_via_monotone_linear_growth.filtered_ring_structure_witt_verschiebung_filtration
  linarith

omit [Infinite K] in
theorem up_succ_positive_definite (f : ℕ) (s : OnePoint K) : Λ.up (f + 1) s = Λ.up f (Λ.up 1 s) := by
  cases s <;> rfl

omit [Infinite K] in
theorem scale_zero_id (s : OnePoint K) : Λ.up 0 s = s := by
  cases s <;> rfl

omit [Infinite K] in
theorem q_succ_eq_q_mul_qf (f : ℕ) : Λ.Q (f + 1) = Λ.q * Λ.Q f := by
  unfold chain_threshold_structure.Q
  push_cast
  ring

omit [Infinite K] in
theorem lambda_injective (f : ℕ) : Function.Injective (Λ.factorization_exponent_stability_result f) := fun a b hab => by
  rw [← Λ.up_then_down_is_id f a, hab, Λ.up_then_down_is_id]

theorem iterate_component (f : ℕ) (ξ : martingale_type_via_monotone_linear_growth Λ M) (s : OnePoint K) : (martingale_type_via_monotone_linear_growth.main_conclusion_under_induction^[f] ξ).box_sum_over_finite_set s = ξ.box_sum_over_finite_set (Λ.up f s) :=
  by
  induction f generalizing s with
  | zero => rw [Function.iterate_zero_apply, scale_zero_id]
  | succ f ih => rw [Function.iterate_succ_apply', martingale_type_via_monotone_linear_growth.dual_scaling_identity, ih, up_succ_positive_definite f s]

theorem iterate_properties (f : ℕ) (ξ η : martingale_type_via_monotone_linear_growth Λ M) (s : OnePoint K) (x : M.F) :
    fin_sum_inclusion (martingale_type_via_monotone_linear_growth.main_conclusion_under_induction^[f] ξ) (martingale_type_via_monotone_linear_growth.main_conclusion_under_induction^[f] η) = fin_sum_inclusion ξ η ∧ (martingale_type_via_monotone_linear_growth.main_conclusion_under_induction^[f] ξ).cyclic_vector_property_cartan_subalgebra_spectral = Λ.Q f * ξ.cyclic_vector_property_cartan_subalgebra_spectral ∧
      martingale_type_via_monotone_linear_growth.derivation_image s (Λ.Q f • x) (martingale_type_via_monotone_linear_growth.main_conclusion_under_induction^[f] ξ) = Λ.Q f * martingale_type_via_monotone_linear_growth.derivation_image (Λ.up f s) x ξ := by
  induction f generalizing s with
  | zero => simp [chain_threshold_structure.Q, scale_zero_id]
  | succ f ih =>
    obtain ⟨i_two_ge_one, d1, c1⟩ := ih (Λ.up 1 s)
    obtain ⟨inv_gamma_mul_eq_one, d2, c2⟩ := martingale_type_via_monotone_linear_growth.scaling_triple_identity (martingale_type_via_monotone_linear_growth.main_conclusion_under_induction^[f] ξ) (martingale_type_via_monotone_linear_growth.main_conclusion_under_induction^[f] η) s (Λ.Q f • x)
    simp only [Function.iterate_succ_apply']
    refine ⟨inv_gamma_mul_eq_one.trans i_two_ge_one, ?_, ?_⟩
    · rw [d2, d1, q_succ_eq_q_mul_qf]
      push_cast
      ring
    · rw [q_succ_eq_q_mul_qf, mul_smul, c2, c1, up_succ_positive_definite f s]
      push_cast
      ring

variable [DecidableEq (OnePoint K)]

theorem insert_split {s : OnePoint K} (hs : s ∉ N) {y' : OnePoint K → M.F} (e : ∀ v ∈ N, y' v = y v) (ξ : martingale_type_via_monotone_linear_growth Λ M) :
    martingale_type_via_monotone_linear_growth.filtered_ring_structure_witt_verschiebung_filtration (insert s N) y' ξ = martingale_type_via_monotone_linear_growth.derivation_image s (y' s) ξ + martingale_type_via_monotone_linear_growth.filtered_ring_structure_witt_verschiebung_filtration N y ξ := by
  have : ∑ v ∈ N, martingale_type_via_monotone_linear_growth.derivation_image v (y' v) ξ = ∑ v ∈ N, martingale_type_via_monotone_linear_growth.derivation_image v (y v) ξ :=
    Finset.sum_congr rfl fun v boolean_component_weight => by rw [e v boolean_component_weight]
  delta martingale_type_via_monotone_linear_growth.filtered_ring_structure_witt_verschiebung_filtration
  rw [Finset.sum_insert hs, this]
  ring

theorem image_scaling (f : ℕ) (N : Finset (OnePoint K)) (y : OnePoint K → M.F) (ξ : martingale_type_via_monotone_linear_growth Λ M) :
    martingale_type_via_monotone_linear_growth.filtered_ring_structure_witt_verschiebung_filtration (N.image (Λ.factorization_exponent_stability_result f)) (fun v => Λ.Q f • y (Λ.up f v)) (martingale_type_via_monotone_linear_growth.main_conclusion_under_induction^[f] ξ) = Λ.Q f * martingale_type_via_monotone_linear_growth.filtered_ring_structure_witt_verschiebung_filtration N y ξ :=
      by
  have hc : ∀ v, martingale_type_via_monotone_linear_growth.derivation_image (Λ.factorization_exponent_stability_result f v) (Λ.Q f • y (Λ.up f (Λ.factorization_exponent_stability_result f v))) (martingale_type_via_monotone_linear_growth.main_conclusion_under_induction^[f] ξ) =
      Λ.Q f * martingale_type_via_monotone_linear_growth.derivation_image v (y v) ξ := fun v => by
    rw [(iterate_properties f ξ ξ _ _).2.2, Λ.up_then_down_is_id]
  have hd : (martingale_type_via_monotone_linear_growth.main_conclusion_under_induction^[f] ξ).digit_weighted_with_piecewise_gamma = Λ.Q f * ξ.digit_weighted_with_piecewise_gamma := by
    show ((martingale_type_via_monotone_linear_growth.main_conclusion_under_induction^[f] ξ).cyclic_vector_property_cartan_subalgebra_spectral).toReal = (Λ.Q f : ℝ) * ξ.cyclic_vector_property_cartan_subalgebra_spectral.toReal
    rw [(iterate_properties f ξ ξ OnePoint.infty 0).2.1, ENNReal.toReal_mul, ENNReal.coe_toReal]
  delta martingale_type_via_monotone_linear_growth.filtered_ring_structure_witt_verschiebung_filtration
  simp only [Finset.sum_image fun a _ b _ hab => lambda_injective f hab, hc, hd, ← Finset.mul_sum]
  ring

theorem image_descent (f : ℕ) {g : martingale_type_via_monotone_linear_growth Λ M}
    (H : martingale_type_via_monotone_linear_growth.quadratic_form_optimality_structure (N.image (Λ.factorization_exponent_stability_result f)) (fun v => Λ.Q f • y (Λ.up f v)) (Λ.Q f • martingale_type_via_monotone_linear_growth.main_conclusion_under_induction^[f] g)) :
    martingale_type_via_monotone_linear_growth.quadratic_form_optimality_structure N y g := by
  have hQ : (0 : ℝ) < Λ.Q f := by exact_mod_cast Λ.q_positive f
  have h_valuation_bound_5 : ∀ ξ : martingale_type_via_monotone_linear_growth Λ M, (martingale_type_via_monotone_linear_growth.main_conclusion_under_induction^[f] ξ).cyclic_vector_property_cartan_subalgebra_spectral = Λ.Q f * ξ.cyclic_vector_property_cartan_subalgebra_spectral :=
    fun ξ => (iterate_properties f ξ ξ OnePoint.infty 0).2.1
  have h_red : ∀ ξ : martingale_type_via_monotone_linear_growth Λ M, p_adic_norm_formula (martingale_type_via_monotone_linear_growth.main_conclusion_under_induction^[f] ξ) = p_adic_norm_formula ξ := fun ξ => by
    have := (iterate_properties f ξ ξ OnePoint.infty 0).1
    rw [norm_sq_eq_sq_norm, norm_sq_eq_sq_norm] at this
    exact (pow_left_inj₀ (norm_nonneg_normed_cone_structure_3 _) (norm_nonneg_normed_cone_structure_3 _) two_ne_zero).1 this
  have fin : g.martingale_integrable := by
    intro htop
    have h1 : (Λ.Q f • martingale_type_via_monotone_linear_growth.main_conclusion_under_induction^[f] g).cyclic_vector_property_cartan_subalgebra_spectral ≠ ∞ := H.fin
    simp [martingale_type_via_monotone_linear_growth.norm_scalar_mul_martingale_evaluation_projection_properties, h_valuation_bound_5, htop, (Λ.q_positive f).ne'] at h1
  refine ⟨fin, fun ξ hξ => ?_, ?_⟩
  · have h1 := H.le _ (by show _ ≠ ∞; rw [h_valuation_bound_5]; exact ENNReal.mul_ne_top ENNReal.coe_ne_top hξ)
    rw [image_scaling, inner_smul_right_normed_cone_structure, (iterate_properties f ξ g OnePoint.infty 0).1] at h1
    exact le_of_mul_le_mul_left h1 hQ
  · have h1 := H.eq
    rw [martingale_type_via_monotone_linear_growth.energy_smul, image_scaling, norm_smul_nnreal, h_red] at h1
    have h2 : (Λ.Q f : ℝ) * (Λ.Q f * martingale_type_via_monotone_linear_growth.filtered_ring_structure_witt_verschiebung_filtration N y g) = Λ.Q f * (Λ.Q f * p_adic_norm_formula g ^ 2) := by
      rw [h1]
      ring
    exact mul_left_cancel₀ hQ.ne' (mul_left_cancel₀ hQ.ne' h2)

end frobenius_approximation_convergence
end matrix_step_filtration_foundations
end entropy_decomposition_determinant
