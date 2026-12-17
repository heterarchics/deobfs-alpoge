module

public import Proofs.distinguished_subset_steps
public import Proofs.sub_unit_predicate_lattice

@[expose] public section

open MeasureTheory Filter Topology
open scoped NNReal
noncomputable section
namespace entropy_decomposition_determinant
namespace step_function_structure_entropy_decomposition_determinant
open normed_smul_metric_space valued_lattice
variable {L : Type*} [valued_complete_lattice L]

theorem step_value_triangle_inequality (x y : step_function_structure_entropy_decomposition_determinant L) (a : ℝ) {r : ℝ} (hr : 0 < r) :
    val (x.step a) ≤ val (y.step (a - r)) + dist x y ^ 2 / r ^ 2 := by
  have h := (le_div_iff₀' (by positivity)).2 (rel_map_triangle_inequality x y a hr)
  have := val_monotone_orthogonal_pair_lattice_steps_3 (inf_le_right : x.step a ⊓ y.step (a - r) ≤ _)
  unfold rel at h
  linarith

private theorem eventually_small_dist_squared {α X : Type*} [PseudoMetricSpace X] {l : Filter α}
    {x : α → X} {x₀ : X} (hx : Tendsto x l (𝓝 x₀)) (r : ℝ) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n in l, dist (x n) x₀ ^ 2 / r ^ 2 < ε :=
  (((tendsto_iff_dist_tendsto_zero.1 hx).pow 2).div_const _).eventually_lt_const (by simpa)

theorem step_value_limit_inequality {L' : Type*} [valued_complete_lattice L'] {α : Type*} {l : Filter α} [l.NeBot]
    {x : α → step_function_structure_entropy_decomposition_determinant L}
    {y : α → step_function_structure_entropy_decomposition_determinant L'} {x₀ : step_function_structure_entropy_decomposition_determinant L} {y₀ : step_function_structure_entropy_decomposition_determinant L'} (hx : Tendsto x l (𝓝 x₀)) (hy : Tendsto y l (𝓝 y₀))
    (h : ∀ n a, val ((x n).step a) ≤ val ((y n).step a)) (a : ℝ) :
    val (x₀.step a) ≤ val (y₀.step a) := by
  refine le_of_forall_pos_lt_add fun ε hε => ?_
  obtain ⟨b, hb, hbv⟩ := step_val_approximation_orthogonal_pair_lattice_steps y₀ a (ε := ε / 3) (by positivity)
  obtain ⟨r, hr, rfl⟩ : ∃ r > 0, b = a - r - r := ⟨(a - b) / 2, by linarith, by ring⟩
  obtain ⟨n, hn1, hn2⟩ := ((eventually_small_dist_squared hx r (ε := ε / 3) (by positivity)).and
    (eventually_small_dist_squared hy r (ε := ε / 3) (by positivity))).exists
  have e1 := step_value_triangle_inequality x₀ (x n) a hr
  rw [dist_comm] at e1
  linarith [h n (a - r), step_value_triangle_inequality (y n) y₀ (a - r) hr]

private local instance inst_finite_measure (x : step_function_structure_entropy_decomposition_determinant L) : IsFiniteMeasure (joint_step_measure x x) :=
  (exists_product_measure_from_steps x x).choose_spec.1

private local instance inst_finite_measure_2 (x : step_function_structure_entropy_decomposition_determinant L) : IsFiniteMeasure x.measure_m_equals_opaque_constant := by
  unfold measure_m_equals_opaque_constant
  infer_instance

private theorem step_value_equals_cdf (x : step_function_structure_entropy_decomposition_determinant L) (a : ℝ) : x.measure_m_equals_opaque_constant.real (Set.Ici a) = val (x.step a) := by
  have h1 : (joint_step_measure x x).real (Set.Ici a ×ˢ Set.Ici a) = val (x.step a ⊓ x.step a) :=
    (exists_product_measure_from_steps x x).choose_spec.2 a a
  rw [measure_m_equals_opaque_constant, map_measureReal_apply measurable_fst measurableSet_Ici, ← Set.prod_univ,
    ← Set.Ici_union_Iio (a := a), Set.prod_union, measureReal_union
      (Set.disjoint_prod.2 (.inr (Set.Ici_disjoint_Iio le_rfl))) (measurableSet_Ici.prod
      measurableSet_Iio), h1, product_interval_formula, rel, add_sub_cancel]

theorem cdf_equality_from_limits {L' : Type*} [valued_complete_lattice L'] {α : Type*} {l : Filter α} [l.NeBot]
    {x : α → step_function_structure_entropy_decomposition_determinant L}
    {y : α → step_function_structure_entropy_decomposition_determinant L'} {x₀ : step_function_structure_entropy_decomposition_determinant L} {y₀ : step_function_structure_entropy_decomposition_determinant L'} (hx : Tendsto x l (𝓝 x₀)) (hy : Tendsto y l (𝓝 y₀))
    (h : ∀ n a, val ((x n).step a) = val ((y n).step a)) : x₀.measure_m_equals_opaque_constant = y₀.measure_m_equals_opaque_constant := by
  refine Measure.ext_of_Ici _ _ fun a => ?_
  rw [← ofReal_measureReal, ← ofReal_measureReal, step_value_equals_cdf, step_value_equals_cdf,
    le_antisymm (step_value_limit_inequality hx hy (fun n b => (h n b).le) a)
      (step_value_limit_inequality hy hx (fun n b => (h n b).ge) a)]

theorem smul_monotone_2 (t : ℝ≥0) {x y : step_function_structure_entropy_decomposition_determinant L} (h : x ≤ y) : t • x ≤ t • y := by
  intro a
  rcases eq_or_ne t 0 with rfl | ht
  · simp
  · simpa only [smul_step_eq_apply ht] using h _

theorem monotone_orthogonal_pair_lattice_steps_3 (A : ℝ≥0) {x y : step_function_structure_entropy_decomposition_determinant L} (h : x ≤ y) : x.is_rat_trunc A ≤ y.is_rat_trunc A := by
  intro a
  rw [restrict_step_eq_ite, restrict_step_eq_ite]
  split_ifs <;> simp [h a]

theorem smul_eval_commute {t : ℝ≥0} (ht : t ≠ 0) (x : step_function_structure_entropy_decomposition_determinant L) (c : ℝ) :
    t • x.translate_step c = (t • x).translate_step (t * c) := by
  refine step_function_structure_entropy_decomposition_determinant.ext (funext fun a => ?_)
  simp [smul_step_eq_apply ht, sub_div, ht]

private theorem eval_lipschitz_orthogonal_pair_lattice_steps (x : step_function_structure_entropy_decomposition_determinant L) (c d : ℝ) :
    dist (x.translate_step c) (x.translate_step d) ≤ |c - d| * √(lift_sum_formula L) := by
  apply mutual_approx_bound (abs_nonneg _) <;> intro a <;> simp only [shift_step_eq_translate] <;>
    exact x.anti (by linarith [le_abs_self (c - d), neg_abs_le (c - d)])

theorem eval_continuous_orthogonal_pair_lattice_steps {α : Type*} {l : Filter α} {x : α → step_function_structure_entropy_decomposition_determinant L} {c : α → ℝ} {x₀ : step_function_structure_entropy_decomposition_determinant L}
    {c₀ : ℝ}
    (hx : Tendsto x l (𝓝 x₀)) (hc : Tendsto c l (𝓝 c₀)) :
    Tendsto (fun n => (x n).translate_step (c n)) l (𝓝 (x₀.translate_step c₀)) := by
  rw [tendsto_iff_dist_tendsto_zero] at hx ⊢
  refine squeeze_zero (fun _ => dist_nonneg) (fun n => (dist_triangle _ (x₀.translate_step (c n)) _).trans
    (add_le_add (dist_preserved_under_step_map (x n) x₀ (c n)).le (eval_lipschitz_orthogonal_pair_lattice_steps x₀ (c n) c₀))) ?_
  simpa [Real.dist_eq] using hx.add ((tendsto_iff_dist_tendsto_zero.1 hc).mul_const (√(lift_sum_formula L)))

end step_function_structure_entropy_decomposition_determinant
end entropy_decomposition_determinant
