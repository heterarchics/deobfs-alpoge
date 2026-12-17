module
public import Proofs.l2_inner_product_weight
public import Proofs.tail_sum_induction
import Proofs.l_function_subset_monotone
import Proofs.zmod_gauss_sum_reduction
import all Proofs.convex_lift_tower_data

namespace entropy_decomposition_determinant.structure_equiv_lift
end entropy_decomposition_determinant.structure_equiv_lift
open entropy_decomposition_determinant.structure_equiv_lift

@[expose] public section
open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace entropy_decomposition_determinant.structure_equiv_lift.entropy_decomposition_determinant.module_map_teichmuller.cone_approximation_limits
open _root_.entropy_decomposition_determinant
open normed_smul_metric_space probabilistic_independence_bounds
variable {p : ℕ} [Fact p.Prime] {W : alg_closure_zmod_p_probabilistic_independence_bounds p} {n j j' : ℕ} {η l η' l' η'' l'' : ℝ}

def truncated_gauge (γ : ℝ → ℝ≥0) (j : ℕ) : ℕ → ℝ → ℝ≥0 := fun i => if i < j then γ else 0
def low (D : dense_data_structure W) (n : ℕ) (γ : ℝ → ℝ≥0) (j : ℕ) : divisibility_structure W n := digit_weighted_sum D n (truncated_gauge γ j)

theorem shifted_gamma_satisfies_condition {γ : ℝ → ℝ≥0} (h : measurable_bdd_above_on_Ico p γ) (j i : ℕ) : measurable_bdd_above_on_Ico p (truncated_gauge γ j i) := by
  unfold truncated_gauge
  split_ifs
  exacts [h, cone_pairing_decomposition.zero_is_valid_exponent]

omit [Fact p.Prime] in
private theorem product_coefficient_if_min (γ γ' : ℝ → ℝ≥0) (j j' i : ℕ) (μ : ℝ) :
    (truncated_gauge γ j i μ * truncated_gauge γ' j' i μ : ℝ) = if i < min j j' then (γ μ * γ' μ : ℝ) else 0 := by
  simp only [truncated_gauge, lt_min_iff]
  split_ifs <;> simp_all

variable {D : dense_data_structure W} [W.IsDense] {E : saturation_set → ZMod (p ^ n)}

theorem inner_product_truncated_pair (hp : 7 ≤ p) (hE : proper_analytic_action_data E) {γ γ' : ℝ → ℝ≥0} (h : measurable_bdd_above_on_Ico p γ) (h' : measurable_bdd_above_on_Ico p γ')
    (hj : j ≤ n) :
    fin_sum_inclusion (low D n γ j E) (low D n γ' j' E) = (min j j' : ℕ) * inner_product_module_map_teichmuller p γ γ' := by
  have hm : min j j' ≤ n := (min_le_left j j').trans hj
  have z : ∑ i ∈ Finset.Ico (min j j') n, ∫ μ, (truncated_gauge γ j i μ * truncated_gauge γ' j' i μ : ℝ) ∂inverse_measure_on_Ico p = 0 :=
    Finset.sum_eq_zero fun i hi => by
      simp only [product_coefficient_if_min, (Finset.mem_Ico.1 hi).1.not_gt, ↓reduceIte, integral_zero]
  rw [low, low, (weight_family_linearity (shifted_gamma_satisfies_condition h j) (shifted_gamma_satisfies_condition h' j') 1 hE).2.2, D.dense_system_measure_is_canonical (by omega),
    ← Finset.sum_range_add_sum_Ico _ hm, z, add_zero,
    Finset.sum_congr rfl (g := fun _ => inner_product_module_map_teichmuller p γ γ') fun i hi => by
      simp only [product_coefficient_if_min, Finset.mem_range.1 hi, ↓reduceIte, inner_product_module_map_teichmuller],
    Finset.sum_const, Finset.card_range, nsmul_eq_mul]

theorem exists_complement_with_bounds (D : dense_data_structure W) (hE : proper_analytic_action_data E) :
    ∃ h_dense_subspace, step_function_structure_entropy_decomposition_determinant.is_orthogonal_pair (weighted_sum_construction_probabilistic_independence_bounds W n E) h_dense_subspace ∧ ∀ y ∈ cone_pairing_decomposition.polynomial_span_set D E, step_function_structure_entropy_decomposition_determinant.good_matrix_predicate (weighted_sum_construction_probabilistic_independence_bounds W n E) h_dense_subspace y := by
  obtain ⟨B, hB⟩ := hE.exists_basis_x
  obtain ⟨weight_inverse_exists, -, -, transitive_via, -⟩ := main_decomposition_properties (D := D) hE hB
  exact ⟨_, weight_inverse_exists, fun _ ⟨γ, hγ, e⟩ => e ▸ transitive_via γ hγ⟩

omit [W.IsDense] in
theorem low_in_set_truncated_gauge_approximation_3 {γ : ℝ → ℝ≥0} (h : measurable_bdd_above_on_Ico p γ) (j : ℕ) : low D n γ j E ∈ cone_pairing_decomposition.polynomial_span_set D E :=
  ⟨truncated_gauge γ j, shifted_gamma_satisfies_condition h j, rfl⟩

section One
variable (h : probabilistic_independence_bounds.valid_params_probabilistic_independence_bounds p η l) (L : iterative_sequence_structure D η l)
include h
theorem relation_up_low (hj : j ≤ n) (hE : proper_analytic_action_data E) :
    witt_congruence_pair (weighted_sum_construction_probabilistic_independence_bounds W n E) ((L.G j).up n E) (low D n (interval_indicator_probabilistic_independence_bounds_3 η l) j E) :=
  ((L.good j).G_up_properties h hj).2.2.2.2.2 E hE

theorem norm_sq_up_equals_j_times (hj : j ≤ n) (hE : proper_analytic_action_data E) : p_adic_norm_formula ((L.G j).up n E) ^ 2 = j * log_ratio_expr η :=
  (L.good j).norm_sq_of_G_eq_j_times_v h (lift_reduction_interpolation.zmod_reduction_preserves_property hj hE)

theorem nonneg_inner_product (hj : j ≤ n) (hE : proper_analytic_action_data E) {u : W.M.F} (hu : stabilizer_of_coloring E u) :
    0 ≤ fin_sum_inclusion ((L.G j).up n E) u :=
  nonneg_pairing_probabilistic_independence_bounds_3 ((L.good j).G_up_properties h hj).1 ((L.good j).G_up_properties h hj).2.1 hE (hu.coloring_stabilizer_with_local_implies_exists_coloring_stabilizer hE.1)

theorem inner_product_up_lower_bound (hj : j ≤ n) (hE : proper_analytic_action_data E) {y : divisibility_structure W n} (hy : Eqv y) (le : Le ((L.G j).up n) y) :
    j * log_ratio_expr η ≤ fin_sum_inclusion ((L.G j).up n E) (y E) := by
  obtain ⟨Z_is_equivalence, -, eval_le_constant_bound, -⟩ := (L.good j).G_up_properties h hj
  simpa only [Function.id_comp, zero_mul, sub_zero, norm_sq_up_equals_j_times h L hj hE] using
    quadratic_bound_via_local_section (δ := 0) Z_is_equivalence (ϱ := 1) (by simpa only [one_smul] using eval_le_constant_bound) hE.1
      (f := id) hE (hy.span_implies hE) ((delta_approx_iff_pointwise.1 (iff_not_succ.1 le)) E hE)

theorem shift_relation_up (i : Fin 2) (hj : j ≤ n) (hj' : j' ≤ n) (hi : j ≤ j' + i) :
    cone_pairing_decomposition.approx_condition_A ((p : ZMod (p ^ n)) ^ (i : ℕ)) ((L.G j).up n) ((L.G j').up n) := by
  rcases le_or_gt j j' with hle | hlt
  · simpa using (cone_pairing_decomposition.shifted_le_one_iff_le.2 (iterative_sequence_structure.monotonicity_of_up_lift h L hle hj')).mul ((p : ZMod (p ^ n)) ^ (i : ℕ))
  · obtain rfl : i = 1 := by omega
    obtain rfl : j = j' + 1 := by omega
    obtain ⟨O, hG', -⟩ := L.step j'
    refine fun E E' h_k_exists_3 => ?_
    simpa using lift_reduction_interpolation.lift_invariance_under_E_decomposition h (L.good j') hj hG' h_k_exists_3

end One

section Two
variable (h : probabilistic_independence_bounds.valid_params_probabilistic_independence_bounds p η l) (h' : probabilistic_independence_bounds.valid_params_probabilistic_independence_bounds p η' l') (L : iterative_sequence_structure D η l)
  (L' : iterative_sequence_structure D η' l')
include h h'
theorem inner_product_up_upper_bound (hj : j ≤ n) (hj' : j' ≤ n) (hE : proper_analytic_action_data E) :
    fin_sum_inclusion ((L.G j).up n E) ((L'.G j').up n E) ≤ (min j j' : ℕ) * inner_product_module_map_teichmuller p (interval_indicator_probabilistic_independence_bounds_3 η l) (interval_indicator_probabilistic_independence_bounds_3 η' l') := by
  obtain ⟨h_dense_subspace, weight_inverse_exists, transitive_via⟩ := exists_complement_with_bounds D hE
  rw [← inner_product_truncated_pair (D := D) h.prime_bound_3 hE (indicator_measure_property η l) (indicator_measure_property η' l') hj]
  exact (busemann_parallel_dist_comparison weight_inverse_exists (transitive_via _ (low_in_set_truncated_gauge_approximation_3 (indicator_measure_property η l) j))
    (transitive_via _ (low_in_set_truncated_gauge_approximation_3 (indicator_measure_property η' l') j')) (relation_up_low h L hj hE) (relation_up_low h' L' hj' hE)).1

theorem inner_product_cross_lower_bound (sub : holds_for_small_eta η' l' ⊆ holds_for_small_eta η l) (hj : j ≤ j') (hj' : j' ≤ n) (hE : proper_analytic_action_data E) :
    j * log_ratio_expr η' ≤ fin_sum_inclusion ((L'.G j).up n E) ((L.G j').up n E) := by
  have r := (L.good j').G_up_properties h hj'
  refine inner_product_up_lower_bound h' L' (hj.trans hj') hE r.1.eqv
    (Le.trans ?_ ((L'.good j').G_up_properties h' hj').1 r.1.eqv
    (iterative_sequence_structure.monotonicity_of_up_lift h' L' hj hj') (lift_reduction_interpolation.monotonicity_of_up_lift hj' (entropy_decomposition_determinant.module_map_teichmuller.l_function_monotone_under_subsets h h' sub L L' j')))
  exact ((L'.good j).G_up_properties h' (hj.trans hj')).1.eqv

end Two

omit [Fact p.Prime] in
theorem lo_pos_and_le_upper (h : probabilistic_independence_bounds.valid_params_probabilistic_independence_bounds p η l) : 0 < lo η l := by
  rw [lo]; nlinarith [h.eta_lt_quarter, h.height_one_inv_le_two]

omit [Fact p.Prime] in
theorem lo_lt_upper_grid_approximation_measure (h : probabilistic_independence_bounds.valid_params_probabilistic_independence_bounds p η l) : lo η l < hi_expand η l := by
  rw [lo, hi_expand]; nlinarith [h.eta_pos, h.height_one_inv_le_two]

omit [Fact p.Prime] in
theorem nonexpansive (h : probabilistic_independence_bounds.valid_params_probabilistic_independence_bounds p η l) : 5 * hi_expand η l < 6 * lo η l := by
  rw [lo, hi_expand]; nlinarith [h.eta_lt_quarter, h.height_one_inv_le_two]

omit [Fact p.Prime] in
theorem log_ratio_eq_log_diff (h : probabilistic_independence_bounds.valid_params_probabilistic_independence_bounds p η l) : log_ratio_expr η = Real.log (hi_expand η l) - Real.log (lo η l) := by
  rw [← Real.log_div (lo_pos_and_le_upper h |>.trans (lo_lt_upper_grid_approximation_measure h)).ne' (lo_pos_and_le_upper h).ne', log_ratio_expr, hi_expand, lo,
    mul_div_mul_left _ _ (by linarith [h.height_one_inv_le_two] : (0 : ℝ) < l).ne']

omit [Fact p.Prime] in
theorem indicator_product_eq_interval_indicator (η l η' l' μ : ℝ) : (interval_indicator_probabilistic_independence_bounds_3 η l μ * interval_indicator_probabilistic_independence_bounds_3 η' l' μ : ℝ) =
    (Set.Ioo (max (lo η l) (lo η' l')) (min (hi_expand η l) (hi_expand η' l'))).indicator 1 μ := by
  simp only [interval_indicator_probabilistic_independence_bounds_3, holds_for_small_eta, Set.indicator_apply, Set.mem_Ioo, max_lt_iff, lt_min_iff]
  split_ifs <;> simp_all

theorem pairing_zero_when_disjoint (h : min (hi_expand η l) (hi_expand η' l') ≤ max (lo η l) (lo η' l')) :
    inner_product_module_map_teichmuller p (interval_indicator_probabilistic_independence_bounds_3 η l) (interval_indicator_probabilistic_independence_bounds_3 η' l') = 0 := by
  simp only [inner_product_module_map_teichmuller, indicator_product_eq_interval_indicator, Set.Ioo_eq_empty_of_le h, Set.indicator_empty, integral_zero]

theorem pairing_eq_log_ratio_for_intersection (h : probabilistic_independence_bounds.valid_params_probabilistic_independence_bounds p η'' l'') (a : lo η'' l'' = max (lo η l) (lo η' l'))
    (b : hi_expand η'' l'' = min (hi_expand η l) (hi_expand η' l')) : inner_product_module_map_teichmuller p (interval_indicator_probabilistic_independence_bounds_3 η l) (interval_indicator_probabilistic_independence_bounds_3 η' l') = log_ratio_expr η'' := by
  rw [inner_product_module_map_teichmuller, ← h.integral_of_weighted_indicator_equals_sqrt_two_pow_j_inv.1]
  congr 1
  funext μ
  rw [indicator_product_eq_interval_indicator, ← a, ← b]
  simp only [interval_indicator_probabilistic_independence_bounds_3, holds_for_small_eta, Set.indicator_apply]
  split_ifs <;> simp

theorem up_additivity_decomposition (h : probabilistic_independence_bounds.valid_params_probabilistic_independence_bounds p η l) (h' : probabilistic_independence_bounds.valid_params_probabilistic_independence_bounds p η' l')
    (h'' : probabilistic_independence_bounds.valid_params_probabilistic_independence_bounds p η'' l'') (L : iterative_sequence_structure D η l) (L' : iterative_sequence_structure D η' l')
    (L'' : iterative_sequence_structure D η'' l'') (a : lo η' l' = lo η l) (b : hi_expand η' l' = lo η'' l'')
    (c : hi_expand η'' l'' = hi_expand η l) (hj : j ≤ n) (hE : proper_analytic_action_data E) :
    (L.G j).up n E = (L'.G j).up n E ⊞₂ (L''.G j).up n E := by
  have s' :=
    inner_product_cross_lower_bound h h' L L' (Set.Ioo_subset_Ioo a.ge (by linarith [lo_lt_upper_grid_approximation_measure h''])) le_rfl hj hE
  have s'' :=
    inner_product_cross_lower_bound h h'' L L'' (Set.Ioo_subset_Ioo (by linarith [lo_lt_upper_grid_approximation_measure h']) c.le) le_rfl hj hE
  have x := inner_product_up_upper_bound h' h'' L' L'' hj hj hE
  rw [pairing_zero_when_disjoint (by rw [b]; exact (min_le_left _ _).trans (le_max_right _ _)), mul_zero] at x
  have w : (j : ℝ) * log_ratio_expr η = j * log_ratio_expr η' + j * log_ratio_expr η'' := by
    rw [log_ratio_eq_log_diff h, log_ratio_eq_log_diff h', log_ratio_eq_log_diff h'', a, b, c]; ring
  have d := dist_sq_expansion_normed_cone_structure ((L.G j).up n E) ((L'.G j).up n E ⊞₂ (L''.G j).up n E)
  rw [norm_sq_expansion, norm_sq_up_equals_j_times h L hj hE, norm_sq_up_equals_j_times h' L' hj hE, norm_sq_up_equals_j_times h'' L'' hj hE] at d
  have pair_set_bounded_dependence_structure := additive_pairing ((L.G j).up n E) ((L'.G j).up n E) ((L''.G j).up n E)
  rw [hermitian_trace_form_symmetric _ ((L'.G j).up n E), hermitian_trace_form_symmetric _ ((L''.G j).up n E)] at pair_set_bounded_dependence_structure
  refine (dist_eq_zero.1 (pow_eq_zero_iff two_ne_zero |>.1 (le_antisymm ?_ (sq_nonneg _))))
  linarith

variable (D) in
theorem exists_subinterval_with_nonempty (h : probabilistic_independence_bounds.valid_params_probabilistic_independence_bounds p η l) (hI : holds_for_small_eta η l ⊆ support_interval p) {a b : ℝ} (ha : lo η l ≤ a)
    (hab : a < b) (hb : b ≤ hi_expand η l) :
    ∃ η' l', probabilistic_independence_bounds.valid_params_probabilistic_independence_bounds p η' l' ∧ lo η' l' = a ∧ hi_expand η' l' = b ∧ Nonempty (iterative_sequence_structure D η' l') := by
  obtain ⟨h2, hp⟩ := (Set.Ioo_subset_Ioo_iff (lo_lt_upper_grid_approximation_measure h)).1 hI
  obtain ⟨η', l', h', e, e'⟩ :=
    exists_sieve_parameters h.prime_bound_3 (by linarith) hab (by linarith) (by linarith [nonexpansive h])
  exact ⟨η', l', h', e, e', nonempty_lift_structure h'⟩

def morphism_structure (L' : iterative_sequence_structure D η' l') (L : iterative_sequence_structure D η l) : Prop :=
  ∀ ⦃n j : ℕ⦄, j ≤ n → ∀ ⦃E : saturation_set → ZMod (p ^ n)⦄, proper_analytic_action_data E → ∀ ⦃u : W.M.F⦄, stabilizer_of_coloring E u →
    fin_sum_inclusion u ((L'.G j).up n E) ≤ fin_sum_inclusion u ((L.G j).up n E)

theorem chain_subdivision_relation (h : probabilistic_independence_bounds.valid_params_probabilistic_independence_bounds p η l) (h' : probabilistic_independence_bounds.valid_params_probabilistic_independence_bounds p η' l')
    (h'' : probabilistic_independence_bounds.valid_params_probabilistic_independence_bounds p η'' l'') (L : iterative_sequence_structure D η l) (L' : iterative_sequence_structure D η' l')
    (L'' : iterative_sequence_structure D η'' l'') (a : lo η' l' = lo η l) (b : hi_expand η' l' = lo η'' l'')
    (c : hi_expand η'' l'' = hi_expand η l) : morphism_structure L' L ∧ morphism_structure L'' L := by
  refine ⟨fun n j hj E hE u hu => ?_, fun n j hj E hE u hu => ?_⟩ <;>
    rw [up_additivity_decomposition h h' h'' L L' L'' a b c hj hE] <;>
    linarith [additive_pairing u ((L'.G j).up n E) ((L''.G j).up n E), nonneg_inner_product h'' L'' hj hE hu,
      nonneg_inner_product h' L' hj hE hu, hermitian_trace_form_symmetric u ((L''.G j).up n E), hermitian_trace_form_symmetric u ((L'.G j).up n E)]

theorem exists_subinterval_shrinking_lo (h : probabilistic_independence_bounds.valid_params_probabilistic_independence_bounds p η l) (hI : holds_for_small_eta η l ⊆ support_interval p) (L : iterative_sequence_structure D η l) {a : ℝ}
    (ha : lo η l ≤ a) (hb : a < hi_expand η l) :
    ∃ η' l', probabilistic_independence_bounds.valid_params_probabilistic_independence_bounds p η' l' ∧ lo η' l' = a ∧ hi_expand η' l' = hi_expand η l ∧
      ∃ L' : iterative_sequence_structure D η' l', morphism_structure L' L := by
  rcases ha.eq_or_lt with rfl | ha
  · exact ⟨η, l, h, rfl, rfl, L, fun _ _ _ _ _ _ _ => le_rfl⟩
  obtain ⟨η₁, l₁, h₁, e₁, f₁, ⟨L₁⟩⟩ := exists_subinterval_with_nonempty D h hI le_rfl ha hb.le
  obtain ⟨η₂, l₂, h₂, e₂, f₂, ⟨L₂⟩⟩ := exists_subinterval_with_nonempty D h hI ha.le hb le_rfl
  exact ⟨η₂, l₂, h₂, e₂, f₂, L₂, (chain_subdivision_relation h h₁ h₂ L L₁ L₂ e₁ (f₁.trans e₂.symm) f₂).2⟩

theorem exists_subinterval_shrinking_hi (h : probabilistic_independence_bounds.valid_params_probabilistic_independence_bounds p η l) (hI : holds_for_small_eta η l ⊆ support_interval p) (L : iterative_sequence_structure D η l) {b : ℝ}
    (ha : lo η l < b) (hb : b ≤ hi_expand η l) :
    ∃ η' l', probabilistic_independence_bounds.valid_params_probabilistic_independence_bounds p η' l' ∧ lo η' l' = lo η l ∧ hi_expand η' l' = b ∧
      ∃ L' : iterative_sequence_structure D η' l', morphism_structure L' L := by
  rcases hb.eq_or_lt with rfl | hb
  · exact ⟨η, l, h, rfl, rfl, L, fun _ _ _ _ _ _ _ => le_rfl⟩
  obtain ⟨η₁, l₁, h₁, e₁, f₁, ⟨L₁⟩⟩ := exists_subinterval_with_nonempty D h hI le_rfl ha hb.le
  obtain ⟨η₂, l₂, h₂, e₂, f₂, ⟨L₂⟩⟩ := exists_subinterval_with_nonempty D h hI ha.le hb le_rfl
  exact ⟨η₁, l₁, h₁, e₁, f₁, L₁, (chain_subdivision_relation h h₁ h₂ L L₁ L₂ e₁ (f₁.trans e₂.symm) f₂).1⟩

theorem up_map_lower_bound (h : probabilistic_independence_bounds.valid_params_probabilistic_independence_bounds p η l) (h' : probabilistic_independence_bounds.valid_params_probabilistic_independence_bounds p η' l') (hI : holds_for_small_eta η l ⊆ support_interval p)
    (L : iterative_sequence_structure D η l) (L' : iterative_sequence_structure D η' l') (hj : j ≤ j') (hj' : j' ≤ n) (hE : proper_analytic_action_data E) :
    j * inner_product_module_map_teichmuller p (interval_indicator_probabilistic_independence_bounds_3 η l) (interval_indicator_probabilistic_independence_bounds_3 η' l') ≤ fin_sum_inclusion ((L.G j).up n E) ((L'.G j').up n E) := by
  have hu := ((L'.good j').G_up_properties h' hj').1.eqv.span_implies hE
  by_cases hd : min (hi_expand η l) (hi_expand η' l') ≤ max (lo η l) (lo η' l')
  · rw [pairing_zero_when_disjoint hd, mul_zero]
    exact nonneg_inner_product h L (hj.trans hj') hE hu
  push Not at hd
  obtain ⟨η₁, l₁, h₁, e₁, f₁, L₁, b₁⟩ :=
    exists_subinterval_shrinking_lo h hI L (le_max_left _ _) (hd.trans_le (min_le_left _ _))
  have s₁ : holds_for_small_eta η₁ l₁ ⊆ holds_for_small_eta η l := Set.Ioo_subset_Ioo (e₁ ▸ le_max_left _ _) f₁.le
  obtain ⟨η₂, l₂, h₂, e₂, f₂, L₂, b₂⟩ :=
    exists_subinterval_shrinking_hi h₁ (s₁.trans hI) L₁ (e₁ ▸ hd) (f₁ ▸ min_le_left _ _)
  have s := inner_product_cross_lower_bound h' h₂ L' L₂
    (Set.Ioo_subset_Ioo (e₂.trans e₁ ▸ le_max_right _ _) (f₂ ▸ min_le_right _ _)) hj hj' hE
  rw [pairing_eq_log_ratio_for_intersection h₂ (e₂.trans e₁) f₂, hermitian_trace_form_symmetric]
  exact (s.trans_eq (hermitian_trace_form_symmetric _ _)).trans ((b₂ (hj.trans hj') hE hu).trans (b₁ (hj.trans hj') hE hu))

omit [W.IsDense] in
theorem pairing_symmetric_measure_interpolation_bounds (γ γ' : ℝ → ℝ≥0) : inner_product_module_map_teichmuller p γ γ' = inner_product_module_map_teichmuller p γ' γ := by
  simp only [inner_product_module_map_teichmuller, mul_comm]

theorem up_map_distance_exact (h : probabilistic_independence_bounds.valid_params_probabilistic_independence_bounds p η l) (h' : probabilistic_independence_bounds.valid_params_probabilistic_independence_bounds p η' l') (hI : holds_for_small_eta η l ⊆ support_interval p)
    (hI' : holds_for_small_eta η' l' ⊆ support_interval p) (L : iterative_sequence_structure D η l) (L' : iterative_sequence_structure D η' l') (hj : j ≤ n) (hj' : j' ≤ n)
    (hE : proper_analytic_action_data E) :
    fin_sum_inclusion ((L.G j).up n E) ((L'.G j').up n E) = (min j j' : ℕ) * inner_product_module_map_teichmuller p (interval_indicator_probabilistic_independence_bounds_3 η l) (interval_indicator_probabilistic_independence_bounds_3 η' l') := by
  refine le_antisymm (inner_product_up_upper_bound h h' L L' hj hj' hE) ?_
  rcases le_total j j' with j_eq_j_prime | j_eq_j_prime
  · rw [min_eq_left j_eq_j_prime]
    exact up_map_lower_bound h h' hI L L' j_eq_j_prime hj' hE
  · rw [min_eq_right j_eq_j_prime, hermitian_trace_form_symmetric, pairing_symmetric_measure_interpolation_bounds]
    exact up_map_lower_bound h' h hI' L' L j_eq_j_prime hj hE

end entropy_decomposition_determinant.structure_equiv_lift.entropy_decomposition_determinant.module_map_teichmuller.cone_approximation_limits
