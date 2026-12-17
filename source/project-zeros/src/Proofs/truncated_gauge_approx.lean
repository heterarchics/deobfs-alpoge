module
public import Proofs.teichmuller_inner_product
public import Proofs.tail_sum_support_decomp
import Proofs.l_function_subset_mono
import Proofs.zmod_reduction_lift
import all Proofs.convex_lift_invariance

@[expose] public section
open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace entropy_decomposition_determinant.module_map_teichmuller.cone_approximation_limits
open normed_smul_metric_space probabilistic_independence_bounds
variable {p : ℕ} [Fact p.Prime] {W : alg_closure_zmod_p_probabilistic_independence_bounds p} {n j j' : ℕ} {η l η' l' η'' l'' : ℝ}

def truncated_gauge (γ : ℝ → ℝ≥0) (j : ℕ) : ℕ → ℝ → ℝ≥0 := fun i => if i < j then γ else 0
def low (D : dense_data_structure W) (n : ℕ) (γ : ℝ → ℝ≥0) (j : ℕ) : modular_function_space W n := digit_weighted_sum D n (truncated_gauge γ j)

theorem shifted_gamma_satisfies_condition {γ : ℝ → ℝ≥0} (h : measurable_bdd_above_on_Ico p γ) (j i : ℕ) : measurable_bdd_above_on_Ico p (truncated_gauge γ j i) := by
  unfold truncated_gauge
  split_ifs
  exacts [h, cone_pairing_decomposition.zero_is_valid_weight]

omit [Fact p.Prime] in
private theorem product_coefficient_if_min (γ γ' : ℝ → ℝ≥0) (j j' i : ℕ) (μ : ℝ) :
    (truncated_gauge γ j i μ * truncated_gauge γ' j' i μ : ℝ) = if i < min j j' then (γ μ * γ' μ : ℝ) else 0 := by
  simp only [truncated_gauge, lt_min_iff]
  split_ifs <;> simp_all

variable {D : dense_data_structure W} [W.IsDense] {E : product_finite_type → ZMod (p ^ n)}

theorem inner_product_shift_one (hp : 7 ≤ p) (hE : uniform_random_variable E) {γ γ' : ℝ → ℝ≥0} (h : measurable_bdd_above_on_Ico p γ) (h' : measurable_bdd_above_on_Ico p γ')
    (hj : j ≤ n) :
    inner_product_form (low D n γ j E) (low D n γ' j' E) = (min j j' : ℕ) * inner_product_module_map_teichmuller p γ γ' := by
  have hm : min j j' ≤ n := (min_le_left j j').trans hj
  have z : ∑ i ∈ Finset.Ico (min j j') n, ∫ μ, (truncated_gauge γ j i μ * truncated_gauge γ' j' i μ : ℝ) ∂inverse_measure_on_Ico p = 0 :=
    Finset.sum_eq_zero fun i hi => by
      simp only [product_coefficient_if_min, (Finset.mem_Ico.1 hi).1.not_gt, ↓reduceIte, integral_zero]
  rw [low, low, (weight_family_linearity (shifted_gamma_satisfies_condition h j) (shifted_gamma_satisfies_condition h' j') 1 hE).2.2, D.dense_system_measure_is_canonical (by omega),
    ← Finset.sum_range_add_sum_Ico _ hm, z, add_zero,
    Finset.sum_congr rfl (g := fun _ => inner_product_module_map_teichmuller p γ γ') fun i hi => by
      simp only [product_coefficient_if_min, Finset.mem_range.1 hi, ↓reduceIte, inner_product_module_map_teichmuller],
    Finset.sum_const, Finset.card_range, nsmul_eq_mul]

theorem cone_image_coverage (D : dense_data_structure W) (hE : uniform_random_variable E) :
    ∃ h_dense_subspace, step_function_structure_entropy_decomposition_determinant.is_orthogonal_pair (weighted_sum_construction_probabilistic_independence_bounds W n E) h_dense_subspace ∧ ∀ y ∈ cone_pairing_decomposition.polynomial_span_set D E, step_function_structure_entropy_decomposition_determinant.good_matrix_predicate (weighted_sum_construction_probabilistic_independence_bounds W n E) h_dense_subspace y := by
  obtain ⟨B, hB⟩ := hE.exists_basis_x
  obtain ⟨top_relation, -, -, transitive_via, -⟩ := main_decomposition_properties (D := D) hE hB
  exact ⟨_, top_relation, fun _ ⟨γ, hγ, e⟩ => e ▸ transitive_via γ hγ⟩

omit [W.IsDense] in
theorem low_mem_C {γ : ℝ → ℝ≥0} (h : measurable_bdd_above_on_Ico p γ) (j : ℕ) : low D n γ j E ∈ cone_pairing_decomposition.polynomial_span_set D E :=
  ⟨truncated_gauge γ j, shifted_gamma_satisfies_condition h j, rfl⟩

section One
variable (h : probabilistic_independence_bounds.valid_params_probabilistic_independence_bounds p η l) (L : step_finite_decomposition D η l)
include h
theorem relation_up_low (hj : j ≤ n) (hE : uniform_random_variable E) :
    corner_distance_structure (weighted_sum_construction_probabilistic_independence_bounds W n E) ((L.G j).up n E) (low D n (interval_indicator_probabilistic_independence_bounds_3 η l) j E) :=
  ((L.good j).G_up_properties h hj).2.2.2.2.2 E hE

theorem norm_sq_up_equals_j_times (hj : j ≤ n) (hE : uniform_random_variable E) : norm_from_origin ((L.G j).up n E) ^ 2 = j * log_ratio_expr η :=
  (L.good j).sq_norm_eq_integral_sq h (lift_reduction_interpolation.zmod_reduction_preserves_property hj hE)

theorem nonneg_inner_product (hj : j ≤ n) (hE : uniform_random_variable E) {u : W.M.F} (hu : stabilizer_of_coloring E u) :
    0 ≤ inner_product_form ((L.G j).up n E) u :=
  nonneg_pairing_probabilistic_independence_bounds_3 ((L.good j).G_up_properties h hj).1 ((L.good j).G_up_properties h hj).2.1 hE (hu.coloring_stabilizer_with_local_implies_exists_coloring_stabilizer hE.1)

theorem inner_product_up_lower_bound (hj : j ≤ n) (hE : uniform_random_variable E) {y : modular_function_space W n} (hy : Eqv y) (le : Le ((L.G j).up n) y) :
    j * log_ratio_expr η ≤ inner_product_form ((L.G j).up n E) (y E) := by
  obtain ⟨output_satisfies, -, eval_le_constant_bound, -⟩ := (L.good j).G_up_properties h hj
  simpa only [Function.id_comp, zero_mul, sub_zero, norm_sq_up_equals_j_times h L hj hE] using
    quadratic_bound_via_local_section (δ := 0) output_satisfies (ϱ := 1) (by simpa only [one_smul] using eval_le_constant_bound) hE.1
      (f := id) hE (hy.span_implies hE) ((delta_approx_iff_pointwise.1 (phi_app_le_iff.1 le)) E hE)

theorem shift_relation_up (i : Fin 2) (hj : j ≤ n) (hj' : j' ≤ n) (hi : j ≤ j' + i) :
    cone_pairing_decomposition.approx_condition_A ((p : ZMod (p ^ n)) ^ (i : ℕ)) ((L.G j).up n) ((L.G j').up n) := by
  rcases le_or_gt j j' with hle | hlt
  · simpa using (cone_pairing_decomposition.shifted_le_one_iff_le.2 (step_finite_decomposition.monotonicity_of_up_lift h L hle hj')).mul ((p : ZMod (p ^ n)) ^ (i : ℕ))
  · obtain rfl : i = 1 := by omega
    obtain rfl : j = j' + 1 := by omega
    obtain ⟨O, hG', -⟩ := L.step j'
    refine fun E E' h_k_exists_2 => ?_
    simpa using lift_reduction_interpolation.lift_invariance_under_E_decomposition h (L.good j') hj hG' h_k_exists_2

end One

section Two
variable (h : probabilistic_independence_bounds.valid_params_probabilistic_independence_bounds p η l) (h' : probabilistic_independence_bounds.valid_params_probabilistic_independence_bounds p η' l') (L : step_finite_decomposition D η l)
  (L' : step_finite_decomposition D η' l')
include h h'
theorem inner_product_up_upper_bound (hj : j ≤ n) (hj' : j' ≤ n) (hE : uniform_random_variable E) :
    inner_product_form ((L.G j).up n E) ((L'.G j').up n E) ≤ (min j j' : ℕ) * inner_product_module_map_teichmuller p (interval_indicator_probabilistic_independence_bounds_3 η l) (interval_indicator_probabilistic_independence_bounds_3 η' l') := by
  obtain ⟨h_dense_subspace, top_relation, transitive_via⟩ := cone_image_coverage D hE
  rw [← inner_product_shift_one (D := D) h.prime_bound_2 hE (indicator_measure_property η l) (indicator_measure_property η' l') hj]
  exact (busemann_parallel_dist_comparison top_relation (transitive_via _ (low_mem_C (indicator_measure_property η l) j))
    (transitive_via _ (low_mem_C (indicator_measure_property η' l') j')) (relation_up_low h L hj hE) (relation_up_low h' L' hj' hE)).1

theorem inner_product_cross_lower_bound (sub : shift_join η' l' ⊆ shift_join η l) (hj : j ≤ j') (hj' : j' ≤ n) (hE : uniform_random_variable E) :
    j * log_ratio_expr η' ≤ inner_product_form ((L'.G j).up n E) ((L.G j').up n E) := by
  have r := (L.good j').G_up_properties h hj'
  refine inner_product_up_lower_bound h' L' (hj.trans hj') hE r.1.eqv
    (Le.trans ?_ ((L'.good j').G_up_properties h' hj').1 r.1.eqv
    (step_finite_decomposition.monotonicity_of_up_lift h' L' hj hj') (lift_reduction_interpolation.monotonicity_of_up_lift hj' (entropy_decomposition_determinant.module_map_teichmuller.c_plus_8_leq_C h h' sub L L' j')))
  exact ((L'.good j).G_up_properties h' (hj.trans hj')).1.eqv

end Two

omit [Fact p.Prime] in
theorem lo_pos_and_le_upper (h : probabilistic_independence_bounds.valid_params_probabilistic_independence_bounds p η l) : 0 < lo η l := by
  rw [lo]; nlinarith [h.eta_lt_quarter, h.sum_le_sqrt_bound]

omit [Fact p.Prime] in
theorem lo_lt_hi (h : probabilistic_independence_bounds.valid_params_probabilistic_independence_bounds p η l) : lo η l < hi_expand η l := by
  rw [lo, hi_expand]; nlinarith [h.eta_pos, h.sum_le_sqrt_bound]

omit [Fact p.Prime] in
theorem nonexpansive (h : probabilistic_independence_bounds.valid_params_probabilistic_independence_bounds p η l) : 5 * hi_expand η l < 6 * lo η l := by
  rw [lo, hi_expand]; nlinarith [h.eta_lt_quarter, h.sum_le_sqrt_bound]

omit [Fact p.Prime] in
theorem log_ratio_eq_log_diff (h : probabilistic_independence_bounds.valid_params_probabilistic_independence_bounds p η l) : log_ratio_expr η = Real.log (hi_expand η l) - Real.log (lo η l) := by
  rw [← Real.log_div (lo_pos_and_le_upper h |>.trans (lo_lt_hi h)).ne' (lo_pos_and_le_upper h).ne', log_ratio_expr, hi_expand, lo,
    mul_div_mul_left _ _ (by linarith [h.sum_le_sqrt_bound] : (0 : ℝ) < l).ne']

omit [Fact p.Prime] in
theorem indicator_product_eq_interval_indicator (η l η' l' μ : ℝ) : (interval_indicator_probabilistic_independence_bounds_3 η l μ * interval_indicator_probabilistic_independence_bounds_3 η' l' μ : ℝ) =
    (Set.Ioo (max (lo η l) (lo η' l')) (min (hi_expand η l) (hi_expand η' l'))).indicator 1 μ := by
  simp only [interval_indicator_probabilistic_independence_bounds_3, shift_join, Set.indicator_apply, Set.mem_Ioo, max_lt_iff, lt_min_iff]
  split_ifs <;> simp_all

theorem pairing_zero_when_disjoint (h : min (hi_expand η l) (hi_expand η' l') ≤ max (lo η l) (lo η' l')) :
    inner_product_module_map_teichmuller p (interval_indicator_probabilistic_independence_bounds_3 η l) (interval_indicator_probabilistic_independence_bounds_3 η' l') = 0 := by
  simp only [inner_product_module_map_teichmuller, indicator_product_eq_interval_indicator, Set.Ioo_eq_empty_of_le h, Set.indicator_empty, integral_zero]

theorem pairing_eq_log_ratio_for_intersection (h : probabilistic_independence_bounds.valid_params_probabilistic_independence_bounds p η'' l'') (a : lo η'' l'' = max (lo η l) (lo η' l'))
    (b : hi_expand η'' l'' = min (hi_expand η l) (hi_expand η' l')) : inner_product_module_map_teichmuller p (interval_indicator_probabilistic_independence_bounds_3 η l) (interval_indicator_probabilistic_independence_bounds_3 η' l') = log_ratio_expr η'' := by
  rw [inner_product_module_map_teichmuller, ← h.three_integral_identities.1]
  congr 1
  funext μ
  rw [indicator_product_eq_interval_indicator, ← a, ← b]
  simp only [interval_indicator_probabilistic_independence_bounds_3, shift_join, Set.indicator_apply]
  split_ifs <;> simp

theorem up_additivity_decomposition (h : probabilistic_independence_bounds.valid_params_probabilistic_independence_bounds p η l) (h' : probabilistic_independence_bounds.valid_params_probabilistic_independence_bounds p η' l')
    (h'' : probabilistic_independence_bounds.valid_params_probabilistic_independence_bounds p η'' l'') (L : step_finite_decomposition D η l) (L' : step_finite_decomposition D η' l')
    (L'' : step_finite_decomposition D η'' l'') (a : lo η' l' = lo η l) (b : hi_expand η' l' = lo η'' l'')
    (c : hi_expand η'' l'' = hi_expand η l) (hj : j ≤ n) (hE : uniform_random_variable E) :
    (L.G j).up n E = (L'.G j).up n E ⊞₂ (L''.G j).up n E := by
  have s' :=
    inner_product_cross_lower_bound h h' L L' (Set.Ioo_subset_Ioo a.ge (by linarith [lo_lt_hi h''])) le_rfl hj hE
  have s'' :=
    inner_product_cross_lower_bound h h'' L L'' (Set.Ioo_subset_Ioo (by linarith [lo_lt_hi h']) c.le) le_rfl hj hE
  have x := inner_product_up_upper_bound h' h'' L' L'' hj hj hE
  rw [pairing_zero_when_disjoint (by rw [b]; exact (min_le_left _ _).trans (le_max_right _ _)), mul_zero] at x
  have w : (j : ℝ) * log_ratio_expr η = j * log_ratio_expr η' + j * log_ratio_expr η'' := by
    rw [log_ratio_eq_log_diff h, log_ratio_eq_log_diff h', log_ratio_eq_log_diff h'', a, b, c]; ring
  have d := dist_sq_expansion_normed_cone_structure ((L.G j).up n E) ((L'.G j).up n E ⊞₂ (L''.G j).up n E)
  rw [norm_sq_expansion, norm_sq_up_equals_j_times h L hj hE, norm_sq_up_equals_j_times h' L' hj hE, norm_sq_up_equals_j_times h'' L'' hj hE] at d
  have bounded_function_finset := additive_pairing ((L.G j).up n E) ((L'.G j).up n E) ((L''.G j).up n E)
  rw [inner_symm_normed_cone_structure _ ((L'.G j).up n E), inner_symm_normed_cone_structure _ ((L''.G j).up n E)] at bounded_function_finset
  refine (dist_eq_zero.1 (pow_eq_zero_iff two_ne_zero |>.1 (le_antisymm ?_ (sq_nonneg _))))
  linarith

variable (D) in
theorem exists_subinterval_with_nonempty (h : probabilistic_independence_bounds.valid_params_probabilistic_independence_bounds p η l) (hI : shift_join η l ⊆ open_interval_one_to_p p) {a b : ℝ} (ha : lo η l ≤ a)
    (hab : a < b) (hb : b ≤ hi_expand η l) :
    ∃ η' l', probabilistic_independence_bounds.valid_params_probabilistic_independence_bounds p η' l' ∧ lo η' l' = a ∧ hi_expand η' l' = b ∧ Nonempty (step_finite_decomposition D η' l') := by
  obtain ⟨h2, hp⟩ := (Set.Ioo_subset_Ioo_iff (lo_lt_hi h)).1 hI
  obtain ⟨η', l', h', e, e'⟩ :=
    existence_interval_with_given_bounds h.prime_bound_2 (by linarith) hab (by linarith) (by linarith [nonexpansive h])
  exact ⟨η', l', h', e, e', isometric_Lp_embedding h'⟩

def morphism_structure (L' : step_finite_decomposition D η' l') (L : step_finite_decomposition D η l) : Prop :=
  ∀ ⦃n j : ℕ⦄, j ≤ n → ∀ ⦃E : product_finite_type → ZMod (p ^ n)⦄, uniform_random_variable E → ∀ ⦃u : W.M.F⦄, stabilizer_of_coloring E u →
    inner_product_form u ((L'.G j).up n E) ≤ inner_product_form u ((L.G j).up n E)

theorem chain_subdivision_relation (h : probabilistic_independence_bounds.valid_params_probabilistic_independence_bounds p η l) (h' : probabilistic_independence_bounds.valid_params_probabilistic_independence_bounds p η' l')
    (h'' : probabilistic_independence_bounds.valid_params_probabilistic_independence_bounds p η'' l'') (L : step_finite_decomposition D η l) (L' : step_finite_decomposition D η' l')
    (L'' : step_finite_decomposition D η'' l'') (a : lo η' l' = lo η l) (b : hi_expand η' l' = lo η'' l'')
    (c : hi_expand η'' l'' = hi_expand η l) : morphism_structure L' L ∧ morphism_structure L'' L := by
  refine ⟨fun n j hj E hE u hu => ?_, fun n j hj E hE u hu => ?_⟩ <;>
    rw [up_additivity_decomposition h h' h'' L L' L'' a b c hj hE] <;>
    linarith [additive_pairing u ((L'.G j).up n E) ((L''.G j).up n E), nonneg_inner_product h'' L'' hj hE hu,
      nonneg_inner_product h' L' hj hE hu, inner_symm_normed_cone_structure u ((L''.G j).up n E), inner_symm_normed_cone_structure u ((L'.G j).up n E)]

theorem exists_subinterval_shrinking_lo (h : probabilistic_independence_bounds.valid_params_probabilistic_independence_bounds p η l) (hI : shift_join η l ⊆ open_interval_one_to_p p) (L : step_finite_decomposition D η l) {a : ℝ}
    (ha : lo η l ≤ a) (hb : a < hi_expand η l) :
    ∃ η' l', probabilistic_independence_bounds.valid_params_probabilistic_independence_bounds p η' l' ∧ lo η' l' = a ∧ hi_expand η' l' = hi_expand η l ∧
      ∃ L' : step_finite_decomposition D η' l', morphism_structure L' L := by
  rcases ha.eq_or_lt with rfl | ha
  · exact ⟨η, l, h, rfl, rfl, L, fun _ _ _ _ _ _ _ => le_rfl⟩
  obtain ⟨η₁, l₁, h₁, e₁, f₁, ⟨L₁⟩⟩ := exists_subinterval_with_nonempty D h hI le_rfl ha hb.le
  obtain ⟨η₂, l₂, h₂, e₂, f₂, ⟨L₂⟩⟩ := exists_subinterval_with_nonempty D h hI ha.le hb le_rfl
  exact ⟨η₂, l₂, h₂, e₂, f₂, L₂, (chain_subdivision_relation h h₁ h₂ L L₁ L₂ e₁ (f₁.trans e₂.symm) f₂).2⟩

theorem exists_subinterval_shrinking_hi (h : probabilistic_independence_bounds.valid_params_probabilistic_independence_bounds p η l) (hI : shift_join η l ⊆ open_interval_one_to_p p) (L : step_finite_decomposition D η l) {b : ℝ}
    (ha : lo η l < b) (hb : b ≤ hi_expand η l) :
    ∃ η' l', probabilistic_independence_bounds.valid_params_probabilistic_independence_bounds p η' l' ∧ lo η' l' = lo η l ∧ hi_expand η' l' = b ∧
      ∃ L' : step_finite_decomposition D η' l', morphism_structure L' L := by
  rcases hb.eq_or_lt with rfl | hb
  · exact ⟨η, l, h, rfl, rfl, L, fun _ _ _ _ _ _ _ => le_rfl⟩
  obtain ⟨η₁, l₁, h₁, e₁, f₁, ⟨L₁⟩⟩ := exists_subinterval_with_nonempty D h hI le_rfl ha hb.le
  obtain ⟨η₂, l₂, h₂, e₂, f₂, ⟨L₂⟩⟩ := exists_subinterval_with_nonempty D h hI ha.le hb le_rfl
  exact ⟨η₁, l₁, h₁, e₁, f₁, L₁, (chain_subdivision_relation h h₁ h₂ L L₁ L₂ e₁ (f₁.trans e₂.symm) f₂).1⟩

theorem up_map_lower_bound (h : probabilistic_independence_bounds.valid_params_probabilistic_independence_bounds p η l) (h' : probabilistic_independence_bounds.valid_params_probabilistic_independence_bounds p η' l') (hI : shift_join η l ⊆ open_interval_one_to_p p)
    (L : step_finite_decomposition D η l) (L' : step_finite_decomposition D η' l') (hj : j ≤ j') (hj' : j' ≤ n) (hE : uniform_random_variable E) :
    j * inner_product_module_map_teichmuller p (interval_indicator_probabilistic_independence_bounds_3 η l) (interval_indicator_probabilistic_independence_bounds_3 η' l') ≤ inner_product_form ((L.G j).up n E) ((L'.G j').up n E) := by
  have hu := ((L'.good j').G_up_properties h' hj').1.eqv.span_implies hE
  by_cases hd : min (hi_expand η l) (hi_expand η' l') ≤ max (lo η l) (lo η' l')
  · rw [pairing_zero_when_disjoint hd, mul_zero]
    exact nonneg_inner_product h L (hj.trans hj') hE hu
  push Not at hd
  obtain ⟨η₁, l₁, h₁, e₁, f₁, L₁, b₁⟩ :=
    exists_subinterval_shrinking_lo h hI L (le_max_left _ _) (hd.trans_le (min_le_left _ _))
  have s₁ : shift_join η₁ l₁ ⊆ shift_join η l := Set.Ioo_subset_Ioo (e₁ ▸ le_max_left _ _) f₁.le
  obtain ⟨η₂, l₂, h₂, e₂, f₂, L₂, b₂⟩ :=
    exists_subinterval_shrinking_hi h₁ (s₁.trans hI) L₁ (e₁ ▸ hd) (f₁ ▸ min_le_left _ _)
  have s := inner_product_cross_lower_bound h' h₂ L' L₂
    (Set.Ioo_subset_Ioo (e₂.trans e₁ ▸ le_max_right _ _) (f₂ ▸ min_le_right _ _)) hj hj' hE
  rw [pairing_eq_log_ratio_for_intersection h₂ (e₂.trans e₁) f₂, inner_symm_normed_cone_structure]
  exact (s.trans_eq (inner_symm_normed_cone_structure _ _)).trans ((b₂ (hj.trans hj') hE hu).trans (b₁ (hj.trans hj') hE hu))

omit [W.IsDense] in
theorem pairing_symmetric_measure_interpolation_bounds (γ γ' : ℝ → ℝ≥0) : inner_product_module_map_teichmuller p γ γ' = inner_product_module_map_teichmuller p γ' γ := by
  simp only [inner_product_module_map_teichmuller, mul_comm]

theorem up_map_distance_exact (h : probabilistic_independence_bounds.valid_params_probabilistic_independence_bounds p η l) (h' : probabilistic_independence_bounds.valid_params_probabilistic_independence_bounds p η' l') (hI : shift_join η l ⊆ open_interval_one_to_p p)
    (hI' : shift_join η' l' ⊆ open_interval_one_to_p p) (L : step_finite_decomposition D η l) (L' : step_finite_decomposition D η' l') (hj : j ≤ n) (hj' : j' ≤ n)
    (hE : uniform_random_variable E) :
    inner_product_form ((L.G j).up n E) ((L'.G j').up n E) = (min j j' : ℕ) * inner_product_module_map_teichmuller p (interval_indicator_probabilistic_independence_bounds_3 η l) (interval_indicator_probabilistic_independence_bounds_3 η' l') := by
  refine le_antisymm (inner_product_up_upper_bound h h' L L' hj hj' hE) ?_
  rcases le_total j j' with j_eq_j_prime | j_eq_j_prime
  · rw [min_eq_left j_eq_j_prime]
    exact up_map_lower_bound h h' hI L L' j_eq_j_prime hj' hE
  · rw [min_eq_right j_eq_j_prime, inner_symm_normed_cone_structure, pairing_symmetric_measure_interpolation_bounds]
    exact up_map_lower_bound h' h hI' L' L j_eq_j_prime hj hE

end entropy_decomposition_determinant.module_map_teichmuller.cone_approximation_limits
