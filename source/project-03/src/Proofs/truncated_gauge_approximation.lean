module
public import Proofs.l2_weight_inner_product
public import Proofs.tail_sum_decomposition
import Proofs.multiset_coefficient_monotone
import Proofs.zmod_gauss_sum_reduction
import all Proofs.tower_lift_interpolation

@[expose] public section
open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace entropy_decomposition_determinant.module_map_teichmuller.cone_approximation_limits
open normed_smul_metric_space probabilistic_independence_bounds
variable {p : ℕ} [Fact p.Prime] {W : alg_closure_zmod_p_probabilistic_independence_bounds p} {n j j' : ℕ} {η l η' l' η'' l'' : ℝ}

def truncated_gauge (γ : ℝ → ℝ≥0) (j : ℕ) : ℕ → ℝ → ℝ≥0 := fun i => if i < j then γ else 0
def low (D : dense_data_structure W) (n : ℕ) (γ : ℝ → ℝ≥0) (j : ℕ) : modular_function_space W n := digit_weighted_sum D n (truncated_gauge γ j)

theorem shifted_gamma_satisfies_condition {γ : ℝ → ℝ≥0} (h : measurable_bdd_above_condition p γ) (j i : ℕ) : measurable_bdd_above_condition p (truncated_gauge γ j i) := by
  unfold truncated_gauge
  split_ifs
  exacts [h, cone_pairing_decomposition.zero_orthogonal_lift_decomposition]

variable {D : dense_data_structure W} [W.IsDense] {E : product_finite_type → ZMod (p ^ n)}

theorem pairing_shift_mixed (hp : 7 ≤ p) (hE : uniform_random_variable E) {γ γ' : ℝ → ℝ≥0} (h : measurable_bdd_above_condition p γ) (h' : measurable_bdd_above_condition p γ') (hj : j ≤ n) :
    inner_product_form (low D n γ j E) (low D n γ' j' E) = (min j j' : ℕ) * inner_product_module_map_teichmuller p γ γ' := by
  rw [low, low, (weighted_measure_linearity (shifted_gamma_satisfies_condition h j) (shifted_gamma_satisfies_condition h' j') 1 hE).2.2, D.D_measure_eq_canonical (by omega),
    ← Finset.sum_subset (Finset.range_mono ((min_le_left j j').trans hj)) fun i _ hi => ?_,
    Finset.sum_congr rfl (g := fun _ => inner_product_module_map_teichmuller p γ γ') fun i hi => ?_, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  · obtain ⟨h₁, h₂⟩ := lt_min_iff.1 (Finset.mem_range.1 hi)
    simp only [truncated_gauge, h₁, h₂, ite_true, inner_product_module_map_teichmuller]
  · rcases min_le_iff.1 (not_lt.1 (Finset.mem_range.not.1 hi)) with h₁ | h₁ <;> simp [truncated_gauge, h₁.not_gt]

theorem exists_good_approximant (D : dense_data_structure W) (hE : uniform_random_variable E) :
    ∃ h_dense_subspace, step_function_structure_entropy_decomposition_determinant.is_orthogonal_pair (taylor_expand_map W n E) h_dense_subspace ∧ ∀ y ∈ cone_pairing_decomposition.unit_coefficient_set D E, step_function_structure_entropy_decomposition_determinant.is_orthogonal_all_levels (taylor_expand_map W n E) h_dense_subspace y := by
  obtain ⟨E', -, ind⟩ := exists_independent_surjective Unit hE.1
  obtain ⟨B, hB, -⟩ := hE.indep_exists_block ind.symm
  obtain ⟨H_dominates_image, -, -, step_bound_transfer, -⟩ := base_and_box_sum_properties (D := D) hE hB
  refine ⟨_, H_dominates_image, ?_⟩
  rintro _ ⟨γ, hγ, rfl⟩
  exact step_bound_transfer γ hγ

omit [W.IsDense] in
theorem low_mem_C {γ : ℝ → ℝ≥0} (h : measurable_bdd_above_condition p γ) (j : ℕ) : low D n γ j E ∈ cone_pairing_decomposition.unit_coefficient_set D E :=
  ⟨_, shifted_gamma_satisfies_condition h j, rfl⟩

section One
variable (h : probabilistic_independence_bounds.sieve_parameter_conditions p η l) (L : step_finite_decomposition D η l)
include h
theorem up_low_relation (hj : j ≤ n) (hE : uniform_random_variable E) : witt_congruence_pair (taylor_expand_map W n E) ((L.G j).up n E) (low D n (interval_indicator_probabilistic_independence_bounds_2 η l) j E) :=
  ((L.good j).G_up_n_properties h hj).2.2.2.2.2 E hE
theorem up_squared_equals_j_times (hj : j ≤ n) (hE : uniform_random_variable E) : norm_from_origin ((L.G j).up n E) ^ 2 = j * eval_option_pl_u η :=
  (L.good j).rep_norm_squared h (lift_reduction_interpolation.exponential_sum_preserved_under_reduction hj hE)
theorem nonneg_pairing_G_j (hj : j ≤ n) (hE : uniform_random_variable E) {u : W.M.F} (hu : stabilizer_of_fixed_point E u) : 0 ≤ inner_product_form ((L.G j).up n E) u :=
  nonneg_pairing_probabilistic_independence_bounds_2 ((L.good j).G_up_n_properties h hj).1 ((L.good j).G_up_n_properties h hj).2.1 hE (hu.satisfies_loc_implies_periodic hE.1)
theorem up_inner_product_lower_bound (hj : j ≤ n) (hE : uniform_random_variable E) {y : modular_function_space W n} (hy : Eqv y) (le : Le ((L.G j).up n) y) :
    j * eval_option_pl_u η ≤ inner_product_form ((L.G j).up n E) (y E) := by
  obtain ⟨Z_equiv, -, tower_self_domination, -⟩ := (L.good j).G_up_n_properties h hj
  have := le_variance_inequality (ϱ := 1) Z_equiv (by simpa only [one_smul] using tower_self_domination) hE.1 (f := id) hE (hy.holds_operator_norm_indicator_properties hE)
    (approx_iff_eventwise.1 (instance_size_le_iff.1 le) E hE)
  rwa [zero_mul, sub_zero, Function.id_comp, up_squared_equals_j_times h L hj hE] at this
theorem power_congruence_up (i : Fin 2) (hj : j ≤ n) (hj' : j' ≤ n) (hi : j ≤ j' + i) :
    cone_pairing_decomposition.approx_condition_A ((p : ZMod (p ^ n)) ^ (i : ℕ)) ((L.G j).up n) ((L.G j').up n) := by
  rcases le_or_gt j j' with hle | hlt
  · simpa using (cone_pairing_decomposition.shifted_le_one_iff_le.2 (L.le_pow_two_mono h hle hj')).mul ((p : ZMod (p ^ n)) ^ (i : ℕ))
  · obtain rfl : i = 1 := by omega
    obtain rfl : j = j' + 1 := by omega
    obtain ⟨O, hG', -⟩ := L.step j'
    intro E E' hE
    simpa using lift_reduction_interpolation.lift_congruence_invariance h (L.good j') hj hG' hE
end One

section Two
variable (h : probabilistic_independence_bounds.sieve_parameter_conditions p η l) (h' : probabilistic_independence_bounds.sieve_parameter_conditions p η' l') (L : step_finite_decomposition D η l) (L' : step_finite_decomposition D η' l')
include h h'
theorem up_up_inner_product_bound (hj : j ≤ n) (hj' : j' ≤ n) (hE : uniform_random_variable E) :
    inner_product_form ((L.G j).up n E) ((L'.G j').up n E) ≤ (min j j' : ℕ) * inner_product_module_map_teichmuller p (interval_indicator_probabilistic_independence_bounds_2 η l) (interval_indicator_probabilistic_independence_bounds_2 η' l') := by
  obtain ⟨h_dense_subspace, H_dominates_image, step_bound_transfer⟩ := exists_good_approximant D hE
  rw [← pairing_shift_mixed (D := D) h.prime_bound hE (satisfies_probabilistic_independence_bounds_3 η l) (satisfies_probabilistic_independence_bounds_3 η' l') hj]
  exact (approximate_congruence_biconditional H_dominates_image (step_bound_transfer _ (low_mem_C (satisfies_probabilistic_independence_bounds_3 η l) j)) (step_bound_transfer _ (low_mem_C (satisfies_probabilistic_independence_bounds_3 η' l') j'))
    (up_low_relation h L hj hE) (up_low_relation h' L' hj' hE)).1
theorem up_inner_product_lower_bound_sub (sub : shift_join η' l' ⊆ shift_join η l) (hj : j ≤ j') (hj' : j' ≤ n) (hE : uniform_random_variable E) :
    j * eval_option_pl_u η' ≤ inner_product_form ((L'.G j).up n E) ((L.G j').up n E) := by
  have Z_equiv := fun i (hi : i ≤ n) => lift_reduction_interpolation.up_preserves_property_lift_interpolation_and_zmod_reduction_2 hi (L'.good i).Z_equiv
  have top := (lift_reduction_interpolation.up_preserves_property_lift_interpolation_and_zmod_reduction_2 hj' (L.good j').Z_equiv).eqv
  exact up_inner_product_lower_bound h' L' (hj.trans hj') hE top (Le.trans (Z_equiv j (hj.trans hj')).eqv (Z_equiv j' hj') top
    (L'.le_pow_two_mono h' hj hj') (lift_reduction_interpolation.le_pow_two_mono hj' (norm_add_le_of_le_padic_norm_bounds_and_embeddings h h' sub L L' j')))
end Two

omit [Fact p.Prime] in
theorem lo_positive_row_ops_weighted_comb (h : probabilistic_independence_bounds.sieve_parameter_conditions p η l) : 0 < lo η l := mul_pos (by linarith [h.q_times_H1_times_exp_le_H1_pi]) (by linarith [h.eta_lt_quarter])
omit [Fact p.Prime] in
theorem lo_lt (h : probabilistic_independence_bounds.sieve_parameter_conditions p η l) : lo η l < hi_embedding η l := by rw [lo, hi_embedding]; nlinarith [h.eta_pos, h.q_times_H1_times_exp_le_H1_pi]
omit [Fact p.Prime] in
theorem ratio_bound_lo (h : probabilistic_independence_bounds.sieve_parameter_conditions p η l) : 5 * hi_embedding η l < 6 * lo η l := by rw [lo, hi_embedding]; nlinarith [h.eta_lt_quarter, h.q_times_H1_times_exp_le_H1_pi]
omit [Fact p.Prime] in
theorem log_formula_truncated_gauge_approximation (h : probabilistic_independence_bounds.sieve_parameter_conditions p η l) : eval_option_pl_u η = Real.log (hi_embedding η l) - Real.log (lo η l) := by
  have relative_measure_of_cell_submodule : l ≠ 0 := ne_of_gt (by linarith [h.q_times_H1_times_exp_le_H1_pi])
  rw [← Real.log_div ((lo_positive_row_ops_weighted_comb h).trans (lo_lt h)).ne' (lo_positive_row_ops_weighted_comb h).ne', lo, hi_embedding, mul_div_mul_left _ _ relative_measure_of_cell_submodule, eval_option_pl_u]

omit [Fact p.Prime] in
theorem product_indicator (η l η' l' μ : ℝ) : (interval_indicator_probabilistic_independence_bounds_2 η l μ * interval_indicator_probabilistic_independence_bounds_2 η' l' μ : ℝ) =
    (Set.Ioo (max (lo η l) (lo η' l')) (min (hi_embedding η l) (hi_embedding η' l'))).indicator 1 μ := by
  rw [← Set.Ioo_inter_Ioo, Set.inter_indicator_one]
  by_cases a : μ ∈ shift_join η l <;> by_cases b : μ ∈ shift_join η' l' <;> simp [interval_indicator_probabilistic_independence_bounds_2, a, b, ← shift_join.eq_1]
theorem pairing_zero_when_min_le_max (h : min (hi_embedding η l) (hi_embedding η' l') ≤ max (lo η l) (lo η' l')) :
    inner_product_module_map_teichmuller p (interval_indicator_probabilistic_independence_bounds_2 η l) (interval_indicator_probabilistic_independence_bounds_2 η' l') = 0 := by
  simp [inner_product_module_map_teichmuller, product_indicator, Set.Ioo_eq_empty h.not_gt]
theorem pairing_equals_value_when_extremal (h : probabilistic_independence_bounds.sieve_parameter_conditions p η'' l'') (a : lo η'' l'' = max (lo η l) (lo η' l'))
    (b : hi_embedding η'' l'' = min (hi_embedding η l) (hi_embedding η' l')) : inner_product_module_map_teichmuller p (interval_indicator_probabilistic_independence_bounds_2 η l) (interval_indicator_probabilistic_independence_bounds_2 η' l') = eval_option_pl_u η'' := by
  rw [← h.first_three_moments.1, inner_product_module_map_teichmuller]
  refine integral_congr_ae (.of_forall fun μ => ?_)
  simp only [product_indicator, ← a, ← b]
  by_cases c : μ ∈ shift_join η'' l'' <;> simp [interval_indicator_probabilistic_independence_bounds_2, c, ← shift_join.eq_1]

theorem up_decomposition_additive (h : probabilistic_independence_bounds.sieve_parameter_conditions p η l) (h' : probabilistic_independence_bounds.sieve_parameter_conditions p η' l') (h'' : probabilistic_independence_bounds.sieve_parameter_conditions p η'' l'') (L : step_finite_decomposition D η l)
    (L' : step_finite_decomposition D η' l') (L'' : step_finite_decomposition D η'' l'') (a : lo η' l' = lo η l) (b : hi_embedding η' l' = lo η'' l'')
    (c : hi_embedding η'' l'' = hi_embedding η l) (hj : j ≤ n) (hE : uniform_random_variable E) :
    (L.G j).up n E = (L'.G j).up n E ⊞₂ (L''.G j).up n E := by
  have sub' : shift_join η' l' ⊆ shift_join η l := Set.Ioo_subset_Ioo a.ge (by rw [b, ← c]; exact (lo_lt h'').le)
  have h_shift_join_subset : shift_join η'' l'' ⊆ shift_join η l := Set.Ioo_subset_Ioo (by rw [← a, ← b]; exact (lo_lt h').le) c.le
  have h₁ := up_inner_product_lower_bound_sub h h' L L' sub' le_rfl hj hE
  have h₂ := up_inner_product_lower_bound_sub h h'' L L'' h_shift_join_subset le_rfl hj hE
  have h₃ := up_up_inner_product_bound h' h'' L' L'' hj hj hE
  rw [pairing_zero_when_min_le_max ((min_le_left _ _).trans (b.le.trans (le_max_right _ _))), mul_zero] at h₃
  have h₄ := inner_add_le_right ((L.G j).up n E) ((L'.G j).up n E) ((L''.G j).up n E)
  have add : eval_option_pl_u η = eval_option_pl_u η' + eval_option_pl_u η'' := by rw [log_formula_truncated_gauge_approximation h, log_formula_truncated_gauge_approximation h', log_formula_truncated_gauge_approximation h'', a, b, c]; ring
  refine dist_eq_zero.1 (pow_eq_zero_iff two_ne_zero |>.1 (le_antisymm ?_ (sq_nonneg _)))
  rw [dist_sq_formula_geodesic_square_embedding, norm_add_sq_x, up_squared_equals_j_times h L hj hE, up_squared_equals_j_times h' L' hj hE, up_squared_equals_j_times h'' L'' hj hE, add]
  rw [dist_symm_normed_cone_structure] at h₁ h₂
  linarith

variable (D) in
theorem exists_subinterval_with_given_endpoints (h : probabilistic_independence_bounds.sieve_parameter_conditions p η l) (hI : shift_join η l ⊆ support_interval p) {a b : ℝ} (ha : lo η l ≤ a) (hab : a < b)
    (hb : b ≤ hi_embedding η l) : ∃ η' l', probabilistic_independence_bounds.sieve_parameter_conditions p η' l' ∧ lo η' l' = a ∧ hi_embedding η' l' = b ∧ Nonempty (step_finite_decomposition D η' l') := by
  obtain ⟨h₁, h₂⟩ := (Set.Ioo_subset_Ioo_iff (lo_lt h)).1 hI
  obtain ⟨η', l', h', e₁, e₂⟩ := existence_interval_partition h.prime_bound (h₁.trans ha) hab (hb.trans h₂) (by linarith [ratio_bound_lo h])
  exact ⟨η', l', h', e₁, e₂, sorted_enumeration_exists h'⟩

def equiv_structure (L' : step_finite_decomposition D η' l') (L : step_finite_decomposition D η l) : Prop :=
  ∀ ⦃n j : ℕ⦄, j ≤ n → ∀ ⦃E : product_finite_type → ZMod (p ^ n)⦄, uniform_random_variable E → ∀ ⦃u : W.M.F⦄, stabilizer_of_fixed_point E u →
    inner_product_form u ((L'.G j).up n E) ≤ inner_product_form u ((L.G j).up n E)

theorem domination_under_interval_split (h : probabilistic_independence_bounds.sieve_parameter_conditions p η l) (h' : probabilistic_independence_bounds.sieve_parameter_conditions p η' l') (h'' : probabilistic_independence_bounds.sieve_parameter_conditions p η'' l'') (L : step_finite_decomposition D η l)
    (L' : step_finite_decomposition D η' l') (L'' : step_finite_decomposition D η'' l'') (a : lo η' l' = lo η l) (b : hi_embedding η' l' = lo η'' l'')
    (c : hi_embedding η'' l'' = hi_embedding η l) : equiv_structure L' L ∧ equiv_structure L'' L := by
  constructor <;> intro n j hj E hE u hu <;> rw [up_decomposition_additive h h' h'' L L' L'' a b c hj hE] <;>
    refine le_trans ?_ (inner_add_le_right _ _ _)
  · exact le_add_of_nonneg_right (dist_symm_normed_cone_structure u _ ▸ nonneg_pairing_G_j h'' L'' hj hE hu)
  · exact le_add_of_nonneg_left (dist_symm_normed_cone_structure u _ ▸ nonneg_pairing_G_j h' L' hj hE hu)

theorem infimum_of_antitone_family_exists (h : probabilistic_independence_bounds.sieve_parameter_conditions p η l) (hI : shift_join η l ⊆ support_interval p) (L : step_finite_decomposition D η l) {a : ℝ} (ha : lo η l ≤ a)
    (hb : a < hi_embedding η l) :
    ∃ η' l', probabilistic_independence_bounds.sieve_parameter_conditions p η' l' ∧ lo η' l' = a ∧ hi_embedding η' l' = hi_embedding η l ∧ ∃ L' : step_finite_decomposition D η' l', equiv_structure L' L := by
  rcases ha.eq_or_lt with e | lt
  · exact ⟨η, l, h, e, rfl, L, fun _ _ _ _ _ _ _ => le_rfl⟩
  · obtain ⟨η₁, l₁, h₁, a₁, b₁, ⟨L₁⟩⟩ := exists_subinterval_with_given_endpoints D h hI le_rfl lt hb.le
    obtain ⟨η₂, l₂, h₂, a₂, b₂, ⟨L₂⟩⟩ := exists_subinterval_with_given_endpoints D h hI ha hb le_rfl
    exact ⟨η₂, l₂, h₂, a₂, b₂, L₂, (domination_under_interval_split h h₁ h₂ L L₁ L₂ a₁ (b₁.trans a₂.symm) b₂).2⟩
theorem exists_dominating_subinterval_upper (h : probabilistic_independence_bounds.sieve_parameter_conditions p η l) (hI : shift_join η l ⊆ support_interval p) (L : step_finite_decomposition D η l) {b : ℝ} (ha : lo η l < b)
    (hb : b ≤ hi_embedding η l) :
    ∃ η' l', probabilistic_independence_bounds.sieve_parameter_conditions p η' l' ∧ lo η' l' = lo η l ∧ hi_embedding η' l' = b ∧ ∃ L' : step_finite_decomposition D η' l', equiv_structure L' L := by
  rcases hb.eq_or_lt with e | lt
  · exact ⟨η, l, h, rfl, e.symm, L, fun _ _ _ _ _ _ _ => le_rfl⟩
  · obtain ⟨η₁, l₁, h₁, a₁, b₁, ⟨L₁⟩⟩ := exists_subinterval_with_given_endpoints D h hI le_rfl ha hb
    obtain ⟨η₂, l₂, h₂, a₂, b₂, ⟨L₂⟩⟩ := exists_subinterval_with_given_endpoints D h hI ha.le lt le_rfl
    exact ⟨η₁, l₁, h₁, a₁, b₁, L₁, (domination_under_interval_split h h₁ h₂ L L₁ L₂ a₁ (b₁.trans a₂.symm) b₂).1⟩

theorem pairing_lower_bound_on_witt_coefficient (h : probabilistic_independence_bounds.sieve_parameter_conditions p η l) (h' : probabilistic_independence_bounds.sieve_parameter_conditions p η' l') (hI : shift_join η l ⊆ support_interval p) (L : step_finite_decomposition D η l)
    (L' : step_finite_decomposition D η' l') (hj : j ≤ j') (hj' : j' ≤ n) (hE : uniform_random_variable E) :
    j * inner_product_module_map_teichmuller p (interval_indicator_probabilistic_independence_bounds_2 η l) (interval_indicator_probabilistic_independence_bounds_2 η' l') ≤ inner_product_form ((L.G j).up n E) ((L'.G j').up n E) := by
  have fix := (lift_reduction_interpolation.up_preserves_property_lift_interpolation_and_zmod_reduction_2 hj' (L'.good j').Z_equiv).eqv.holds_operator_norm_indicator_properties hE
  rcases le_or_gt (min (hi_embedding η l) (hi_embedding η' l')) (max (lo η l) (lo η' l')) with implies_period_matrix_proportionality | lt
  · rw [pairing_zero_when_min_le_max implies_period_matrix_proportionality, mul_zero]
    exact nonneg_pairing_G_j h L (hj.trans hj') hE fix
  obtain ⟨η₁, l₁, h₁, a₁, b₁, L₁, h_infimum_bound_2⟩ := infimum_of_antitone_family_exists h hI L (le_max_left _ (lo η' l'))
    (lt.trans_le (min_le_left _ _))
  have hI₁ : shift_join η₁ l₁ ⊆ support_interval p := (Set.Ioo_subset_Ioo (a₁ ▸ le_max_left _ _) b₁.le).trans hI
  obtain ⟨η₂, l₂, h₂, a₂, b₂, L₂, dominating_subinterval⟩ := exists_dominating_subinterval_upper h₁ hI₁ L₁ (a₁ ▸ lt) (b₁ ▸ min_le_left _ _)
  have sub : shift_join η₂ l₂ ⊆ shift_join η' l' :=
    Set.Ioo_subset_Ioo (by rw [a₂, a₁]; exact le_max_right _ _) (b₂ ▸ min_le_right _ _)
  rw [pairing_equals_value_when_extremal h₂ (a₂.trans a₁) b₂, dist_symm_normed_cone_structure]
  exact ((up_inner_product_lower_bound_sub h' h₂ L' L₂ sub hj hj' hE).trans_eq (dist_symm_normed_cone_structure _ _)).trans
    ((dominating_subinterval (hj.trans hj') hE fix).trans (h_infimum_bound_2 (hj.trans hj') hE fix))

omit [W.IsDense] in
theorem symmetric_measure_interpolation_bounds (γ γ' : ℝ → ℝ≥0) : inner_product_module_map_teichmuller p γ γ' = inner_product_module_map_teichmuller p γ' γ := by simp only [inner_product_module_map_teichmuller, mul_comm]

theorem pairing_G_formula (h : probabilistic_independence_bounds.sieve_parameter_conditions p η l) (h' : probabilistic_independence_bounds.sieve_parameter_conditions p η' l') (hI : shift_join η l ⊆ support_interval p) (hI' : shift_join η' l' ⊆ support_interval p)
    (L : step_finite_decomposition D η l) (L' : step_finite_decomposition D η' l') (hj : j ≤ n) (hj' : j' ≤ n) (hE : uniform_random_variable E) :
    inner_product_form ((L.G j).up n E) ((L'.G j').up n E) = (min j j' : ℕ) * inner_product_module_map_teichmuller p (interval_indicator_probabilistic_independence_bounds_2 η l) (interval_indicator_probabilistic_independence_bounds_2 η' l') := by
  refine le_antisymm (up_up_inner_product_bound h h' L L' hj hj' hE) ?_
  rcases le_total j j' with le | le
  · rw [min_eq_left le]
    exact pairing_lower_bound_on_witt_coefficient h h' hI L L' le hj' hE
  · rw [min_eq_right le, symmetric_measure_interpolation_bounds, dist_symm_normed_cone_structure]
    exact pairing_lower_bound_on_witt_coefficient h' h hI' L' L le hj hE

end entropy_decomposition_determinant.module_map_teichmuller.cone_approximation_limits
