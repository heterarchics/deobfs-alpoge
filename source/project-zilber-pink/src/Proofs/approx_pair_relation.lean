module

public import Proofs.submodule_separating_family
public import Proofs.riemann_sum_norm_bounds

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace entropy_decomposition_determinant.probabilistic_independence_bounds
open normed_smul_metric_space katet_metric_space
open matrix_step_filtration_foundations
variable {K : Type} [Field K] {M N : finite_strict_complete_distance.{0} K}

structure approx_pair_structure_probabilistic_independence_bounds (n n' : M.F) (κ : ℝ≥0) (θ : ℝ) (R : ℕ) (c : matrix_step_filtration_foundations.pair_with_step_bound M) : Prop where
  weight_inverse_exists : step_function_structure_entropy_decomposition_determinant.is_orthogonal_pair n n'
  range : c.R = R
  z : c.z = trunc_id_of_bounded R ((κ • n).translate_step θ)
  preserves_distinguished : ∀ S, step_function_structure_entropy_decomposition_determinant.is_orthogonal_at_level n n' S → step_function_structure_entropy_decomposition_determinant.is_orthogonal_at_level c.z c.z' S
theorem exists_approx_pair {n n' : M.F} (h : step_function_structure_entropy_decomposition_determinant.is_orthogonal_pair n n') {κ : ℝ≥0} (hκ : κ ≠ 0) (θ : ℝ) (R : ℕ) :
    ∃ c, approx_pair_structure_probabilistic_independence_bounds n n' κ θ R c := by
  obtain ⟨c, hR, hz, hk⟩ := exists_C h (inv_ne_zero hκ) θ R
  exact ⟨c, h, hR, by rw [hz, inv_inv], hk⟩
theorem prime_power_approx_pair (p : ℕ) [Fact p.Prime] {n n' : M.F} (h : step_function_structure_entropy_decomposition_determinant.is_orthogonal_pair n n') (j : ℕ) (θ : ℝ)
    (ϱ : ℕ) : approx_pair_structure_probabilistic_independence_bounds n n' ((p : ℝ≥0) ^ j) θ (ϱ * p ^ j) (choose_valuation_data p h j θ ϱ) := by
  obtain ⟨hR, hz, hk⟩ := (exists_C h (inverse_power_nonzero_probabilistic_independence_bounds_3 p j) θ (ϱ * p ^ j)).choose_spec
  exact ⟨h, hR, hz.trans (by rw [inv_inv]), hk⟩
theorem approx_pair_commutes_with_map (f : M.Sub Unit →o N.Sub Unit) (boolean_component_weight ht) (R : ℕ) (κ : ℝ≥0) (θ : ℝ)
    (n : M.F) : step_function_structure_entropy_decomposition_determinant.map_step_function f boolean_component_weight ht (trunc_id_of_bounded R ((κ • n).translate_step θ)) =
      trunc_id_of_bounded R ((κ • step_function_structure_entropy_decomposition_determinant.map_step_function f boolean_component_weight ht n).translate_step θ) := by
  rw [trunc_id_of_bounded, trunc_id_of_bounded, ← step_function_structure_entropy_decomposition_determinant.map_smul_orthogonal_pair_lattice_steps]
  ext a
  simp only [step_function_structure_entropy_decomposition_determinant.map_step_eq_apply, step_function_structure_entropy_decomposition_determinant.ceil_shift_step_eq, step_function_structure_entropy_decomposition_determinant.restrict_step_eq_ite, step_function_structure_entropy_decomposition_determinant.shift_step_eq_translate, apply_ite f, ht,
    step_function_structure_entropy_decomposition_determinant.f_maps_bot_to_bot_orthogonal_pair_lattice_steps f boolean_component_weight]
namespace approx_pair_structure_probabilistic_independence_bounds
variable {n n' : M.F} {κ : ℝ≥0} {θ : ℝ} {R : ℕ} {c : matrix_step_filtration_foundations.pair_with_step_bound M} (h : approx_pair_structure_probabilistic_independence_bounds n n' κ θ R c)
include h
theorem transitive_via {x} (hx : step_function_structure_entropy_decomposition_determinant.good_matrix_predicate n n' x) : step_function_structure_entropy_decomposition_determinant.good_matrix_predicate c.z c.z' x := fun a => h.preserves_distinguished _ (hx a)
theorem phi_from_scaled : step_function_structure_entropy_decomposition_determinant.good_matrix_predicate n n' c.z ∧ step_function_structure_entropy_decomposition_determinant.good_matrix_predicate n n' c.z' :=
  h.weight_inverse_exists.equivalence_respects_pairing c.weight_inverse_exists (h.transitive_via h.weight_inverse_exists.mirror_point_n) (h.transitive_via h.weight_inverse_exists.between_self)
theorem approx_pair_relation_transfer {u u'} (hu : step_function_structure_entropy_decomposition_determinant.is_orthogonal_pair u u') (h₁ : step_function_structure_entropy_decomposition_determinant.good_matrix_predicate u u' n) (h₂ : step_function_structure_entropy_decomposition_determinant.good_matrix_predicate u u' n') :
    step_function_structure_entropy_decomposition_determinant.good_matrix_predicate u u' c.z ∧ step_function_structure_entropy_decomposition_determinant.good_matrix_predicate u u' c.z' :=
  (fun k => hu.equivalence_respects_pairing c.weight_inverse_exists (h.transitive_via k.1) (h.transitive_via k.2)) (h.weight_inverse_exists.equivalence_respects_pairing hu h₁ h₂)
theorem approx_pair_z_prime_unique {y} (hy : step_function_structure_entropy_decomposition_determinant.is_orthogonal_pair c.z y) (hk : step_function_structure_entropy_decomposition_determinant.good_matrix_predicate n n' y) : c.z' = y :=
  (c.weight_inverse_exists.disjoint_unique_complement hy (h.transitive_via hk)).symm
theorem approx_pair_step_trichotomy (hκ : κ ≠ 0) (a : ℝ) :
    c.z.step a = ⊤ ∨ c.z.step a = ⊥ ∨ ∃ b, c.z.step a = n.step b := by
  rw [h.z, trunc_id_of_bounded, step_function_structure_entropy_decomposition_determinant.ceil_shift_step_eq, step_function_structure_entropy_decomposition_determinant.restrict_step_eq_ite]
  split_ifs
  exacts [Or.inl rfl, Or.inr (Or.inr ⟨_, by rw [step_function_structure_entropy_decomposition_determinant.shift_step_eq_translate, step_function_structure_entropy_decomposition_determinant.smul_step_eq_apply hκ]⟩),
    Or.inr (Or.inl rfl)]
theorem limit_is_lipschitz (hM : M.lift_sum_formula = 1) (hκ : κ ≠ 0) (hθ : |θ| ≤ 1) {ϱ : ℝ≥0} (hR : (R : ℝ≥0) = κ * ϱ) :
    dist (κ⁻¹ • c.z) n ≤ dist n (n.is_rat_trunc ϱ) + 2 / κ ∧
      dist (κ⁻¹ • c.z') n' ≤ dist n (n.is_rat_trunc ϱ) + 2 / κ := by
  have hm : entropy_decomposition_determinant.lift_sum_formula (M.Sub Unit) = 1 := hM
  have hκ' : (0 : ℝ) < κ := NNReal.coe_pos.2 (pos_iff_ne_zero.2 hκ)
  have r : dist c.z (((κ • n).translate_step θ).is_rat_trunc R) ≤ 1 := by
    have := step_function_structure_entropy_decomposition_determinant.approx_point_within_delta (θ := 0) one_pos (((κ • n).translate_step θ).is_rat_trunc R)
    rwa [hm, Real.sqrt_one, mul_one, dist_comm, ← trunc_id_of_bounded, ← h.z] at this
  have hc : (κ • n).is_rat_trunc R = κ • n.is_rat_trunc ϱ := by rw [hR, step_function_structure_entropy_decomposition_determinant.smul_commute_orthogonal_pair_lattice_steps_3 hκ]
  have l := (step_function_structure_entropy_decomposition_determinant.clamp_operator_lipschitz (L := M.Sub Unit) R).dist_le_mul ((κ • n).translate_step θ) (κ • n)
  have t := dist_triangle4 c.z (((κ • n).translate_step θ).is_rat_trunc R) ((κ • n).is_rat_trunc R) (κ • n)
  rw [NNReal.coe_one, one_mul, step_function_structure_entropy_decomposition_determinant.dist_translate_eq_abs_orthogonal_pair_lattice_steps_3 hm, hc] at l
  rw [hc, normed_smul_metric_space.dist_smul_nnreal] at t
  refine ⟨?_, ((c.weight_inverse_exists.smul κ⁻¹).dist_low_eq_up h.weight_inverse_exists (h.weight_inverse_exists.mirror_smul_x h.phi_from_scaled.2 κ⁻¹)
    fun a => (h.transitive_via h.weight_inverse_exists.mirror_point_n a).smul κ⁻¹).trans_le ?_⟩
  all_goals
    rw [← inv_smul_smul₀ hκ n, normed_smul_metric_space.dist_smul_nnreal, inv_smul_smul₀ hκ n, NNReal.coe_inv,
      ← div_eq_inv_mul, div_le_iff₀ hκ', add_mul, div_mul_cancel₀ _ hκ'.ne']
    have := t.trans (add_le_add_left (add_le_add r (l.trans hθ)) _)
    rw [dist_comm (n.is_rat_trunc ϱ) n] at this
    linarith
end approx_pair_structure_probabilistic_independence_bounds

section section_name_69
variable (e : matrix_step_filtration_foundations.pair_with_step_bound M) {x : ℤ → M.F} {R : ℕ}
private theorem exists_approx_with_step_agreement (hx : ∀ m, is_step_function_matrix_step_filtration_foundations (x m) R) : ∃ y : M.F, is_step_function_matrix_step_filtration_foundations y R ∧
    step_function_structure_entropy_decomposition_determinant.good_matrix_predicate e.z e.z' y ∧ ∀ m t, y.step t ⊓ span_power e m = (x m).step t ⊓ span_power e m := by
  set s : ℝ → M.Sub Unit := fun a => (height_range_card e).sup fun m => span_power e m ⊓ (x m).step a
  have h_val_eq_step : ∀ a, val (s a) = ∑ m ∈ height_range_card e, val (span_power e m ⊓ (x m).step a) :=
    fun a => sup_val_eq_sum _ fun _ => inf_le_left
  have top : ∀ a ≤ -(R : ℝ), s a = ⊤ := fun a ha => (Finset.sup_congr rfl fun m _ => by
    rw [top_unique ((hx m).2.1.ge.trans ((x m).anti ha)), inf_top_eq]).trans (atoms_cover_top e)
  have bot : ∀ a ≥ (R : ℝ) + 1, s a = ⊥ := fun a ha => (Finset.sup_eq_bot_iff _ _).2 fun m _ =>
    le_bot_iff.1 (inf_le_right.trans (((x m).anti ha).trans (hx m).2.2.le))
  have int : ∀ a, s a = s (⌈a⌉ : ℤ) := fun a => Finset.sup_congr rfl fun m _ => by
    rw [(hx m).1 a]
  refine ⟨step_function_structure_entropy_decomposition_determinant.of_exists_and_bound s (step_function_structure_entropy_decomposition_determinant.antitone_decomposition_criterion (fun j : height_range_card e => x j)
    (fun a b hab => Finset.sup_mono_fun fun m _ => inf_le_inf_left _ ((x m).anti hab))
    (fun a b hab => ?_) (fun a => ?_) (fun a => ?_)), ⟨int, top _ le_rfl, bot _ le_rfl⟩,
    fun a => sup_is_supported (height_range_card e) fun m => inf_le_left, fun m t => ?_⟩
  · simp only [Finset.sum_coe_sort (height_range_card e) fun m => val ((x m).step a) - val ((x m).step b)]
    rw [h_val_eq_step, h_val_eq_step, ← Finset.sum_sub_distrib]
    exact Finset.sum_le_sum fun m _ => valued_lattice.inf_val_difference_bound _ ((x m).anti hab)
  · simp only [Finset.sum_coe_sort (height_range_card e) fun m => val ((x m).step a)]
    rw [h_val_eq_step]
    exact Finset.sum_le_sum fun m _ => valued_lattice.val_monotone_orthogonal_pair_lattice_steps_3 inf_le_right
  · have := Finset.sum_le_sum fun m (_ : m ∈ height_range_card e) =>
      valued_lattice.inf_val_difference_bound (span_power e m) (le_top : (x m).step a ≤ ⊤)
    rw [Finset.sum_sub_distrib, ← h_val_eq_step] at this
    simp only [inf_top_eq] at this
    rw [← sup_val_eq_sum _ fun _ => le_rfl, atoms_cover_top] at this
    simp only [Finset.sum_coe_sort (height_range_card e) fun m => lift_sum_formula (M.Sub Unit) - val ((x m).step a)]
    exact this
  · rw [sup_infimum_intersection (height_range_card e) (A := fun m => span_power e m ⊓ (x m).step t) (fun m => inf_le_left)]
    split_ifs with hm
    · exact inf_comm _ _
    · rw [proj_eq_bot_outside_support hm, inf_bot_eq]
theorem exists_glued_approx_family (cs : ℤ → matrix_step_filtration_foundations.pair_with_step_bound M) (hR : ∀ m, (cs m).R ≤ R)
    (hk : ∀ m, step_function_structure_entropy_decomposition_determinant.good_matrix_predicate e.z e.z' (cs m).z ∧ step_function_structure_entropy_decomposition_determinant.good_matrix_predicate e.z e.z' (cs m).z') :
    ∃ c, compatible_triple e c cs := by
  obtain ⟨y, hy, period_domain_implies_product_expansion, one_point_to_pair_snd⟩ := exists_approx_with_step_agreement e fun m => (cs m).int.mono (hR m)
  obtain ⟨y', -, ky', h_rpow_pos_2⟩ := exists_approx_with_step_agreement e fun m => (cs m).pair_snd_has_int_bound.mono (hR m)
  have weight_inverse_exists : step_function_structure_entropy_decomposition_determinant.is_orthogonal_pair y y' := by
    refine step_function_structure_entropy_decomposition_determinant.step_inf_bot_implies_disjoint (fun a b hab => ?_) ?_
    · refine eq_of_meets_eq_on_support (e.weight_inverse_exists.closed_under_sup_and_inf (period_domain_implies_product_expansion a) (ky' b)).2 (step_function_structure_entropy_decomposition_determinant.bottom_element_is_related _ _)
        fun m _ => ?_
      rw [bot_inf_eq, inf_inf_distrib_right, one_point_to_pair_snd, h_rpow_pos_2, ← inf_inf_distrib_right,
        (cs m).weight_inverse_exists.inf_step_distrib hab, bot_inf_eq]
    · rw [← step_function_structure_entropy_decomposition_determinant.eval_top_equals_norm, ← step_function_structure_entropy_decomposition_determinant.eval_top_equals_norm, eval_eq_sum_proj_evals e.weight_inverse_exists.disjoint_implies_top_le period_domain_implies_product_expansion,
        eval_eq_sum_proj_evals e.weight_inverse_exists.disjoint_implies_top_le ky', ← Finset.sum_add_distrib]
      refine (Finset.sum_eq_zero fun m _ => ?_).ge
      have derivation_vanishes_on_k0 := (cs m).weight_inverse_exists.equivalence_respects_pairing e.weight_inverse_exists (hk m).1 (hk m).2
      rw [top_inf_eq, eval_congruence_on_meets (one_point_to_pair_snd m), eval_congruence_on_meets (h_rpow_pos_2 m)]
      exact proj_in_interval (cs m).weight_inverse_exists derivation_vanishes_on_k0.1 derivation_vanishes_on_k0.2 m
  exact ⟨⟨y, y', R, weight_inverse_exists, hy⟩, ⟨period_domain_implies_product_expansion, ky'⟩, fun m t => ⟨one_point_to_pair_snd m t, h_rpow_pos_2 m t⟩⟩
end section_name_69
def approx_pair_shift_probabilistic_independence_bounds_3 (c : matrix_step_filtration_foundations.pair_with_step_bound M) (k : ℤ) : matrix_step_filtration_foundations.pair_with_step_bound M :=
  ⟨c.z.translate_step k, c.z'.translate_step (-k), c.R + k.natAbs, c.weight_inverse_exists.translate_step k, c.int.translate_step k⟩
theorem approx_pair_shift_preserves_relation {c : matrix_step_filtration_foundations.pair_with_step_bound M} {n n' : M.F}
    (h : step_function_structure_entropy_decomposition_determinant.good_matrix_predicate n n' c.z ∧ step_function_structure_entropy_decomposition_determinant.good_matrix_predicate n n' c.z') (k : ℤ) :
    step_function_structure_entropy_decomposition_determinant.good_matrix_predicate n n' (approx_pair_shift_probabilistic_independence_bounds_3 c k).z ∧ step_function_structure_entropy_decomposition_determinant.good_matrix_predicate n n' (approx_pair_shift_probabilistic_independence_bounds_3 c k).z' :=
  ⟨fun a => h.1 (a - k), fun a => h.2 (a - -k)⟩
end entropy_decomposition_determinant.probabilistic_independence_bounds
