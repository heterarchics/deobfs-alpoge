module

public import Proofs.staircase_indicator_bound
import Proofs.zeta_kernel_orthogonality
import Proofs.weighted_selector_bounds
import Proofs.staircase_indicator_identities

@[expose] public section

open Filter Topology Asymptotics MeasureTheory
open scoped NNReal BigOperators

namespace entropy_decomposition_determinant.measure_minkowski_constructions
open indicator_weight_kernel_identities

theorem staircase_interleave_condition {n : ℕ} (o : Fin n) (i : ℕ) : interleave_condition (staircase_indicator o (i + 1)) (staircase_indicator o i) := by
  have up : ∀ l, tag_of (staircase_indicator o (i + 1)) l ≤ tag_of (staircase_indicator o i) l + 1 := fun l => by
    rw [cumulative_sum_recurrence, to_stepFunction_add, indicator_coefficient_formula]
    split_ifs <;> simp
  refine fun l => ⟨?_, up l, ?_⟩
  · rw [cumulative_sum_recurrence, to_stepFunction_add]
    exact le_self_add
  · rcases lt_or_ge l o with h | h
    · have := tail_sum_recursion (staircase_indicator o i) ⟨l, by omega⟩
      rw [staircase_indicator, ite_eq_right (Fin.ne_of_lt h), ite_eq_left (Fin.lt_def.2 h), add_comm] at this
      exact (up (l + 1)).trans this.ge
    · rw [cumulative_sum_vanishes_beyond_o o _ (by omega)]
      exact zero_le

theorem monotone_in_time {n : ℕ} (o : Fin n) {t t' : ℝ≥0} (h : t ≤ t') (l : ℕ) : tag_of (indicator_at_index_measure_minkowski_constructions o t) l ≤ tag_of (indicator_at_index_measure_minkowski_constructions o t') l := by
  rw [indicator_coefficient_formula, indicator_coefficient_formula]
  split_ifs
  exacts [h, le_rfl]

namespace cone_framework
open ultrafilter_growth_data
variable {R : ultrafilter_growth_data} (W : cone_framework R) {σ : Type} [Fintype σ] {o : Fin R.n}

theorem scalar_mul_homogeneity_indexed_family_kernel {X z} (h : R.distribution_approximation X z) (s t : ℝ≥0) : W.single_index_element o (s * t) X = s • W.single_index_element o t X := by
  rw [single_index_element, single_index_element, ← W.K_smul (good_tuple_structure_truncated_gauge_approximation.is_good_family_intro h)]
  refine congrArg (W.K _) (funext fun p => ?_)
  simp [indicator_at_index_measure_minkowski_constructions]

theorem squared_norm_identity_indexed_family_kernel {X z} (h : R.distribution_approximation X z) (t : ℝ≥0) : norm_from_origin (W.single_index_element o t X) ^ 2 = t ^ 2 * ((o + 1) * W.κ) := by
  rw [normed_lattice_class.rep_norm_squared, single_index_element, W.K_inner_product_formula (good_tuple_structure_truncated_gauge_approximation.is_good_family_intro h), Fintype.sum_unique]
  simp only [mul_assoc, ← Finset.mul_sum, indicator_dot_product_indicator_weight_kernel_identities, min_self]
  ring

theorem norm_upper_bound_indexed_family_kernel {X z} (h : R.distribution_approximation X z) (t : ℝ≥0) : norm_from_origin (W.single_index_element o t X) ≤ t * √W.total_scale := by
  have hκ := W.kappa_pos.le
  have ho : ((o : ℕ) : ℝ) + 1 ≤ R.n := by exact_mod_cast o.2
  refine abs_le_of_sq_le_sq' ?_ (by positivity) |>.2
  rw [W.squared_norm_identity_indexed_family_kernel h, mul_pow, Real.sq_sqrt (by unfold total_scale; positivity), total_scale]
  gcongr

theorem in_range_of_K {Z : σ → indexed_integer_family_abbrev} (h : good_tuple_structure_truncated_gauge_approximation R Z) (t : ℝ≥0) (α : σ) : W.single_index_element o t (Z α) ∈ Set.range (W.K Z) := by
  classical
  exact ⟨_, W.kernel_single_coordinate_decompose h α (indicator_at_index_measure_minkowski_constructions o t)⟩

theorem K_decomposition_orthogonality_indexed_family_kernel_2 [DecidableEq σ] {Z : σ → indexed_integer_family_abbrev} (h : good_tuple_structure_truncated_gauge_approximation R Z) (a : σ × Fin R.n → ℝ≥0) (α : σ) {t : ℝ≥0}
    (ha : ∀ j, a (α, j) = indicator_at_index_measure_minkowski_constructions o t j) :
    W.K Z a = W.single_index_element o t (Z α) ⊞ W.K Z (fun p => if p.1 = α then 0 else a p) ∧
      inner_product_form (W.single_index_element o t (Z α)) (W.K Z fun p => if p.1 = α then 0 else a p) = 0 := by
  have split : a = (fun p => if p.1 = α then indicator_at_index_measure_minkowski_constructions o t p.2 else 0) + fun p => if p.1 = α then 0 else a p := by
    funext ⟨β, j⟩
    by_cases hβ : β = α <;> simp [hβ, ha]
  rw [single_index_element, ← W.kernel_single_coordinate_decompose h α (indicator_at_index_measure_minkowski_constructions o t), ← W.K_additive h, ← split, W.K_inner_product_formula h]
  refine ⟨rfl, Finset.sum_eq_zero fun β _ => ?_⟩
  by_cases hβ : β = α <;> simp [hβ]

private theorem pair_distance_bound {X Y : indexed_integer_family_abbrev} {x y} (h : R.indexed_family_independence ![X, Y] ![x, y]) (r : ℕ) :
    dist (W.K ![X, Y] (weight_pair_def (staircase_indicator o) r)) (W.single_index_element o r X) ≤ (o : ℕ) * √W.total_scale := by
  have hF := good_tuple_structure_truncated_gauge_approximation.is_good_family_intro h
  have hζ : W.single_index_element o r X = W.K ![X, Y] fun p => indicator_at_index_measure_minkowski_constructions o (![r, 0] p.1 : ℕ) p.2 := by
    refine (W.kernel_single_coordinate_decompose hF 0 (indicator_at_index_measure_minkowski_constructions o r)).symm.trans (congrArg _ (funext fun ⟨α, j⟩ => ?_))
    fin_cases α <;> simp [indicator_at_index_measure_minkowski_constructions]
  have hκ := W.kappa_pos.le
  refine abs_le_of_sq_le_sq' ?_ (by positivity) |>.2
  rw [hζ, W.K_distance_formula hF, mul_pow, Real.sq_sqrt (by unfold total_scale; positivity)]
  simp only [weight_pair_def, ← mul_assoc, ← Finset.sum_mul]
  refine (mul_le_mul_of_nonneg_right (Finset.sum_le_sum fun α _ => double_sum_bound_indicator_weight_kernel_identities o _) hκ).trans_eq ?_
  rw [Fin.sum_univ_two, total_scale]
  ring

theorem perturbation_distance_bound_indexed_family_kernel {𝔭 : place_type_measure_minkowski_constructions} (h_intro_var_4 : 𝔭.valid_encoding_structure_conditional_midpoint_protocol R) {𝔖} (hc : W.range_isometry_property 𝔭 𝔖) {r z} (hr : 0 < r) (hl : W.chain_condition_indexed_family_kernel 𝔭 𝔖 r z)
    {Z Y : indexed_integer_family_abbrev} (h : R.indexed_family_independence ![Z, Y] ![z 0, z r]) :
    dist (W.ν 𝔭 (W.single_index_element o r Z)) (W.ν 𝔭 (W.single_index_element o r (Z + (𝔭.summand_weight ^ r) • Y))) ≤ 2 * (o : ℕ) * √W.total_scale := by
  obtain ⟨h', e⟩ := relation_preservation_under_scaling (staircase_interleave_condition o) h_intro_var_4 hc hr hl h
  have d := (W.lipschitz_2 𝔭 _ _ h_intro_var_4).trans (W.pair_distance_bound (o := o) h r)
  have d' := (W.lipschitz_2 𝔭 _ _ h_intro_var_4).trans (W.pair_distance_bound (o := o) h' r)
  rw [← e] at d'
  linarith [dist_triangle_left (W.ν 𝔭 (W.single_index_element o r Z)) (W.ν 𝔭 (W.single_index_element o r (Z + (𝔭.summand_weight ^ r) • Y)))
    (W.ν 𝔭 (W.K ![Z, Y] (weight_pair_def (staircase_indicator o) r)))]

theorem perturbation_distance_bound_refined {𝔭 : place_type_measure_minkowski_constructions} (h_intro_var_4 : 𝔭.valid_encoding_structure_conditional_midpoint_protocol R) {𝔖} (hc : W.range_isometry_property 𝔭 𝔖) {r z} (hl : W.chain_condition_indexed_family_kernel 𝔭 𝔖 r z) {Z Y : indexed_integer_family_abbrev}
    (morphism_evaluation_at_points : R.distribution_approximation Z (z 0)) (hY : ∀ i, Loc (Y i))
    (hi : R.negligible_vs_inverse_J fun i => total_variation_distance (well_typed_assignment.map fun ω => (Z i ω, Y i ω)) ((well_typed_assignment.map (Z i)).prod (well_typed_assignment.map (Y i))))
    (hb : R.equiv_structure Y fun i => Real.exp (z r i) / R.J i) :
    dist (W.ν 𝔭 (W.single_index_element o r Z)) (W.ν 𝔭 (W.single_index_element o r (Z + (𝔭.summand_weight ^ r) • Y))) ≤ 4 * (o : ℕ) * √W.total_scale := by
  have small : R.equiv_structure ((𝔭.summand_weight ^ r) • Y) fun i => 1 * Real.exp (z 0 i) / R.J i := by
    refine row_update_decay.decay_preserved_under_scalar_mult hb _ ?_
    filter_upwards [row_update_decay.iterated_exponential_decay_bound hl r le_rfl, entropy_asymptotic_bounds.J_eventually_positive] with i h left_kernel_of_one_minus_eps
    rw [Pi.pow_apply, abs_of_nonneg (by exact_mod_cast pow_nonneg (row_update_decay.weight_nonneg_row_update_decay 𝔭 i) r), one_mul, ← mul_div_assoc]
    exact div_le_div_of_nonneg_right (by exact_mod_cast h) left_kernel_of_one_minus_eps.le
  have hZ' : R.distribution_approximation (Z + (𝔭.summand_weight ^ r) • Y) (z 0) :=
    (perturbation_preserves_regularity morphism_evaluation_at_points (fun _ => hY) (locality_implies_relation (morphism_evaluation_at_points.1 ()) hY hi) (fun i y => (𝔭.summand_weight ^ r) i * y ()) ⟨1, small⟩).1
  rcases r.eq_zero_or_pos with rfl | hr
  · rw [Nat.cast_zero, ← zero_mul 0, W.scalar_mul_homogeneity_indexed_family_kernel morphism_evaluation_at_points, W.scalar_mul_homogeneity_indexed_family_kernel hZ', normed_lattice_class.zero_smul', normed_lattice_class.zero_smul', dist_self]
    positivity
  have l : ∀ α i, Loc (![Z, Y] α i) := fun α => by
    fin_cases α
    exacts [morphism_evaluation_at_points.1 (), hY]
  obtain ⟨T, hT, hind⟩ := exists_independent_single_family l (hl.1 r le_rfl).2
  have hTi := indep_fun_implies (R := R) (hT.1 ()) l hind
  obtain ⟨hT', h_perturbed⟩ := perturbation_preserves_regularity hT l hTi (fun _ x => x 1) ⟨1, by
    simp only [one_mul]
    exact hb⟩
  have c₁ : R.indexed_family_independence ![Z, T + Y] ![z 0, z r] :=
    relation_from_pairwise morphism_evaluation_at_points hT' (h_perturbed.comp (hT'.1 ()) l fun _ _ x => x 0)
  have c₂ : R.indexed_family_independence ![Z + (𝔭.summand_weight ^ r) • Y, T] ![z 0, z r] :=
    relation_from_pairwise hZ' hT (hTi.comp (hT.1 ()) l fun _ i x => x 0 + (𝔭.summand_weight ^ r) i * x 1)
  have d₁ := W.perturbation_distance_bound_indexed_family_kernel (o := o) h_intro_var_4 hc hr hl c₁
  have d₂ := W.perturbation_distance_bound_indexed_family_kernel (o := o) h_intro_var_4 hc hr hl c₂
  rw [smul_add, ← add_assoc, add_right_comm] at d₁
  linarith [dist_triangle_right (W.ν 𝔭 (W.single_index_element o r Z)) (W.ν 𝔭 (W.single_index_element o r (Z + (𝔭.summand_weight ^ r) • Y)))
    (W.ν 𝔭 (W.single_index_element o r (Z + (𝔭.summand_weight ^ r) • Y + (𝔭.summand_weight ^ r) • T)))]

theorem update_K_distance_squared_bound [DecidableEq σ] {𝔭 : place_type_measure_minkowski_constructions} (h_intro_var_4 : 𝔭.valid_encoding_structure_conditional_midpoint_protocol R) {𝔖} (hc : W.range_isometry_property 𝔭 𝔖) {Z : σ → indexed_integer_family_abbrev} {z}
    (hz : ∀ α, z α ∈ 𝔖) (α : σ) {Z' : indexed_integer_family_abbrev} (h : R.indexed_family_independence Z z) (h' : R.indexed_family_independence (Function.update Z α Z') z)
    (a : σ × Fin R.n → ℝ≥0) {t : ℝ≥0} (ha : ∀ j, a (α, j) = indicator_at_index_measure_minkowski_constructions o t j) {δ : ℝ}
    (hδ : dist (W.ν 𝔭 (W.single_index_element o t (Z α))) (W.ν 𝔭 (W.single_index_element o t Z')) ≤ δ) :
    dist (W.ν 𝔭 (W.K Z a)) (W.ν 𝔭 (W.K (Function.update Z α Z') a)) ^ 2 ≤ 8 * δ * norm_from_origin (W.K Z a) + 4 * δ ^ 2 := by
  have hF := good_tuple_structure_truncated_gauge_approximation.is_good_family_intro h
  have hF' := good_tuple_structure_truncated_gauge_approximation.is_good_family_intro h'
  set lower_step_map : σ × Fin R.n → ℝ≥0 := fun p => if p.1 = α then 0 else a p with h_prod_bound_2
  have T_r_determine_point : W.K (Function.update Z α Z') lower_step_map = W.K Z lower_step_map := W.kernel_well_defined_on_agreement hF' hF _ fun β ⟨j, hj⟩ =>
    Function.update_of_ne (fun e => hj (ite_eq_left e)) _ _
  obtain ⟨e, p⟩ := W.K_decomposition_orthogonality_indexed_family_kernel_2 hF a α ha
  obtain ⟨e', p'⟩ := W.K_decomposition_orthogonality_indexed_family_kernel_2 hF' a α ha
  rw [← h_prod_bound_2] at e p
  rw [← h_prod_bound_2, T_r_determine_point, Function.update_self] at e' p'
  have hcd : W.to_lex_ordering 𝔭 (W.K Z lower_step_map) (W.single_index_element o t (Z α)) = 0 := hc Z z h hz _ (W.in_range_of_K hF t α) _ ⟨lower_step_map, rfl⟩
  have h4 := inductive_step_and_zeta_orthogonality.distance_bound_shifted_pair W h_intro_var_4 (p.trans p'.symm).le hδ
  rw [hcd, mul_zero, add_zero, ← e, ← e'] at h4
  have hω : norm_from_origin (W.K Z lower_step_map) ≤ norm_from_origin (W.K Z a) := by
    refine abs_le_of_sq_le_sq' ?_ dist_nonneg |>.2
    rw [normed_lattice_class.rep_norm_squared (W.K Z a), e, normed_lattice_class.box_inner_product, p, ← normed_lattice_class.rep_norm_squared, ← normed_lattice_class.rep_norm_squared]
    linarith [sq_nonneg (norm_from_origin (W.single_index_element o t (Z α)))]
  have h0 : 0 ≤ δ := dist_nonneg.trans hδ
  refine h4.trans ?_
  gcongr

end cone_framework
end entropy_decomposition_determinant.measure_minkowski_constructions
