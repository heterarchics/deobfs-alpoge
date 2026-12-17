module

public import Proofs.indicator_offset_bounds
import Proofs.kernel_zeta_orthogonality
import Proofs.sparse_weight_truncation
import Proofs.indicator_sum_identities

@[expose] public section

open Filter Topology Asymptotics MeasureTheory
open scoped NNReal BigOperators

namespace entropy_decomposition_determinant.measure_minkowski_constructions
open indicator_weight_kernel_identities

theorem indicator_offset_interleave_condition {n : ℕ} (o : Fin n) (i : ℕ) : interleave_condition (indicator_offset o (i + 1)) (indicator_offset o i) :=
    fun l => by
  rw [cumulative_sum_recurrence, lp_to_step_additive, lp_to_step_additive, indicator_coefficient_formula, indicator_coefficient_formula]
  refine ⟨le_self_add, add_le_add le_rfl ?_, ?_⟩
  · split_ifs <;> simp
  split_ifs with h
  · have hn : l < n := by omega
    have hw : indicator_offset o i ⟨l, hn⟩ = 1 := by
      simp [indicator_offset, Fin.ext_iff, Fin.lt_def, show l ≠ (o : ℕ) by omega, show l < (o : ℕ) by omega]
    have := tail_sum_succ (indicator_offset o i) ⟨l, hn⟩
    rw [Fin.val_mk, hw] at this
    rw [this, add_comm]
  · rw [indicator_out_of_range_zero o i (by omega)]
    simp

theorem monotone_in_t_measure_minkowski_constructions {n : ℕ} (o : Fin n) {t t' : ℝ≥0} (h : t ≤ t') (l : ℕ) :
    tag_of (character_existence_on_fiber o t) l ≤ tag_of (character_existence_on_fiber o t') l := by
  rw [indicator_coefficient_formula, indicator_coefficient_formula]
  split_ifs
  exacts [h, le_rfl]

namespace cone_framework
open ultrafilter_growth_data
variable {R : ultrafilter_growth_data} (W : cone_framework R) {σ : Type} [Fintype σ] {o : Fin R.n}

theorem homogeneous_indexed_family_kernel {X z} (h : R.equidistribution_bound_probabilistic_independence_bounds X z) (s t : ℝ≥0) : W.make_X_from_offset o (s * t) X = s • W.make_X_from_offset o t X := by
  rw [make_X_from_offset, make_X_from_offset, ← W.kernel_smul (compatible_family_truncated_gauge_approximation.locally_orthogonal_of_pointwise h)]
  refine congrArg (W.K _) (funext fun p => ?_)
  simp only [character_existence_on_fiber, Pi.smul_apply, smul_eq_mul]
  split_ifs <;> simp

theorem squared_indexed_family_kernel {X z} (h : R.equidistribution_bound_probabilistic_independence_bounds X z) (t : ℝ≥0) :
    p_adic_norm_formula (W.make_X_from_offset o t X) ^ 2 = t ^ 2 * ((o + 1) * W.κ) := by
  rw [normed_lattice_class.norm_sq_of_G_eq_j_times_v, make_X_from_offset, W.kernel_inner_product_formula_indexed_family_kernel (compatible_family_truncated_gauge_approximation.locally_orthogonal_of_pointwise h), Fintype.sum_unique,
    Finset.sum_eq_single o (fun j _ hj => by simp [character_existence_on_fiber, hj]) (by simp),
    Finset.sum_eq_single o (fun j _ hj => by simp [character_existence_on_fiber, hj]) (by simp)]
  simp only [character_existence_on_fiber, ite_true, min_self]
  ring

theorem bound_indexed_family_kernel {X z} (h : R.equidistribution_bound_probabilistic_independence_bounds X z) (t : ℝ≥0) : p_adic_norm_formula (W.make_X_from_offset o t X) ≤ t * √W.total_scale := by
  have hz : 0 ≤ W.total_scale := mul_nonneg (Nat.cast_nonneg _) W.kappa_pos_2.le
  have ho : ((o : ℕ) : ℝ) + 1 ≤ R.n := by exact_mod_cast o.2
  refine (sq_le_sq₀ dist_nonneg (by positivity)).1 ?_
  rw [W.squared_indexed_family_kernel h, mul_pow, Real.sq_sqrt hz, total_scale]
  exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right ho W.kappa_pos_2.le) (sq_nonneg _)

theorem in_range_K {Z : σ → indexed_integer_family_abbrev} (h : compatible_family_truncated_gauge_approximation R Z) (t : ℝ≥0) (α : σ) :
    W.make_X_from_offset o t (Z α) ∈ Set.range (W.K Z) := by
  classical
  exact ⟨_, W.kernel_single_index_decompose h α (character_existence_on_fiber o t)⟩

theorem K_decomposition_orthogonality_indexed_family_kernel_3 [DecidableEq σ] {Z : σ → indexed_integer_family_abbrev} (h : compatible_family_truncated_gauge_approximation R Z) (a : σ × Fin R.n → ℝ≥0) (α : σ)
    {t : ℝ≥0} (ha : ∀ j, a (α, j) = character_existence_on_fiber o t j) :
    W.K Z a = W.make_X_from_offset o t (Z α) ⊞ W.K Z (fun p => if p.1 = α then 0 else a p) ∧
      fin_sum_inclusion (W.make_X_from_offset o t (Z α)) (W.K Z fun p => if p.1 = α then 0 else a p) = 0 := by
  have hs : W.make_X_from_offset o t (Z α) = W.K Z fun p => if p.1 = α then character_existence_on_fiber o t p.2 else 0 :=
    (W.kernel_single_index_decompose h α _).symm
  have hsum : a = (fun p => if p.1 = α then character_existence_on_fiber o t p.2 else 0) +
      fun p => if p.1 = α then 0 else a p := by
    funext ⟨β, j⟩
    by_cases hβ : β = α
    · subst hβ
      simp [ha]
    · simp [hβ]
  refine ⟨by rw [hs, ← W.kernel_additive h, ← hsum], ?_⟩
  rw [hs, W.kernel_inner_product_formula_indexed_family_kernel h]
  refine Finset.sum_eq_zero fun β _ => ?_
  by_cases hβ : β = α <;> simp [hβ]

private theorem dist_K_bound {X Y : indexed_integer_family_abbrev} {x y} (h : R.indexed_family_independence ![X, Y] ![x, y]) (r : ℕ) :
    dist (W.K ![X, Y] (weight_pair_def (indicator_offset o) r)) (W.make_X_from_offset o r X) ≤ (o : ℕ) * √W.total_scale := by
  have hF := compatible_family_truncated_gauge_approximation.locally_orthogonal_of_pointwise h
  have hs : W.make_X_from_offset o r X = W.K ![X, Y] fun p => if p.1 = 0 then character_existence_on_fiber o r p.2 else 0 :=
    (W.kernel_single_index_decompose hF 0 _).symm
  have hz : 0 ≤ W.total_scale := mul_nonneg (Nat.cast_nonneg _) W.kappa_pos_2.le
  have s0 : ∀ j, character_existence_on_fiber o ((0 : ℕ) : ℝ≥0) j = 0 := fun j => by simp [character_existence_on_fiber]
  have e0 := mul_le_mul_of_nonneg_right (double_sum_bounded_by_o_sq_n_div_two o r) W.kappa_pos_2.le
  have e1 := mul_le_mul_of_nonneg_right (double_sum_bounded_by_o_sq_n_div_two o 0) W.kappa_pos_2.le
  simp only [Finset.sum_mul, mul_assoc, s0, NNReal.coe_zero, sub_zero] at e0 e1
  refine (sq_le_sq₀ dist_nonneg (by positivity)).1 ?_
  rw [hs, W.kernel_distance_formula hF, Fin.sum_univ_two, mul_pow, Real.sq_sqrt hz, total_scale]
  simp only [weight_pair_def, Matrix.cons_val_zero, Matrix.cons_val_one, ite_true,
    Fin.one_eq_zero_iff, OfNat.ofNat_ne_one, ite_false, NNReal.coe_zero, sub_zero, Fin.isValue,
    mul_assoc]
  linarith

theorem dist_bound_single_perturbation {𝔭 : transcendental_witness} (h_intro_var_8 : 𝔭.base_change_data R) {𝔖} (hc : W.range_isometry_property 𝔭 𝔖) {r z} (hr : 0 < r)
    (hl : W.step_condition 𝔭 𝔖 r z) {Z Y : indexed_integer_family_abbrev} (h : R.indexed_family_independence ![Z, Y] ![z 0, z r]) :
    dist (W.ν 𝔭 (W.make_X_from_offset o r Z)) (W.ν 𝔭 (W.make_X_from_offset o r (Z + (𝔭.summand_weight ^ r) • Y))) ≤
      2 * (o : ℕ) * √W.total_scale := by
  obtain ⟨h', joint_condition_transfer⟩ := relation_preservation_under_scalar_shift (W := W) (indicator_offset_interleave_condition o) h_intro_var_8 hc hr hl h
  have d := (W.lipschitz_2 𝔭 _ _ h_intro_var_8).trans (W.dist_K_bound (o := o) h r)
  have d' := (W.lipschitz_2 𝔭 _ _ h_intro_var_8).trans (W.dist_K_bound (o := o) h' r)
  rw [← joint_condition_transfer] at d'
  exact (dist_triangle_left _ _ _).trans ((add_le_add d d').trans_eq (by ring))

theorem dist_bound_local_perturbation {𝔭 : transcendental_witness} (h_intro_var_8 : 𝔭.base_change_data R) {𝔖} (hc : W.range_isometry_property 𝔭 𝔖) {r z}
    (hl : W.step_condition 𝔭 𝔖 r z) {Z Y : indexed_integer_family_abbrev} (one_point_weighted_sum_probabilistic_independence_bounds : R.equidistribution_bound_probabilistic_independence_bounds Z (z 0)) (hY : ∀ i, Loc (Y i))
    (hi : R.negligible_vs_inverse_J fun i => trace_sequence (e7_structure.map fun ω => (Z i ω, Y i ω)) ((e7_structure.map (Z i)).prod (e7_structure.map (Y i))))
    (hb : R.morphism_structure Y fun i => Real.exp (z r i) / R.J i) :
    dist (W.ν 𝔭 (W.make_X_from_offset o r Z)) (W.ν 𝔭 (W.make_X_from_offset o r (Z + (𝔭.summand_weight ^ r) • Y))) ≤
      4 * (o : ℕ) * √W.total_scale := by
  have small : R.morphism_structure ((𝔭.summand_weight ^ r) • Y) fun i => 1 * Real.exp (z 0 i) / R.J i := by
    refine row_update_decay.bounded_scalar_preserves_relation hb _ ?_
    filter_upwards [row_update_decay.poly_times_exp_bounded hl r le_rfl, entropy_asymptotic_bounds.eventually_j_positive]
      with i hi left_kernel_of_one_minus_eps
    rw [Pi.pow_apply, abs_of_nonneg (by exact_mod_cast pow_nonneg (row_update_decay.sequence_nonneg_row_update_decay 𝔭 i) r),
      one_mul, ← mul_div_assoc]
    exact div_le_div_of_nonneg_right (by exact_mod_cast hi) left_kernel_of_one_minus_eps.le
  have hZ' : R.equidistribution_bound_probabilistic_independence_bounds (Z + (𝔭.summand_weight ^ r) • Y) (z 0) :=
    (add_function_preserves_regularity one_point_weighted_sum_probabilistic_independence_bounds (fun _ => hY) (independence_from_product_measure (one_point_weighted_sum_probabilistic_independence_bounds.1 ()) hY hi)
      (fun i y => (𝔭.summand_weight ^ r) i * y ()) ⟨1, small⟩).1
  rcases r.eq_zero_or_pos with rfl | hr
  · rw [Nat.cast_zero, ← zero_mul (1 : ℝ≥0), W.homogeneous_indexed_family_kernel one_point_weighted_sum_probabilistic_independence_bounds, W.homogeneous_indexed_family_kernel hZ', normed_lattice_class.zero_smul',
      normed_lattice_class.zero_smul', dist_self]
    positivity
  have l : ∀ α i, Loc (![Z, Y] α i) := fun α => by
    fin_cases α
    exacts [one_point_weighted_sum_probabilistic_independence_bounds.1 (), hY]
  obtain ⟨T, hT, hind⟩ := entropy_dual_neg l (hl.1 r le_rfl).2
  have hTi := indep_of_indep_fun (R := R) (hT.1 ()) l hind
  obtain ⟨hT', h_perturbed⟩ := add_function_preserves_regularity hT l hTi (fun _ x => x 1) ⟨1, by
    simp only [one_mul]
    exact hb⟩
  have c₁ : R.indexed_family_independence ![Z, T + Y] ![z 0, z r] :=
    independence_implies_pairing one_point_weighted_sum_probabilistic_independence_bounds hT' (h_perturbed.comp (hT'.1 ()) l fun _ _ x => x 0)
  have c₂ : R.indexed_family_independence ![Z + (𝔭.summand_weight ^ r) • Y, T] ![z 0, z r] :=
    independence_implies_pairing hZ' hT (hTi.comp (hT.1 ()) l fun _ i x => x 0 + (𝔭.summand_weight ^ r) i * x 1)
  have d₁ := W.dist_bound_single_perturbation h_intro_var_8 hc hr hl c₁ (o := o)
  have d₂ := W.dist_bound_single_perturbation h_intro_var_8 hc hr hl c₂ (o := o)
  rw [smul_add, ← add_assoc, add_right_comm] at d₁
  exact (dist_triangle_right _ _ _).trans ((add_le_add d₁ d₂).trans_eq (by ring))

theorem single_update_distance_squared_bound [DecidableEq σ] {𝔭 : transcendental_witness} (h_intro_var_8 : 𝔭.base_change_data R) {𝔖} (hc : W.range_isometry_property 𝔭 𝔖)
    {Z : σ → indexed_integer_family_abbrev} {z} (hz : ∀ α, z α ∈ 𝔖) (α : σ) {Z' : indexed_integer_family_abbrev} (h : R.indexed_family_independence Z z)
    (h' : R.indexed_family_independence (Function.update Z α Z') z) (a : σ × Fin R.n → ℝ≥0) {t : ℝ≥0}
    (ha : ∀ j, a (α, j) = character_existence_on_fiber o t j) {δ : ℝ}
    (hδ : dist (W.ν 𝔭 (W.make_X_from_offset o t (Z α))) (W.ν 𝔭 (W.make_X_from_offset o t Z')) ≤ δ) :
    dist (W.ν 𝔭 (W.K Z a)) (W.ν 𝔭 (W.K (Function.update Z α Z') a)) ^ 2 ≤
      8 * δ * p_adic_norm_formula (W.K Z a) + 4 * δ ^ 2 := by
  have hF := compatible_family_truncated_gauge_approximation.locally_orthogonal_of_pointwise h
  have hF' := compatible_family_truncated_gauge_approximation.locally_orthogonal_of_pointwise h'
  obtain ⟨e, o₁⟩ := W.K_decomposition_orthogonality_indexed_family_kernel_3 hF a α ha
  obtain ⟨e', o₂⟩ := W.K_decomposition_orthogonality_indexed_family_kernel_3 hF' a α ha
  rw [Function.update_self] at e' o₂
  have def_complement_element : W.K (Function.update Z α Z') (fun p => if p.1 = α then 0 else a p) =
      W.K Z fun p => if p.1 = α then 0 else a p := by
    refine (W.kernel_depends_on_support hF hF' _ fun β ⟨j, hj⟩ => ?_).symm
    have hβ : β ≠ α := fun hβ => hj (by simp [hβ])
    rw [Function.update_of_ne hβ]
  rw [def_complement_element] at e' o₂
  have clean : W.to_lex_ordering 𝔭 (W.K Z fun p => if p.1 = α then 0 else a p) (W.make_X_from_offset o t (Z α)) = 0 :=
    hc Z z h hz _ (W.in_range_K hF t α) _ ⟨_, rfl⟩
  have key := inductive_step_and_zeta_orthogonality.dist_bound_with_shift W h_intro_var_8 (by rw [o₁, o₂]) hδ
  rw [clean, mul_zero, add_zero, ← e, ← e'] at key
  have h_delta_nonneg_3 : 0 ≤ δ := dist_nonneg.trans hδ
  have hn : p_adic_norm_formula (W.K Z fun p => if p.1 = α then 0 else a p) ≤ p_adic_norm_formula (W.K Z a) := by
    refine (sq_le_sq₀ dist_nonneg dist_nonneg).1 ?_
    rw [e, normed_lattice_class.norm_sq_of_G_eq_j_times_v, normed_lattice_class.norm_sq_of_G_eq_j_times_v, normed_lattice_class.box_inner_product, o₁]
    nlinarith [normed_lattice_class.norm_sq_of_G_eq_j_times_v (W.make_X_from_offset o t (Z α)), sq_nonneg (p_adic_norm_formula (W.make_X_from_offset o t (Z α)))]
  nlinarith [mul_le_mul_of_nonneg_left hn h_delta_nonneg_3]

end cone_framework
end entropy_decomposition_determinant.measure_minkowski_constructions
