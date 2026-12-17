module

public import Proofs.step_diff_embedding_bounds
import Proofs.step_function_convolution
import Proofs.evaluation_lipschitz_scaling

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace entropy_decomposition_determinant.measure_minkowski_constructions.step_refinement_convolution
open normed_smul_metric_space

section Order
variable {L : Type*} [Lattice L] [OrderBot L] [IsModularLattice L] {r : ℕ} {Y Z : ℤ → L}

private theorem conv_sum_inequality (hY : ideal_norm_height_bounds.antitone_bounded_sequence r Y) (morphism_evaluation_at_points : ideal_norm_height_bounds.antitone_bounded_sequence r Z) (h0 : Y (-r) = Z (-r))
    (hc : ∀ i j, Y i ≤ Z j ∨ Z j ≤ Y i) (χ : L → ℝ) (h₀ : χ ⊥ = 0) :
    ∑ i ∈ Finset.Ioc (-(r : ℤ)) r, (χ (Y i) + χ (Z i)) ≤
      ∑ i ∈ Finset.Ioc (-(2 * r : ℤ)) (2 * r), χ (ideal_norm_height_bounds.conv r Y Z i) := by
  have total : ∀ a b, a ∈ Set.range Y ∪ Set.range Z → b ∈ Set.range Y ∪ Set.range Z → a ≤ b ∨ b ≤ a := by
    rintro _ _ (⟨i, rfl⟩ | ⟨i, rfl⟩) (⟨j, rfl⟩ | ⟨j, rfl⟩)
    · exact (le_total j i).imp (fun h => hY.anti h) fun h => hY.anti h
    · exact hc i j
    · exact (hc j i).symm
    · exact (le_total j i).imp (fun h => morphism_evaluation_at_points.anti h) fun h => morphism_evaluation_at_points.anti h
  have main := ideal_norm_height_bounds.conv_subadditivity_inequality hY morphism_evaluation_at_points (q := 2 * r) Nat.lt_two_pow_self.le h0
    (fun a => a ∈ Set.range Y ∪ Set.range Z) (fun j => ⟨.inl ⟨j, rfl⟩, .inr ⟨j, rfl⟩⟩)
    (fun a b ha hb => ?_) (fun a b ha hb => ?_) χ h₀ 0 fun a b ha hb => ?_
  · simpa only [mul_zero, sub_zero] using main
  · rcases total a b ha hb with h | h
    · rwa [sup_of_le_right h]
    · rwa [sup_of_le_left h]
  · rcases total a b ha hb with h | h
    · rwa [inf_of_le_left h]
    · rwa [inf_of_le_right h]
  · rcases total a b ha hb with h | h
    · rw [sup_of_le_right h, inf_of_le_left h, sub_zero, add_comm]
    · rw [sup_of_le_left h, inf_of_le_right h, sub_zero]

private theorem conv_sum_equality (hY : ideal_norm_height_bounds.antitone_bounded_sequence r Y) (morphism_evaluation_at_points : ideal_norm_height_bounds.antitone_bounded_sequence r Z) (h0 : Y (-r) = Z (-r))
    (hc : ∀ i j, Y i ≤ Z j ∨ Z j ≤ Y i) (χ : L → ℝ) (h₀ : χ ⊥ = 0) :
    ∑ i ∈ Finset.Ioc (-(2 * r : ℤ)) (2 * r), χ (ideal_norm_height_bounds.conv r Y Z i) =
      ∑ i ∈ Finset.Ioc (-(r : ℤ)) r, (χ (Y i) + χ (Z i)) := by
  refine le_antisymm ?_ (conv_sum_inequality hY morphism_evaluation_at_points h0 hc χ h₀)
  have neg := conv_sum_inequality hY morphism_evaluation_at_points h0 hc (fun a => -χ a) (by rw [h₀, neg_zero])
  simpa only [← neg_add, Finset.sum_neg_distrib, neg_le_neg_iff] using neg
end Order

section admissible_sequence_structure
variable {K : Type} [Field K] {M : finite_strict_complete_distance.{0} K} {y y' : M.F} {ρ ρ' : ℕ}

private theorem step_sum_periodic_extension (h : matrix_step_filtration_foundations.is_step_function_matrix_step_filtration_foundations y ρ) (φ : M.Sub Unit → ℝ) (k : ℕ) :
    ∑ i ∈ Finset.Ioc (-((ρ + k : ℕ) : ℤ)) (ρ + k : ℕ), φ (y.step i) =
      ∑ i ∈ Finset.Ioc (-(ρ : ℤ)) ρ, φ (y.step i) + k * (φ ⊤ + φ ⊥) := by
  induction k with
  | zero => simp
  | succ k ih =>
    have split : Finset.Ioc (-((ρ + (k + 1) : ℕ) : ℤ)) (ρ + (k + 1) : ℕ) = insert (-((ρ + k : ℕ) : ℤ))
        (insert (((ρ + k : ℕ) : ℤ) + 1) (Finset.Ioc (-((ρ + k : ℕ) : ℤ)) (ρ + k : ℕ))) := by
      ext i
      simp only [Finset.mem_Ioc, Finset.mem_insert]
      omega
    have hk := h.mono (Nat.le_add_right ρ k)
    rw [split, Finset.sum_insert (by simp only [Finset.mem_Ioc, Finset.mem_insert]; omega),
      Finset.sum_insert (by simp only [Finset.mem_Ioc]; omega), ih, Int.cast_neg, Int.cast_add, Int.cast_one,
      Int.cast_natCast, hk.2.1, hk.2.2]
    push_cast
    ring

theorem step_sum_additive (h : matrix_step_filtration_foundations.is_step_function_matrix_step_filtration_foundations y ρ) (h' : matrix_step_filtration_foundations.is_step_function_matrix_step_filtration_foundations y' ρ') (hc : def_step_comparable y y') (φ : M.Sub Unit → ℝ) :
    ∑ i ∈ Finset.Ioc (-((ρ + ρ' : ℕ) : ℤ)) (ρ + ρ' : ℕ), φ ((y ⊞₂ y').step i) =
      ∑ i ∈ Finset.Ioc (-(ρ : ℤ)) ρ, φ (y.step i) + ∑ i ∈ Finset.Ioc (-(ρ' : ℤ)) ρ', φ (y'.step i) := by
  have my := bounded_iff.2 (h.mono (Nat.le_add_right ρ ρ'))
  have measurable_p_y := bounded_iff.2 (h'.mono (Nat.le_add_left ρ' ρ))
  have floor : ⌊((ρ + ρ' : ℕ) : ℝ) / 1⌋₊ = ρ + ρ' := by rw [div_one, Nat.floor_natCast]
  obtain ⟨hY, top⟩ := my.step_function_finite_support_bound_step_function_discretization_2 one_pos floor.le
  obtain ⟨morphism_evaluation_at_points, top'⟩ := measurable_p_y.step_function_finite_support_bound_step_function_discretization_2 one_pos floor.le
  have merge := conv_sum_equality hY morphism_evaluation_at_points (top.trans top'.symm) (fun i j => hc _ _) (fun U => φ U - φ ⊥) (sub_self _)
  have conv := fun i => my.add_step one_pos measurable_p_y i
  simp only [floor] at conv
  simp only [ideal_norm_height_bounds.conv, ← conv] at merge
  have wide := step_sum_periodic_extension h φ ρ'
  have step_sum_periodic := step_sum_periodic_extension h' φ ρ
  have h_periodic_sum := step_sum_periodic_extension (h.box h') φ (ρ + ρ')
  rw [add_comm ρ' ρ] at step_sum_periodic
  rw [← two_mul, Nat.cast_mul, Nat.cast_ofNat] at h_periodic_sum
  simp only [mul_one, Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_const, Int.card_Ioc,
    nsmul_eq_mul, wide, step_sum_periodic, h_periodic_sum] at merge
  have count : (2 * ((ρ + ρ' : ℕ) : ℤ) - -(2 * ((ρ + ρ' : ℕ) : ℤ))).toNat =
      2 * (((ρ + ρ' : ℕ) : ℤ) - -((ρ + ρ' : ℕ) : ℤ)).toNat := by omega
  rw [count, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_add (R := ℝ)] at merge
  linarith

theorem unit_sub_eval_eq_one (U : M.Sub Unit) : matrix_step_filtration_foundations.is_step_function_matrix_step_filtration_foundations (step_function_structure_entropy_decomposition_determinant.is_unit_of_is_unit_submodule U : M.F) 1 := by
  refine ⟨fun a => ?_, step_function_structure_entropy_decomposition_determinant.scaling_step_eq_top_nonpos U (by simp), step_function_structure_entropy_decomposition_determinant.scaling_step_eq_bot_gt_one U (by simp)⟩
  have low : ((⌈a⌉ : ℤ) : ℝ) ≤ 0 ↔ a ≤ 0 := by exact_mod_cast Int.ceil_le (z := 0)
  have high : ((⌈a⌉ : ℤ) : ℝ) ≤ 1 ↔ a ≤ 1 := by exact_mod_cast Int.ceil_le (z := 1)
  simp only [step_function_structure_entropy_decomposition_determinant.indicator_step_eq_ite, low, high]
end admissible_sequence_structure

section relation_path_of_length
variable {L : Type*} [valued_complete_lattice L] {y y' w w' : step_function_structure_entropy_decomposition_determinant L}

def step_in_W_iff (w y : step_function_structure_entropy_decomposition_determinant L) : Prop := ∀ a, w.step a = ⊤ ∨ w.step a = ⊥ ∨ ∃ b, w.step a = y.step b

theorem step_in_W_iff.step_refines_respects_equiv (h : step_in_W_iff w y) (h' : step_in_W_iff w' y') (hc : def_step_comparable y y') : def_step_comparable w w' := fun a b => by
  rcases h a with e | e | ⟨c, e⟩
  · exact .inr (e ▸ le_top)
  · exact .inl (e ▸ bot_le)
  rcases h' b with e' | e' | ⟨c', e'⟩
  · exact .inl (e' ▸ le_top)
  · exact .inr (e' ▸ bot_le)
  · exact e ▸ e' ▸ hc c c'

theorem step_in_W_iff.is_unit_translation (h : step_in_W_iff w y) (c : ℝ) : step_in_W_iff (w.is_unit_translation c) y := fun a => h (a - c)

theorem scaling_refines (y : step_function_structure_entropy_decomposition_determinant L) (a : ℝ≥0) : step_in_W_iff (y.is_unit_dilation a) y := fun b => by
  rw [step_function_structure_entropy_decomposition_determinant.restrict_step_eq_ite]
  split_ifs
  exacts [.inl rfl, .inr (.inr ⟨b, rfl⟩), .inr (.inl rfl)]

theorem smul_refines (y : step_function_structure_entropy_decomposition_determinant L) (t : ℝ≥0) : step_in_W_iff (t • y) y := fun b => by
  rw [step_function_structure_entropy_decomposition_determinant.admissible_smul_unfold, step_function_structure_entropy_decomposition_determinant.scale_step_eq_div, step_function_structure_entropy_decomposition_determinant.const_step_eq_ite]
  split_ifs
  exacts [.inl rfl, .inr (.inl rfl), .inr (.inr ⟨_, rfl⟩)]

theorem sub_le_implies_equiv {U U' : L} (h : U' ≤ U) : def_step_comparable (step_function_structure_entropy_decomposition_determinant.is_unit_of_is_unit_submodule U) (step_function_structure_entropy_decomposition_determinant.is_unit_of_is_unit_submodule U') := fun a b => by
  rw [step_function_structure_entropy_decomposition_determinant.indicator_step_eq_ite, step_function_structure_entropy_decomposition_determinant.indicator_step_eq_ite]
  split_ifs <;> simp [h]
end relation_path_of_length

section measure_minkowski_constructions
variable {A : adelic_structure} (d : entropy_structure A) {y y' : A.M.F} {ρ ρ' : ℕ}

private theorem derivative_as_step_sum (fin_rank_congruence : A.finite_step_range_condition y) (h : matrix_step_filtration_foundations.is_step_function_matrix_step_filtration_foundations y ρ) :
    d.D y = -∑ i ∈ Finset.Ioc (-(ρ : ℤ)) ρ, d.deg (y.step i) := by
  simpa only [d.trivial_defect_eq_D, d.trivial_degree_eq_deg] using d.defect_as_finite_sum (adelic_structure.geometric_data.triv A) fin_rank_congruence h

theorem depth_triangle_inequality (fin_rank_congruence : A.finite_step_range_condition y) (h_exists_6 : A.finite_step_range_condition y') (h : matrix_step_filtration_foundations.is_step_function_matrix_step_filtration_foundations y ρ) (h' : matrix_step_filtration_foundations.is_step_function_matrix_step_filtration_foundations y' ρ') (hc : def_step_comparable y y') :
    d.D (y ⊞₂ y') = d.D y + d.D y' := by
  rw [derivative_as_step_sum d (fin_rank_congruence.box h_exists_6) (h.box h'), derivative_as_step_sum d fin_rank_congruence h, derivative_as_step_sum d h_exists_6 h', step_sum_additive h h' hc, neg_add]

theorem weight_additive_step_refinement_convolution (h : matrix_step_filtration_foundations.is_step_function_matrix_step_filtration_foundations y ρ) (h' : matrix_step_filtration_foundations.is_step_function_matrix_step_filtration_foundations y' ρ') (hc : def_step_comparable y y') (z : A.M.F) (r : ℕ) (t : ℚ) :
    d.cross_entropy_sum (y ⊞₂ y') z (ρ + ρ') r t = d.cross_entropy_sum y z ρ r t + d.cross_entropy_sum y' z ρ' r t :=
  step_sum_additive h h' hc fun U =>
    d.entropy_with_trivial_index (adelic_structure.step_submodule_from_function z r) (power_matrix_unit_fin t r) U - finite_strict_complete_distance.r_log_bound U * (z.step_mean * Real.log |(t : ℝ)|)

theorem eq_step_refinement_convolution (ℓ : Nat.Primes) (U U' : A.M.Sub Unit) : A.mod_index ℓ (step_function_structure_entropy_decomposition_determinant.is_unit_of_is_unit_submodule U) (step_function_structure_entropy_decomposition_determinant.is_unit_of_is_unit_submodule U') = A.prime_join_defect ℓ U U' := by
  have m := bounded_iff.2 (unit_sub_eval_eq_one U)
  have m' := bounded_iff.2 (unit_sub_eval_eq_one U')
  have levels : Finset.Ioc (-(2 * (1 : ℕ) : ℤ)) (2 * (1 : ℕ)) = {-1, 0, 1, 2} := by decide
  have h_icc_eq : Finset.Icc (-((1 : ℕ) : ℤ)) (1 : ℕ) = {-1, 0, 1} := by decide
  rw [adelic_structure.discrete_sum_with_lattice ℓ one_pos m m']
  simp only [m.add_step one_pos m', div_one, Nat.floor_natCast, levels, h_icc_eq]
  norm_num [step_function_structure_entropy_decomposition_determinant.indicator_step_eq_ite, adelic_structure.lattice_map_bot_is_bot, adelic_structure.prime_join_defect]
  rw [(A.pl ℓ).T.rel_eq_zero_of_le_modular_lattice_metric le_sup_left, (A.pl ℓ).T.rel_eq_zero_of_le_modular_lattice_metric (le_sup_of_le_right le_sup_left),
    (A.pl ℓ).T.rel_eq_zero_of_le_modular_lattice_metric le_rfl, sup_comm U', sup_comm (A.d_minus ℓ U')]
  simp only [ENNReal.toReal_zero, zero_add, add_zero]

theorem pairing_formula_step_refinement_convolution {U U' : A.M.Sub Unit} (h : A.sub_module_closure_inductive U) (h' : A.sub_module_closure_inductive U') (t : ℝ≥0) (c c' : ℝ) :
    d.joint_deficiency ((t • step_function_structure_entropy_decomposition_determinant.is_unit_of_is_unit_submodule U).is_unit_translation c) ((t • step_function_structure_entropy_decomposition_determinant.is_unit_of_is_unit_submodule U').is_unit_translation c') = t * (d.deg (U ⊔ U') + d.deg (U ⊓ U') -
      d.deg U - d.deg U' - ∑' ℓ : Nat.Primes, Real.log ℓ * A.prime_join_defect ℓ U U') := by
  have box : (t • step_function_structure_entropy_decomposition_determinant.is_unit_of_is_unit_submodule U).is_unit_translation c ⊞₂ (t • step_function_structure_entropy_decomposition_determinant.is_unit_of_is_unit_submodule U').is_unit_translation c' =
      (t • (step_function_structure_entropy_decomposition_determinant.is_unit_of_is_unit_submodule (U ⊔ U') ⊞₂ step_function_structure_entropy_decomposition_determinant.is_unit_of_is_unit_submodule (U ⊓ U'))).is_unit_translation (c' + c) := by
    rw [step_function_structure_entropy_decomposition_determinant.shift_join_commute, add2_comm, step_function_structure_entropy_decomposition_determinant.shift_join_commute, add2_comm, step_function_structure_entropy_decomposition_determinant.shift_add_compose_orthogonal_pair_lattice_steps, ← smul_sup_2, step_function_structure_entropy_decomposition_determinant.binary_sup_meet_distributivity]
  have chain := depth_triangle_inequality d (adelic_structure.finite_step_range_condition.is_unit_of_is_unit_submodule (h.sup h')) (adelic_structure.finite_step_range_condition.is_unit_of_is_unit_submodule (h.inf h')) (unit_sub_eval_eq_one _) (unit_sub_eval_eq_one _)
    (sub_le_implies_equiv inf_le_sup)
  simp only [entropy_structure.joint_deficiency, box, d.D_smul_scaling, chain, d.D_of_lifted_sub, adelic_structure.translation_invariant_submodule_elimination_and_entropy, adelic_structure.scalar_homogeneity_submodule_elimination_and_entropy_2, eq_step_refinement_convolution,
    mul_left_comm _ (t : ℝ), tsum_mul_left]
  ring

theorem approximate_scaled_projection (fin_rank_congruence : A.finite_step_range_condition y) (hy : matrix_step_filtration_foundations.is_step_function_matrix_step_filtration_foundations y ρ) (a : ℝ≥0) : ∃ w, A.finite_step_range_condition w ∧ d.D w ≤ d.D y ∧
    dist w (y.is_unit_dilation a).shift_by_neg_mean ≤ 2 ∧ matrix_step_filtration_foundations.is_step_function_matrix_step_filtration_foundations w (2 * ⌈(a : ℝ)⌉₊) ∧ step_in_W_iff w y := by
  have hm := asymptotic_bounds_and_scaling.sub_unit_has_trivial_valuation A
  set n := ⌈(a : ℝ)⌉₊
  set m := (y.is_unit_dilation n).step_mean
  have mean : |m| ≤ n := asymptotic_bounds_and_scaling.ball_bound_abs_coord hm (step_function_structure_entropy_decomposition_determinant.truncation_has_bounded_support y n) (Nat.cast_nonneg n)
  have low : -(n : ℤ) ≤ ⌈-m⌉ := by
    exact_mod_cast (show -(n : ℝ) ≤ ⌈-m⌉ by linarith [(abs_le.1 mean).2, Int.le_ceil (-m)])
  have high : ⌈-m⌉ ≤ n := Int.ceil_le.2 (by push_cast; linarith [(abs_le.1 mean).1])
  refine ⟨(y.is_unit_dilation n).is_unit_translation (⌈-m⌉ : ℤ), (fin_rank_congruence.is_unit_dilation n).is_unit_translation _, (asymptotic_bounds_and_scaling.scaling_preserves_dimension d _ _).trans_le (d.distance_nonnegative_scaling_bound fin_rank_congruence n),
    ?_, ((asymptotic_bounds_and_scaling.scaling_preserves_membership_asymptotic_bounds_and_scaling hy n).is_unit_translation _).mono (by omega), (scaling_refines y n).is_unit_translation _⟩
  have shift : dist ((y.is_unit_dilation n).is_unit_translation (⌈-m⌉ : ℤ)) (y.is_unit_dilation n).shift_by_neg_mean ≤ 1 := by
    have e : (y.is_unit_dilation n).is_unit_translation (⌈-m⌉ : ℤ) = (y.is_unit_dilation n).shift_by_neg_mean.is_unit_translation (⌈-m⌉ + m) := by
      rw [step_function_structure_entropy_decomposition_determinant.shift_by_neg_mean, step_function_structure_entropy_decomposition_determinant.shift_add_compose_orthogonal_pair_lattice_steps]
      congr 1
      ring
    rw [e, step_function_structure_entropy_decomposition_determinant.dist_translate_eq_abs_orthogonal_pair_lattice_steps_2 hm, abs_le]
    constructor <;> linarith [Int.le_ceil (-m), Int.ceil_lt_add_one (-m)]
  have level : dist (y.is_unit_dilation n).shift_by_neg_mean (y.is_unit_dilation a).shift_by_neg_mean ≤ 1 := by
    refine (step_function_structure_entropy_decomposition_determinant.proj_distance_le_distance hm _ _).trans ((asymptotic_bounds_and_scaling.evaluation_lipschitz_bound_asymptotic_bounds_and_scaling hm y n a).trans ?_)
    rw [NNReal.coe_natCast, abs_le]
    constructor <;> linarith [Nat.le_ceil (a : ℝ), Nat.ceil_lt_add_one a.coe_nonneg]
  linarith [dist_triangle ((y.is_unit_dilation n).is_unit_translation (⌈-m⌉ : ℤ)) (y.is_unit_dilation n).shift_by_neg_mean (y.is_unit_dilation a).shift_by_neg_mean]
end measure_minkowski_constructions

end entropy_decomposition_determinant.measure_minkowski_constructions.step_refinement_convolution
