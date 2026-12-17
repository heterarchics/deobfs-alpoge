module
public import Proofs.davenport_sieve_reduction
public import Proofs.cone_integral_square_bound
public import Proofs.cone_eval_mod_p
public import Proofs.binomial_triangular_matrix
public import Proofs.davenport_shear_transform
public import Proofs.cone_operation_admissibility
public import Proofs.equidistribution_linear_independence

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace spectral_character_approximation.cone_evaluation_bounds.security_energy_estimates
open entropy_decomposition_determinant entropy_decomposition_determinant.probabilistic_independence_bounds entropy_decomposition_determinant.module_map_teichmuller normed_smul_metric_space katet_metric_space matrix_step_filtration_foundations

variable {p : ℕ} [Fact p.Prime] {W : alg_closure_zmod_p_probabilistic_independence_bounds p} [W.IsDense] {D : dense_data_structure W} {r n : ℕ}

private theorem zmod_cast_hom_at_one (x : ZMod (p ^ 1)) :
    tensor_decomposition_constrained p 0 x = ZMod.castHom (dvd_pow_self p one_ne_zero) (ZMod p) x := by
  have : NeZero (p ^ 1) := ⟨pow_ne_zero _ (Fact.out : p.Prime).ne_zero⟩
  unfold tensor_decomposition_constrained
  rw [ZMod.castHom_apply, pow_zero, Nat.div_one, ZMod.cast_eq_val]

private theorem polynomial_eval_expansion_mod_p (a : Fin (r + 1) → ZMod (p ^ 1)) (e : product_finite_type → Fin (r + 1) → ZMod p) :
    mod_p_linear_combination 0 a (fun α ω => ((e ω α).cast : ZMod (p ^ 1))) =
      fun ω => ∑ α, ZMod.castHom (dvd_pow_self p one_ne_zero) (ZMod p) (a α) * e ω α := by
  funext ω
  simp only [mod_p_linear_combination, integral_step_def, Function.comp_apply, additive_combinatorics_sieve.Cone.cone_matrix_frobenius_sieve.frobenius_cast_identity le_rfl]
  simp only [zmod_cast_hom_at_one]

private theorem cast_preserves_independence {e : product_finite_type → Fin (r + 1) → ZMod p} (he : uniform_random_variable e) :
    uniform_random_variable fun ω α => ((e ω α).cast : ZMod (p ^ 1)) := by
  have h : p ^ 1 ∣ p := by rw [pow_one]
  have kernel_nonzero_2 : NeZero p := ⟨(Fact.out : p.Prime).ne_zero⟩
  refine he.comp (surjective_add_hom_is_measurable ((ZMod.castHom h (ZMod (p ^ 1))).toAddMonoidHom.compLeft (Fin (r + 1))) ?_)
  intro q
  refine ⟨fun α => ((q α).val : ZMod p), ?_⟩
  funext α
  have : NeZero (p ^ 1) := ⟨pow_ne_zero _ (Fact.out : p.Prime).ne_zero⟩
  show ZMod.castHom h (ZMod (p ^ 1)) (((q α).val : ZMod p)) = q α
  rw [map_natCast, ZMod.natCast_zmod_val]

omit [Fact p.Prime] in
private theorem idempotent_davenport_sieve_inequalities (f : ℝ → ℝ≥0) : additive_combinatorics_sieve.step_indicator_diff_orthogonal_pair_lattice_steps p (additive_combinatorics_sieve.step_indicator_diff_orthogonal_pair_lattice_steps p f) = additive_combinatorics_sieve.step_indicator_diff_orthogonal_pair_lattice_steps p f := by
  unfold additive_combinatorics_sieve.step_indicator_diff_orthogonal_pair_lattice_steps
  rw [Set.indicator_indicator, Set.inter_self]

omit [W.IsDense] in
private theorem cone_expansion_nat_to_nnnnreal (S : zeta_measure_structure D) (n : ℕ) (a : ℕ → ℝ → ℝ≥0) (E : product_finite_type → ZMod (p ^ n)) :
    additive_combinatorics_sieve.mollifier_function_construction S n (fun m => additive_combinatorics_sieve.step_indicator_diff_orthogonal_pair_lattice_steps p (a m)) E = additive_combinatorics_sieve.mollifier_function_construction S n a E := by
  unfold additive_combinatorics_sieve.mollifier_function_construction
  congr 1
  funext m
  congr 1
  funext μ
  unfold additive_combinatorics_sieve.step_indicator_diff_orthogonal_pair_lattice_steps
  by_cases h : μ ∈ entropy_decomposition_determinant.module_map_teichmuller.open_interval_one_to_p p
  · simp [Set.indicator_of_mem h]
  · simp [Set.indicator_of_notMem h]
private theorem main_inequality_with_unit_matrix (S : zeta_measure_structure D) {E : Fin (r + 1) → product_finite_type → ZMod (p ^ (0 + 1))} (hE : uniform_random_variable fun ω α => E α ω)
    (g : Matrix (Fin (r + 1)) (Fin (r + 1)) (ZMod (p ^ (0 + 1)))) (hg : IsUnit g)
    (γ : Fin (r + 1) → ℕ → ℝ → ℝ≥0) (hγ : ∀ α, additive_combinatorics_sieve.decreasing_truncated_sequence_prop 1 (γ α)) :
    probabilistic_independence_bounds.corner_distance_structure (multilinear_form_from_evaluations W (0 + 1) E) (span_of_finset_pairwise Finset.univ fun α => additive_combinatorics_sieve.mollifier_function_construction S 1 (γ α) (integral_step_def (g α) E))
      (span_of_finset_pairwise Finset.univ fun α => D.filter_set_def (additive_combinatorics_sieve.step_indicator_diff_orthogonal_pair_lattice_steps p (γ α 0)) (mod_p_linear_combination 0 (g α) E)) := by
  have hp : 3 ≤ p := le_trans (by norm_num) S.prime_bound_2
  have hl : ∀ α, uniform_random_variable (integral_step_def (g α) E) := by
    intro α
    exact ((indep_pi_iff (E := fun α ω => integral_step_def (g α) E ω)).1 (index_pairing_independence.unit_matrix_preserves_relation hE hg)).1 α
  have hx : ∀ α, probabilistic_independence_bounds.stabilizer_of_coloring (integral_step_def (g α) E) (additive_combinatorics_sieve.mollifier_function_construction S 1 (γ α) (integral_step_def (g α) E)) := fun α =>
    additive_combinatorics_sieve.Cone.cone_matrix_frobenius_sieve.sieve_value_is_bounded S (hγ α) (hl α)
  have box_extension_bound : ∀ α, probabilistic_independence_bounds.corner_distance_structure (weighted_sum_construction_probabilistic_independence_bounds W (0 + 1) (integral_step_def (g α) E)) (additive_combinatorics_sieve.mollifier_function_construction S 1 (γ α) (integral_step_def (g α) E))
      (digit_weighted_sum D (0 + 1) (fun i => additive_combinatorics_sieve.step_indicator_diff_orthogonal_pair_lattice_steps p (γ α i)) (integral_step_def (g α) E)) := fun α =>
    additive_combinatorics_sieve.Cone.cone_measure_triple_relation S (hγ α) (hl α)
  have key := p_adic_lift_bound hE g hg (fun α i => additive_combinatorics_sieve.step_indicator_diff_orthogonal_pair_lattice_steps p (γ α i)) (fun α i => additive_combinatorics_sieve.Cone.cone_matrix_frobenius_sieve.sieve_construction_is_valid (hγ α) i)
    (fun α => additive_combinatorics_sieve.mollifier_function_construction S 1 (γ α) (integral_step_def (g α) E)) hx box_extension_bound hp
  simpa only [zero_add, Finset.range_one, finprod_singleton] using key

private theorem main_inequality_mod_p (S : zeta_measure_structure D) {e : product_finite_type → Fin (r + 1) → ZMod p} (he : uniform_random_variable e) (a : mono_data r)
    (ha : ∀ α, additive_combinatorics_sieve.decreasing_truncated_sequence_prop 1 (a α)) (w : option_int_type) :
    probabilistic_independence_bounds.corner_distance_structure (multilinear_form_from_evaluations W (0 + 1) fun α ω => ((e ω α).cast : ZMod (p ^ (0 + 1))))
      (cone_family_by_option_int S 1 a (fun ω α => ((e ω α).cast : ZMod (p ^ 1))) w) (construct_mf_from_data D (fun i => a i 0) e w) := by
  have hE := cast_preserves_independence (r := r) he
  cases w with
  | none =>
    have key := main_inequality_with_unit_matrix S hE 1 isUnit_one (a ∘ Fin.rev) (fun α => ha _)
    convert key using 2
    · simp only [cone_family_by_option_int, cone_reversed_coefficients, additive_combinatorics_sieve.Cone.cone_module_from_family]
      congr 1
      funext α
      congr 1
      funext ω
      simp [integral_step_def, Matrix.one_apply]
    · simp only [construct_mf_from_data]
      congr 1
      funext α
      congr 1
      rw [polynomial_eval_expansion_mod_p]
      funext ω
      simp [Matrix.one_apply]
  | some u =>
    have hg : IsUnit (binomial_lower_triangular_matrix r ((u : ZMod (p ^ (0 + 1))))) :=
      (Matrix.isUnit_iff_isUnit_det _).2 (by rw [elementary_matrix_det_eq_one]; exact isUnit_one)
    have key := main_inequality_with_unit_matrix S hE _ hg a ha
    convert key using 2
    · simp only [cone_family_by_option_int, cone_with_integer_shift, additive_combinatorics_sieve.Cone.cone_module_from_family]
      congr 1
    · simp only [construct_mf_from_data]
      congr 1
      funext α
      congr 1
      rw [polynomial_eval_expansion_mod_p]
      funext ω
      simp only [binomial_power_matrix, Matrix.mulVec, dotProduct, binomial_lower_triangular_matrix, map_mul, map_pow, map_natCast, map_intCast]

private def truncated_cone_coefficients (p r : ℕ) (ω c : ℝ → ℝ≥0) : mono_data r :=
  fun i m => additive_combinatorics_sieve.step_indicator_diff_orthogonal_pair_lattice_steps p (affine_cone_generator r (additive_combinatorics_sieve.Cone.truncate_at_j 1 ω) (additive_combinatorics_sieve.Cone.truncate_at_j 1 c) i m)

private theorem main_inequality_one_point (S : zeta_measure_structure D) (hW : additive_combinatorics_sieve.prime_interval_and_condition_prop) {e : product_finite_type → Fin (r + 1) → ZMod p}
    (he : uniform_random_variable e) {Δ : Type} {Z' : product_finite_type → Δ} (h_sets_eq : Indep e Z') (N : Finset (OnePoint (ZMod p)))
    (ω c : OnePoint (ZMod p) → ℝ → ℝ≥0) (hω : ∀ v, measurable_bdd_above_on_Ico p (ω v)) (hc : ∀ v, measurable_bdd_above_on_Ico p (c v))
    (ℓ : OnePoint (ZMod p) → option_int_type) (hℓ : ∀ v, (ℓ v).mk_word p = v) {y : OnePoint (ZMod p) → W.M.F}
    (hy : ∀ v ∈ N, stabilizer_of_coloring Z' (y v)) (s : OnePoint (ZMod p)) :
    norm_from_origin (fibonacci_map_zmod_p p N (fun v => construct_mf_from_data D (shifted_weight_function_davenport_sieve_inequalities r (ω v) (c v)) e (ℓ v) ⊞₂ y v) s) ^ 2 ≤
      cone_integral_bound_cone_evaluation_bounds_3 p r N (fun v => additive_combinatorics_sieve.Cone.truncate_at_j 1 (ω v)) (fun v => additive_combinatorics_sieve.Cone.truncate_at_j 1 (c v)) 0 +
        norm_from_origin (fibonacci_map_zmod_p p N y s) ^ 2 := by
  set Z : product_finite_type → Fin (r + 1) → ZMod (p ^ 1) := fun ω α => ((e ω α).cast : ZMod (p ^ 1)) with z_def_4
  have one_point_weighted_sum_probabilistic_independence_bounds : uniform_random_variable Z := cast_preserves_independence he
  have h_d_exists : ∀ ω α, tensor_decomposition_constrained p 0 (Z ω α) = e ω α := fun ω α => additive_combinatorics_sieve.Cone.cone_matrix_frobenius_sieve.frobenius_cast_identity le_rfl _
  have h_transform_inv_cancel : Indep Z Z' := h_sets_eq.mono (fun ω ω' h => by simp only [z_def_4, h]) (fun _ _ h => h)
  have complex_structure_sq : MeasurableSet (entropy_decomposition_determinant.module_map_teichmuller.open_interval_one_to_p p) := by rw [hW.1 p]; exact measurableSet_Ioo
  have hT : ∀ v, all_satisfy_predicate 1 (truncated_cone_coefficients p r (ω v) (c v)) := by
    intro v i
    obtain ⟨obtain_triple, weight_bound_2, h_nonneg_pow⟩ := hω v
    obtain ⟨unitary_inverse_product, centralizer_extension, hBc⟩ := hc v
    refine ⟨fun m => ?_, ⟨r * weight_bound_2 + centralizer_extension, fun m μ => ?_⟩, fun m μ => ?_, fun m hm => ?_⟩
    · refine Measurable.indicator ?_ complex_structure_sq
      unfold affine_cone_generator additive_combinatorics_sieve.Cone.truncate_at_j
      split_ifs
      · exact (obtain_triple.const_smul _).add unitary_inverse_product
      · exact (measurable_const.const_smul _).add measurable_const
    · unfold truncated_cone_coefficients additive_combinatorics_sieve.step_indicator_diff_orthogonal_pair_lattice_steps
      by_cases h : μ ∈ entropy_decomposition_determinant.module_map_teichmuller.open_interval_one_to_p p
      · rw [Set.indicator_of_mem h]
        have hμ : μ ∈ Set.Ico 1 (p : ℝ) := by
          rw [hW.1 p] at h
          exact ⟨h.1.le, h.2⟩
        have h1 : ω v μ ≤ weight_bound_2 := h_nonneg_pow ⟨μ, hμ, rfl⟩
        have h2 : c v μ ≤ centralizer_extension := hBc ⟨μ, hμ, rfl⟩
        unfold affine_cone_generator additive_combinatorics_sieve.Cone.truncate_at_j
        split_ifs
        · rw [Pi.add_apply, Pi.smul_apply, nsmul_eq_mul]
          have hri : ((r - (i : ℕ) : ℕ) : ℝ≥0) ≤ r := by exact_mod_cast Nat.sub_le r i
          exact add_le_add (mul_le_mul hri h1 (by positivity) (by positivity)) h2
        · simp
      · rw [Set.indicator_of_notMem h]
        positivity
    · unfold truncated_cone_coefficients additive_combinatorics_sieve.step_indicator_diff_orthogonal_pair_lattice_steps affine_cone_generator additive_combinatorics_sieve.Cone.truncate_at_j
      simp
    · unfold truncated_cone_coefficients additive_combinatorics_sieve.step_indicator_diff_orthogonal_pair_lattice_steps affine_cone_generator additive_combinatorics_sieve.Cone.truncate_at_j
      have : ¬ m < 1 := by omega
      simp [this]
  have h_log_height : ∀ v, cone_family_by_option_int S 1 (affine_cone_generator r (additive_combinatorics_sieve.Cone.truncate_at_j 1 (ω v)) (additive_combinatorics_sieve.Cone.truncate_at_j 1 (c v))) Z (ℓ v) =
      cone_family_by_option_int S 1 (truncated_cone_coefficients p r (ω v) (c v)) Z (ℓ v) := by
    intro v
    cases ℓ v with
    | none =>
      simp only [cone_family_by_option_int, cone_reversed_coefficients, additive_combinatorics_sieve.Cone.cone_module_from_family, Function.comp_apply]
      congr 1
      funext α
      exact (cone_expansion_nat_to_nnnnreal S 1 _ _).symm
    | some u =>
      simp only [cone_family_by_option_int, cone_with_integer_shift, additive_combinatorics_sieve.Cone.cone_module_from_family]
      congr 1
      funext α
      exact (cone_expansion_nat_to_nnnnreal S 1 _ _).symm
  have h_bdd_support : ∀ v, construct_mf_from_data D (shifted_weight_function_davenport_sieve_inequalities r (ω v) (c v)) e (ℓ v) =
      construct_mf_from_data D (fun i => truncated_cone_coefficients p r (ω v) (c v) i 0) e (ℓ v) := by
    intro v
    have height_bound_bilinear : ∀ i, truncated_cone_coefficients p r (ω v) (c v) i 0 = additive_combinatorics_sieve.step_indicator_diff_orthogonal_pair_lattice_steps p (shifted_weight_function_davenport_sieve_inequalities r (ω v) (c v) i) := by
      intro i
      simp [truncated_cone_coefficients, affine_cone_generator, shifted_weight_function_davenport_sieve_inequalities, additive_combinatorics_sieve.Cone.truncate_at_j]
    cases ℓ v with
    | none => simp only [construct_mf_from_data, height_bound_bilinear, idempotent_davenport_sieve_inequalities]
    | some u => simp only [construct_mf_from_data, height_bound_bilinear, idempotent_davenport_sieve_inequalities]
  have h_eval_eq_5 : uniform_random_variable fun ω (α : Fin (r + 1)) => (fun α ω => Z ω α) α ω := one_point_weighted_sum_probabilistic_independence_bounds
  obtain ⟨B, hB, h_omega_bound_2⟩ := uniform_random_variable.indep_implies_exists_basis h_eval_eq_5 h_transform_inv_cancel
  obtain ⟨h_dense_subspace, h_le_two_s_minus_t, -, -, hoff, h_bit_decode_eq⟩ := existence_of_decomposition_probabilistic_independence_bounds (W := W) h_eval_eq_5 hB
  have hfd : ∀ x : W.M.F, stabilizer_of_coloring e x → step_function_structure_entropy_decomposition_determinant.good_matrix_predicate (multilinear_form_from_evaluations W 1 fun α ω => Z ω α) h_dense_subspace x := by
    intro x hx
    refine h_bit_decode_eq 0 Nat.one_pos _ (hx.mono ?_)
    intro ω ω' h
    funext α
    have := congrFun h α
    simpa only [h_d_exists] using this
  have orthogonal_all_levels : ∀ v, step_function_structure_entropy_decomposition_determinant.good_matrix_predicate (multilinear_form_from_evaluations W 1 fun α ω => Z ω α) h_dense_subspace (cone_family_by_option_int S 1 (truncated_cone_coefficients p r (ω v) (c v)) Z (ℓ v)) := by
    intro v
    refine hfd _ ((cone_eval_is_nonneg S (hT v) one_point_weighted_sum_probabilistic_independence_bounds (ℓ v)).mono ?_)
    intro ω ω' h
    simp only [z_def_4, h]
  have h_weyl_norm : ∀ v ∈ N, step_function_structure_entropy_decomposition_determinant.good_matrix_predicate (multilinear_form_from_evaluations W 1 fun α ω => Z ω α) h_dense_subspace
      (cone_family_by_option_int S 1 (truncated_cone_coefficients p r (ω v) (c v)) Z (ℓ v) ⊞₂ y v) := fun v boolean_component_weight =>
    h_le_two_s_minus_t.between_add_closed (orthogonal_all_levels v) (hoff _ ((hy v boolean_component_weight).sqrt_2 h_omega_bound_2))
  have box_extension_bound : ∀ v ∈ N, probabilistic_independence_bounds.corner_distance_structure (multilinear_form_from_evaluations W 1 fun α ω => Z ω α)
      (construct_mf_from_data D (fun i => truncated_cone_coefficients p r (ω v) (c v) i 0) e (ℓ v) ⊞₂ y v)
      (cone_family_by_option_int S 1 (truncated_cone_coefficients p r (ω v) (c v)) Z (ℓ v) ⊞₂ y v) := by
    intro v boolean_component_weight
    have hfb := davenport_point_satisfies_conditions (D := D) he (γ := fun i => truncated_cone_coefficients p r (ω v) (c v) i 0)
      (fun i => by
        obtain ⟨hm, ⟨B, hB⟩, -, -⟩ := hT v i
        exact ⟨hm 0, ⟨B, by rintro _ ⟨μ, -, rfl⟩; exact hB 0 μ⟩⟩) (ℓ v)
    refine (busemann_parallel_dist_comparison h_le_two_s_minus_t (orthogonal_all_levels v) (hoff _ ((hy v boolean_component_weight).sqrt_2 h_omega_bound_2))
      (modular_pair_constructions.approximation_symmetry (main_inequality_mod_p S he _ (hT v) (ℓ v))) (modular_pair_constructions.relation_reflexivity_modular_pair_constructions _ _)).2 ?_
    rw [inner_indep_families_zero h_transform_inv_cancel (cone_eval_is_integral S (hT v) one_point_weighted_sum_probabilistic_independence_bounds (ℓ v)) (cone_eval_is_nonneg S (hT v) one_point_weighted_sum_probabilistic_independence_bounds (ℓ v)) (hy v boolean_component_weight),
      inner_indep_families_zero h_sets_eq hfb.1 hfb.2 (hy v boolean_component_weight)]
  have h1 := (swap_comparison_bound h_le_two_s_minus_t N h_weyl_norm box_extension_bound s).1
  have h2 := cone_square_bound S hW one_point_weighted_sum_probabilistic_independence_bounds h_transform_inv_cancel N ω c hω hc ℓ hℓ hy s
  simp only [← h_log_height] at h1
  simp only [h_bdd_support]
  exact (pow_le_pow_left₀ (norm_nonneg_normed_cone_structure_3 _) h1 2).trans h2


theorem main_inequality_public (hW : additive_combinatorics_sieve.prime_interval_and_condition_prop) (S : zeta_measure_structure D) {e : product_finite_type → Fin (r + 1) → ZMod p} (he : uniform_random_variable e)
    {Δ : Type} {Z' : product_finite_type → Δ} (h_sets_eq : Indep e Z') (N : Finset (OnePoint (ZMod p)))
    (ω c : OnePoint (ZMod p) → ℝ → ℝ≥0) (hω : ∀ v, measurable_bdd_above_on_Ico p (ω v)) (hc : ∀ v, measurable_bdd_above_on_Ico p (c v))
    (ℓ : OnePoint (ZMod p) → option_int_type) (hℓ : ∀ v, (ℓ v).mk_word p = v) {y : OnePoint (ZMod p) → W.M.F}
    (hy : ∀ v ∈ N, stabilizer_of_coloring Z' (y v)) (s : OnePoint (ZMod p)) :
    norm_from_origin (fibonacci_map_zmod_p p N (fun v => construct_mf_from_data D (shifted_weight_function_davenport_sieve_inequalities r (ω v) (c v)) e (ℓ v) ⊞₂ y v) s) ^ 2 ≤
      cone_integral_bound_cone_evaluation_bounds_3 p r N (fun v => additive_combinatorics_sieve.Cone.truncate_at_j 1 (ω v)) (fun v => additive_combinatorics_sieve.Cone.truncate_at_j 1 (c v)) 0 +
        norm_from_origin (fibonacci_map_zmod_p p N y s) ^ 2 :=
  main_inequality_one_point S hW he h_sets_eq N ω c hω hc ℓ hℓ hy s

end spectral_character_approximation.cone_evaluation_bounds.security_energy_estimates
