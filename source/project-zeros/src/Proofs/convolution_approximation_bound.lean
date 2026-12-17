module
public import Proofs.measurable_p_norm_bounds
public import Proofs.gauss_sum_mod_reduction
public import Proofs.sieve_distance_bound_2
public import Proofs.group_action_distance_invariance
public import Proofs.elstructure_depth_bound
public import Proofs.step_projection_volume
public import Proofs.pointwise_limit_ordering
public import Proofs.probabilistic_independence_bounds_4
public import Proofs.lift_construction_height_bound

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace additive_combinatorics_sieve
open entropy_decomposition_determinant entropy_decomposition_determinant.probabilistic_independence_bounds entropy_decomposition_determinant.probabilistic_independence_bounds.independent_family_measure normed_smul_metric_space

theorem main_inequality_with_energy_bound (w : main_construction_data_additive_combinatorics_sieve) {P : Nat.Primes} {k : ℕ} (hk : 3 ≤ k) (build_W_prime_M_F_from_E : k ≤ (P : ℕ))
    {f : ℝ → ℝ≥0} (hfm : Measurable f) {l : ℝ} (hl : 1 ≤ l) (hfl : ∀ μ, (f μ : ℝ) ≤ l)
    (hfμ : ∀ μ, 0 ≤ μ → (f μ : ℝ) ≤ μ) (hsupp : ∀ μ, f μ ≠ 0 → μ ∈ Set.Icc 1 (2 * l)) (h_root_subfield : 2 * l < P)
    (h_j_bound_2 : 4 * k * l * √(Real.log P) / P ≤ 1)
    {q₀ q' : ℕ} [NeZero q₀] [NeZero q'] {X : product_finite_type → ZMod q₀} {Y : product_finite_type → ZMod q'} (hX : Loc X) (hY : Loc Y)
    {τ f₀ : ℝ} (hf₀ : 0 ≤ f₀) {y : w.A.M.F}
    (hy : ∀ E : product_finite_type → ZMod ((P : ℕ) ^ 1), exceptional_set_density_prop τ E (lift_vec_to_O X) →
      dist (w.A.field_map P y) (w.filter_set_def P (fun μ => f μ / l.toNNReal) (tensor_decomposition_constrained (P : ℕ) 0 ∘ E)) ≤ f₀)
    {z : w.A.M.F} (hz : dist z (l.toNNReal • y) ≤ 2)
    (g : Fin k → equiv_relabeling_as_monodromy_matrix) (hg : ∀ v : Fin k, loc_action (g v) X = shift_label X fun o => -((v : ℕ) : ℤ) * lift_vec_to_O Y o)
    (E : matroid_structure_entropy_decomposition_determinant_3.bounded_matrix_family w.A k) (he_apply : ∀ v, E.z v = g v • z) (h_eval_factorization : ∀ v, E.parameterized_level_map v = !![1, ((v : ℕ) : ℤ); 0, 1])
    {R : ℕ} (h_taylor_eq : ∀ v, E.R v = R) {Q : ℕ} (hQ : 1 ≤ Q)
    (cone_satisfaction : ∀ E' : matrix_step_filtration_foundations.matrix_step_function_data_structure (w.A.res P).M k, E.matrix_family_local_compat P E' →
      dist (w.A.field_map P ((E.h w.A.mass).support_pair (int_pair_to_rat_pair ((Q : ℤ), 1))))
          ((E'.h (w.A.res P).mass).support_pair (((Q : ℤ) : algebraic_closure_zmod P), ((1 : ℤ) : algebraic_closure_zmod P))) ≤ 1 ∧
      ∀ v : Fin k, dist (w.A.field_map P ((E.h w.A.mass).support_pair (int_pair_to_rat_pair (-((v : ℕ) : ℤ), 1))))
          ((E'.h (w.A.res P).mass).support_pair (((-((v : ℕ) : ℤ) : ℤ) : algebraic_closure_zmod P), ((1 : ℤ) : algebraic_closure_zmod P))) ≤ 1)
    {E₁ E₂ : product_finite_type → ZMod ((P : ℕ) ^ 1)} (hE : uniform_random_variable (shifted_pair E₁ E₂))
    (apply_extension : ∀ v : ℕ, v < k → exceptional_set_density_prop τ (fun o => E₁ o - ((Q + v : ℕ) : ZMod ((P : ℕ) ^ 1)) * E₂ o)
      (lift_vec_to_O (shift_label X fun o => -(v : ℤ) * lift_vec_to_O Y o))) :
    dist (w.A.field_map P ((((k : ℝ≥0) * l.toNNReal)⁻¹ • E.support_pair (int_pair_to_rat_pair ((Q : ℤ), 1))).is_rat_of))
        (w.filter_set_def P (fun μ => upper_bound_function_additive_combinatorics_sieve k f μ / l.toNNReal) (tensor_decomposition_constrained (P : ℕ) 0 ∘ E₁) ⊞₂
          w.filter_set_def P (fun μ => (f μ - upper_bound_function_additive_combinatorics_sieve k f μ) / l.toNNReal) (tensor_decomposition_constrained (P : ℕ) 0 ∘ E₂)) ≤ f₀ + 4 / l ∧
      ∑ v, inner_product_form (E.z v) (E.mk_step_function_data.support_pair (int_pair_to_rat_pair (-((v : ℕ) : ℤ), 1))) - norm_from_origin (E.support_pair (int_pair_to_rat_pair ((Q : ℤ), 1))) ^ 2 ≤
        k * (2 * (∫ μ, (upper_bound_function_additive_combinatorics_sieve k f μ : ℝ)) - ∫ μ, (f μ : ℝ)) +
          20 * (k : ℝ) ^ 2 * (l * f₀ + 4) * (l + l * f₀ + 4) := by
  classical
  set c := w.core P
  set D := w.digits P
  set F : ℝ → ℝ≥0 := step_indicator_diff_orthogonal_pair_lattice_steps P f with h_theta_zero_linear
  have complex_structure_sq : entropy_decomposition_determinant.module_map_teichmuller.open_interval_one_to_p (P : ℕ) = Set.Ioo 1 ((P : ℕ) : ℝ) := w.rational_linear_map_integrality.1 P
  have h_last_bound_3 : (0 : ℝ) < l := by linarith
  have h_log_nonneg_42 : ((l.toNNReal : ℝ≥0) : ℝ) = l := Real.coe_toNNReal _ h_last_bound_3.le
  have h_in_weight_submodule_2 : ∀ μ, F μ ≤ f μ := fun μ => Set.indicator_le_self _ _ μ
  have h_measurable_5 : Measurable F := measurable_p_norm complex_structure_sq hfm
  have h_eval_factor : ∀ μ, (F μ : ℝ) ≤ l := fun μ => le_trans (by exact_mod_cast h_in_weight_submodule_2 μ) (hfl μ)
  have f_leq_id : ∀ μ, 0 ≤ μ → (F μ : ℝ) ≤ μ := fun μ h => le_trans (by exact_mod_cast h_in_weight_submodule_2 μ) (hfμ μ h)
  have hFs : ∀ μ, F μ ≠ 0 → μ ∈ Set.Icc 1 (2 * l) := fun μ h =>
    hsupp μ fun h0 => h (le_antisymm (h0 ▸ h_in_weight_submodule_2 μ) bot_le)
  have h_norm_bound_9 : ∀ μ, F μ ≤ l.toNNReal := fun μ => by
    rw [← NNReal.coe_le_coe, h_log_nonneg_42]; exact h_eval_factor μ
  have abs_fp_eq_fp : measurable_bdd_above_on_Ico (P : ℕ) F := pred_dom_of_le h_measurable_5 h_norm_bound_9
  have h_ramification_bound : measurable_bdd_above_on_Ico (P : ℕ) (upper_bound_function_additive_combinatorics_sieve k F) :=
    pred_dom_of_le (measurable_op_k k h_measurable_5) fun μ => le_trans (approx_le_density k F μ) (h_norm_bound_9 μ)
  have h_aeval_in_p_2 : measurable_bdd_above_on_Ico (P : ℕ) (F - upper_bound_function_additive_combinatorics_sieve k F) :=
    pred_dom_of_le (h_measurable_5.sub (measurable_op_k k h_measurable_5)) fun μ => le_trans tsub_le_self (h_norm_bound_9 μ)
  set e₁ : product_finite_type → ZMod (P : ℕ) := fun ω => tensor_decomposition_constrained (P : ℕ) 0 (E₁ ω) - (Q : ZMod (P : ℕ)) * tensor_decomposition_constrained (P : ℕ) 0 (E₂ ω)
  set e₂ : product_finite_type → ZMod (P : ℕ) := tensor_decomposition_constrained (P : ℕ) 0 ∘ E₂
  have hd : uniform_random_variable (shifted_pair (tensor_decomposition_constrained (P : ℕ) 0 ∘ E₁) e₂) := frobenius_satisfies_property hE
  have he : uniform_random_variable (shifted_pair e₁ e₂) := independence_add_right hd _
  have hint' : ∀ v, matrix_step_filtration_foundations.is_step_function_matrix_step_filtration_foundations (w.A.field_map P (E.z v)) R := fun v => matroid_structure_entropy_decomposition_determinant_3.preserved_under_submodule_elimination_and_entropy_4 P (h_taylor_eq v ▸ E.int v)
  set E' : matrix_step_filtration_foundations.matrix_step_function_data_structure (w.A.res P).M k :=
    symmetry_extension.mk_configured_data (symmetry_extension.fin_to_rat_injective (algebraic_closure_zmod P) (P : ℕ) build_W_prime_M_F_from_E) (fun v => w.A.field_map P (E.z v)) R hint'
  have h_main_bound_3 : E.matrix_family_local_compat P E' := ⟨fun v => by simp [E', symmetry_extension.mk_configured_data, h_eval_factorization v], fun v => rfl,
    funext fun v => (h_taylor_eq v).symm⟩
  have h_g_matrix_form : ∀ v, E'.g v = matrix_map_int_to_ring _ !![1, ((v : ℕ) : ℤ); 0, 1] := fun v => rfl
  obtain ⟨h_last_hyp, coeff_eval_eq⟩ := cone_satisfaction E' h_main_bound_3
  have hloc : ∀ v : ℕ, Loc (lift_vec_to_O (shift_label X fun o => -(v : ℤ) * lift_vec_to_O Y o)) := fun v =>
    (hX.shifted_pair hY).comp (fun x : ZMod q₀ × ZMod q' => ((x.1 + ((-(v : ℤ) * ((x.2.val : ℕ) : ℤ) : ℤ) : ZMod q₀)).val : ℤ))
  have evaluation_degree_bound_weighted_homogeneity_evaluation_integral : ∀ v : Fin k, dist (E'.z v) (c.core_morphism_map (D.filter_set_def F fun ω => e₁ ω - ((v : ℕ) : ZMod (P : ℕ)) * e₂ ω)) ≤
      l * f₀ + 2 := by
    intro v
    set bounded_height_property_algebraic_independence_heights_3 : product_finite_type → ZMod ((P : ℕ) ^ 1) := fun o => E₁ o - ((Q + (v : ℕ) : ℕ) : ZMod ((P : ℕ) ^ 1)) * E₂ o
    have aeval_vanishes := apply_extension v v.2
    have h_tensor_decomp_eq : (fun ω => e₁ ω - ((v : ℕ) : ZMod (P : ℕ)) * e₂ ω) = tensor_decomposition_constrained (P : ℕ) 0 ∘ bounded_height_property_algebraic_independence_heights_3 := by
      funext ω
      simp only [e₁, e₂, bounded_height_property_algebraic_independence_heights_3, Function.comp, reduce_mod_p_respects_sub_mul]
      push_cast
      ring
    have split_witness_2 : uniform_random_variable (tensor_decomposition_constrained (P : ℕ) 0 ∘ bounded_height_property_algebraic_independence_heights_3) := digit_map_measurable aeval_vanishes.1
    have h_exceptional_density_2 : exceptional_set_density_prop τ (loc_action (g v)⁻¹ bounded_height_property_algebraic_independence_heights_3) (lift_vec_to_O X) := by
      have h1 := aeval_vanishes.loc_action (hloc v) (g v)⁻¹
      have h2 : loc_action (g v)⁻¹ (lift_vec_to_O (shift_label X fun o => -((v : ℕ) : ℤ) * lift_vec_to_O Y o)) = lift_vec_to_O X := by
        rw [← hg v]
        funext ω
        simp only [loc_action, lift_vec_to_O, Function.comp_apply, InvMemClass.coe_inv, Equiv.Perm.inv_def, Equiv.symm_symm,
          Equiv.symm_apply_apply]
      rwa [h2] at h1
    have h_bdd_support : w.filter_set_def P f (tensor_decomposition_constrained (P : ℕ) 0 ∘ loc_action (g v)⁻¹ bounded_height_property_algebraic_independence_heights_3) =
        l.toNNReal • w.filter_set_def P (fun μ => f μ / l.toNNReal) (tensor_decomposition_constrained (P : ℕ) 0 ∘ loc_action (g v)⁻¹ bounded_height_property_algebraic_independence_heights_3) := by
      have hU : uniform_random_variable (tensor_decomposition_constrained (P : ℕ) 0 ∘ loc_action (g v)⁻¹ bounded_height_property_algebraic_independence_heights_3) := digit_map_measurable h_exceptional_density_2.1
      unfold main_construction_data_additive_combinatorics_sieve.filter_set_def
      rw [scaling_divides_p_norm, D.smul abs_fp_eq_fp hU, c.nnonneg_smul, smul_smul, mul_inv_cancel₀ (by positivity), one_smul]
    rw [h_tensor_decomp_eq]
    show dist (w.A.field_map P (E.z v)) (w.filter_set_def P f (tensor_decomposition_constrained (P : ℕ) 0 ∘ bounded_height_property_algebraic_independence_heights_3)) ≤ l * f₀ + 2
    rw [he_apply v]
    rw [w.reduction_dist_gal_invariance P (g v) z abs_fp_eq_fp split_witness_2]
    change dist (w.A.field_map P z) (w.filter_set_def P f (tensor_decomposition_constrained (P : ℕ) 0 ∘ loc_action (g v)⁻¹ bounded_height_property_algebraic_independence_heights_3)) ≤ l * f₀ + 2
    calc dist (w.A.field_map P z) (w.filter_set_def P f (tensor_decomposition_constrained (P : ℕ) 0 ∘ loc_action (g v)⁻¹ bounded_height_property_algebraic_independence_heights_3))
        ≤ dist (w.A.field_map P z) (w.A.field_map P (l.toNNReal • y)) +
            dist (w.A.field_map P (l.toNNReal • y)) (w.filter_set_def P f (tensor_decomposition_constrained (P : ℕ) 0 ∘ loc_action (g v)⁻¹ bounded_height_property_algebraic_independence_heights_3)) :=
          dist_triangle _ _ _
      _ ≤ 2 + l * f₀ := by
          gcongr
          · exact le_trans (entropy_decomposition_determinant.probabilistic_independence_bounds.restriction_is_contraction P z _) hz
          · rw [matroid_structure_entropy_decomposition_determinant_3.commutes_with_smul, h_bdd_support, normed_smul_metric_space.dist_smul_nnreal, h_log_nonneg_42]
            exact mul_le_mul_of_nonneg_left (hy _ h_exceptional_density_2) h_last_bound_3.le
      _ = l * f₀ + 2 := by ring
  have hδ : 0 ≤ l * f₀ + 2 := by positivity
  have hf2 := p_norm_squared_bound complex_structure_sq hfm hl hfl hfμ hsupp
  set h : ℤ → (w.A.res P).M.F := fun s => w.A.field_map P ((E.h w.A.mass).support_pair (int_pair_to_rat_pair (s, 1))) with h_sum_eq_7
  have hQ' : dist (h Q) ((E'.h (w.A.res P).mass).support_pair (((Q : ℤ) : algebraic_closure_zmod P), 1)) ≤ 1 := by
    simpa [h] using h_last_hyp
  have hv' : ∀ v : Fin k, dist (h (-((v : ℕ) : ℤ)))
      ((E'.h (w.A.res P).mass).support_pair (((-((v : ℕ) : ℤ) : ℤ) : algebraic_closure_zmod P), 1)) ≤ 1 := fun v => by
    simpa [h] using coeff_eval_eq v
  obtain ⟨hA, hB⟩ := dist_bound_and_sum_inequality c D hk build_W_prime_M_F_from_E abs_fp_eq_fp hl hδ h_eval_factor f_leq_id hFs hf2 h_j_bound_2 he (fun v => E'.z v) E' rfl
    h_g_matrix_form evaluation_degree_bound_weighted_homogeneity_evaluation_integral (Q : ℤ) h hQ' hv'
  have hoff := symmetry_extension.diagram_rational_point_property E h_eval_factorization hQ
  have h_res_eq : w.A.field_map P (E.support_pair (int_pair_to_rat_pair ((Q : ℤ), 1))) = h Q := by
    simp only [h]
    rw [show (E.h w.A.mass) = E.mk_step_function_data from rfl, matrix_step_filtration_foundations.matrix_step_function_data_structure.step_id_on_valid _ hoff]
  have extension_defect : uniform_random_variable E₁ := indep_fst hE
  have threshold_bound_indexing_construction : uniform_random_variable E₂ := pair_independent_snd hE
  refine ⟨?_, ?_⟩
  · have h_comap_iff : (Q : ℤ) ∈ insert (Q : ℤ) ((Finset.univ : Finset (Fin k)).image fun v : Fin k => -((v : ℕ) : ℤ)) :=
      Finset.mem_insert_self _ _
    have hA1 := hA (Q : ℤ) h_comap_iff
    have h_bit_decode_eq : (fun ω => e₁ ω + (((Q : ℤ) : ℤ) : ZMod (P : ℕ)) * e₂ ω) = tensor_decomposition_constrained (P : ℕ) 0 ∘ E₁ := by
      funext ω
      simp only [e₁, e₂, Function.comp, Int.cast_natCast]
      ring
    rw [h_bit_decode_eq] at hA1
    set T' := c.core_morphism_map (D.filter_set_def (upper_bound_function_additive_combinatorics_sieve k F) (tensor_decomposition_constrained (P : ℕ) 0 ∘ E₁) ⊞₂ D.filter_set_def (F - upper_bound_function_additive_combinatorics_sieve k F) e₂) with h_t_prime_def
    have hc1 : step_indicator_diff_orthogonal_pair_lattice_steps (P : ℕ) (upper_bound_function_additive_combinatorics_sieve k f) = upper_bound_function_additive_combinatorics_sieve k F := by
      simp only [F, step_indicator_diff_orthogonal_pair_lattice_steps, indicator_commutes_with_op_k]
    have norm_inv_two_complex_le_one : step_indicator_diff_orthogonal_pair_lattice_steps (P : ℕ) (fun μ => f μ - upper_bound_function_additive_combinatorics_sieve k f μ) = F - upper_bound_function_additive_combinatorics_sieve k F := by
      funext μ
      simp only [F, step_indicator_diff_orthogonal_pair_lattice_steps, indicator_commutes_with_op_k, Pi.sub_apply]
      by_cases hμ : μ ∈ entropy_decomposition_determinant.module_map_teichmuller.open_interval_one_to_p (P : ℕ)
      · simp [Set.indicator_of_mem hμ]
      · simp [Set.indicator_of_notMem hμ]
    have hT : w.filter_set_def P (fun μ => upper_bound_function_additive_combinatorics_sieve k f μ / l.toNNReal) (tensor_decomposition_constrained (P : ℕ) 0 ∘ E₁) ⊞₂
        w.filter_set_def P (fun μ => (f μ - upper_bound_function_additive_combinatorics_sieve k f μ) / l.toNNReal) (tensor_decomposition_constrained (P : ℕ) 0 ∘ E₂) = l.toNNReal⁻¹ • T' := by
      unfold main_construction_data_additive_combinatorics_sieve.filter_set_def
      rw [scaling_divides_p_norm, scaling_divides_p_norm, hc1, norm_inv_two_complex_le_one, D.smul h_ramification_bound (digit_map_measurable extension_defect), D.smul h_aeval_in_p_2 (digit_map_measurable threshold_bound_indexing_construction), c.nnonneg_smul,
        c.nnonneg_smul, h_t_prime_def, c.additive_probabilistic_independence_bounds, normed_smul_metric_space.smul_dist_add]
    have : (w.core P).W'.IsDense := (w.core P).dense
    have h_sieve_weight_2 : T'.step_mean = 0 := by
      rw [h_t_prime_def, (c.map_preserves_components _).2]
      exact is_nonpositive_on_special_set.step_mean (entropy_decomposition_determinant.module_map_teichmuller.product_mmf_pairing.sum_of_eqv_elements_is_eqv (D.output_satisfies h_ramification_bound) (D.output_satisfies h_aeval_in_p_2) hd)
    have h_step_mean_zero_23 : (l.toNNReal⁻¹ • T').step_mean = 0 := by
      rw [step_function_structure_entropy_decomposition_determinant.scalar_mul_mean_homogeneous, h_sieve_weight_2, mul_zero]
    have top_val_eq : entropy_decomposition_determinant.top_val ((w.A.res P).M.Sub Unit) = 1 := by
      rw [finite_strict_complete_distance.val_eq_M_val]
      exact (w.A.res P).mass
    rw [hT, Lift.lift_proj_commutes, matroid_structure_entropy_decomposition_determinant_3.commutes_with_smul, h_res_eq]
    have transition_matrix_existence : (k : ℝ≥0) ≠ 0 := by exact_mod_cast (show k ≠ 0 by omega)
    have h_z : l.toNNReal ≠ 0 := by simp; linarith
    have aeval_homogeneous_scaling_span_integrality_transcendence : l.toNNReal⁻¹ • T' = ((k : ℝ≥0) * l.toNNReal)⁻¹ • ((k : ℝ≥0) • T') := by
      rw [smul_smul]
      congr 1
      field_simp
    calc dist ((((k : ℝ≥0) * l.toNNReal)⁻¹ • h Q).is_rat_of) (l.toNNReal⁻¹ • T')
        ≤ dist (((k : ℝ≥0) * l.toNNReal)⁻¹ • h Q) (l.toNNReal⁻¹ • T') := (proj_dist_le_dist top_val_eq _ h_step_mean_zero_23).1
      _ = ((((k : ℝ≥0) * l.toNNReal)⁻¹ : ℝ≥0) : ℝ) * dist (h Q) ((k : ℝ≥0) • T') := by
          rw [aeval_homogeneous_scaling_span_integrality_transcendence, normed_smul_metric_space.dist_smul_nnreal]
      _ ≤ ((((k : ℝ≥0) * l.toNNReal)⁻¹ : ℝ≥0) : ℝ) * (k * (l * f₀ + 2) + 2) := by gcongr
      _ ≤ f₀ + 4 / l := by
          have from_membership : (1 : ℝ) ≤ k := by exact_mod_cast (show 1 ≤ k by omega)
          rw [NNReal.coe_inv, NNReal.coe_mul, h_log_nonneg_42, NNReal.coe_natCast]
          rw [inv_mul_le_iff₀ (by positivity)]
          have : k * l * (f₀ + 4 / l) = k * l * f₀ + 4 * k := by field_simp
          rw [this]
          nlinarith
  · have hint := integral_identity_op_k_p_norm complex_structure_sq k hfm hfl hsupp h_root_subfield
    have hB' := hB
    rw [hint] at hB'
    have hsum : ∑ v, inner_product_form (E.z v) (E.mk_step_function_data.support_pair (int_pair_to_rat_pair (-((v : ℕ) : ℤ), 1))) ≤
        ∑ v : Fin k, inner_product_form (E'.z v) (h (-((v : ℕ) : ℤ))) :=
      Finset.sum_le_sum fun v _ => matroid_structure_entropy_decomposition_determinant_3.integral_monotone_in_distance P _ _
    have h_red : norm_from_origin (E.support_pair (int_pair_to_rat_pair ((Q : ℤ), 1))) = norm_from_origin (h Q) := by
      rw [← h_res_eq, matroid_structure_entropy_decomposition_determinant_3.map_preserves_lattice_configuration_box_element_4]
    have mv_poly_bounded : 20 * (k : ℝ) ^ 2 * (l * f₀ + 2 + 2) * (l + (l * f₀ + 2) + 2) =
        20 * (k : ℝ) ^ 2 * (l * f₀ + 4) * (l + l * f₀ + 4) := by ring
    rw [h_red]
    linarith

end additive_combinatorics_sieve
