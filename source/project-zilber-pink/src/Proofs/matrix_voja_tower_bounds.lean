module
public import Proofs.measurable_norm_integrability
public import Proofs.zmod_reduction_shear
public import Proofs.sieve_distance_bound
public import Proofs.galois_reduction_invariance
public import Proofs.reduction_map_monotonicity
public import Proofs.reduction_map_commutes
public import Proofs.reduction_map_congruence
public import Proofs.sieve_depth_approximation
public import Proofs.step_projection_volume
public import Proofs.pointwise_limit_ordering_2
public import Proofs.probabilistic_independence_bounds_5
public import Proofs.lift_matrix_approximation

namespace entropy_decomposition_determinant.structure_equiv_lift
end entropy_decomposition_determinant.structure_equiv_lift
open entropy_decomposition_determinant.structure_equiv_lift

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators NumberField
noncomputable section
namespace additive_combinatorics_sieve.Field.field_galois_approximation
open entropy_decomposition_determinant entropy_decomposition_determinant.probabilistic_independence_bounds entropy_decomposition_determinant.probabilistic_independence_bounds.independent_family_measure normed_smul_metric_space additive_combinatorics_sieve.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

private theorem matrix_map_ring_hom_commutes_field_galois_approximation {K : Type} [CommRing K] (ι : 𝓞 L →+* K) (v : ℕ) :
    matrix_map_int_to_ring K !![1, ((v : ℕ) : ℤ); 0, 1] = (!![1, ((v : ℕ) : 𝓞 L); 0, 1] : Matrix (Fin 2) (Fin 2) (𝓞 L)).map ι := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [matrix_map_int_to_ring]

private theorem toF_matrix_integer_entry (v : ℕ) :
    toF (𝔽 := L) (!![1, ((v : ℕ) : 𝓞 L); 0, 1] : Matrix (Fin 2) (Fin 2) (𝓞 L)) =
      matrix_map_int_to_ring L !![1, ((v : ℕ) : ℤ); 0, 1] := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [matrix_map_int_to_ring, toF]

theorem main_inequality_with_energy_bound (w : main_construction_data_additive_combinatorics_sieve L) {β : L ≃ₐ[ℚ] L} {P : Nat.Primes} (hP : P ∈ w.multiplicative_submultiplicative) {k : ℕ} (hk : 3 ≤ k)
    (build_W_prime_M_F_from_E : k ≤ (P : ℕ))
    {f : ℝ → ℝ≥0} (hfm : Measurable f) {l : ℝ} (hl : 1 ≤ l) (hfl : ∀ μ, (f μ : ℝ) ≤ l)
    (hfμ : ∀ μ, 0 ≤ μ → (f μ : ℝ) ≤ μ) (hsupp : ∀ μ, f μ ≠ 0 → μ ∈ Set.Icc 1 (2 * l)) (h_root_subfield : 2 * l < P)
    (h_j_bound_2 : 4 * k * l * √(Real.log P) / P ≤ 1)
    {q₀ q' : ℕ} [NeZero q₀] [NeZero q'] {X : saturation_set → uniform_ball w.D q₀} {Y : saturation_set → uniform_ball w.D q'} (hX : Loc X) (hY : Loc Y)
    {τ f₀ : ℝ} (hf₀ : 0 ≤ f₀) {y : w.W.M.F}
    (hy : ∀ E : saturation_set → ZMod ((P : ℕ) ^ 1), w.good_reduction_condition_field_sieve_construction P 1 τ E (w.twisted_module_map β X) →
      dist (w.truncated_composition_in_kernel P y) (w.omega_is_good.convolution_decomposition_under_partition P (fun μ => f μ / l.toNNReal) (distribution_concentration_property (P : ℕ) 0 ∘ E)) ≤ f₀)
    {z : w.W.M.F} (hz : dist z (l.toNNReal • y) ≤ 2)
    (g : Fin k → equiv_relabeling_as_monodromy_matrix) (hg : ∀ v : Fin k, loc_action (g v) X = w.elementary_row_map β X fun o => -((v : ℕ) : 𝓞 L) * w.twisted_module_map β Y o)
    (E : w.matrix_family_structure k) (he_apply : ∀ v, E.z v = g v • z) (h_eval_factorization : ∀ v, E.parameterized_level_map v = !![1, ((v : ℕ) : 𝓞 L); 0, 1])
    {R : ℕ} (h_taylor_eq : ∀ v, E.R v = R) {Q : ℕ} (hQ : 1 ≤ Q)
    (cone_satisfaction : ∀ E' : matrix_step_filtration_foundations.matrix_step_function_data_structure (w.A.res P).M k, E.matrix_family_local_compat (w.prime_index_pair P hP) E' →
      dist (w.truncated_composition_in_kernel P ((E.h w.W.mass).box_sum_over_finite_set (((Q : ℤ) : L), ((1 : ℤ) : L))))
          ((E'.h (w.A.res P).mass).box_sum_over_finite_set (((Q : ℤ) : algebraic_closure_zmod P), ((1 : ℤ) : algebraic_closure_zmod P))) ≤ 1 ∧
      ∀ v : Fin k, dist (w.truncated_composition_in_kernel P ((E.h w.W.mass).box_sum_over_finite_set (((-((v : ℕ) : ℤ) : ℤ) : L), ((1 : ℤ) : L))))
          ((E'.h (w.A.res P).mass).box_sum_over_finite_set (((-((v : ℕ) : ℤ) : ℤ) : algebraic_closure_zmod P), ((1 : ℤ) : algebraic_closure_zmod P))) ≤ 1)
    {E₁ E₂ : saturation_set → ZMod ((P : ℕ) ^ 1)} (hE : proper_analytic_action_data (pair_height_add E₁ E₂))
    (apply_extension : ∀ v : ℕ, v < k → w.good_reduction_condition_field_sieve_construction P 1 τ (fun o => E₁ o - ((Q + v : ℕ) : ZMod ((P : ℕ) ^ 1)) * E₂ o)
      (w.twisted_module_map β (w.elementary_row_map β X fun o => -(v : 𝓞 L) * w.twisted_module_map β Y o))) :
    dist (w.truncated_composition_in_kernel P ((((k : ℝ≥0) * l.toNNReal)⁻¹ • E.box_sum_over_finite_set (((Q : ℤ) : L), ((1 : ℤ) : L))).is_rat_of))
        (w.omega_is_good.convolution_decomposition_under_partition P (fun μ => upper_bound_function_additive_combinatorics_sieve k f μ / l.toNNReal) (distribution_concentration_property (P : ℕ) 0 ∘ E₁) ⊞₂
          w.omega_is_good.convolution_decomposition_under_partition P (fun μ => (f μ - upper_bound_function_additive_combinatorics_sieve k f μ) / l.toNNReal) (distribution_concentration_property (P : ℕ) 0 ∘ E₂)) ≤ f₀ + 4 / l ∧
      ∑ v, fin_sum_inclusion (E.z v) (E.prime_power_vanishing.box_sum_over_finite_set (((-((v : ℕ) : ℤ) : ℤ) : L), ((1 : ℤ) : L))) -
          p_adic_norm_formula (E.box_sum_over_finite_set (((Q : ℤ) : L), ((1 : ℤ) : L))) ^ 2 ≤
        k * (2 * (∫ μ, (upper_bound_function_additive_combinatorics_sieve k f μ : ℝ)) - ∫ μ, (f μ : ℝ)) +
          20 * (k : ℝ) ^ 2 * (l * f₀ + 4) * (l + l * f₀ + 4) := by
  classical
  have h_transfer_map_eq : ∀ x : w.W.M.F, w.truncated_composition_in_kernel P x = (w.res (w.prime_index_pair P hP)).field_map x := fun x => by
    simp only [main_construction_data_additive_combinatorics_sieve.truncated_composition_in_kernel, dif_pos hP]; rfl

  have transfer_map_smul : ∀ (t : ℝ≥0) (x : w.W.M.F), w.truncated_composition_in_kernel P (t • x) = t • w.truncated_composition_in_kernel P x := fun t x => by
    rw [h_transfer_map_eq, h_transfer_map_eq]; exact (w.res (w.prime_index_pair P hP)).proj_smul_x t x
  have h_transfer_shift_comm : ∀ x : w.W.M.F, w.truncated_composition_in_kernel P x.is_rat_of = (w.truncated_composition_in_kernel P x).is_rat_of := fun x => by
    rw [h_transfer_map_eq, h_transfer_map_eq]; exact (w.res (w.prime_index_pair P hP)).lift_proj_commutes x
  have transfer_map_lipschitz : ∀ x x' : w.W.M.F, dist (w.truncated_composition_in_kernel P x) (w.truncated_composition_in_kernel P x') ≤ dist x x' := fun x x' => by
    rw [h_transfer_map_eq, h_transfer_map_eq]; exact (w.res (w.prime_index_pair P hP)).dist_nonexpanding_under x x'
  have h_inner_le : ∀ x x' : w.W.M.F, fin_sum_inclusion x x' ≤ fin_sum_inclusion (w.truncated_composition_in_kernel P x) (w.truncated_composition_in_kernel P x') := fun x x' => by
    rw [h_transfer_map_eq, h_transfer_map_eq]; exact (w.res (w.prime_index_pair P hP)).integral_monotone_in_distance x x'
  have h_norm_preserved : ∀ x : w.W.M.F, p_adic_norm_formula (w.truncated_composition_in_kernel P x) = p_adic_norm_formula x := fun x => by
    rw [h_transfer_map_eq]; exact ((w.res (w.prime_index_pair P hP)).map_preserves_lattice_configuration_box_element_3 x).2
  set c := w.omega_is_good.core P
  set D := w.omega_is_good.digits P
  set F : ℝ → ℝ≥0 := predicate_monotone_in_radius_v2 P f with h_theta_zero_linear
  have complex_structure_sq : entropy_decomposition_determinant.module_map_teichmuller.support_interval (P : ℕ) = Set.Ioo 1 ((P : ℕ) : ℝ) := w.implies_cohomological_bound_hypotheses_3.1 P
  have h_last_bound_4 : (0 : ℝ) < l := by linarith
  have h_log_nonneg_19 : ((l.toNNReal : ℝ≥0) : ℝ) = l := Real.coe_toNNReal _ h_last_bound_4.le
  have h_in_weight_submodule_3 : ∀ μ, F μ ≤ f μ := fun μ => Set.indicator_le_self _ _ μ
  have h_measurable_3 : Measurable F := measurable_p_norm complex_structure_sq hfm
  have h_eval_factor : ∀ μ, (F μ : ℝ) ≤ l := fun μ => le_trans (by exact_mod_cast h_in_weight_submodule_3 μ) (hfl μ)
  have f_leq_id : ∀ μ, 0 ≤ μ → (F μ : ℝ) ≤ μ := fun μ h => le_trans (by exact_mod_cast h_in_weight_submodule_3 μ) (hfμ μ h)
  have hFs : ∀ μ, F μ ≠ 0 → μ ∈ Set.Icc 1 (2 * l) := fun μ h =>
    hsupp μ fun h0 => h (le_antisymm (h0 ▸ h_in_weight_submodule_3 μ) bot_le)
  have h_norm_bound_4 : ∀ μ, F μ ≤ l.toNNReal := fun μ => by
    rw [← NNReal.coe_le_coe, h_log_nonneg_19]; exact h_eval_factor μ
  have abs_fp_eq_fp : measurable_bdd_above_on_Ico (P : ℕ) F := pred_dom_of_le h_measurable_3 h_norm_bound_4
  have h_ramification_bound : measurable_bdd_above_on_Ico (P : ℕ) (upper_bound_function_additive_combinatorics_sieve k F) :=
    pred_dom_of_le (measurable_op_k k h_measurable_3) fun μ => le_trans (approx_le_density k F μ) (h_norm_bound_4 μ)
  have h_aeval_in_p : measurable_bdd_above_on_Ico (P : ℕ) (F - upper_bound_function_additive_combinatorics_sieve k F) :=
    pred_dom_of_le (h_measurable_3.sub (measurable_op_k k h_measurable_3)) fun μ => le_trans tsub_le_self (h_norm_bound_4 μ)
  set e₁ : saturation_set → ZMod (P : ℕ) := fun ω => distribution_concentration_property (P : ℕ) 0 (E₁ ω) - (Q : ZMod (P : ℕ)) * distribution_concentration_property (P : ℕ) 0 (E₂ ω)
  set e₂ : saturation_set → ZMod (P : ℕ) := distribution_concentration_property (P : ℕ) 0 ∘ E₂
  have hd : proper_analytic_action_data (pair_height_add (distribution_concentration_property (P : ℕ) 0 ∘ E₁) e₂) := frobenius_satisfies_property hE
  have he : proper_analytic_action_data (pair_height_add e₁ e₂) := independence_add_right hd _
  have hint' : ∀ v, matrix_step_filtration_foundations.is_step_function_matrix_step_filtration_foundations (w.truncated_composition_in_kernel P (E.z v)) R := fun v => by
    rw [h_transfer_map_eq]; exact (w.res (w.prime_index_pair P hP)).preserves_congruence (h_taylor_eq v ▸ E.int v)
  set E' : matrix_step_filtration_foundations.matrix_step_function_data_structure (w.A.res P).M k :=
    symmetry_extension.construct_diagram_data (symmetry_extension.onepoint_image_injective (algebraic_closure_zmod P) (P : ℕ) build_W_prime_M_F_from_E) (fun v => w.truncated_composition_in_kernel P (E.z v)) R hint'
  have h_main_bound_2 : E.matrix_family_local_compat (w.prime_index_pair P hP) E' := by
    refine ⟨fun v => ?_, fun v => h_transfer_map_eq _, funext fun v => (h_taylor_eq v).symm⟩
    show matrix_map_int_to_ring (algebraic_closure_zmod P) !![1, ((v : ℕ) : ℤ); 0, 1] = (E.parameterized_level_map v).map (w.prime_index_pair P hP).1.ι
    rw [h_eval_factorization v]
    exact matrix_map_ring_hom_commutes_field_galois_approximation _ v
  have h_g_matrix_form : ∀ v, E'.g v = matrix_map_int_to_ring _ !![1, ((v : ℕ) : ℤ); 0, 1] := fun v => rfl
  obtain ⟨h_last_hyp_2, coeff_eval_eq⟩ := cone_satisfaction E' h_main_bound_2
  have hloc : ∀ v : ℕ, Loc (w.twisted_module_map β (w.elementary_row_map β X fun o => -(v : 𝓞 L) * w.twisted_module_map β Y o)) := fun v =>
    (hX.pair_height_add hY).comp (fun x : uniform_ball w.D q₀ × uniform_ball w.D q' =>
      inv_apply_2 (w.ext_galois_basis β) (add_basis_repr_to_zmod (w.ext_galois_basis β) x.1 (-(v : 𝓞 L) * inv_apply_2 (w.ext_galois_basis β) x.2)))
  have evaluation_degree_bound_weighted_homogeneity_evaluation_integrality : ∀ v : Fin k, dist (E'.z v) (c.core_morphism_map (D.convolution_decomposition_under_partition F fun ω => e₁ ω - ((v : ℕ) : ZMod (P : ℕ)) * e₂ ω)) ≤
      l * f₀ + 2 := by
    intro v
    set col_dual_map : saturation_set → ZMod ((P : ℕ) ^ 1) := fun o => E₁ o - ((Q + (v : ℕ) : ℕ) : ZMod ((P : ℕ) ^ 1)) * E₂ o
    have aeval_vanishes_2 := apply_extension v v.2
    have h_tensor_decomp_eq : (fun ω => e₁ ω - ((v : ℕ) : ZMod (P : ℕ)) * e₂ ω) = distribution_concentration_property (P : ℕ) 0 ∘ col_dual_map := by
      funext ω
      simp only [e₁, e₂, col_dual_map, Function.comp, reduce_mod_p_respects_sub_mul]
      push_cast
      ring
    have split_witness : proper_analytic_action_data (distribution_concentration_property (P : ℕ) 0 ∘ col_dual_map) := digit_preserves_equidistribution aeval_vanishes_2.1
    have h_exceptional_density_2 : w.good_reduction_condition_field_sieve_construction P 1 τ (loc_action (g v)⁻¹ col_dual_map) (w.twisted_module_map β X) := by
      have h1 := aeval_vanishes_2.loc_action (hloc v) (g v)⁻¹
      have h2 : loc_action (g v)⁻¹ (w.twisted_module_map β (w.elementary_row_map β X fun o => -((v : ℕ) : 𝓞 L) * w.twisted_module_map β Y o)) = w.twisted_module_map β X := by
        rw [← hg v]
        funext ω
        simp only [loc_action, main_construction_data_additive_combinatorics_sieve.twisted_module_map, Function.comp_apply, InvMemClass.coe_inv, Equiv.Perm.inv_def,
          Equiv.symm_symm, Equiv.symm_apply_apply]
      rwa [h2] at h1
    have h_bdd_support : w.omega_is_good.convolution_decomposition_under_partition P f (distribution_concentration_property (P : ℕ) 0 ∘ loc_action (g v)⁻¹ col_dual_map) =
        l.toNNReal • w.omega_is_good.convolution_decomposition_under_partition P (fun μ => f μ / l.toNNReal) (distribution_concentration_property (P : ℕ) 0 ∘ loc_action (g v)⁻¹ col_dual_map) := by
      have hU : proper_analytic_action_data (distribution_concentration_property (P : ℕ) 0 ∘ loc_action (g v)⁻¹ col_dual_map) := digit_preserves_equidistribution h_exceptional_density_2.1
      unfold additive_combinatorics_sieve.main_construction_data_additive_combinatorics_sieve.convolution_decomposition_under_partition
      rw [scaling_divides_p_norm, D.smul abs_fp_eq_fp hU, c.nnonneg_smul, smul_smul, mul_inv_cancel₀ (by positivity), one_smul]
    rw [h_tensor_decomp_eq]
    show dist (w.truncated_composition_in_kernel P (E.z v)) (w.omega_is_good.convolution_decomposition_under_partition P f (distribution_concentration_property (P : ℕ) 0 ∘ col_dual_map)) ≤ l * f₀ + 2
    rw [he_apply v]
    rw [w.reduction_dist_gal_invariance P hP (g v) z abs_fp_eq_fp split_witness]
    calc dist (w.truncated_composition_in_kernel P z) (w.omega_is_good.convolution_decomposition_under_partition P f (distribution_concentration_property (P : ℕ) 0 ∘ loc_action (g v)⁻¹ col_dual_map))
        ≤ dist (w.truncated_composition_in_kernel P z) (w.truncated_composition_in_kernel P (l.toNNReal • y)) +
            dist (w.truncated_composition_in_kernel P (l.toNNReal • y)) (w.omega_is_good.convolution_decomposition_under_partition P f (distribution_concentration_property (P : ℕ) 0 ∘ loc_action (g v)⁻¹ col_dual_map)) :=
          dist_triangle _ _ _
      _ ≤ 2 + l * f₀ := by
          gcongr
          · exact le_trans (transfer_map_lipschitz z _) hz
          · rw [transfer_map_smul, h_bdd_support]
            refine (le_of_eq (normed_smul_metric_space.dist_smul_nnreal ..)).trans ?_
            rw [h_log_nonneg_19]
            exact mul_le_mul_of_nonneg_left (hy _ h_exceptional_density_2) h_last_bound_4.le
      _ = l * f₀ + 2 := by ring
  have hδ : 0 ≤ l * f₀ + 2 := by positivity
  have hf2 := p_norm_squared_bound complex_structure_sq hfm hl hfl hfμ hsupp
  set h : ℤ → (w.A.res P).M.F := fun s => w.truncated_composition_in_kernel P ((E.h w.W.mass).box_sum_over_finite_set (((s : ℤ) : L), ((1 : ℤ) : L)))
    with h_sum_eq_6
  have hQ' : dist (h Q) ((E'.h (w.A.res P).mass).box_sum_over_finite_set (((Q : ℤ) : algebraic_closure_zmod P), 1)) ≤ 1 := by
    simpa [h] using h_last_hyp_2
  have hv' : ∀ v : Fin k, dist (h (-((v : ℕ) : ℤ)))
      ((E'.h (w.A.res P).mass).box_sum_over_finite_set (((-((v : ℕ) : ℤ) : ℤ) : algebraic_closure_zmod P), 1)) ≤ 1 := fun v => by
    simpa [h] using coeff_eval_eq v
  obtain ⟨hA, hB⟩ := dist_bound_and_sum_inequality c D hk build_W_prime_M_F_from_E abs_fp_eq_fp hl hδ h_eval_factor f_leq_id hFs hf2 h_j_bound_2 he (fun v => E'.z v) E' rfl
    h_g_matrix_form evaluation_degree_bound_weighted_homogeneity_evaluation_integrality (Q : ℤ) h hQ' hv'
  have hoff : E.bounded_prime_predicate (((Q : ℤ) : L), ((1 : ℤ) : L)) := by
    refine symmetry_extension.nonvanishing_linear_form_on_data E.tomatrix_step_function_data_structure (fun v => ?_) (Q := (Q : ℤ)) (fun v => ?_)
    · rw [E.cast v, h_eval_factorization v]
      exact toF_matrix_integer_entry v
    · have : (0 : ℤ) < (Q : ℤ) + ((v : ℕ) : ℤ) := by omega
      exact_mod_cast this.ne'
  have h_res_eq : w.truncated_composition_in_kernel P (E.box_sum_over_finite_set (((Q : ℤ) : L), ((1 : ℤ) : L))) = h Q := by
    simp only [h]
    rw [show (E.h w.W.mass) = E.prime_power_vanishing from rfl, matrix_step_filtration_foundations.matrix_step_function_data_structure.step_id_on_valid _ hoff]
  have extension_defect : proper_analytic_action_data E₁ := joint_valid_implies_component_valid hE
  have threshold_bound_indexing_construction : proper_analytic_action_data E₂ := pairwise_indep_proj_right hE
  refine ⟨?_, ?_⟩
  · have h_comap_iff : (Q : ℤ) ∈ insert (Q : ℤ) ((Finset.univ : Finset (Fin k)).image fun v : Fin k => -((v : ℕ) : ℤ)) :=
      Finset.mem_insert_self _ _
    have hA1 := hA (Q : ℤ) h_comap_iff
    have h_bit_decode_eq : (fun ω => e₁ ω + (((Q : ℤ) : ℤ) : ZMod (P : ℕ)) * e₂ ω) = distribution_concentration_property (P : ℕ) 0 ∘ E₁ := by
      funext ω
      simp only [e₁, e₂, Function.comp, Int.cast_natCast]
      ring
    rw [h_bit_decode_eq] at hA1
    set T' := c.core_morphism_map (D.convolution_decomposition_under_partition (upper_bound_function_additive_combinatorics_sieve k F) (distribution_concentration_property (P : ℕ) 0 ∘ E₁) ⊞₂ D.convolution_decomposition_under_partition (F - upper_bound_function_additive_combinatorics_sieve k F) e₂) with h_t_prime_def
    have hc1 : predicate_monotone_in_radius_v2 (P : ℕ) (upper_bound_function_additive_combinatorics_sieve k f) = upper_bound_function_additive_combinatorics_sieve k F := by
      simp only [F, predicate_monotone_in_radius_v2, indicator_commutes_with_op_k]
    have norm_inv_two_complex_le_one : predicate_monotone_in_radius_v2 (P : ℕ) (fun μ => f μ - upper_bound_function_additive_combinatorics_sieve k f μ) = F - upper_bound_function_additive_combinatorics_sieve k F := by
      funext μ
      simp only [F, predicate_monotone_in_radius_v2, indicator_commutes_with_op_k, Pi.sub_apply]
      by_cases hμ : μ ∈ entropy_decomposition_determinant.module_map_teichmuller.support_interval (P : ℕ)
      · simp [Set.indicator_of_mem hμ]
      · simp [Set.indicator_of_notMem hμ]
    have hT : w.omega_is_good.convolution_decomposition_under_partition P (fun μ => upper_bound_function_additive_combinatorics_sieve k f μ / l.toNNReal) (distribution_concentration_property (P : ℕ) 0 ∘ E₁) ⊞₂
        w.omega_is_good.convolution_decomposition_under_partition P (fun μ => (f μ - upper_bound_function_additive_combinatorics_sieve k f μ) / l.toNNReal) (distribution_concentration_property (P : ℕ) 0 ∘ E₂) = l.toNNReal⁻¹ • T' := by
      unfold additive_combinatorics_sieve.main_construction_data_additive_combinatorics_sieve.convolution_decomposition_under_partition
      rw [scaling_divides_p_norm, scaling_divides_p_norm, hc1, norm_inv_two_complex_le_one, D.smul h_ramification_bound (digit_preserves_equidistribution extension_defect), D.smul h_aeval_in_p (digit_preserves_equidistribution threshold_bound_indexing_construction), c.nnonneg_smul,
        c.nnonneg_smul, h_t_prime_def, c.additive_probabilistic_independence_bounds, normed_smul_metric_space.box_equivariant]
    have : c.W'.IsDense := c.dense
    have h_sieve_weight_2 : T'.step_mean = 0 := by
      rw [h_t_prime_def, (c.map_preserves_components _).2]
      exact is_nonpositive_on_special_set.step_mean (entropy_decomposition_determinant.module_map_teichmuller.product_mmf_pairing.sum_of_eqv_elements_is_eqv (D.Z_is_equivalence h_ramification_bound) (D.Z_is_equivalence h_aeval_in_p) hd)
    have h_step_mean_zero_13 : (l.toNNReal⁻¹ • T').step_mean = 0 := by
      rw [step_function_structure_entropy_decomposition_determinant.rho_uniform_decomposition, h_sieve_weight_2, mul_zero]
    have top_val_eq : entropy_decomposition_determinant.lift_sum_formula ((w.A.res P).M.Sub Unit) = 1 := by
      rw [finite_strict_complete_distance.val_eq_M_val]
      exact (w.A.res P).mass
    erw [hT]
    rw [h_transfer_shift_comm, transfer_map_smul, h_res_eq]
    have transition_matrix_existence : (k : ℝ≥0) ≠ 0 := by exact_mod_cast (show k ≠ 0 by omega)
    have h_z : l.toNNReal ≠ 0 := by simp; linarith
    have P_holds_for_algebra_map : l.toNNReal⁻¹ • T' = ((k : ℝ≥0) * l.toNNReal)⁻¹ • ((k : ℝ≥0) • T') := by
      rw [smul_smul]
      congr 1
      field_simp
    calc dist ((((k : ℝ≥0) * l.toNNReal)⁻¹ • h Q).is_rat_of) (l.toNNReal⁻¹ • T')
        ≤ dist (((k : ℝ≥0) * l.toNNReal)⁻¹ • h Q) (l.toNNReal⁻¹ • T') := (proj_dist_le_dist top_val_eq _ h_step_mean_zero_13).1
      _ = ((((k : ℝ≥0) * l.toNNReal)⁻¹ : ℝ≥0) : ℝ) * dist (h Q) ((k : ℝ≥0) • T') := by
          rw [P_holds_for_algebra_map]; erw [normed_smul_metric_space.dist_smul_nnreal]
      _ ≤ ((((k : ℝ≥0) * l.toNNReal)⁻¹ : ℝ≥0) : ℝ) * (k * (l * f₀ + 2) + 2) := by
          gcongr
          exact hA1
      _ ≤ f₀ + 4 / l := by
          have from_membership : (1 : ℝ) ≤ k := by exact_mod_cast (show 1 ≤ k by omega)
          rw [NNReal.coe_inv, NNReal.coe_mul, h_log_nonneg_19, NNReal.coe_natCast]
          rw [inv_mul_le_iff₀ (by positivity)]
          have : k * l * (f₀ + 4 / l) = k * l * f₀ + 4 * k := by field_simp
          rw [this]
          nlinarith
  · have hint := integral_identity_op_k_p_norm complex_structure_sq k hfm hfl hsupp h_root_subfield
    have hB' := hB
    rw [hint] at hB'
    have hsum : ∑ v, fin_sum_inclusion (E.z v) (E.prime_power_vanishing.box_sum_over_finite_set (((-((v : ℕ) : ℤ) : ℤ) : L), ((1 : ℤ) : L))) ≤
        ∑ v : Fin k, fin_sum_inclusion (E'.z v) (h (-((v : ℕ) : ℤ))) :=
      Finset.sum_le_sum fun v _ => by
        show _ ≤ fin_sum_inclusion (w.truncated_composition_in_kernel P (E.z v)) (w.truncated_composition_in_kernel P ((E.h w.W.mass).box_sum_over_finite_set _))
        exact h_inner_le _ _
    have h_red : p_adic_norm_formula (E.box_sum_over_finite_set (((Q : ℤ) : L), ((1 : ℤ) : L))) = p_adic_norm_formula (h Q) := by
      rw [← h_res_eq, h_norm_preserved]
    have mv_poly_bounded : 20 * (k : ℝ) ^ 2 * (l * f₀ + 2 + 2) * (l + (l * f₀ + 2) + 2) =
        20 * (k : ℝ) ^ 2 * (l * f₀ + 4) * (l + l * f₀ + 4) := by ring
    have etale_lifting_3 : ∑ v : Fin k, fin_sum_inclusion (E'.z v) (h (-((v : ℕ) : ℤ))) - p_adic_norm_formula (h Q) ^ 2 ≤
        k * (2 * (∫ μ, (upper_bound_function_additive_combinatorics_sieve k f μ : ℝ)) - ∫ μ, (f μ : ℝ)) +
          20 * (k : ℝ) ^ 2 * (l * f₀ + 2 + 2) * (l + (l * f₀ + 2) + 2) := hB'
    rw [h_red]
    linarith

end additive_combinatorics_sieve.Field.field_galois_approximation
