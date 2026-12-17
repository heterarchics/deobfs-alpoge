module
public import Proofs.analytic_bound_estimates
public import Proofs.galois_field_major_prop
public import Proofs.field_sieve_approximation_2
public import Proofs.projection_module_properties
public import Proofs.field_galois_approximation_4

namespace entropy_decomposition_determinant.structure_equiv_lift
end entropy_decomposition_determinant.structure_equiv_lift
open entropy_decomposition_determinant.structure_equiv_lift

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators NumberField
noncomputable section
namespace additive_combinatorics_sieve.Field.field_galois_approximation
open entropy_decomposition_determinant entropy_decomposition_determinant.probabilistic_independence_bounds normed_smul_metric_space additive_combinatorics_sieve.Field additive_combinatorics_sieve


variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

namespace main_distance_bound

open Classical in
theorem dist_bound_convolution (w : main_construction_data_additive_combinatorics_sieve L) {P : Nat.Primes} (hP : P ∈ w.multiplicative_submultiplicative) (h_card_bound_6 : 7 ≤ (P : ℕ)) {l : ℝ} (linear_le_tower : 2 ≤ l)
    {U : ℝ → ℝ≥0} (h_chi_mul_2 : Measurable U) (extension_defect : ∀ μ, U μ ≤ 1) {f g : ℝ → ℝ≥0} (hfm : Measurable f)
    (hgm : Measurable g) (degree_bound_result : ∀ μ, (f μ : ℝ) ≤ 3) (hg3 : ∀ μ, (g μ : ℝ) ≤ 3)
    (h_separation_4 : ∀ e₁ e₂ : saturation_set → ZMod (P : ℕ), proper_analytic_action_data (pair_height_add e₁ e₂) →
      one_point_weighted_sum_probabilistic_independence_bounds (P : ℕ) (fun i => ((degree_triple i : ℕ) : ℤ))
                                                                (fun v => l.toNNReal • w.omega_is_good.convolution_decomposition_under_partition P U fun ω => e₁ ω + ((degree_triple v : ℕ) : ZMod (P : ℕ)) * e₂ ω) 6 =
        l.toNNReal • (w.omega_is_good.convolution_decomposition_under_partition P f (fun ω => e₁ ω + 6 * e₂ ω) ⊞₂ w.omega_is_good.convolution_decomposition_under_partition P g (fun ω => e₁ ω + 2 * e₂ ω)))
    {E₆ E' : saturation_set → ZMod ((P : ℕ) ^ 1)} (hE : proper_analytic_action_data (pair_height_add E₆ E')) {y : Fin 3 → w.W.M.F} {d : Fin 3 → ℝ}
    (hy : ∀ v, dist (w.truncated_composition_in_kernel P (y v)) (w.omega_is_good.cone_module_from_family P 1 (fun (_ : Unit) => zero_or_gamma_selector U)
      (fun (_ : Unit) ω => E₆ ω - ((6 - degree_triple v : ℕ) : ZMod ((P : ℕ) ^ 1)) * E' ω)) ≤ d v)
    {project_shifted_filter : w.W.M.F} {δ : ℝ}
    (hF : ∀ nd : Fin 3 → OnePoint (algebraic_closure_zmod P), Function.Injective nd →
      (∀ v, linear_form_apply_field_galois_approximation (w.ι P hP) ((mod_p_independence_counting.shear_matrix_shear_matrix_equidistribution (degree_triple v)).map (Int.cast : ℤ → 𝓞 L)) (matrix_step_filtration_foundations.scaled_y0 (nd v)) = 0) →
      ∀ s : OnePoint (algebraic_closure_zmod P), s ∉ Set.range nd →
      (matrix_step_filtration_foundations.scaled_y0 s).1 * ((((6, 1) : ℤ × ℤ).2 : ℤ) : algebraic_closure_zmod P) = (matrix_step_filtration_foundations.scaled_y0 s).2 * ((((6, 1) : ℤ × ℤ).1 : ℤ) : algebraic_closure_zmod P) →
      ∀ z : OnePoint (algebraic_closure_zmod P) → (w.A.res P).M.F,
        dist (w.truncated_composition_in_kernel P project_shifted_filter) (limit_of_frobenius_twists (P : ℕ) (Finset.univ.image nd) z s) ≤
          ∑ v, dist (w.truncated_composition_in_kernel P (l.toNNReal • y v)) (z (nd v)) + 2 * ((3 : ℕ) : ℝ) + δ + |∑ v, (z (nd v)).step_mean|) :
    dist (w.truncated_composition_in_kernel P (l⁻¹.toNNReal • project_shifted_filter))
        (w.omega_is_good.cone_module_from_family P 1 (Sum.elim (fun (_ : Unit) => zero_or_gamma_selector f) (fun (_ : Unit) => zero_or_gamma_selector g))
          (Sum.elim (fun (_ : Unit) => E₆) (fun (_ : Unit) ω => E₆ ω - 4 * E' ω))) ≤
      ∑ v, d v + (6 + δ) / l := by
  have : Fact (P : ℕ).Prime := ⟨P.2⟩
  have h_last_bound_4 : 0 < l := by linarith
  set χ : ZMod ((P : ℕ) ^ 1) ≃+* ZMod (P : ℕ) := ZMod.ringEquivCongr (pow_one (P : ℕ)) with hχ
  have h_bit_decode_eq : ∀ x : ZMod ((P : ℕ) ^ 1), distribution_concentration_property (P : ℕ) 0 x = χ x := by
    intro x
    rw [teichmuller_zero_is_cast (p := (P : ℕ)) (n := 0) x]
    exact RingHom.congr_fun (RingHom.ext_zmod (ZMod.castHom _ (ZMod (P : ℕ)))
      (χ : ZMod ((P : ℕ) ^ 1) →+* ZMod (P : ℕ))) x
  set e₁ : saturation_set → ZMod (P : ℕ) := fun ω => χ (E₆ ω - 6 * E' ω) with he₁
  set e₂ : saturation_set → ZMod (P : ℕ) := fun ω => χ (E' ω) with he₂
  have h_lift_preserves_pair : proper_analytic_action_data (pair_height_add e₁ e₂) := by
    let g : ZMod ((P : ℕ) ^ 1) × ZMod ((P : ℕ) ^ 1) ≃ ZMod (P : ℕ) × ZMod (P : ℕ) :=
      { toFun := fun x => (χ (x.1 - 6 * x.2), χ x.2)
        invFun := fun x => (χ.symm x.1 + 6 * χ.symm x.2, χ.symm x.2)
        left_inv := fun x => by simp
        right_inv := fun x => by simp }
    exact hE.comp (equiv_is_measurable g)
  have has_deriv_at_smul_single : ∀ k : ℕ, k ≤ 6 → ∀ ω,
      distribution_concentration_property (P : ℕ) 0 (E₆ ω - ((6 - k : ℕ) : ZMod ((P : ℕ) ^ 1)) * E' ω) = e₁ ω + (k : ZMod (P : ℕ)) * e₂ ω := by
    intro k hk ω
    rw [h_bit_decode_eq]
    simp only [he₁, he₂, Nat.cast_sub hk, map_sub, map_mul, map_natCast, map_ofNat]
    ring
  have h_valuation_six : ∀ ω, distribution_concentration_property (P : ℕ) 0 (E₆ ω) = e₁ ω + 6 * e₂ ω := by
    intro ω
    rw [h_bit_decode_eq]
    simp only [he₁, he₂, map_sub, map_mul, map_ofNat]
    ring
  have htwo : ∀ ω, distribution_concentration_property (P : ℕ) 0 (E₆ ω - 4 * E' ω) = e₁ ω + 2 * e₂ ω := by
    intro ω
    rw [h_bit_decode_eq]
    simp only [he₁, he₂, map_sub, map_mul, map_ofNat]
    ring
  have proper_analytic_all_c : ∀ c : ZMod ((P : ℕ) ^ 1), proper_analytic_action_data fun ω => E₆ ω - c * E' ω := by
    intro c
    have h := mod_p_independence_counting.linear_combination_preserves_property_shear_matrix_equidistribution hE (-c)
    have e : (fun ω => E₆ ω - c * E' ω) = fun ω => E₆ ω + -c * E' ω := by
      funext ω; ring
    rw [e]; exact h
  have hn3 : ∀ v : Fin 3, degree_triple v ≤ 6 := by
    intro v; fin_cases v <;> simp [degree_triple]
  have alg_hom_result : ∀ v : Fin 3, w.omega_is_good.cone_module_from_family P 1 (fun (_ : Unit) => zero_or_gamma_selector U)
      (fun (_ : Unit) ω => E₆ ω - ((6 - degree_triple v : ℕ) : ZMod ((P : ℕ) ^ 1)) * E' ω) =
        w.omega_is_good.convolution_decomposition_under_partition P U (fun ω => e₁ ω + ((degree_triple v : ℕ) : ZMod (P : ℕ)) * e₂ ω) := by
    intro v
    rw [additive_combinatorics_sieve.main_construction_data_additive_combinatorics_sieve.type_n_sum_unit_collapse, additive_combinatorics_sieve.main_construction_data_additive_combinatorics_sieve.type1_sum_equals_type0_with_composed_embedding w.omega_is_good h_card_bound_6 h_chi_mul_2 ⟨1, extension_defect⟩ (proper_analytic_all_c _)]
    congr 1
    funext ω
    simp only [Function.comp_apply]
    exact has_deriv_at_smul_single _ (hn3 v) ω
  have h_f_le_three : ∀ μ, f μ ≤ 3 := fun μ => by exact_mod_cast degree_bound_result μ
  have h_growth_bound_13 : ∀ μ, g μ ≤ 3 := fun μ => by exact_mod_cast hg3 μ
  have hT : w.omega_is_good.cone_module_from_family P 1 (Sum.elim (fun (_ : Unit) => zero_or_gamma_selector f) (fun (_ : Unit) => zero_or_gamma_selector g))
        (Sum.elim (fun (_ : Unit) => E₆) (fun (_ : Unit) ω => E₆ ω - 4 * E' ω)) =
      w.omega_is_good.convolution_decomposition_under_partition P f (fun ω => e₁ ω + 6 * e₂ ω) ⊞₂ w.omega_is_good.convolution_decomposition_under_partition P g (fun ω => e₁ ω + 2 * e₂ ω) := by
    rw [additive_combinatorics_sieve.main_construction_data_additive_combinatorics_sieve.type_n_sum_sumtype_split]
    simp only [Sum.elim_inl, Sum.elim_inr]
    rw [additive_combinatorics_sieve.main_construction_data_additive_combinatorics_sieve.type1_sum_equals_type0_with_composed_embedding w.omega_is_good h_card_bound_6 hfm ⟨3, h_f_le_three⟩ (proper_analytic_action_data.prod_fst_x hE),
      additive_combinatorics_sieve.main_construction_data_additive_combinatorics_sieve.type1_sum_equals_type0_with_composed_embedding w.omega_is_good h_card_bound_6 hgm ⟨3, h_growth_bound_13⟩ (proper_analytic_all_c 4)]
    have h_c6_eq : (distribution_concentration_property (P : ℕ) 0 ∘ E₆) = fun ω => e₁ ω + 6 * e₂ ω := funext h_valuation_six
    have norm_inv_two_complex_le_one : (distribution_concentration_property (P : ℕ) 0 ∘ fun ω => E₆ ω - 4 * E' ω) = fun ω => e₁ ω + 2 * e₂ ω := funext htwo
    rw [h_c6_eq, norm_inv_two_complex_le_one]
  set nd : Fin 3 → OnePoint (algebraic_closure_zmod P) := fun v => ((((degree_triple v : ℕ) : ℤ) : algebraic_closure_zmod P) : OnePoint (algebraic_closure_zmod P)) with hnd
  set scaled_ker_projection : Fin 3 → (w.A.res P).M.F :=
    fun v => l.toNNReal • w.omega_is_good.convolution_decomposition_under_partition P U fun ω => e₁ ω + ((degree_triple v : ℕ) : ZMod (P : ℕ)) * e₂ ω with almost_every
  have hinj : Function.Injective nd := OnePoint.coe_injective.comp (coefficients_injective_mod_p h_card_bound_6)
  set z : OnePoint (algebraic_closure_zmod P) → (w.A.res P).M.F := fun x => scaled_ker_projection (Function.invFun nd x) with z_def
  have evaluation_degree_bound_weighted_homogeneity_evaluation_integrality : ∀ v, z (nd v) = scaled_ker_projection v := by
    intro v
    show scaled_ker_projection (Function.invFun nd (nd v)) = scaled_ker_projection v
    rw [Function.leftInverse_invFun hinj v]
  have height_bound_bilinear : ∀ v, linear_form_apply_field_galois_approximation (w.ι P hP) ((mod_p_independence_counting.shear_matrix_shear_matrix_equidistribution (degree_triple v)).map (Int.cast : ℤ → 𝓞 L)) (matrix_step_filtration_foundations.scaled_y0 (nd v)) = 0 := by
    intro v
    simp [linear_form_apply_field_galois_approximation, mod_p_independence_counting.shear_matrix_shear_matrix_equidistribution, matrix_step_filtration_foundations.scaled_y0, hnd, Matrix.map_apply]
  have six_not_in_range : (((6 : ℤ) : algebraic_closure_zmod P) : OnePoint (algebraic_closure_zmod P)) ∉ Set.range nd := by
    rintro ⟨v, boolean_component_weight⟩
    have h1 : (((degree_triple v : ℕ) : ℤ) : algebraic_closure_zmod P) = ((6 : ℤ) : algebraic_closure_zmod P) := OnePoint.coe_injective boolean_component_weight
    have h3 : (((6 - ((degree_triple v : ℕ) : ℤ)) : ℤ) : algebraic_closure_zmod P) = 0 := by
      rw [Int.cast_sub, ← h1, sub_self]
    rw [CharP.intCast_eq_zero_iff (algebraic_closure_zmod P) (P : ℕ)] at h3
    have h_projection : degree_triple v ≤ 3 := by fin_cases v <;> simp [degree_triple]
    have hpos : (0 : ℤ) < 6 - ((degree_triple v : ℕ) : ℤ) := by omega
    have hle := Int.le_of_dvd hpos h3
    have hP' : (7 : ℤ) ≤ ((P : ℕ) : ℤ) := by exact_mod_cast h_card_bound_6
    omega
  have existence_special_eigenvector : (matrix_step_filtration_foundations.scaled_y0 (((6 : ℤ) : algebraic_closure_zmod P) : OnePoint (algebraic_closure_zmod P))).1 * ((((6, 1) : ℤ × ℤ).2 : ℤ) : algebraic_closure_zmod P) =
      (matrix_step_filtration_foundations.scaled_y0 (((6 : ℤ) : algebraic_closure_zmod P) : OnePoint (algebraic_closure_zmod P))).2 * ((((6, 1) : ℤ × ℤ).1 : ℤ) : algebraic_closure_zmod P) := by
    simp [matrix_step_filtration_foundations.scaled_y0]
  have h_norm_bound_4 := hF nd hinj height_bound_bilinear _ six_not_in_range existence_special_eigenvector z
  have hinf : limit_of_frobenius_twists (P : ℕ) (Finset.univ.image nd) z (((6 : ℤ) : algebraic_closure_zmod P) : OnePoint (algebraic_closure_zmod P)) =
      l.toNNReal • (w.omega_is_good.convolution_decomposition_under_partition P f (fun ω => e₁ ω + 6 * e₂ ω) ⊞₂ w.omega_is_good.convolution_decomposition_under_partition P g (fun ω => e₁ ω + 2 * e₂ ω)) := by
    rw [hnd, mod_p_independence_counting.eval_agrees_on_three_points P scaled_ker_projection z evaluation_degree_bound_weighted_homogeneity_evaluation_integrality]
    exact h_separation_4 e₁ e₂ h_lift_preserves_pair
  rw [hinf] at h_norm_bound_4
  have hsum : ∑ v, dist (w.truncated_composition_in_kernel P (l.toNNReal • y v)) (z (nd v)) ≤ l * ∑ v, d v := by
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun v _ => ?_
    rw [evaluation_degree_bound_weighted_homogeneity_evaluation_integrality]
    simp only [almost_every]
    rw [← alg_hom_result v, w.projection_is_homogeneous_nnreal]
    erw [normed_smul_metric_space.dist_smul_nnreal]
    rw [Real.coe_toNNReal _ h_last_bound_4.le]
    exact mul_le_mul_of_nonneg_left (hy v) h_last_bound_4.le
  have h_sieve_weight_2 : ∑ v, (z (nd v)).step_mean = 0 := by
    refine Finset.sum_eq_zero fun v _ => ?_
    rw [evaluation_degree_bound_weighted_homogeneity_evaluation_integrality]
    simp only [almost_every]
    rw [← alg_hom_result v]
    erw [step_function_structure_entropy_decomposition_determinant.rho_uniform_decomposition]
    erw [w.omega_is_good.has_zero_mean P h_card_bound_6 (fun _ => bounded_measurable_integrable_additive_combinatorics_sieve h_chi_mul_2 ⟨1, extension_defect⟩) (mod_p_independence_counting.equidistributed_constant_extension (proper_analytic_all_c _)), mul_zero]
  rw [h_sieve_weight_2, abs_zero, add_zero] at h_norm_bound_4
  have hinv : l⁻¹.toNNReal * l.toNNReal = 1 := by
    rw [← Real.toNNReal_mul (inv_nonneg.mpr h_last_bound_4.le), inv_mul_cancel₀ h_last_bound_4.ne', Real.toNNReal_one]
  have h_rk_apply : w.omega_is_good.convolution_decomposition_under_partition P f (fun ω => e₁ ω + 6 * e₂ ω) ⊞₂ w.omega_is_good.convolution_decomposition_under_partition P g (fun ω => e₁ ω + 2 * e₂ ω) =
      l⁻¹.toNNReal • (l.toNNReal • (w.omega_is_good.convolution_decomposition_under_partition P f (fun ω => e₁ ω + 6 * e₂ ω) ⊞₂
        w.omega_is_good.convolution_decomposition_under_partition P g (fun ω => e₁ ω + 2 * e₂ ω))) := by
    rw [smul_smul, hinv, one_smul]
  rw [hT, h_rk_apply, w.projection_is_homogeneous_nnreal]
  erw [normed_smul_metric_space.dist_smul_nnreal]
  rw [Real.toNNReal_inv, NNReal.coe_inv,
    Real.coe_toNNReal _ h_last_bound_4.le]
  have key : dist (w.truncated_composition_in_kernel P project_shifted_filter) (l.toNNReal • (w.omega_is_good.convolution_decomposition_under_partition P f (fun ω => e₁ ω + 6 * e₂ ω) ⊞₂
      w.omega_is_good.convolution_decomposition_under_partition P g (fun ω => e₁ ω + 2 * e₂ ω))) ≤ l * ∑ v, d v + (6 + δ) := by
    have reduction_coordinate_height_dichotomy : (2 : ℝ) * ((3 : ℕ) : ℝ) = 6 := by norm_num
    linarith
  calc l⁻¹ * dist (w.truncated_composition_in_kernel P project_shifted_filter) _ ≤ l⁻¹ * (l * ∑ v, d v + (6 + δ)) :=
        mul_le_mul_of_nonneg_left key (inv_nonneg.mpr h_last_bound_4.le)
    _ = ∑ v, d v + (6 + δ) / l := by field_simp

end main_distance_bound

end additive_combinatorics_sieve.Field.field_galois_approximation
