module
public import Proofs.diophantine_approximation_majorant
public import Proofs.probabilistic_independence_4
public import Proofs.shear_matrix_equidistribution
public import Proofs.modular_assignment_setup

namespace entropy_decomposition_determinant.structure_equiv_lift
end entropy_decomposition_determinant.structure_equiv_lift
open entropy_decomposition_determinant.structure_equiv_lift

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace additive_combinatorics_sieve
open entropy_decomposition_determinant entropy_decomposition_determinant.probabilistic_independence_bounds normed_smul_metric_space

namespace main_distance_bound

theorem bound_a_plus_b_plus_ratio {S p a b q₁ dehydrate_polynomial : ℝ} (hS : 100 ≤ S) (hp : 0 ≤ p) (h_poly_pos_2 : 0 < dehydrate_polynomial)
    (ha : a ≤ p / q₁) (hb : b ≤ p / dehydrate_polynomial) (hq₁ : 100 * p * S ^ 60 ≤ q₁) (h_root_exists : 4 * p * S ^ 20 ≤ dehydrate_polynomial)
    (h_eq_q : dehydrate_polynomial * S ^ 40 ≤ q₁) : a + b + 12 * dehydrate_polynomial / q₁ ≤ delta_i S := by
  have hS1 : 1 ≤ S := by linarith
  set T : ℝ := S ^ 20 with hT
  have h_t_lower_bound : 48 ≤ T := by
    have : S ≤ S ^ 20 := le_self_pow₀ hS1 (by norm_num)
    linarith
  have valuation_subring_integral : 0 < T := by linarith
  have h_bound_78 : S ^ 40 = T * T := by rw [hT]; ring
  have h_div_le_self : S ^ 60 = T * T * T := by rw [hT]; ring
  have h_q1_ne_zero : 0 < q₁ := by
    have : 0 < dehydrate_polynomial * S ^ 40 := by rw [h_bound_78]; positivity
    linarith
  have e1 : p / q₁ ≤ 1 / (4 * T) := by
    rw [div_le_div_iff₀ h_q1_ne_zero (by positivity)]
    rw [h_div_le_self] at hq₁
    nlinarith [mul_nonneg hp valuation_subring_integral.le, mul_nonneg (mul_nonneg hp valuation_subring_integral.le) valuation_subring_integral.le]
  have e2 : p / dehydrate_polynomial ≤ 1 / (4 * T) := by
    rw [div_le_div_iff₀ h_poly_pos_2 (by positivity)]
    linarith
  have g_inverse_lipschitz : 12 * dehydrate_polynomial / q₁ ≤ 1 / (4 * T) := by
    rw [div_le_div_iff₀ h_q1_ne_zero (by positivity)]
    rw [h_bound_78] at h_eq_q
    nlinarith [mul_nonneg h_poly_pos_2.le valuation_subring_integral.le]
  have h_measure_bound_3 : delta_i S = 1 / T := by
    unfold delta_i
    rw [inv_pow, hT, one_div]
  rw [h_measure_bound_3]
  have eventually_property_c_at_top : 1 / (4 * T) = 1 / 4 * (1 / T) := (one_div_mul_one_div 4 T).symm
  have bounded_height_and_index_main_implication : 0 < 1 / T := by positivity
  linarith

theorem sqrt_log_growth_bound {S L : ℝ} (hL : 2 ≤ L) (hS : 1 ≤ S) (h_log_le_4 : Real.log S ≤ L) :
    0 ≤ 20 * √L * √(1 + Real.log (√L * S)) + 2 ∧ 20 * √L * √(1 + Real.log (√L * S)) + 2 ≤ 41 * L := by
  have l_pos : 0 < L := by linarith
  have hsL : 0 < √L := Real.sqrt_pos.mpr l_pos
  have h_one_le_sqrt : 1 ≤ √L := Real.one_le_sqrt.mpr (by linarith)
  have h_sqrt_le_l : √L ≤ L := Real.sqrt_le_iff.mpr ⟨by linarith, by nlinarith⟩
  have h_log_nonneg_14 : Real.log (√L * S) = Real.log √L + Real.log S := Real.log_mul hsL.ne' (by linarith)
  have h_log_sqrt_le : Real.log √L ≤ L := (Real.log_le_sub_one_of_pos hsL).trans (by linarith)
  have h0 : 0 ≤ Real.log (√L * S) := Real.log_nonneg (one_le_mul_of_one_le_of_one_le h_one_le_sqrt hS)
  have opaque_X_property_from_group_data : 1 + Real.log (√L * S) ≤ 3 * L := by linarith
  have key : √L * √(1 + Real.log (√L * S)) ≤ 2 * L := by
    rw [← Real.sqrt_mul l_pos.le]
    exact Real.sqrt_le_iff.mpr ⟨by linarith, by nlinarith⟩
  refine ⟨by positivity, ?_⟩
  have e : 20 * √L * √(1 + Real.log (√L * S)) = 20 * (√L * √(1 + Real.log (√L * S))) := by ring
  rw [e]
  linarith

theorem recursive_bound_chain {L l R : ℝ} {c₀ : ℕ} (hL : 2 ≤ L) (hl : 2 ≤ l) (h_log_le_self : Real.log l ≤ L)
    (r_nonneg : 0 ≤ R) (hR : R ≤ 41 * L) :
    (l⁻¹.toNNReal : ℝ) * (∑ _v : Fin 3, l * (l * L ^ c₀) +
      4000 * (((3 : ℕ) : ℝ) * (l * R + 3)) ^ 2 * Real.log (2 * ((6 : ℕ) : ℝ) * (((3 : ℕ) : ℝ) * (l * R + 3)))) ≤
      l * L ^ (c₀ + 40) := by
  have h_last_bound_4 : 0 < l := by linarith
  have l_pos : 0 < L := by linarith
  rw [Real.coe_toNNReal _ (inv_nonneg.mpr h_last_bound_4.le), inv_mul_le_iff₀ h_last_bound_4]
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, Nat.cast_ofNat]
  set T : ℝ := l * R + 3 with hT
  have implies_chain_step : 3 ≤ T := by have : 0 ≤ l * R := mul_nonneg h_last_bound_4.le r_nonneg; linarith
  have h_t_upper_bound : T ≤ 42 * (l * L) := by
    have h1 : l * R ≤ l * (41 * L) := mul_le_mul_of_nonneg_left hR h_last_bound_4.le
    have h2 : 4 ≤ l * L := by nlinarith
    linarith
  have lie_decomp : (1512 : ℝ) ≤ L ^ 11 := by
    have : (2 : ℝ) ^ 11 ≤ L ^ 11 := pow_le_pow_left₀ (by norm_num) hL 11
    norm_num at this ⊢; linarith
  have h_log_discr : Real.log L ≤ L := (Real.log_le_sub_one_of_pos l_pos).trans (by linarith)
  have pair_fst_arg : 2 * 6 * (3 * T) ≤ L ^ 11 * l * L := by
    have h1 : 2 * 6 * (3 * T) ≤ 1512 * (l * L) := by linarith
    have h2 : 1512 * (l * L) ≤ L ^ 11 * (l * L) := mul_le_mul_of_nonneg_right lie_decomp (by positivity)
    linarith
  have nonvanishing_log_representation : Real.log (2 * 6 * (3 * T)) ≤ 13 * L := by
    have h1 := Real.log_le_log (by positivity) pair_fst_arg
    rw [Real.log_mul (by positivity) l_pos.ne', Real.log_mul (by positivity) h_last_bound_4.ne', Real.log_pow] at h1
    push_cast at h1
    linarith
  have h_log_nonneg_29 : 0 ≤ Real.log (2 * 6 * (3 * T)) := Real.log_nonneg (by linarith)
  have hsq : (3 * T) ^ 2 ≤ (126 * (l * L)) ^ 2 := pow_le_pow_left₀ (by linarith) (by linarith) 2
  have hX : 4000 * (3 * T) ^ 2 * Real.log (2 * 6 * (3 * T)) ≤ 4000 * (126 * (l * L)) ^ 2 * (13 * L) := by
    have := mul_le_mul hsq nonvanishing_log_representation h_log_nonneg_29 (by positivity)
    nlinarith
  set M : ℝ := L ^ c₀ with hM
  have hM1 : 1 ≤ M := one_le_pow₀ (by linarith)
  have hK : (2 : ℝ) ^ 37 ≤ L ^ 37 := pow_le_pow_left₀ (by norm_num) hL 37
  have hC : 8 ≤ L ^ 3 := by
    have : (2 : ℝ) ^ 3 ≤ L ^ 3 := pow_le_pow_left₀ (by norm_num) hL 3
    norm_num at this; linarith
  have hsplit : L ^ (c₀ + 40) = M * L ^ 37 * L ^ 3 := by rw [hM, ← pow_add, ← pow_add]
  have pade_approx_main : L * L * L = L ^ 3 := by ring
  have key : 3 * M + 825552000 * L ^ 3 ≤ M * L ^ 37 * L ^ 3 := by
    have h1 : M * L ^ 3 * 2 ^ 37 ≤ M * L ^ 3 * L ^ 37 :=
      mul_le_mul_of_nonneg_left hK (by positivity)
    have h2 : M ≤ M * L ^ 3 := by nlinarith
    have h3 : L ^ 3 ≤ M * L ^ 3 := by nlinarith
    nlinarith
  have linear_le_tower : 0 ≤ l * l := by positivity
  calc (3 : ℝ) * (l * (l * M)) + 4000 * (3 * T) ^ 2 * Real.log (2 * 6 * (3 * T))
      ≤ 3 * (l * (l * M)) + 4000 * (126 * (l * L)) ^ 2 * (13 * L) := by linarith
    _ = (l * l) * (3 * M + 825552000 * L ^ 3) := by rw [← pade_approx_main]; ring
    _ ≤ (l * l) * (M * L ^ 37 * L ^ 3) := mul_le_mul_of_nonneg_left key linear_le_tower
    _ = l * (l * L ^ (c₀ + 40)) := by rw [hsplit]; ring

theorem linear_bound_by_power_seven {S L l R : ℝ} (hS : 100 ≤ S) (h_finrank_le_s : L ≤ S) (hl : 1 ≤ l) (hR : R ≤ 41 * L) :
    (l⁻¹.toNNReal : ℝ) * (((3 : ℕ) : ℝ) * (l * R + 3) + 2 * ((3 : ℕ) : ℝ)) ≤ S ^ 7 := by
  have h_last_bound_4 : 0 < l := by linarith
  rw [Real.coe_toNNReal _ (inv_nonneg.mpr h_last_bound_4.le), inv_mul_le_iff₀ h_last_bound_4]
  push_cast
  have c6_norm_bound : 138 ≤ S ^ 6 := by
    have : (100 : ℝ) ^ 6 ≤ S ^ 6 := pow_le_pow_left₀ (by norm_num) hS 6
    norm_num at this; linarith
  have h_pair_data : 138 * S ≤ S ^ 7 := by
    have : S ^ 7 = S ^ 6 * S := by ring
    rw [this]; nlinarith
  have h1 : l * R ≤ l * (41 * S) := mul_le_mul_of_nonneg_left (by linarith) h_last_bound_4.le
  have h2 : l * (138 * S) ≤ l * S ^ 7 := mul_le_mul_of_nonneg_left h_pair_data h_last_bound_4.le
  nlinarith

open Classical in
theorem dist_bound_convolution (w : main_construction_data_additive_combinatorics_sieve) {P : Nat.Primes} (h_card_bound_6 : 7 ≤ (P : ℕ)) {l : ℝ} (linear_le_tower : 2 ≤ l)
    {U : ℝ → ℝ≥0} (h_chi_mul_2 : Measurable U) (extension_defect : ∀ μ, U μ ≤ 1) {f g : ℝ → ℝ≥0} (hfm : Measurable f)
    (hgm : Measurable g) (degree_bound_result : ∀ μ, (f μ : ℝ) ≤ 3) (hg3 : ∀ μ, (g μ : ℝ) ≤ 3)
    (h_separation_4 : ∀ e₁ e₂ : saturation_set → ZMod (P : ℕ), proper_analytic_action_data (pair_height_add e₁ e₂) →
      one_point_weighted_sum_probabilistic_independence_bounds (P : ℕ) (fun i => ((degree_triple i : ℕ) : ℤ))
                                                                (fun v => l.toNNReal • w.convolution_decomposition_under_partition P U fun ω => e₁ ω + ((degree_triple v : ℕ) : ZMod (P : ℕ)) * e₂ ω) 6 =
        l.toNNReal • (w.convolution_decomposition_under_partition P f (fun ω => e₁ ω + 6 * e₂ ω) ⊞₂ w.convolution_decomposition_under_partition P g (fun ω => e₁ ω + 2 * e₂ ω)))
    {E₆ E' : saturation_set → ZMod ((P : ℕ) ^ 1)} (hE : proper_analytic_action_data (pair_height_add E₆ E')) {y : Fin 3 → w.A.M.F} {d : Fin 3 → ℝ}
    (hy : ∀ v, dist (w.A.field_map P (y v)) (w.cone_module_from_family P 1 (fun (_ : Unit) => zero_or_gamma_selector U)
      (fun (_ : Unit) ω => E₆ ω - ((6 - degree_triple v : ℕ) : ZMod ((P : ℕ) ^ 1)) * E' ω)) ≤ d v)
    {project_shifted_filter : w.A.M.F} {δ : ℝ}
    (hF : ∀ nd : Fin 3 → OnePoint (algebraic_closure_zmod P), Function.Injective nd →
      (∀ v, matrix_linear_form_apply (mod_p_independence_counting.shear_matrix_shear_matrix_equidistribution (degree_triple v)) (matrix_step_filtration_foundations.scaled_y0 (nd v)) = 0) → ∀ s : OnePoint (algebraic_closure_zmod P), s ∉ Set.range nd →
      (matrix_step_filtration_foundations.scaled_y0 s).1 * ((((6, 1) : ℤ × ℤ).2 : ℤ) : algebraic_closure_zmod P) = (matrix_step_filtration_foundations.scaled_y0 s).2 * ((((6, 1) : ℤ × ℤ).1 : ℤ) : algebraic_closure_zmod P) →
      ∀ z : OnePoint (algebraic_closure_zmod P) → (w.A.res P).M.F,
        dist (w.A.field_map P project_shifted_filter) (limit_of_frobenius_twists (P : ℕ) (Finset.univ.image nd) z s) ≤
          ∑ v, dist (w.A.field_map P (l.toNNReal • y v)) (z (nd v)) + 2 * ((3 : ℕ) : ℝ) + δ + |∑ v, (z (nd v)).step_mean|) :
    dist (w.A.field_map P (l⁻¹.toNNReal • project_shifted_filter))
        (w.cone_module_from_family P 1 (Sum.elim (fun (_ : Unit) => zero_or_gamma_selector f) (fun (_ : Unit) => zero_or_gamma_selector g))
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
  have alg_hom_result : ∀ v : Fin 3, w.cone_module_from_family P 1 (fun (_ : Unit) => zero_or_gamma_selector U)
      (fun (_ : Unit) ω => E₆ ω - ((6 - degree_triple v : ℕ) : ZMod ((P : ℕ) ^ 1)) * E' ω) =
        w.convolution_decomposition_under_partition P U (fun ω => e₁ ω + ((degree_triple v : ℕ) : ZMod (P : ℕ)) * e₂ ω) := by
    intro v
    rw [main_construction_data_additive_combinatorics_sieve.type_n_sum_unit_collapse, main_construction_data_additive_combinatorics_sieve.type1_sum_equals_type0_with_composed_embedding w h_card_bound_6 h_chi_mul_2 ⟨1, extension_defect⟩ (proper_analytic_all_c _)]
    congr 1
    funext ω
    simp only [Function.comp_apply]
    exact has_deriv_at_smul_single _ (hn3 v) ω
  have h_f_le_three : ∀ μ, f μ ≤ 3 := fun μ => by exact_mod_cast degree_bound_result μ
  have h_growth_bound_13 : ∀ μ, g μ ≤ 3 := fun μ => by exact_mod_cast hg3 μ
  have hT : w.cone_module_from_family P 1 (Sum.elim (fun (_ : Unit) => zero_or_gamma_selector f) (fun (_ : Unit) => zero_or_gamma_selector g))
        (Sum.elim (fun (_ : Unit) => E₆) (fun (_ : Unit) ω => E₆ ω - 4 * E' ω)) =
      w.convolution_decomposition_under_partition P f (fun ω => e₁ ω + 6 * e₂ ω) ⊞₂ w.convolution_decomposition_under_partition P g (fun ω => e₁ ω + 2 * e₂ ω) := by
    rw [main_construction_data_additive_combinatorics_sieve.type_n_sum_sumtype_split]
    simp only [Sum.elim_inl, Sum.elim_inr]
    rw [main_construction_data_additive_combinatorics_sieve.type1_sum_equals_type0_with_composed_embedding w h_card_bound_6 hfm ⟨3, h_f_le_three⟩ (proper_analytic_action_data.prod_fst_x hE),
      main_construction_data_additive_combinatorics_sieve.type1_sum_equals_type0_with_composed_embedding w h_card_bound_6 hgm ⟨3, h_growth_bound_13⟩ (proper_analytic_all_c 4)]
    have h_c6_eq : (distribution_concentration_property (P : ℕ) 0 ∘ E₆) = fun ω => e₁ ω + 6 * e₂ ω := funext h_valuation_six
    have norm_inv_two_complex_le_one : (distribution_concentration_property (P : ℕ) 0 ∘ fun ω => E₆ ω - 4 * E' ω) = fun ω => e₁ ω + 2 * e₂ ω := funext htwo
    rw [h_c6_eq, norm_inv_two_complex_le_one]
  set nd : Fin 3 → OnePoint (algebraic_closure_zmod P) := fun v => ((((degree_triple v : ℕ) : ℤ) : algebraic_closure_zmod P) : OnePoint (algebraic_closure_zmod P)) with hnd
  set scaled_ker_projection : Fin 3 → (w.A.res P).M.F :=
    fun v => l.toNNReal • w.convolution_decomposition_under_partition P U fun ω => e₁ ω + ((degree_triple v : ℕ) : ZMod (P : ℕ)) * e₂ ω with almost_every
  have hinj : Function.Injective nd := OnePoint.coe_injective.comp (coefficients_injective_mod_p h_card_bound_6)
  set z : OnePoint (algebraic_closure_zmod P) → (w.A.res P).M.F := fun x => scaled_ker_projection (Function.invFun nd x) with z_def
  have evaluation_degree_bound_weighted_homogeneity_evaluation_integrality : ∀ v, z (nd v) = scaled_ker_projection v := by
    intro v
    show scaled_ker_projection (Function.invFun nd (nd v)) = scaled_ker_projection v
    rw [Function.leftInverse_invFun hinj v]
  have height_bound_bilinear : ∀ v, matrix_linear_form_apply (mod_p_independence_counting.shear_matrix_shear_matrix_equidistribution (degree_triple v)) (matrix_step_filtration_foundations.scaled_y0 (nd v)) = 0 := by
    intro v
    simp [matrix_linear_form_apply, mod_p_independence_counting.shear_matrix_shear_matrix_equidistribution, matrix_step_filtration_foundations.scaled_y0, hnd]
  have six_not_in_range : (((6 : ℤ) : algebraic_closure_zmod P) : OnePoint (algebraic_closure_zmod P)) ∉ Set.range nd := by
    rintro ⟨v, boolean_component_weight⟩
    have h1 : (((degree_triple v : ℕ) : ℤ) : algebraic_closure_zmod P) = ((6 : ℤ) : algebraic_closure_zmod P) := OnePoint.coe_injective boolean_component_weight
    have h3 : (((6 - ((degree_triple v : ℕ) : ℤ)) : ℤ) : algebraic_closure_zmod P) = 0 := by
      rw [Int.cast_sub, ← h1, sub_self]
    rw [CharP.intCast_eq_zero_iff (algebraic_closure_zmod P) (P : ℕ)] at h3
    have h_projection : degree_triple v ≤ 3 := by fin_cases v <;> simp [degree_triple]
    have hpos : (0 : ℤ) < 6 - ((degree_triple v : ℕ) : ℤ) := by omega
    have hle := Int.le_of_dvd hpos h3
    have hP : (7 : ℤ) ≤ ((P : ℕ) : ℤ) := by exact_mod_cast h_card_bound_6
    omega
  have existence_special_eigenvector : (matrix_step_filtration_foundations.scaled_y0 (((6 : ℤ) : algebraic_closure_zmod P) : OnePoint (algebraic_closure_zmod P))).1 * ((((6, 1) : ℤ × ℤ).2 : ℤ) : algebraic_closure_zmod P) =
      (matrix_step_filtration_foundations.scaled_y0 (((6 : ℤ) : algebraic_closure_zmod P) : OnePoint (algebraic_closure_zmod P))).2 * ((((6, 1) : ℤ × ℤ).1 : ℤ) : algebraic_closure_zmod P) := by
    simp [matrix_step_filtration_foundations.scaled_y0]
  have h_norm_bound_4 := hF nd hinj height_bound_bilinear _ six_not_in_range existence_special_eigenvector z
  have hinf : limit_of_frobenius_twists (P : ℕ) (Finset.univ.image nd) z (((6 : ℤ) : algebraic_closure_zmod P) : OnePoint (algebraic_closure_zmod P)) =
      l.toNNReal • (w.convolution_decomposition_under_partition P f (fun ω => e₁ ω + 6 * e₂ ω) ⊞₂ w.convolution_decomposition_under_partition P g (fun ω => e₁ ω + 2 * e₂ ω)) := by
    rw [hnd, mod_p_independence_counting.eval_agrees_on_three_points P scaled_ker_projection z evaluation_degree_bound_weighted_homogeneity_evaluation_integrality]
    exact h_separation_4 e₁ e₂ h_lift_preserves_pair
  rw [hinf] at h_norm_bound_4
  have hsum : ∑ v, dist (w.A.field_map P (l.toNNReal • y v)) (z (nd v)) ≤ l * ∑ v, d v := by
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun v _ => ?_
    rw [evaluation_degree_bound_weighted_homogeneity_evaluation_integrality]
    simp only [almost_every]
    rw [← alg_hom_result v, matroid_structure_entropy_decomposition_determinant_3.proj_smul_x, normed_smul_metric_space.dist_smul_nnreal, Real.coe_toNNReal _ h_last_bound_4.le]
    exact mul_le_mul_of_nonneg_left (hy v) h_last_bound_4.le
  have h_sieve_weight_2 : ∑ v, (z (nd v)).step_mean = 0 := by
    refine Finset.sum_eq_zero fun v _ => ?_
    rw [evaluation_degree_bound_weighted_homogeneity_evaluation_integrality]
    simp only [almost_every]
    rw [← alg_hom_result v, step_function_structure_entropy_decomposition_determinant.rho_uniform_decomposition,
      w.has_zero_mean P h_card_bound_6 (fun _ => bounded_measurable_integrable_additive_combinatorics_sieve h_chi_mul_2 ⟨1, extension_defect⟩) (mod_p_independence_counting.equidistributed_constant_extension (proper_analytic_all_c _)), mul_zero]
  rw [h_sieve_weight_2, abs_zero, add_zero] at h_norm_bound_4
  have hinv : l⁻¹.toNNReal * l.toNNReal = 1 := by
    rw [← Real.toNNReal_mul (inv_nonneg.mpr h_last_bound_4.le), inv_mul_cancel₀ h_last_bound_4.ne', Real.toNNReal_one]
  have h_rk_apply : w.convolution_decomposition_under_partition P f (fun ω => e₁ ω + 6 * e₂ ω) ⊞₂ w.convolution_decomposition_under_partition P g (fun ω => e₁ ω + 2 * e₂ ω) =
      l⁻¹.toNNReal • (l.toNNReal • (w.convolution_decomposition_under_partition P f (fun ω => e₁ ω + 6 * e₂ ω) ⊞₂
        w.convolution_decomposition_under_partition P g (fun ω => e₁ ω + 2 * e₂ ω))) := by
    rw [smul_smul, hinv, one_smul]
  rw [hT, h_rk_apply, matroid_structure_entropy_decomposition_determinant_3.proj_smul_x, normed_smul_metric_space.dist_smul_nnreal, Real.toNNReal_inv, NNReal.coe_inv,
    Real.coe_toNNReal _ h_last_bound_4.le]
  have key : dist (w.A.field_map P project_shifted_filter) (l.toNNReal • (w.convolution_decomposition_under_partition P f (fun ω => e₁ ω + 6 * e₂ ω) ⊞₂
      w.convolution_decomposition_under_partition P g (fun ω => e₁ ω + 2 * e₂ ω))) ≤ l * ∑ v, d v + (6 + δ) := by
    have reduction_coordinate_height_dichotomy : (2 : ℝ) * ((3 : ℕ) : ℝ) = 6 := by norm_num
    linarith
  calc l⁻¹ * dist (w.A.field_map P project_shifted_filter) _ ≤ l⁻¹ * (l * ∑ v, d v + (6 + δ)) :=
        mul_le_mul_of_nonneg_left key (inv_nonneg.mpr h_last_bound_4.le)
    _ = ∑ v, d v + (6 + δ) / l := by field_simp

end main_distance_bound

end additive_combinatorics_sieve
