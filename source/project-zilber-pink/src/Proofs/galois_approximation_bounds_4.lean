module
public import Proofs.galois_field_major_prop
public import Proofs.probabilistic_independence_4
public import Proofs.main_distance_bound
public import Proofs.mod_p_counting_independence
public import Proofs.regularity_error_bound
public import Proofs.large_sieve_local
public import Proofs.rational_approximation_distance
public import Proofs.rational_approximation_bound_2
public import Proofs.projection_module_properties
public import Proofs.reduction_mod_prime_power
public import Proofs.measure_lattice_good_pair
public import Proofs.cone_module_approximation
public import Proofs.analytic_bound_estimates
public import Proofs.weighted_prime_exception

namespace entropy_decomposition_determinant.structure_equiv_lift
end entropy_decomposition_determinant.structure_equiv_lift
open entropy_decomposition_determinant.structure_equiv_lift

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators NumberField
noncomputable section
namespace additive_combinatorics_sieve.Field.field_galois_approximation
open entropy_decomposition_determinant entropy_decomposition_determinant.probabilistic_independence_bounds normed_smul_metric_space additive_combinatorics_sieve.Field

attribute [-instance] entropy_decomposition_determinant.measure_minkowski_constructions.instFactPrimeValNat_proofsroofs

set_option maxHeartbeats 800000


private theorem field_element_sum_bound_field_galois_approximation {S p a b q₁ dehydrate_polynomial d : ℝ} (hS : 100 ≤ S) (hp : 0 ≤ p) (h_poly_pos_2 : 0 < dehydrate_polynomial)
    (ha : a ≤ p / q₁) (hb : b ≤ p / dehydrate_polynomial) (hq₁ : 100 * p * S ^ 60 ≤ q₁) (h_root_exists : 4 * p * S ^ 20 ≤ dehydrate_polynomial)
    (h_eq_q : dehydrate_polynomial * S ^ 40 ≤ q₁) (moller_character_formula : 0 ≤ d) (hd : d ≤ S) : a + b + 12 * d * dehydrate_polynomial / q₁ ≤ delta_i S := by
  have hS0 : 0 < S := by linarith
  have hS1 : 1 ≤ S := by linarith
  have hu0 : 0 < S ^ 20 := by positivity
  have h_q1_ne_zero : 0 < q₁ := lt_of_lt_of_le (by positivity) h_eq_q
  have h_measure_bound_3 : delta_i S = 1 / S ^ 20 := by unfold delta_i; rw [inv_pow, one_div]
  have h_pow_le_pow_35 : S ^ 20 ≤ S ^ 60 := pow_le_pow_right₀ hS1 (by norm_num)
  have h1 : p / q₁ ≤ 1 / (100 * S ^ 20) := by
    rw [div_le_div_iff₀ h_q1_ne_zero (by positivity)]
    have : 100 * p * S ^ 20 ≤ 100 * p * S ^ 60 := mul_le_mul_of_nonneg_left h_pow_le_pow_35 (by positivity)
    linarith
  have h2 : p / dehydrate_polynomial ≤ 1 / (4 * S ^ 20) := by
    rw [div_le_div_iff₀ h_poly_pos_2 (by positivity)]
    linarith
  have u_pow_pos : 48 ≤ S ^ 19 := le_trans (by linarith) (le_self_pow₀ hS1 (by norm_num : (19 : ℕ) ≠ 0))
  have h3 : 12 * d * dehydrate_polynomial / q₁ ≤ 1 / (4 * S ^ 20) := by
    rw [div_le_div_iff₀ h_q1_ne_zero (by positivity)]
    have h_k_pos_2 : S ^ 40 = S * S ^ 19 * S ^ 20 := by ring
    have matrix_right_inverse : 48 * d * S ^ 20 ≤ S * S ^ 19 * S ^ 20 := by
      have : 48 * d ≤ S * S ^ 19 := by nlinarith
      exact mul_le_mul_of_nonneg_right this hu0.le
    have matrix_left_inverse : dehydrate_polynomial * (48 * d * S ^ 20) ≤ dehydrate_polynomial * S ^ 40 := by
      rw [h_k_pos_2]; exact mul_le_mul_of_nonneg_left matrix_right_inverse h_poly_pos_2.le
    nlinarith
  have h4 : 1 / (100 * S ^ 20) + 1 / (4 * S ^ 20) + 1 / (4 * S ^ 20) ≤ 1 / S ^ 20 := by
    rw [div_add_div _ _ (by positivity) (by positivity), div_add_div _ _ (by positivity) (by positivity),
      div_le_div_iff₀ (by positivity) hu0]
    nlinarith
  rw [h_measure_bound_3]
  linarith

private theorem log_sum_power_bound {AuxiliaryDataStructure l R supported_by_K_only : ℝ} {c₀ : ℕ} (hL : 2 ≤ AuxiliaryDataStructure) (hl : 2 ≤ l)
    (h_log_le_self : Real.log l ≤ AuxiliaryDataStructure) (r_nonneg : 0 ≤ R) (hR : R ≤ 41 * AuxiliaryDataStructure) (hc0 : 0 ≤ supported_by_K_only) (hc : supported_by_K_only ≤ AuxiliaryDataStructure) :
    (l⁻¹.toNNReal : ℝ) * (∑ _v : Fin 3, l * (l * AuxiliaryDataStructure ^ c₀) +
      4 * supported_by_K_only * (((3 : ℕ) : ℝ) * (l * R + 3)) ^ 2 * Real.log (2 * ((6 : ℕ) : ℝ) * (((3 : ℕ) : ℝ) * (l * R + 3)))) ≤
      l * AuxiliaryDataStructure ^ (c₀ + 41) := by
  have h := additive_combinatorics_sieve.main_distance_bound.recursive_bound_chain (c₀ := c₀) hL hl h_log_le_self r_nonneg hR
  set A : ℝ := ∑ _v : Fin 3, l * (l * AuxiliaryDataStructure ^ c₀) with hA
  set X : ℝ := (((3 : ℕ) : ℝ) * (l * R + 3)) ^ 2 * Real.log (2 * ((6 : ℕ) : ℝ) * (((3 : ℕ) : ℝ) * (l * R + 3)))
    with hX
  have h_last_bound_4 : 0 < l := by linarith
  have h_poly_coeff_nonneg : 0 ≤ A := Finset.sum_nonneg fun _ _ => by positivity
  have h_log_height_nonneg_3 : 0 ≤ X := by
    refine mul_nonneg (sq_nonneg _) (Real.log_nonneg ?_)
    push_cast
    nlinarith
  have complexification_tensor_lift_2 : 1 ≤ AuxiliaryDataStructure := by linarith
  have e1 : 4 * supported_by_K_only * (((3 : ℕ) : ℝ) * (l * R + 3)) ^ 2 *
      Real.log (2 * ((6 : ℕ) : ℝ) * (((3 : ℕ) : ℝ) * (l * R + 3))) = 4 * supported_by_K_only * X := by rw [hX]; ring
  have e2 : 4000 * (((3 : ℕ) : ℝ) * (l * R + 3)) ^ 2 *
      Real.log (2 * ((6 : ℕ) : ℝ) * (((3 : ℕ) : ℝ) * (l * R + 3))) = 4000 * X := by rw [hX]; ring
  rw [e2] at h
  rw [e1]
  have hk : (0 : ℝ) ≤ (l⁻¹.toNNReal : ℝ) := NNReal.coe_nonneg _
  have hb : A + 4 * supported_by_K_only * X ≤ AuxiliaryDataStructure * (A + 4000 * X) := by nlinarith
  calc (l⁻¹.toNNReal : ℝ) * (A + 4 * supported_by_K_only * X) ≤ (l⁻¹.toNNReal : ℝ) * (AuxiliaryDataStructure * (A + 4000 * X)) :=
        mul_le_mul_of_nonneg_left hb hk
    _ = AuxiliaryDataStructure * ((l⁻¹.toNNReal : ℝ) * (A + 4000 * X)) := by ring
    _ ≤ AuxiliaryDataStructure * (l * AuxiliaryDataStructure ^ (c₀ + 40)) := mul_le_mul_of_nonneg_left h (by linarith)
    _ = l * AuxiliaryDataStructure ^ (c₀ + 41) := by ring

private theorem matrix_determinant_and_house_bound (L : Type) [Field L] [NumberField L] :
    (∀ v : Fin 3, ((additive_combinatorics_sieve.mod_p_independence_counting.shear_matrix_shear_matrix_equidistribution (degree_triple v)).map (Int.cast : ℤ → 𝓞 L)).det = 1) ∧
      (Pairwise fun v v' : Fin 3 =>
        (additive_combinatorics_sieve.mod_p_independence_counting.shear_matrix_shear_matrix_equidistribution (degree_triple v)).map (Int.cast : ℤ → 𝓞 L) 0 0 *
            (additive_combinatorics_sieve.mod_p_independence_counting.shear_matrix_shear_matrix_equidistribution (degree_triple v')).map (Int.cast : ℤ → 𝓞 L) 0 1 -
          (additive_combinatorics_sieve.mod_p_independence_counting.shear_matrix_shear_matrix_equidistribution (degree_triple v)).map (Int.cast : ℤ → 𝓞 L) 0 1 *
            (additive_combinatorics_sieve.mod_p_independence_counting.shear_matrix_shear_matrix_equidistribution (degree_triple v')).map (Int.cast : ℤ → 𝓞 L) 0 0 ≠ 0) ∧
      (∀ (v : Fin 3) (i j : Fin 2),
        NumberField.house ((((additive_combinatorics_sieve.mod_p_independence_counting.shear_matrix_shear_matrix_equidistribution (degree_triple v)).map (Int.cast : ℤ → 𝓞 L) i j : 𝓞 L)) : L) ≤
          ((6 : ℕ) : ℝ)) ∧
      (∀ v : Fin 3, (additive_combinatorics_sieve.mod_p_independence_counting.shear_matrix_shear_matrix_equidistribution (degree_triple v)).map (Int.cast : ℤ → 𝓞 L) 0 0 * ((((6, 1) : ℤ × ℤ).1 : ℤ) : 𝓞 L) +
        (additive_combinatorics_sieve.mod_p_independence_counting.shear_matrix_shear_matrix_equidistribution (degree_triple v)).map (Int.cast : ℤ → 𝓞 L) 0 1 * ((((6, 1) : ℤ × ℤ).2 : ℤ) : 𝓞 L) ≠ 0) := by
  obtain ⟨differentiability_of_matrix_determinant, hap, hH, -, hoff, -⟩ := additive_combinatorics_sieve.mod_p_independence_counting.three_shear_matrices_properties
  refine ⟨fun v => ?_, fun v v' h_mul_self_sqrt => ?_, fun v i j => ?_, fun v => ?_⟩
  · rw [show (additive_combinatorics_sieve.mod_p_independence_counting.shear_matrix_shear_matrix_equidistribution (degree_triple v)).map (Int.cast : ℤ → 𝓞 L) =
      (Int.castRingHom (𝓞 L)).mapMatrix (additive_combinatorics_sieve.mod_p_independence_counting.shear_matrix_shear_matrix_equidistribution (degree_triple v)) from rfl, ← RingHom.map_det, differentiability_of_matrix_determinant v, map_one]
  · have h := hap h_mul_self_sqrt
    simp only [Matrix.map_apply]
    exact_mod_cast h
  · simp only [Matrix.map_apply]
    rw [show (((additive_combinatorics_sieve.mod_p_independence_counting.shear_matrix_shear_matrix_equidistribution (degree_triple v) i j : ℤ) : 𝓞 L) : L) = ((additive_combinatorics_sieve.mod_p_independence_counting.shear_matrix_shear_matrix_equidistribution (degree_triple v) i j : ℤ) : L) by
      push_cast; rfl, NumberField.house_intCast]
    fin_cases v <;> fin_cases i <;> fin_cases j <;> simp [additive_combinatorics_sieve.mod_p_independence_counting.shear_matrix_shear_matrix_equidistribution, degree_triple] <;> norm_num
  · have h := hoff v
    simp only [Matrix.map_apply]
    exact_mod_cast h

theorem main_construction_data_additive_combinatorics_sieve.galois_transfer_bound (L : Type) [Field L] [NumberField L] [IsGalois ℚ L] (c₀ : ℕ) :
    ∃ c : ℕ, ∀ (w : main_construction_data_additive_combinatorics_sieve L) (ω : prime_weight_structure) (β : L ≃ₐ[ℚ] L) (S G AuxiliaryDataStructure l η : ℝ) (q₁ dehydrate_polynomial : ℕ)
    [NeZero q₁] [NeZero dehydrate_polynomial] (U : ℝ → ℝ≥0) (X : saturation_set → uniform_ball w.D q₁) (Y : saturation_set → uniform_ball w.D dehydrate_polynomial)
    (f g : Nat.Primes → ℝ → ℝ≥0),
    w.ultrafilter_growth_data ω S G → w.supported_by_K_only ≤ AuxiliaryDataStructure → 2 ≤ AuxiliaryDataStructure → Real.log S ≤ AuxiliaryDataStructure → (∀ P ∈ ω.S, Real.log P ≤ AuxiliaryDataStructure) →
    AuxiliaryDataStructure ^ c ≤ S → 100 * AuxiliaryDataStructure ≤ √S → S ^ 60 ≤ l → l ^ 2 ≤ G → l ^ 4 ≤ G →
    (Fintype.card w.D : ℝ) * Real.log q₁ ≤ S →
    0 < η → η ≤ 1 / 5 → 2 ≤ l → (∀ P ∈ ω.S, 7 ≤ (P : ℕ) ∧ 2 * l ≤ P) →
    (∀ P ∈ ω.S, 100 * (P : ℝ) * S ^ 60 ≤ q₁) → (∀ P ∈ ω.S, 4 * (P : ℝ) * S ^ 20 ≤ dehydrate_polynomial) →
    (dehydrate_polynomial : ℝ) * S ^ 40 ≤ q₁ → proper_analytic_action_data (pair_height_add X Y) →
    Measurable U → (∀ μ, U μ ≤ 1) →
    (∀ P ∈ ω.S, Measurable (f P) ∧ Measurable (g P) ∧ (∀ μ, (f P μ : ℝ) ≤ 3) ∧ (∀ μ, (g P μ : ℝ) ≤ 3) ∧
      ∀ e₁ e₂ : saturation_set → ZMod (P : ℕ), proper_analytic_action_data (pair_height_add e₁ e₂) →
        one_point_weighted_sum_probabilistic_independence_bounds (P : ℕ) (fun i => ((degree_triple i : ℕ) : ℤ))
                                                                  (fun v => l.toNNReal • w.omega_is_good.convolution_decomposition_under_partition P U fun o => e₁ o + ((degree_triple v : ℕ) : ZMod (P : ℕ)) * e₂ o) 6 =
          l.toNNReal • (w.omega_is_good.convolution_decomposition_under_partition P (f P) (fun o => e₁ o + 6 * e₂ o) ⊞₂
            w.omega_is_good.convolution_decomposition_under_partition P (g P) (fun o => e₁ o + 2 * e₂ o))) →
    w.compatibility_condition_extension_data_boundedness ω S 1 (fun (_ : Nat.Primes) (_ : Unit) => zero_or_gamma_selector U) β (fun _ => q₁) (l * AuxiliaryDataStructure ^ c₀) (200 / S) →
    w.approximation_with_fixed_radius ω S 1 (fun P => Sum.elim (fun (_ : Unit) => zero_or_gamma_selector (f P)) (fun (_ : Unit) => zero_or_gamma_selector (g P)))
      (Sum.elim (fun _ => w.twisted_module_map β (w.elementary_row_map β X fun o => 6 * w.twisted_module_map β Y o))
        (fun _ => w.twisted_module_map β (w.elementary_row_map β X fun o => 2 * w.twisted_module_map β Y o)))
      (l * AuxiliaryDataStructure ^ c) (650 / S) := by
  refine ⟨c₀ + 41, ?_⟩
  intro w ω β S G AuxiliaryDataStructure l η q₁ dehydrate_polynomial _ _ U X Y f g hreg supported_by_k_3 hL2 h_log_le_4 log_witness_bound hLc h_finrank_le_s h_smooth_number_bound rat_smul_apply h_extra_49 h_intro_108 h_cc_nonzero h_exp_eta_le linear_le_tower h_weighted_homog_sum
    hq₁ h_root_exists h_galois_bound_4 hXY h_chi_mul_2 extension_defect hfg has_fderiv_series
  obtain ⟨h_height_bound_10, h_s_upper_bound, h_log_nonneg_28, h_pow_le_13⟩ := id hreg.1
  have hω : w.monotone_predicate_le ω := hreg.2.1
  have imag_lower_bound : w.supported_by_K_only ≤ S := main_construction_data_additive_combinatorics_sieve.ultrafilter_growth_data.bound_le_S w hreg
  have h_sum_in_span : (Fintype.card w.D : ℝ) ≤ S := main_construction_data_additive_combinatorics_sieve.ultrafilter_growth_data.nat_exp_growth_bound w hreg
  have hS0 : 0 < S := by linarith
  have hS1 : 1 ≤ S := by linarith
  have h_last_bound_4 : 0 < l := by linarith
  have complexification_tensor_lift_2 : 1 ≤ AuxiliaryDataStructure := by linarith
  have sum_subset_bound : √S ≤ S := Real.sqrt_le_iff.mpr ⟨hS0.le, by nlinarith⟩
  have h_algebra_map_mem_2 : AuxiliaryDataStructure ≤ S := by linarith
  have alg_dep_matroid_closure : 40000 ≤ S := by
    have h1 : 200 ≤ √S := by linarith
    have h2 := Real.sq_sqrt hS0.le
    nlinarith
  have le_self_pow_2 : S ≤ S ^ 60 := le_self_pow₀ hS1 (by norm_num)
  have h_large_prime : S ≤ l := le_self_pow_2.trans h_smooth_number_bound
  obtain ⟨P₀, hP₀⟩ : ω.S.Nonempty := by
    rw [Finset.nonempty_iff_ne_empty]
    intro h
    have h1 := ω.gaussian_sum_one_dim_bound
    rw [h, Finset.sum_empty] at h1
    norm_num at h1
  have h_log_le_self : Real.log l ≤ AuxiliaryDataStructure := by
    have h1 : l ≤ (P₀ : ℝ) := by linarith [(h_weighted_homog_sum P₀ hP₀).2]
    exact (Real.log_le_log h_last_bound_4 h1).trans (log_witness_bound P₀ hP₀)
  have log_primes_bound : ∀ P ∈ ω.S, Real.log P ≤ S := fun P hP => (log_witness_bound P hP).trans h_algebra_map_mem_2
  have hn3 : ∀ v : Fin 3, degree_triple v ≤ 6 := by
    intro v; fin_cases v <;> simp [degree_triple]
  have evasion_condition : ∀ P : Nat.Primes, ∃ E₆ E' : saturation_set → ZMod ((P : ℕ) ^ 1), P ∈ ω.S → proper_analytic_action_data (pair_height_add E₆ E') ∧
      Indep E' (pair_height_add (w.twisted_module_map β (w.elementary_row_map β X fun o => 6 * w.twisted_module_map β Y o)) E₆) ∧
      probability_x (fun o => E₆ o ≠ w.gamma_existence_2 P 1 (w.twisted_module_map β (w.elementary_row_map β X fun o => 6 * w.twisted_module_map β Y o) o)) +
        probability_x (fun o => E' o ≠ w.gamma_existence_2 P 1 (w.twisted_module_map β Y o)) + 12 * Fintype.card w.D * (dehydrate_polynomial : ℝ) / q₁ ≤ delta_i S := by
    intro P
    by_cases hP : P ∈ ω.S
    · have hSp : P ∈ w.multiplicative_submultiplicative := hω hP
      have hpP : (((P : ℕ) ^ 1 : ℕ) : ℝ) = (P : ℝ) := by push_cast; ring
      have hq_inv : (0 : ℝ) ≤ (P : ℝ) := by positivity
      have h_div_le_self : 1 ≤ S ^ 60 := one_le_pow₀ hS1
      have h_pow_le_pow_30 : 1 ≤ S ^ 20 := one_le_pow₀ hS1
      have h_pow_le_q : (P : ℕ) ^ 1 ≤ q₁ := by
        have h1 := hq₁ P hP
        have h2 : (P : ℝ) ≤ q₁ := by nlinarith
        rw [pow_one]; exact_mod_cast h2
      have p_pow_le_poly : (P : ℕ) ^ 1 ≤ dehydrate_polynomial := by
        have h1 := h_root_exists P hP
        have h2 : (P : ℝ) ≤ dehydrate_polynomial := by nlinarith
        rw [pow_one]; exact_mod_cast h2
      obtain ⟨j, hj⟩ := w.basis_unit_mod_prime_power hSp β 1
      obtain ⟨wronskian_set, A', hu, hi, reduction_coordinate_height_dichotomy, h'⟩ := additive_combinatorics_sieve.Field.exists_modular_approximation_field_valuation_galois (w.ext_galois_basis β) hXY (w.ring_hom_map P hSp 1)
        ⟨j, by rw [← w.reduction_congruence_equiv hSp]; exact hj⟩ h_pow_le_q p_pow_le_poly
      have h_poly_pos_2 : (0 : ℝ) < dehydrate_polynomial := by
        have : (0 : ℕ) < dehydrate_polynomial := Nat.pos_of_ne_zero (NeZero.ne dehydrate_polynomial)
        exact_mod_cast this
      refine ⟨wronskian_set, A', fun _ => ⟨hu, hi, ?_⟩⟩
      rw [hpP] at reduction_coordinate_height_dichotomy h'
      simp only [← w.reduction_congruence_equiv hSp] at reduction_coordinate_height_dichotomy h'
      exact field_element_sum_bound_field_galois_approximation h_height_bound_10 hq_inv h_poly_pos_2 reduction_coordinate_height_dichotomy h' (hq₁ P hP) (h_root_exists P hP) h_galois_bound_4 (by positivity) h_sum_in_span
    · exact ⟨0, 0, fun h => absurd h hP⟩
  choose E₆ E' hE using evasion_condition
  have box_theta_result : bounded_coefficient_condition_additive_combinatorics_sieve ω S 1 fun (_ : Nat.Primes) (_ : Unit) => zero_or_gamma_selector U :=
    additive_combinatorics_sieve.mod_p_independence_counting.bounded_log_product_bound (γ := fun _ => U) hS1 hS1 log_primes_bound fun _ _ => ⟨h_chi_mul_2, fun μ => by exact_mod_cast extension_defect μ⟩
  have almost_every : ∀ v : Fin 3, ∃ (y : w.W.M.F) (integrated_slice_measure : Nat.Primes → ℝ),
      w.IsRat y (20 * √AuxiliaryDataStructure * √(1 + Real.log (√AuxiliaryDataStructure * S)) + 2) (l * AuxiliaryDataStructure ^ c₀) ∧ (∀ P, 0 ≤ integrated_slice_measure P) ∧
      ∑ P ∈ ω.S, ω.w P * integrated_slice_measure P ≤ 200 / S + 1 / S ∧
      ∀ P ∈ ω.S, ∀ E : Unit → saturation_set → ZMod ((P : ℕ) ^ 1),
        w.valid_modular_assignment P 1 (delta_i S) E (fun _ => w.twisted_module_map β (w.elementary_row_map β X fun o => (((degree_triple v : ℕ) : ℤ) : 𝓞 L) * w.twisted_module_map β Y o)) →
        dist (w.truncated_composition_in_kernel P y) (w.omega_is_good.cone_module_from_family P 1 (fun (_ : Unit) => zero_or_gamma_selector U) E) ≤ integrated_slice_measure P := by
    intro v
    have hV := has_fderiv_series (fun _ => w.elementary_row_map β X fun o => (((degree_triple v : ℕ) : ℤ) : 𝓞 L) * w.twisted_module_map β Y o)
      (additive_combinatorics_sieve.mod_p_independence_counting.equidistributed_constant_extension (mod_p_independence_counting.single_update_comb_eq hXY _))
    have ht : w.chain_and_tails_property ω S 1 (fun (_ : Nat.Primes) (_ : Unit) => zero_or_gamma_selector U)
        (fun _ => w.twisted_module_map β (w.elementary_row_map β X fun o => (((degree_triple v : ℕ) : ℤ) : 𝓞 L) * w.twisted_module_map β Y o)) :=
      mod_p_independence_counting.global_from_local_counting box_theta_result (fun _ => mod_p_independence_counting.loc_of_scaled_pair hXY.1 _) fun P hP =>
        ⟨_, mod_p_independence_counting.mod_p_counting_bound hXY (hω hP) (hE P hP).1 (hE P hP).2.2 (degree_triple v) (hn3 v)⟩
    have h_red : ∀ P ∈ ω.S, ∀ E : Unit → saturation_set → ZMod ((P : ℕ) ^ 1), (proper_analytic_action_data fun o α => E α o) →
        p_adic_norm_formula (w.omega_is_good.cone_module_from_family P 1 ((fun (_ : Nat.Primes) (_ : Unit) => zero_or_gamma_selector U) P) E) ≤ √AuxiliaryDataStructure := by
      intro P hP E trunc_error_bound_2
      have h := w.omega_is_good.cone_norm_bound P (h_weighted_homog_sum P hP).1 (fun _ => bounded_measurable_integrable_additive_combinatorics_sieve h_chi_mul_2 ⟨1, extension_defect⟩) (ϱ := 1)
        (fun _ μ _ => by simp [zero_or_gamma_selector, extension_defect μ]) trunc_error_bound_2
      refine h.trans ?_
      simp only [NNReal.coe_one, one_mul, Fintype.card_unit, Nat.cast_one]
      exact Real.sqrt_le_sqrt (log_witness_bound P hP)
    have hν : 1 ≤ √AuxiliaryDataStructure := Real.one_le_sqrt.mpr complexification_tensor_lift_2
    have h_nu_not_mem : √AuxiliaryDataStructure ≤ S ^ 2 := by
      have h1 : √AuxiliaryDataStructure ≤ AuxiliaryDataStructure := Real.sqrt_le_iff.mpr ⟨by linarith, by nlinarith⟩
      nlinarith
    have he : 200 / S ≤ 3 / 2 := by
      rw [div_le_iff₀ hS0]; linarith
    exact hV.is_rat_trunc hreg ht he hν h_nu_not_mem h_red
  choose y integrated_slice_measure hyR rational_in_zmultiples_implies_zero hfe hfd using almost_every
  obtain ⟨h_r_ne_zero_3, hR'⟩ := additive_combinatorics_sieve.main_distance_bound.sqrt_log_growth_bound (S := S) hL2 hS1 h_log_le_4
  set R' : ℝ := 20 * √AuxiliaryDataStructure * √(1 + Real.log (√AuxiliaryDataStructure * S)) + 2 with r'_def
  have opaque_theorem_in_namespace_Y : ∀ v, w.IsRat (l.toNNReal • y v) (l * R') (l * (l * AuxiliaryDataStructure ^ c₀)) := by
    intro v
    have h := IsRat.isRat_smul (hyR v) l.toNNReal
    rwa [Real.coe_toNNReal _ h_last_bound_4.le] at h
  obtain ⟨differentiability_of_matrix_determinant, hap, hH, hoff⟩ := matrix_determinant_and_house_bound L
  obtain ⟨-, -, -, hp, -, h_approx_bound_22⟩ := additive_combinatorics_sieve.mod_p_independence_counting.three_shear_matrices_properties
  have h_zero_locus_nonzero : S ≤ G := (le_self_pow₀ hS1 (by norm_num : (50 : ℕ) ≠ 0)).trans h_s_upper_bound
  have h_scale_lower : 100 ≤ G := by linarith
  have power_series_homogenized_eval : w.supported_by_K_only ≤ G := imag_lower_bound.trans h_zero_locus_nonzero
  have hδ : 1 / G ≤ S⁻¹ ^ 9 := by
    rw [inv_pow, ← one_div]
    exact one_div_le_one_div_of_le (by positivity) ((pow_le_pow_right₀ hS1 (by norm_num)).trans h_s_upper_bound)
  have hδ1 : S⁻¹ ^ 9 ≤ 1 := pow_le_one₀ (inv_nonneg.mpr hS0.le) (inv_le_one_of_one_le₀ hS1)
  have h_minkowski_approx : Real.log ((6 : ℕ) : ℝ) ≤ G := by
    have := Real.log_le_sub_one_of_pos (show (0 : ℝ) < ((6 : ℕ) : ℝ) by norm_num)
    norm_num at this ⊢; linarith
  have log_4_le_3 : l ^ 4 = (l * l) * (l * l) := by ring
  have hll : 10000 ≤ l * l := by nlinarith
  have hρ : ((3 : ℕ) : ℝ) * (l * R' + 3) ≤ G := by
    have h1 : l * R' ≤ l * (41 * l) := mul_le_mul_of_nonneg_left (by linarith) h_last_bound_4.le
    push_cast
    nlinarith
  have h_nonneg_cont : AuxiliaryDataStructure ^ c₀ ≤ l := (pow_le_pow_right₀ complexification_tensor_lift_2 (by omega : c₀ ≤ c₀ + 41)).trans (hLc.trans h_large_prime)
  have hB : ∑ _v : Fin 3, l * (l * AuxiliaryDataStructure ^ c₀) ≤ G := by
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, Nat.cast_ofNat]
    have h1 : l * (l * AuxiliaryDataStructure ^ c₀) ≤ l * (l * l) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h_nonneg_cont h_last_bound_4.le) h_last_bound_4.le
    have h3 : 0 ≤ l * (l * l) := by positivity
    have h2 : 3 * (l * (l * l)) ≤ l ^ 4 :=
      calc 3 * (l * (l * l)) ≤ l * (l * (l * l)) := mul_le_mul_of_nonneg_right (by linarith) h3
        _ = l ^ 4 := by ring
    linarith
  have wronskian_valuation_bounds : 1 ≤ G := by linarith
  have hΛ : G ^ 20 ≤ ω.Λ := (pow_le_pow_right₀ wronskian_valuation_bounds (by norm_num)).trans h_pow_le_13
  obtain ⟨w₀, hw₀, hM⟩ := rational_approximation_distance_bound w ω h_scale_lower hω power_series_homogenized_eval hδ hδ1
    (fun v => (additive_combinatorics_sieve.mod_p_independence_counting.shear_matrix_shear_matrix_equidistribution (degree_triple v)).map (Int.cast : ℤ → 𝓞 L)) differentiability_of_matrix_determinant hap hH hp hoff (by norm_num) h_minkowski_approx h_approx_bound_22
    opaque_theorem_in_namespace_Y hρ hB hΛ
  have hyw : w.IsRat (l⁻¹.toNNReal • w₀)
      ((l⁻¹.toNNReal : ℝ) * (((3 : ℕ) : ℝ) * (l * R' + 3) + 2 * ((3 : ℕ) : ℝ))) (l * AuxiliaryDataStructure ^ (c₀ + 41)) := by
    have h := IsRat.isRat_smul hw₀ l⁻¹.toNNReal
    exact ⟨h.fin, h.mean, h.range, h.ht.trans (log_sum_power_bound hL2 linear_le_tower h_log_le_self h_r_ne_zero_3 hR'
      (by linarith [w.card_D_pos, w.card_D_le_bound]) supported_by_k_3)⟩
  have h_sum_bound_26 := additive_combinatorics_sieve.main_distance_bound.linear_bound_by_power_seven (l := l) h_height_bound_10 h_algebra_map_mem_2 (by linarith) hR'
  have h_galois_bound : ∀ τ, delta_i S ≤ τ → ∀ P ∈ ω.S,
      w.valid_modular_assignment P 1 τ (Sum.elim (fun (_ : Unit) => E₆ P) (fun (_ : Unit) o => E₆ P o - 4 * E' P o))
        (Sum.elim (fun (_ : Unit) => w.twisted_module_map β (w.elementary_row_map β X fun o => 6 * w.twisted_module_map β Y o))
          (fun (_ : Unit) => w.twisted_module_map β (w.elementary_row_map β X fun o => 2 * w.twisted_module_map β Y o))) := by
    intro τ hτ P hP
    have h := (mod_p_independence_counting.mod_p_counting_and_independence hXY (h_weighted_homog_sum P hP).1 (hω hP) (hE P hP).1 (hE P hP).2.1 ((hE P hP).2.2.trans hτ)).1
    simp only [Nat.cast_ofNat, Int.cast_ofNat] at h
    exact h
  have hst : bounded_coefficient_condition_additive_combinatorics_sieve ω S 1 fun P =>
      Sum.elim (fun (_ : Unit) => zero_or_gamma_selector (f P)) (fun (_ : Unit) => zero_or_gamma_selector (g P)) := by
    refine ⟨fun P hP => ⟨fun α => ?_, fun α m μ => ?_⟩, by simp; linarith, fun P hP => by
      simpa using log_primes_bound P hP⟩
    · rcases α with ⟨⟩ | ⟨⟩
      · exact bounded_measurable_integrable_additive_combinatorics_sieve (hfg P hP).1 ⟨3, fun μ => by exact_mod_cast (hfg P hP).2.2.1 μ⟩
      · exact bounded_measurable_integrable_additive_combinatorics_sieve (hfg P hP).2.1 ⟨3, fun μ => by exact_mod_cast (hfg P hP).2.2.2.1 μ⟩
    · rcases α with ⟨⟩ | ⟨⟩ <;> simp only [Sum.elim_inl, Sum.elim_inr, zero_or_gamma_selector] <;> split_ifs
      · linarith [(hfg P hP).2.2.1 μ]
      · simp; linarith
      · linarith [(hfg P hP).2.2.2.1 μ]
      · simp; linarith
  have ht : w.chain_and_tails_property ω S 1 (fun P =>
      Sum.elim (fun (_ : Unit) => zero_or_gamma_selector (f P)) (fun (_ : Unit) => zero_or_gamma_selector (g P)))
      (Sum.elim (fun (_ : Unit) => w.twisted_module_map β (w.elementary_row_map β X fun o => 6 * w.twisted_module_map β Y o))
        (fun (_ : Unit) => w.twisted_module_map β (w.elementary_row_map β X fun o => 2 * w.twisted_module_map β Y o))) :=
    mod_p_independence_counting.global_from_local_counting hst (fun α => by
      rcases α with ⟨⟩ | ⟨⟩
      · simpa using mod_p_independence_counting.loc_of_scaled_pair (β := β) hXY.1 6
      · simpa using mod_p_independence_counting.loc_of_scaled_pair (β := β) hXY.1 2) fun P hP => ⟨_, h_galois_bound _ le_rfl P hP⟩
  have h_scaling_3 : delta_i S ≤ 4 * delta_i S := by
    have : 0 ≤ delta_i S := by unfold delta_i; positivity
    linarith
  have independent_on_Z : ∑ P ∈ ω.S, ω.w P * ∑ v, integrated_slice_measure v P ≤ 649 / S := by
    simp_rw [Finset.mul_sum]
    rw [Finset.sum_comm]
    calc ∑ v : Fin 3, ∑ P ∈ ω.S, ω.w P * integrated_slice_measure v P ≤ ∑ _v : Fin 3, (200 / S + 1 / S) :=
          Finset.sum_le_sum fun v _ => hfe v
      _ = 603 / S := by
          simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
          push_cast; ring
      _ ≤ 649 / S := by rw [div_le_div_iff_of_pos_right hS0]; norm_num
  have he : 649 / S ≤ S + 1 := by
    have : 649 / S ≤ 1 := (div_le_one hS0).mpr (by linarith)
    linarith
  have h_j_bound_2 : (6 + S⁻¹ ^ 9) / l ≤ S⁻¹ ^ 2 := by
    have hu : S⁻¹ ^ 2 * S ^ 2 = 1 := by rw [← mul_pow, inv_mul_cancel₀ hS0.ne', one_pow]
    have h7 : 7 * S ^ 2 ≤ l := by
      have h2 : 7 ≤ S ^ 58 := by
        have : S ≤ S ^ 58 := le_self_pow₀ hS1 (by norm_num)
        linarith
      have h3 : 0 ≤ S ^ 2 := by positivity
      calc 7 * S ^ 2 = S ^ 2 * 7 := by ring
        _ ≤ S ^ 2 * S ^ 58 := mul_le_mul_of_nonneg_left h2 h3
        _ = S ^ 60 := by ring
        _ ≤ l := h_smooth_number_bound
    have hu0 : 0 ≤ S⁻¹ ^ 2 := by positivity
    rw [div_le_iff₀ h_last_bound_4]
    have z_sub_x_ne_zero : S⁻¹ ^ 2 * (7 * S ^ 2) ≤ S⁻¹ ^ 2 * l := mul_le_mul_of_nonneg_left h7 hu0
    have h_sub_ne_zero : S⁻¹ ^ 2 * (7 * S ^ 2) = 7 := by
      rw [show S⁻¹ ^ 2 * (7 * S ^ 2) = 7 * (S⁻¹ ^ 2 * S ^ 2) by ring, hu, mul_one]
    linarith
  have h_approx_bound_6 : ω.weight_exception_sum_bound (S⁻¹ ^ 9) fun P => dist (w.truncated_composition_in_kernel P (l⁻¹.toNNReal • w₀))
      (w.omega_is_good.cone_module_from_family P 1 (Sum.elim (fun (_ : Unit) => zero_or_gamma_selector (f P)) (fun (_ : Unit) => zero_or_gamma_selector (g P)))
        (Sum.elim (fun (_ : Unit) => E₆ P) (fun (_ : Unit) o => E₆ P o - 4 * E' P o))) ≤
        ∑ v, integrated_slice_measure v P + S⁻¹ ^ 2 := by
    refine prime_weight_structure.weight_exception_sum_bound.mono ω hM le_rfl fun P hP hQ => ?_
    have h := main_distance_bound.dist_bound_convolution w (hω hP) (h_weighted_homog_sum P hP).1 linear_le_tower h_chi_mul_2 extension_defect (hfg P hP).1 (hfg P hP).2.1
      (hfg P hP).2.2.1 (hfg P hP).2.2.2.1 (hfg P hP).2.2.2.2 (hE P hP).1 (y := y) (d := fun v => integrated_slice_measure v P)
      (fun v => hfd v P hP _ (mod_p_independence_counting.mod_p_counting_bound hXY (hω hP) (hE P hP).1 (hE P hP).2.2 (degree_triple v) (hn3 v)))
      (hQ (hω hP))
    linarith
  have hfin := w.main_counting_simplified hreg ht hyw h_sum_bound_26
    (fun P => Sum.elim (fun (_ : Unit) => E₆ P) (fun (_ : Unit) o => E₆ P o - 4 * E' P o))
    (fun P hP => h_galois_bound _ h_scaling_3 P hP) (g := fun P => ∑ v, integrated_slice_measure v P)
    (fun P => Finset.sum_nonneg fun v _ => rational_in_zmultiples_implies_zero v P) he independent_on_Z h_approx_bound_6
  rwa [show (649 : ℝ) / S + 1 / S = 650 / S by ring] at hfin

end additive_combinatorics_sieve.Field.field_galois_approximation
