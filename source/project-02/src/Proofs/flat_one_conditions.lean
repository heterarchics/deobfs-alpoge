import Proofs.flat_one_index_poly
import Proofs.numerical_composite_bounds
import Proofs.flat_one_key_inequality
import Proofs.ideal_factorization_height
import Proofs.minkowski_discriminant_bound
import Proofs.house_height_bounds_2
import Proofs.witt_vector_valuation_rename

open scoped BigOperators
open Classical
noncomputable section
namespace bounded_height_framework.Flat.One
open entropy_decomposition_determinant entropy_decomposition_determinant.module_map_teichmuller.graded_ideal_witt_constructions MvPolynomial NumberField height_bound_monomial_system bounded_height_framework.algebraic_number_theory_minkowski Module IsDedekindDomain
open bounded_height_framework.height_bound_framework bounded_height_framework.height_bound_framework.step_case
open entropy_decomposition_determinant.probabilistic_independence_bounds (algebraic_closure_zmod_p_probabilistic_independence_bounds_2)

namespace flat_main_implication_chain
variable {F : Type} [Field F] [NumberField F]

def common_fixed_set (r o δ : ℕ) : Prop := 0 < o ∧ ((r ^ 2 ≤ o ∧ r * δ ≤ o) ∨ (o < r ^ 2 ∧ δ ≤ 1))

def flat_one_f (r o : ℕ) : ℕ := if o < r ^ 2 then o else r

def flat_one_g (r o : ℕ) : ℕ := if o < r ^ 2 then 1 else o / r

def flat_one_index_tuple (r : ℕ) (hr : 1 ≤ r) (j : Fin 3) (o : ℕ) : combinatorial_data_structure r :=
  (j, some ⟨min (flat_one_f r o - 1) (r ^ 2 - 1), by have : 1 ≤ r ^ 2 := Nat.one_le_pow _ _ hr; omega⟩)

theorem flat_one_index_snd_eq (r : ℕ) (hr : 2 ≤ r) (j : Fin 3) {o : ℕ} (ho : 0 < o) : (flat_one_index_tuple r (by omega) j o).e = flat_one_f r o := by
  have h1 : r ≤ r ^ 2 := by nlinarith
  simp only [flat_one_index_tuple, combinatorial_data_structure.e, Option.elim, flat_one_f]
  split_ifs with h <;> omega

theorem flat_one_bound_properties {r o δ : ℕ} (hr : 2 ≤ r) (h : common_fixed_set r o δ) :
    0 < flat_one_g r o ∧ δ ≤ flat_one_g r o ∧ flat_one_f r o * flat_one_g r o ≤ o := by
  have h1 : r ≤ r ^ 2 := by nlinarith
  obtain ⟨h0, h⟩ := h
  simp only [flat_one_g, flat_one_f]
  split_ifs with ho
  · refine ⟨one_pos, ?_, by omega⟩
    rcases h with h | h
    · omega
    · exact h.2
  · rcases h with h | h
    · refine ⟨Nat.div_pos (by omega) (by omega), (Nat.le_div_iff_mul_le (by omega)).2 (by linarith [h.2]),
        Nat.mul_div_le o r⟩
    · omega

theorem height_lower_bound_eight {x : F} {t : ℕ} (hsize : (ratio_def t : ℝ) * m3_bound_coefficient (order t) F ≤ diophantine_approximation_height_bounds.ht x)
    (h_bound_82 : 40 ≤ m3_bound_coefficient (order t) F) : 8 * m3_bound_coefficient (order t) F ≤ diophantine_approximation_height_bounds.ht x := by
  have : (8 : ℝ) ≤ ratio_def t := by
    have : 8 ≤ ratio_def t := by
      simp only [ratio_def, digit_weight, q_t_bound]; nlinarith [Nat.zero_le (order t)]
    exact_mod_cast this
  nlinarith

theorem height_upper_bound_four {x : F} {t : ℕ} (hsize : (ratio_def t : ℝ) * m3_bound_coefficient (order t) F ≤ diophantine_approximation_height_bounds.ht x)
    (h_bound_82 : 40 ≤ m3_bound_coefficient (order t) F) : 4 * (digit_weight t : ℝ) ≤ diophantine_approximation_height_bounds.ht x + m3_bound_coefficient (order t) F := by
  have : (digit_weight t : ℝ) ≤ ratio_def t := by
    have : digit_weight t ≤ ratio_def t := by
      have hm1 : 1 ≤ digit_weight t := by unfold digit_weight q_t_bound; omega
      have h2 : 1 ≤ digit_weight t ^ 2 + order t := by nlinarith
      simp only [ratio_def]
      calc digit_weight t = digit_weight t * 1 := (mul_one _).symm
        _ ≤ digit_weight t * (digit_weight t ^ 2 + order t) := Nat.mul_le_mul_left _ h2
    exact_mod_cast this
  have hm : (0 : ℝ) ≤ digit_weight t := Nat.cast_nonneg _
  nlinarith

theorem mvpoly_rename_commute {ι : Type} (p : ℕ) [Fact p.Prime] (m : ℕ)
    (not_indep_x : ∀ k : Fin 2, const_fin_fun 2 (m + 1) k = (fun _ : Fin 2 ⊕ ι => m + 1) (Sum.inl k)) (h : MvPolynomial (Fin 2) (algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p)) :
    rename (entropy_decomposition_determinant.module_map_teichmuller.graded_ideal_witt_constructions.witt_filtration_valuation_bound.reindex_dependency_map Sum.inl not_indep_x) (map_stab p (const_fin_fun 2 (m + 1)) (algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) h) =
      map_stab p (fun _ : Fin 2 ⊕ ι => m + 1) (algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) (rename Sum.inl h) := by
  have key : (rename (entropy_decomposition_determinant.module_map_teichmuller.graded_ideal_witt_constructions.witt_filtration_valuation_bound.reindex_dependency_map Sum.inl not_indep_x)).comp (map_stab p (const_fin_fun 2 (m + 1)) (algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p)) =
      (map_stab p (fun _ : Fin 2 ⊕ ι => m + 1) (algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p)).comp (rename Sum.inl) := by
    refine MvPolynomial.algHom_ext fun y => ?_
    rw [AlgHom.comp_apply, AlgHom.comp_apply, rename_X, map_stab, map_stab, aeval_X, aeval_X, map_pow,
      ← entropy_decomposition_determinant.module_map_teichmuller.graded_ideal_witt_constructions.witt_filtration_valuation_bound.witt_vector_map_rename_coeff (p := p) (K := algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) (dep := fun _ : Fin 2 ⊕ ι => m + 1)
        (h_dep := const_fin_fun 2 (m + 1)) (φ := Sum.inl) not_indep_x y, WittVector.map_coeff]
    rfl
  exact DFunLike.congr_fun key h

theorem height_pow_ineq (x : 𝓞 F) (n : ℕ) : log_house (x ^ n) ≤ n * log_house x := by
  induction n with
  | zero => simp [log_house, house_eq_sup']
  | succ n ih =>
    rw [pow_succ]; push_cast
    linarith [(quotient_etale_pderiv_vanishing.height_submultiplicative_main F (x ^ n) x).1]

theorem height_one_valuation_mul (v : HeightOneSpectrum (𝓞 F)) {x y : 𝓞 F} (hx : x ≠ 0) (hy : y ≠ 0) :
    to_fin_conversion v (x * y) = to_fin_conversion v x + to_fin_conversion v y := by
  unfold to_fin_conversion
  rw [← Ideal.span_singleton_mul_span_singleton]
  refine multiplicity_mul (Ideal.prime_of_isPrime v.ne_bot v.isPrime) ?_
  refine FiniteMultiplicity.of_not_isUnit ?_ ?_
  · rw [Ideal.isUnit_iff]; exact v.isPrime.ne_top
  · rw [Ideal.span_singleton_mul_span_singleton, Ne, Ideal.zero_eq_bot, Ideal.span_singleton_eq_bot]; exact mul_ne_zero hx hy

theorem height_one_valuation_one (v : HeightOneSpectrum (𝓞 F)) : to_fin_conversion v (1 : 𝓞 F) = 0 := by
  unfold to_fin_conversion; rw [Ideal.span_singleton_one]
  have norm_sq_eq_3 : ¬IsUnit v.asIdeal := by rw [Ideal.isUnit_iff]; exact v.isPrime.ne_top
  exact (multiplicity_eq_zero (FiniteMultiplicity.of_not_isUnit norm_sq_eq_3 (by rw [Ideal.zero_eq_bot]; exact top_ne_bot))).2
    fun h => v.isPrime.ne_top (top_le_iff.1 (Ideal.le_of_dvd h))

theorem valuation_nat_pow_scales (v : HeightOneSpectrum (𝓞 F)) {x : 𝓞 F} (hx : x ≠ 0) (n : ℕ) : to_fin_conversion v (x ^ n) = n * to_fin_conversion v x := by
  induction n with
  | zero => simp [height_one_valuation_one]
  | succ n ih => rw [pow_succ, height_one_valuation_mul v (pow_ne_zero _ hx) hx, ih]; ring

theorem height_one_valuation_ideal_membership (v : HeightOneSpectrum (𝓞 F)) {x : 𝓞 F} {n : ℕ} (h : n ≤ to_fin_conversion v x) : x ∈ v.asIdeal ^ n := by
  rw [← Ideal.dvd_span_singleton]; exact pow_dvd_of_le_multiplicity h

theorem nonzero_integral_element_positive {x : 𝓞 F} (hx : x ≠ 0) (v : InfinitePlace F) : 0 < v (x : F) :=
  InfinitePlace.pos_iff.2 (by exact_mod_cast hx)

theorem log_abs_value_bounded_by_height {x : 𝓞 F} (hx : x ≠ 0) (v : InfinitePlace F) : Real.log (v (x : F)) ≤ log_house x :=
  (Real.log_le_iff_le_exp (nonzero_integral_element_positive hx v)).2 (bounded_height_framework.algebraic_number_theory_minkowski.quotient_etale_pderiv_vanishing.matrix_step_function_data_structure.infinite_place_height_bounds.infinite_place_bound_by_mahler_measure v x)

theorem height_one_nonneg (v : HeightOneSpectrum (𝓞 F)) : 0 ≤ top_val v := by
  have frame_derivative_formula : Ideal.absNorm v.asIdeal ≠ 0 := by
    rw [Ne, Ideal.absNorm_eq_zero_iff]; exact v.ne_bot
  exact Real.log_nonneg (by exact_mod_cast Nat.one_le_iff_ne_zero.2 frame_derivative_formula)

theorem house_degree_at_least_two : 2 ≤ approximation_constant F := by
  unfold approximation_constant
  have hd : (1 : ℝ) ≤ finrank ℚ F := by exact_mod_cast Module.finrank_pos (R := ℚ) (M := F)
  have he : 1 ≤ Real.exp (normalized_log_discriminant_algebraic_number_theory_minkowski F) := Real.one_le_exp (house_degree_nonneg F)
  have modular_difference_expression_derivative : (1 : ℝ) ≤ (finrank ℚ F : ℝ) ^ 2 := one_le_pow₀ hd
  nlinarith

theorem exponential_inequality_core {evaluate_y_over_D fin_function_fin_equiv_combinatorics lv θ R G analytic_stratification_jets : ℝ} (one_point_to_pair_snd : 0 < evaluate_y_over_D) (sum_of_coefficients : 0 < fin_function_fin_equiv_combinatorics) (hR : 0 < R) (hG : 0 ≤ G) (cramer_rule_det : 0 ≤ analytic_stratification_jets)
    (h1 : R * Real.log evaluate_y_over_D ≤ (R - 1) * θ + Real.log lv) (h2 : (R + 1) * θ - 2 * R ≤ Real.log fin_function_fin_equiv_combinatorics) (n k : ℕ)
    (hn : (n : ℝ) = G) (hk : (k : ℝ) = analytic_stratification_jets) :
    evaluate_y_over_D ^ n * Real.exp (G * (θ - Real.log lv) / R - 2 * R * analytic_stratification_jets + analytic_stratification_jets * (R + 1) * θ) ≤ fin_function_fin_equiv_combinatorics ^ k * Real.exp (G * θ) := by
  have cross_product_proportionality : G * Real.log evaluate_y_over_D ≤ G * (((R - 1) * θ + Real.log lv) / R) :=
    mul_le_mul_of_nonneg_left ((le_div_iff₀ hR).2 (by linarith)) hG
  have graded_eigenvector_fixed : G * (((R - 1) * θ + Real.log lv) / R) + G * (θ - Real.log lv) / R = G * θ := by
    field_simp; ring
  have divisibility : analytic_stratification_jets * ((R + 1) * θ - 2 * R) ≤ analytic_stratification_jets * Real.log fin_function_fin_equiv_combinatorics := mul_le_mul_of_nonneg_left h2 cramer_rule_det
  have e1 : evaluate_y_over_D ^ n = Real.exp (n * Real.log evaluate_y_over_D) := by rw [Real.exp_nat_mul, Real.exp_log one_point_to_pair_snd]
  have e2 : fin_function_fin_equiv_combinatorics ^ k = Real.exp (k * Real.log fin_function_fin_equiv_combinatorics) := by rw [Real.exp_nat_mul, Real.exp_log sum_of_coefficients]
  rw [e1, e2, ← Real.exp_add, ← Real.exp_add, hn, hk]
  exact Real.exp_le_exp.2 (by linarith)

theorem step_mem_chain {t : ℕ} (hCE : main_polar_statement) (h_degree_bound_25 : uniform_existence_property 3 (shifted_composite_expr 3) (half_power_of_two 3) (bound_l 3))
    (c : abelian_data F (order t) (frame_degree t) (move_type (digit_weight t)) (combinatorial_data_structure (digit_weight t)) (combinatorial_data_structure (digit_weight t)) Unit)
    (hρ : c.ρ = combinatorial_data_structure.constraint_vector) (hw : c.w = masked_perturbed_ratio_flat_main_constructions (digit_weight t))
    (hΛ : ∀ f, c.Λ f = X (.inr (f, 2)) ^ bound_m_times_base (shifted_composite_expr 3) (composite_bound_at_three_flat_one_main t) (half_power_of_two 3 (composite_bound_at_three_flat_one_main t)))
    (is_homogeneous_2 : ∀ f, c.lam f = bound_m_times_base (shifted_composite_expr 3) (composite_bound_at_three_flat_one_main t) (half_power_of_two 3 (composite_bound_at_three_flat_one_main t)) * f.masked_perturbed_ratio_flat_main_constructions 2)
    (hμ : ∀ f, c.μ f = fun _ => X (.inr (f, 0)) ^ f.modified_energy_functional (shifted_composite_expr 3) (composite_bound_at_three_flat_one_main t) (half_power_of_two 3 (composite_bound_at_three_flat_one_main t)))
    (h_mu_bound_2 : ∀ f, c.mu f = fun _ => f.modified_energy_functional (shifted_composite_expr 3) (composite_bound_at_three_flat_one_main t) (half_power_of_two 3 (composite_bound_at_three_flat_one_main t)) * f.masked_perturbed_ratio_flat_main_constructions 0)
    (use_membership_cond : ∀ f, c.use f = Finset.univ) (hE : c.E = bound_s_l_m (shifted_composite_expr 3) (composite_bound_at_three_flat_one_main t) (half_power_of_two 3 (composite_bound_at_three_flat_one_main t))) :
    ∀ (p : ℕ) [Fact p.Prime], frame_degree t < p →
      ∃ (h : MvPolynomial (Fin 2) (algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p)) (δ : ℕ), h ≠ 0 ∧ h.IsHomogeneous δ ∧ δ ≤ frame_degree t ∧
        map_stab p (fun _ : move_type (digit_weight t) => order t) (algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) (rename .inl h) ∈
          Submodule.span (algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) {P | c.good_prime_condition p P} * weight_le_submodule_graded_ideal_witt_constructions_2 p _ (algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) 1 (frame_degree t) := by
  intro p _ hp
  have hr1 : 1 ≤ (digit_weight t) := by unfold digit_weight q_t_bound; omega
  obtain ⟨hn1, -, hn3, h_n_ge_four, filtration_weight⟩ := flat_one_degree_and_value_bounds.degree_constraints t
  have hcd : bound_l 3 (composite_bound_at_three_flat_one_main t) ≤ frame_degree t := Nat.le_add_left _ _
  have hsq := flat_one_degree_and_value_bounds.twenty_f_sq_le_g t
  have eta_decay_lt : (digit_weight t) ^ 2 < p := by omega
  have h_field_prop : bound_l 3 (composite_bound_at_three_flat_one_main t) < p := by omega
  have h_intro_var2 : ((bound_s_l_m (shifted_composite_expr 3) (composite_bound_at_three_flat_one_main t) (half_power_of_two 3 (composite_bound_at_three_flat_one_main t)) : ℕ) : ℝ) ≤ frame_degree t := by
    exact_mod_cast hn3.trans (flat_one_degree_and_value_bounds.composite_bound_at_three_flat_one_degree_and_value_bounds t)
  have hk : 4 * ((digit_weight t) ^ 2 + 2) * bound_m_times_base (shifted_composite_expr 3) (composite_bound_at_three_flat_one_main t) (half_power_of_two 3 (composite_bound_at_three_flat_one_main t)) + 1 ≤ frame_degree t := by
    generalize bound_m_times_base (shifted_composite_expr 3) (composite_bound_at_three_flat_one_main t) (half_power_of_two 3 (composite_bound_at_three_flat_one_main t)) = C at h_n_ge_four filtration_weight ⊢
    generalize digit_weight t ^ 2 = galois_root_adjoin at hn1 filtration_weight ⊢
    generalize frame_degree t = k at filtration_weight ⊢
    nlinarith
  have hinj : Function.Injective (fun v : Fin 3 => ((punctured_nhdb_image_power v : witt_vector_over_Zp p)).coeff 0) := by
    have hp3 : 3 ≤ p := by omega
    have hc : ∀ z : ℤ, ((z : witt_vector_over_Zp p)).coeff 0 = (z : algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) := fun z =>
      map_intCast (WittVector.constantCoeff (p := p) (R := algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p)) z
    have h2 : (2 : algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) ≠ 0 := by
      intro h
      have h' : ((2 : ℕ) : algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) = 0 := by exact_mod_cast h
      rw [CharP.cast_eq_zero_iff (algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) p] at h'
      have := Nat.le_of_dvd two_pos h'; omega
    intro i j hij
    simp only [hc] at hij
    fin_cases i <;> fin_cases j <;> simp [punctured_nhdb_image_power] at hij ⊢ <;>
      first | (apply h2; linear_combination hij) | (apply h2; linear_combination -hij)
  obtain ⟨h, δ, height_bound_with_discriminant_height_and_lattice_definitions, hhom, hδ, hmem⟩ := h_degree_bound_25 (composite_bound_at_three_flat_one_main t) p (algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) (fun j => (punctured_nhdb_image_power j : witt_vector_over_Zp p)) ((digit_weight t) ^ 2) hinj eta_decay_lt h_field_prop
  refine ⟨h, δ, height_bound_with_discriminant_height_and_lattice_definitions, hhom, hδ.trans hcd, ?_⟩
  have not_indep_x : ∀ k : Fin 2, const_fin_fun 2 ((half_power_of_two 3 (composite_bound_at_three_flat_one_main t)) + 1) k = (fun _ : move_type (digit_weight t) => (half_power_of_two 3 (composite_bound_at_three_flat_one_main t)) + 1) (Sum.inl k) := fun _ => rfl
  have h_adjoin_ratio : ev (algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) (const_fin_fun 2 ((half_power_of_two 3 (composite_bound_at_three_flat_one_main t)) + 1)) (fun i => teichm_ller_lift p (fun _ : move_type (digit_weight t) => (half_power_of_two 3 (composite_bound_at_three_flat_one_main t)) + 1) (algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) (.inl i)) =
      rename (entropy_decomposition_determinant.module_map_teichmuller.graded_ideal_witt_constructions.witt_filtration_valuation_bound.reindex_dependency_map Sum.inl not_indep_x) :=
    entropy_decomposition_determinant.module_map_teichmuller.graded_ideal_witt_constructions.witt_filtration_valuation_bound.ev_rename_commute (p := p) (K := algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) (dep := fun _ : move_type (digit_weight t) => (half_power_of_two 3 (composite_bound_at_three_flat_one_main t)) + 1)
      (h_dep := const_fin_fun 2 ((half_power_of_two 3 (composite_bound_at_three_flat_one_main t)) + 1)) (φ := Sum.inl) not_indep_x
  have ho : order t = half_power_of_two 3 (composite_bound_at_three_flat_one_main t) + 1 := rfl
  have scaled_eval_bound_2 : map_stab p (fun _ : move_type (digit_weight t) => order t) (algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) (rename .inl h) =
      rename (entropy_decomposition_determinant.module_map_teichmuller.graded_ideal_witt_constructions.witt_filtration_valuation_bound.reindex_dependency_map Sum.inl not_indep_x) (map_stab p (const_fin_fun 2 ((half_power_of_two 3 (composite_bound_at_three_flat_one_main t)) + 1)) (algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) h) :=
    (mvpoly_rename_commute (ι := combinatorial_data_structure (digit_weight t) × Fin 3) p (half_power_of_two 3 (composite_bound_at_three_flat_one_main t)) not_indep_x h).symm
  rw [scaled_eval_bound_2]
  refine Submodule.span_induction (p := fun x _ => rename (entropy_decomposition_determinant.module_map_teichmuller.graded_ideal_witt_constructions.witt_filtration_valuation_bound.reindex_dependency_map Sum.inl not_indep_x) x ∈ _)
    ?_ ?_ ?_ ?_ hmem
  · rintro _ ⟨P, hP, A, hA, rfl⟩
    rw [map_mul]
    refine Submodule.mul_mem_mul (Submodule.subset_span ?_) ?_
    · have hP1 : P ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p (const_fin_fun 2 ((half_power_of_two 3 (composite_bound_at_three_flat_one_main t)) + 1)) (algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) 1 (2 * ((spectral_decomposition_core (half_power_of_two 3 (composite_bound_at_three_flat_one_main t)) : ℝ) * ((composite_bound_at_three_flat_one_main t) + (shifted_composite_expr 3)))) := (Submodule.mem_inf.1 hP).1
      refine ⟨?_, fun f => ?_⟩
      · refine entropy_decomposition_determinant.module_map_teichmuller.graded_ideal_witt_constructions.witt_filtration_valuation_bound.witt_vector_rename_preserves_valuation_bound (p := p) (K := algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p)
          (dep := fun _ : move_type (digit_weight t) => (half_power_of_two 3 (composite_bound_at_three_flat_one_main t)) + 1) (h_dep := const_fin_fun 2 ((half_power_of_two 3 (composite_bound_at_three_flat_one_main t)) + 1)) (φ := Sum.inl) (ω := 1) not_indep_x fun a ha => ?_
        have h1 := hP1 ha
        have h2 : (2 * ((spectral_decomposition_core (half_power_of_two 3 (composite_bound_at_three_flat_one_main t)) : ℝ) * ((composite_bound_at_three_flat_one_main t : ℝ) + (shifted_composite_expr 3 : ℝ)))) =
            ((bound_s_l_m (shifted_composite_expr 3) (composite_bound_at_three_flat_one_main t) (half_power_of_two 3 (composite_bound_at_three_flat_one_main t)) : ℕ) : ℝ) := by
          push_cast [bound_s_l_m]; ring
        exact h1.trans (h2.le.trans h_intro_var2)
      · have := hCE p (digit_weight t) (shifted_composite_expr 3) (composite_bound_at_three_flat_one_main t) (half_power_of_two 3 (composite_bound_at_three_flat_one_main t)) (frame_degree t) f P hr1 hk hP
        rw [h_adjoin_ratio] at this
        rw [hρ, hw, hΛ, is_homogeneous_2, hμ, h_mu_bound_2, use_membership_cond, hE]
        exact this
    · refine entropy_decomposition_determinant.module_map_teichmuller.graded_ideal_witt_constructions.witt_filtration_valuation_bound.witt_vector_rename_preserves_valuation_bound (p := p) (K := algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p)
          (dep := fun _ : move_type (digit_weight t) => (half_power_of_two 3 (composite_bound_at_three_flat_one_main t)) + 1) (h_dep := const_fin_fun 2 ((half_power_of_two 3 (composite_bound_at_three_flat_one_main t)) + 1)) (φ := Sum.inl) (ω := 1) not_indep_x fun a ha => ?_
      have h1 := hA ha
      have h2 : (δ : ℝ) ≤ frame_degree t := by exact_mod_cast hδ.trans hcd
      exact h1.trans h2
  · simp only [map_zero]; exact zero_mem _
  · intro x y _ _ hx hy; rw [map_add]; exact add_mem hx hy
  · intro a x _ hx; rw [map_smul]; exact Submodule.smul_mem _ a hx

end flat_main_implication_chain

theorem flat_one_instance : flat_main_implication_chain := by
  intro hFE h_exists_base evaluate_at_onepoint limit_of_frobenius_twists h_formally_smooth_8 hCE h_degree_bound_25 F _ _ x t hx0 hx1 hsize delta_bound_hypothesis
  set r := digit_weight t with h_r_def
  set l := composite_bound_at_three_flat_one_main t with l_eq_to_list
  set m := half_power_of_two 3 (composite_bound_at_three_flat_one_main t) with m_def
  set s := shifted_composite_expr 3 with h_s_def
  set C := bound_m_times_base s l m with h_c_def_2
  have norm_inv_two_real_le_one : 2 ≤ r := by simp only [h_r_def, digit_weight, q_t_bound]; omega
  obtain ⟨Δ, h_ne_zero_right, h_discriminant_3, h_split_bound, h_bound_82⟩ := hFE F (order t) (by simp [order])
  set ν := m3_bound_coefficient (order t) F with h_nu_def
  have z_sub_x_ne_zero : 8 * ν ≤ diophantine_approximation_height_bounds.ht x := flat_main_implication_chain.height_lower_bound_eight hsize h_bound_82
  obtain ⟨a, b, hB, hN⟩ := h_exists_base F x Δ ν hx0 hx1 h_ne_zero_right h_split_bound z_sub_x_ne_zero
  set θ := diophantine_approximation_height_bounds.ht x + ν with theta_def_3
  have height_upper_bound_2 : 4 * (r : ℝ) ≤ θ := flat_main_implication_chain.height_upper_bound_four hsize h_bound_82
  obtain ⟨S0, j, j', wronskian_valuation_bounds, term_rlfrrq, delta_bound_2, h_sum_def_3⟩ := h_formally_smooth_8 F x Δ θ a b hB
  set o : HeightOneSpectrum (𝓞 F) → ℕ := fun v => to_fin_conversion v (line_chart (j v) a b) with h_submodule_base_change_3
  set S := S0.filter (fun v => flat_main_implication_chain.common_fixed_set r (o v) (to_fin_conversion v Δ)) with h_s_def_2
  set cls : HeightOneSpectrum (𝓞 F) → combinatorial_data_structure r := fun v => flat_main_implication_chain.flat_one_index_tuple r (by omega) (j v) (o v) with cls_def
  set y : HeightOneSpectrum (𝓞 F) → ℕ := fun v => flat_main_implication_chain.flat_one_g r (o v) with h_y_def_5
  have bounded_dependence_5 : ∀ f : combinatorial_data_structure r, ∃ fin_measurable : Fin 3 → 𝓞 F, flat_auxiliary_condition f Δ θ a b fin_measurable ∧
      (∀ v ∈ S, cls v = f → to_fin_conversion v (fin_measurable 0) = y v ∧ to_fin_conversion v (fin_measurable 2) = to_fin_conversion v Δ) ∧
      (f.2 = none → ∀ v : InfinitePlace F, r * Real.log (v (fin_measurable 0)) ≤ (r - 1) * θ +
        Real.log (v ((line_chart f.1 a b : 𝓞 F) : F)) ∧ (r + 1) * θ - 2 * r ≤ Real.log (v (fin_measurable 2))) := by
    intro f
    obtain ⟨ring_int_embedding, i⟩ := f
    cases i with
    | none =>
      obtain ⟨fin_measurable, hF, frame_derivative_formula⟩ := limit_of_frobenius_twists F x Δ θ a b r ring_int_embedding norm_inv_two_real_le_one height_upper_bound_2 hB
      exact ⟨fin_measurable, hF, fun v _ hc => absurd (congrArg Prod.snd hc) (by simp [cls, flat_main_implication_chain.flat_one_index_tuple]), fun _ => frame_derivative_formula⟩
    | some i =>
      obtain ⟨fin_measurable, hF, frame_derivative_formula⟩ := evaluate_at_onepoint F x Δ θ a b r (ring_int_embedding, some i) (S.filter (fun v => cls v = (ring_int_embedding, some i))) y hB rfl
        (fun v frame_derivative_formula => by
          obtain ⟨h_mem_set_6, hc⟩ := Finset.mem_filter.1 frame_derivative_formula
          obtain ⟨_, hk⟩ := Finset.mem_filter.1 h_mem_set_6
          have hj : j v = ring_int_embedding := congrArg Prod.fst hc
          have he : combinatorial_data_structure.e ((ring_int_embedding, some i) : combinatorial_data_structure r) = flat_main_implication_chain.flat_one_f r (o v) := by
            rw [← hc]; exact flat_main_implication_chain.flat_one_index_snd_eq r norm_inv_two_real_le_one _ hk.1
          obtain ⟨h1, h2, h3⟩ := flat_main_implication_chain.flat_one_bound_properties norm_inv_two_real_le_one hk
          refine ⟨h1, h2, ?_⟩
          rw [he, ← hj]; exact h3)
      exact ⟨fin_measurable, hF, fun v h_mem_set_6 hc => frame_derivative_formula v (Finset.mem_filter.2 ⟨h_mem_set_6, hc⟩), fun h => by simp at h⟩
  choose tt hF hfin hinf using bounded_dependence_5
  set z : move_type r → 𝓞 F := Sum.elim ![a, b] fun q => tt q.1 q.2 with z_def_2
  set g : combinatorial_data_structure r → ℕ := fun f => f.modified_energy_functional s l m with def_g_def
  set h_weights : InfinitePlace F → ℝ := fun v => θ - Real.log (v ((line_chart (j' v) a b : 𝓞 F) : F)) with h_def_12
  set V : InfinitePlace F → ℝ := fun v => g ((j' v, none) : combinatorial_data_structure r) * h_weights v / r - 2 * r * C with h_v_def
  have h_nonneg_7 : 0 ≤ ν := by linarith
  have ht_nonneg : 0 ≤ diophantine_approximation_height_bounds.ht x := by linarith
  have h_siegel_exists : 0 ≤ θ := by linarith
  have homogeneous_lift_valuation_coefficient_matrix_encoding : ∀ w : 𝓞 F, Δ ∣ w → approximation_by_surjective_eval (order t) w := by
    rintro w ⟨c, rfl⟩; exact h_discriminant_3 c
  have log_height_upper_bound_height_bounds_and_monotonicity : m3_bound_coefficient (order t) F ≤ θ ∧ bound_s_l_m s l m ≤ frame_degree t ∧ ∀ q, 0 < masked_perturbed_ratio_flat_main_constructions r q ∧ masked_perturbed_ratio_flat_main_constructions r q ≤ frame_degree t ∧
      approximation_by_surjective_eval (order t) (z q) ∧ log_house (z q) ≤ masked_perturbed_ratio_flat_main_constructions r q * θ := by
    refine ⟨by linarith, (flat_one_degree_and_value_bounds.degree_constraints t).2.2.1.trans (flat_one_degree_and_value_bounds.composite_bound_at_three_flat_one_degree_and_value_bounds t), fun q => ?_⟩
    obtain ⟨hw1, exists_lift_with_decomposition⟩ := flat_one_degree_and_value_bounds.leading_exponent_weight_max t q
    refine ⟨hw1, exists_lift_with_decomposition, ?_, ?_⟩
    · rcases q with i | ⟨f, i⟩
      · fin_cases i
        · exact homogeneous_lift_valuation_coefficient_matrix_encoding _ hB.mem.1
        · exact homogeneous_lift_valuation_coefficient_matrix_encoding _ hB.mem.2.1
      · exact homogeneous_lift_valuation_coefficient_matrix_encoding _ ((hF f).1 i).2.1
    · rcases q with i | ⟨f, i⟩
      · fin_cases i
        · show log_house a ≤ ((1 : ℕ) : ℝ) * θ
          simpa using hB.le.1
        · show log_house b ≤ ((1 : ℕ) : ℝ) * θ
          have := hB.le.2 0
          simpa [line_chart, punctured_nhdb_image_power] using this
      · exact ((hF f).1 i).2.2
  have hrel : ∀ f : combinatorial_data_structure r, (∃ D, period_matrix_structure (frame_degree t) (masked_perturbed_ratio_flat_main_constructions r) (combinatorial_data_structure.constraint_vector f) D) ∧
      aeval z (combinatorial_data_structure.constraint_vector f) = 0 := fun f => ⟨⟨_, flat_one_degree_and_value_bounds.field_element_degree_bound_predicate t f⟩, by
    have h := (hF f).2
    simp only [combinatorial_data_structure.constraint_vector, line_chart, map_sub, map_mul, map_pow, aeval_X, map_intCast]
    show tt f 2 * (b - (punctured_nhdb_image_power f.1 : 𝓞 F) * a) - tt f 0 ^ f.e * tt f 1 = 0
    simp only [line_chart] at h
    rw [h, sub_self]⟩
  have hlead : ∀ f : combinatorial_data_structure r, period_matrix_structure (frame_degree t) (masked_perturbed_ratio_flat_main_constructions r) (X (.inr (f, 2)) ^ C) (C * f.masked_perturbed_ratio_flat_main_constructions 2) ∧
      aeval z (X (.inr (f, 2)) ^ C : MvPolynomial (move_type r) ℤ) ≠ 0 ∧
      log_house (aeval z (X (.inr (f, 2)) ^ C : MvPolynomial (move_type r) ℤ)) ≤ ((C * f.masked_perturbed_ratio_flat_main_constructions 2 : ℕ) : ℝ) * θ := fun f => by
    refine ⟨flat_one_degree_and_value_bounds.power_degree_bound_predicate t _ (flat_one_degree_and_value_bounds.composite_bound_at_three_flat_one_degree_and_value_bounds t), ?_, ?_⟩
    · rw [map_pow, aeval_X]; exact pow_ne_zero _ ((hF f).1 2).1
    · rw [map_pow, aeval_X]
      refine (flat_main_implication_chain.height_pow_ineq _ _).trans ?_
      have h := ((hF f).1 2).2.2
      push_cast
      calc (C : ℝ) * log_house (z (.inr (f, 2))) ≤ C * (f.masked_perturbed_ratio_flat_main_constructions 2 * θ) := mul_le_mul_of_nonneg_left h (Nat.cast_nonneg _)
        _ = C * f.masked_perturbed_ratio_flat_main_constructions 2 * θ := by ring
  have log_height_bound : ∀ f : combinatorial_data_structure r, ∀ ψ ∈ (Finset.univ : Finset Unit),
      period_matrix_structure (frame_degree t) (masked_perturbed_ratio_flat_main_constructions r) (X (.inr (f, 0)) ^ g f) (g f * f.masked_perturbed_ratio_flat_main_constructions 0) ∧
      log_house (aeval z (X (.inr (f, 0)) ^ g f : MvPolynomial (move_type r) ℤ)) ≤ ((g f * f.masked_perturbed_ratio_flat_main_constructions 0 : ℕ) : ℝ) * θ := fun f _ _ => by
    refine ⟨flat_one_degree_and_value_bounds.power_degree_bound_predicate t _ (flat_one_degree_and_value_bounds.fraction_subtraction_inequality t f), ?_⟩
    rw [map_pow, aeval_X]
    refine (flat_main_implication_chain.height_pow_ineq _ _).trans ?_
    have h := ((hF f).1 0).2.2
    push_cast
    calc (g f : ℝ) * log_house (z (.inr (f, 0))) ≤ g f * (f.masked_perturbed_ratio_flat_main_constructions 0 * θ) := mul_le_mul_of_nonneg_left h (Nat.cast_nonneg _)
      _ = g f * f.masked_perturbed_ratio_flat_main_constructions 0 * θ := by ring
  have hfinite : ∀ v ∈ S, ∀ ψ ∈ (Finset.univ : Finset Unit),
      aeval z (X (.inr (cls v, 0)) ^ g (cls v) : MvPolynomial (move_type r) ℤ) ∈ v.asIdeal ^ (g (cls v) * y v) := by
    intro v frame_derivative_formula _ _
    rw [map_pow, aeval_X]
    refine flat_main_implication_chain.height_one_valuation_ideal_membership v ?_
    have h0 : z (.inr (cls v, 0)) ≠ 0 := ((hF (cls v)).1 0).1
    rw [flat_main_implication_chain.valuation_nat_pow_scales v h0]
    have h1 := (hfin (cls v) v frame_derivative_formula rfl).1
    show g (cls v) * y v ≤ g (cls v) * to_fin_conversion v (tt (cls v) 0)
    rw [h1]
  have forall_place_bound : ∀ v : InfinitePlace F, ∀ ψ ∈ (Finset.univ : Finset Unit),
      v ((aeval z (X (.inr (((j' v, none) : combinatorial_data_structure r), 0)) ^ g (j' v, none) : MvPolynomial (move_type r) ℤ) : 𝓞 F) : F) *
        Real.exp (V v + ((C * combinatorial_data_structure.masked_perturbed_ratio_flat_main_constructions ((j' v, none) : combinatorial_data_structure r) 2 : ℕ) : ℝ) * θ) ≤
      v ((aeval z (X (.inr (((j' v, none) : combinatorial_data_structure r), 2)) ^ C : MvPolynomial (move_type r) ℤ) : 𝓞 F) : F) *
        Real.exp (((g (j' v, none) * combinatorial_data_structure.masked_perturbed_ratio_flat_main_constructions ((j' v, none) : combinatorial_data_structure r) 0 : ℕ) : ℝ) * θ) := by
    intro v _ _
    obtain ⟨h1, h2⟩ := hinf ((j' v, none) : combinatorial_data_structure r) rfl v
    have log_height_nonneg_4 : z (.inr (((j' v, none) : combinatorial_data_structure r), 0)) ≠ 0 := ((hF _).1 0).1
    have quadratic_form_real_part_nonnegativity : z (.inr (((j' v, none) : combinatorial_data_structure r), 2)) ≠ 0 := ((hF _).1 2).1
    have indexed_family_pullback_along_sigma := flat_main_implication_chain.nonzero_integral_element_positive log_height_nonneg_4 v
    have sum_of_coefficients := flat_main_implication_chain.nonzero_integral_element_positive quadratic_form_real_part_nonnegativity v
    have hR : (0 : ℝ) < r := by exact_mod_cast (show 0 < r by omega)
    have exists_lift_with_decomposition : combinatorial_data_structure.masked_perturbed_ratio_flat_main_constructions ((j' v, none) : combinatorial_data_structure r) 2 = r + 1 := rfl
    have hw0 : combinatorial_data_structure.masked_perturbed_ratio_flat_main_constructions ((j' v, none) : combinatorial_data_structure r) 0 = 1 := rfl
    have hb := flat_main_implication_chain.exponential_inequality_core indexed_family_pullback_along_sigma sum_of_coefficients hR (Nat.cast_nonneg _) (Nat.cast_nonneg _) h1 h2 (g (j' v, none)) C rfl rfl
    rw [exists_lift_with_decomposition, hw0, map_pow, aeval_X, map_pow, aeval_X]
    push_cast
    rw [map_pow, map_pow]
    convert hb using 3
    all_goals (try simp only [h_v_def, h_def_12])
    all_goals ring
  have h_frame_cond : ∀ v ∈ S, (cls v).e = o v ∧ y v = 1 ∨ (cls v).e = digit_weight t ∧ y v = o v / digit_weight t ∧ digit_weight t ^ 2 ≤ o v := by
    intro v frame_derivative_formula
    have hk := (Finset.mem_filter.1 frame_derivative_formula).2
    have he := flat_main_implication_chain.flat_one_index_snd_eq r norm_inv_two_real_le_one (j v) hk.1
    simp only [flat_main_implication_chain.flat_one_f] at he
    by_cases ho : o v < r ^ 2
    · left; rw [if_pos ho] at he; exact ⟨he, by simp [y, flat_main_implication_chain.flat_one_g, ho]⟩
    · right; rw [if_neg ho] at he; exact ⟨he, by show flat_main_implication_chain.flat_one_g r (o v) = o v / r; simp [flat_main_implication_chain.flat_one_g, ho], Nat.le_of_not_lt ho⟩
  have valuation_bound : ∀ v ∈ S0, v ∉ S → o v ≤ digit_weight t ^ 2 * to_fin_conversion v Δ := by
    intro v frame_derivative_formula h_mem_set_6
    have hnk : ¬ flat_main_implication_chain.common_fixed_set r (o v) (to_fin_conversion v Δ) := fun hk => h_mem_set_6 (Finset.mem_filter.2 ⟨frame_derivative_formula, hk⟩)
    unfold flat_main_implication_chain.common_fixed_set at hnk
    push_neg at hnk
    have hr1 : r ≤ r ^ 2 := by nlinarith
    by_cases h0 : o v = 0
    · rw [h0]; exact Nat.zero_le _
    · obtain ⟨hA, hB'⟩ := hnk (Nat.pos_of_ne_zero h0)
      by_cases ho : r ^ 2 ≤ o v
      · have h1 := hA ho
        nlinarith [Nat.mul_le_mul_right (to_fin_conversion v Δ) hr1]
      · have h2 := hB' (by omega)
        nlinarith
  have hL : 4 * log_house Δ ≤ ν := by
    have := flat_main_implication_chain.house_degree_at_least_two (F := F)
    have h3 : 0 ≤ Real.log (3 * approximation_constant F) := Real.log_nonneg (by linarith)
    linarith
  have hd : ∑ v : InfinitePlace F, (v.mult : ℝ) = finrank ℚ F := by exact_mod_cast InfinitePlace.sum_mult_eq
  have h_sum_split_2 : ∀ v, 0 ≤ h_weights v := fun v => by
    have h1 := flat_main_implication_chain.log_abs_value_bounded_by_height (hB.eq.2 (j' v)) v
    have h2 := hB.le.2 (j' v)
    show 0 ≤ θ - _
    linarith
  obtain ⟨hb', hg'⟩ := flat_one_key_inequalities.flat_one_main_conclusion t (Finset.filter_subset _ S0) o (fun v => to_fin_conversion v Δ) y cls top_val j'
    (fun v => (v.mult : ℝ)) h_weights (fun v => flat_main_implication_chain.height_one_nonneg v) (fun v => Nat.cast_nonneg _) hd h_sum_split_2 h_frame_cond
    valuation_bound wronskian_valuation_bounds term_rlfrrq delta_bound_2 h_sum_def_3 hL (flat_one_key_inequalities.order_bound_by_exponential_number_field t F) hsize delta_bound_hypothesis
  have hbounded : ∑ v ∈ S, ((g (cls v) * y v : ℕ) : ℝ) * top_val v + ∑ v : InfinitePlace F, (v.mult : ℝ) * |V v| ≤
      finrank ℚ F * ((frame_degree t : ℝ) ^ 3 * θ) := hb'
  have base_change_eq : ∀ v ∈ S, to_fin_conversion v (aeval z (X (.inr (cls v, 2)) ^ C : MvPolynomial (move_type r) ℤ)) = C * to_fin_conversion v Δ := by
    intro v frame_derivative_formula
    have h0 : z (.inr (cls v, 2)) ≠ 0 := ((hF (cls v)).1 2).1
    rw [map_pow, aeval_X, flat_main_implication_chain.valuation_nat_pow_scales v h0]
    show C * to_fin_conversion v (tt (cls v) 2) = _
    rw [(hfin (cls v) v frame_derivative_formula rfl).2]
  have sieve_nonzero_cond : (finrank ℚ F : ℝ) * (((bound_s_l_m s l m : ℕ) + 4) * θ) ≤
      ∑ v ∈ S, (((g (cls v) * y v : ℕ) : ℝ) - to_fin_conversion v (aeval z (X (.inr (cls v, 2)) ^ C : MvPolynomial (move_type r) ℤ))) *
        top_val v + ∑ v : InfinitePlace F, (v.mult : ℝ) * V v := by
    refine hg'.trans_eq ?_
    congr 1
    refine Finset.sum_congr rfl fun v frame_derivative_formula => ?_
    rw [base_change_eq v frame_derivative_formula]
  refine ⟨abelian_data.mk θ (masked_perturbed_ratio_flat_main_constructions r) z combinatorial_data_structure.constraint_vector (fun f => X (.inr (f, 2)) ^ C) (fun f => C * f.masked_perturbed_ratio_flat_main_constructions 2)
      (fun f _ => X (.inr (f, 0)) ^ g f) (fun f _ => g f * f.masked_perturbed_ratio_flat_main_constructions 0) (fun _ => Finset.univ) S cls
      (fun v => g (cls v) * y v) (fun v => (j' v, none)) V (bound_s_l_m s l m)
      log_height_upper_bound_height_bounds_and_monotonicity hrel hlead log_height_bound hfinite forall_place_bound hbounded sieve_nonzero_cond, ?_, ?_, ?_⟩
  · show diophantine_approximation_height_bounds.ht x ≤ θ
    linarith
  · refine ⟨fun _ => rfl, ?_, fun v => hB.ge v, ?_⟩
    · show 8 * m3_bound_coefficient (order t) F ≤ θ
      linarith
    · show 4 * Real.log (Ideal.absNorm (Ideal.span {a, b})) ≤ finrank ℚ F * θ
      have h0 : 0 ≤ (finrank ℚ F : ℝ) * (diophantine_approximation_height_bounds.ht x - 3 * ν - 4) := mul_nonneg (Nat.cast_nonneg _) (by linarith)
      nlinarith
  · exact flat_main_implication_chain.step_mem_chain hCE h_degree_bound_25 _ rfl rfl (fun _ => rfl) (fun _ => rfl) (fun _ => rfl) (fun _ => rfl)
      (fun _ => rfl) rfl

end bounded_height_framework.Flat.One
