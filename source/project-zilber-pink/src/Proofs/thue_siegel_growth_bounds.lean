import Proofs.polynomial_growth_closure_2
set_option autoImplicit false
noncomputable section
namespace matrix_quadratic_form_bounds.number_theoretic_transfer.height_bound_thue_siegel
open Matrix Complex
open matrix_quadratic_form_bounds.linear_recurrence_and_polynomial_bounds (over_element_in_subring integral_closure_with_rationals kernel_sub val eval_ring_hom_transcendence_valuation_bounds_3 presentation_data_descent_data_frobenius_lifting good_element_structure_valuation_integral_closure_convergence truncation_cone_approximation lattice_reindexing_linear_maps integer_matrix_properties)
open matrix_quadratic_form_bounds.gaussian_sum_period_domain (vector_field_and_frame_conditions monotone_predicate_le bounded_growth_embeddings)

def cubic_polynomial_derivation_existence_localization (n X : ℕ) : ℕ := (n + 3) * X * X
def vanishing_set_function_family (n c X : ℕ) : ℕ := c * (cubic_polynomial_derivation_existence_localization n X * (n + 4 + (X ^ c + 1) * cubic_polynomial_derivation_existence_localization n X) ^ n) + 1
def threshold_bound_height_bound_thue_siegel (n c X : ℕ) : ℕ := (X + vanishing_set_function_family n c X) ^ c + X ^ c + X
def lift_to_zmod_p_pow (n c X W N : ℕ) : ℕ := (W + N + N * W + N * W * cubic_polynomial_derivation_existence_localization n X + 2) ^ c
def main_upper_bound_expression (n c c' X l W N : ℕ) : ℕ := N * ((n + 3) * (N * W)) + N * (lift_to_zmod_p_pow n c' X W N + 1) +
  (X * (lift_to_zmod_p_pow n c' X W N + X * ((n + 3) * (N * W))) + X + l) + X ^ c

theorem exists_exponent_controlling_bound (n c2 abs_le_one_cases main_result_step_three linear_bound_coefficient main_result_final : ℕ) : ∃ c : ℕ, ∀ X, 2 ≤ X → ∀ l N, l ≤ threshold_bound_height_bound_thue_siegel n c2 X ^ main_result_final → N ≤ (X + l) ^ main_result_step_three →
    main_upper_bound_expression n c2 linear_bound_coefficient X l ((X + l) ^ abs_le_one_cases) N ≤ X ^ c := by
  have hR : rho_structure (cubic_polynomial_derivation_existence_localization n) := ((rho_structure.const _).mul rho_structure.identity_is_polynomial_growth).mul rho_structure.identity_is_polynomial_growth
  have hK : rho_structure (vanishing_set_function_family n c2) := ((rho_structure.const _).mul (hR.mul (((rho_structure.const (n + 4)).add
    (((rho_structure.identity_is_polynomial_growth.pow c2).add (rho_structure.const 1)).mul hR)).pow n))).add (rho_structure.const 1)
  have hY : rho_structure (threshold_bound_height_bound_thue_siegel n c2) := (((rho_structure.identity_is_polynomial_growth.add hK).pow c2).add (rho_structure.identity_is_polynomial_growth.pow c2)).add rho_structure.identity_is_polynomial_growth
  have hl : rho_structure fun X => threshold_bound_height_bound_thue_siegel n c2 X ^ main_result_final := hY.pow main_result_final
  have hW := (rho_structure.identity_is_polynomial_growth.add hl).pow abs_le_one_cases
  have hN := (rho_structure.identity_is_polynomial_growth.add hl).pow main_result_step_three
  have hE := ((((hW.add hN).add (hN.mul hW)).add ((hN.mul hW).mul hR)).add (rho_structure.const 2)).pow linear_bound_coefficient
  have hD := (rho_structure.const (n + 3)).mul (hN.mul hW)
  obtain ⟨c, hc⟩ := (((hN.mul hD).add (hN.mul (hE.add (rho_structure.const 1)))).add
    (((rho_structure.identity_is_polynomial_growth.mul (hE.add (rho_structure.identity_is_polynomial_growth.mul hD))).add rho_structure.identity_is_polynomial_growth).add hl)).add (rho_structure.identity_is_polynomial_growth.pow c2)
  refine ⟨c, fun X hX l N h1 h2 => le_trans ?_ (hc X hX)⟩
  have h3 : N ≤ (X + threshold_bound_height_bound_thue_siegel n c2 X ^ main_result_final) ^ main_result_step_three := h2.trans (by gcongr)
  have h4 : (X + l) ^ abs_le_one_cases ≤ (X + threshold_bound_height_bound_thue_siegel n c2 X ^ main_result_final) ^ abs_le_one_cases := by gcongr
  generalize (X + l) ^ abs_le_one_cases = W at h4
  unfold main_upper_bound_expression lift_to_zmod_p_pow
  beta_reduce
  gcongr

theorem product_power_inequality_height_bound_thue_siegel {n c C R N W b : ℕ} (hN : 0 < N) (hW : 0 < W)
    (h : b * (c * (R * (n + 4 + (C + 1) * R) ^ n) + 1) ≤ c * N) :
    N * W * R * b * ((n + 1) * (N * W) + 2 * N * W + (C + 1) * (N * W * R) + 1) ^ n < N * (N * W) ^ (n + 1) := by
  have zero_pos_def : 0 < N * W := Nat.mul_pos hN hW
  have h1 : (n + 1) * (N * W) + 2 * N * W + (C + 1) * (N * W * R) + 1 ≤ N * W * (n + 4 + (C + 1) * R) := by
    have : N * W * (n + 4 + (C + 1) * R) = (n + 1) * (N * W) + 2 * N * W + (C + 1) * (N * W * R) + N * W := by ring
    omega
  have h2 : R * (n + 4 + (C + 1) * R) ^ n * b < N := by
    generalize R * (n + 4 + (C + 1) * R) ^ n = a at h ⊢
    by_contra hh
    have h3 := Nat.mul_le_mul_left c (not_lt.1 hh)
    have h4 : b * (c * a + 1) = c * (a * b) + b := by ring
    have : b = 0 := by omega
    subst this
    simp at hh
    omega
  calc _ ≤ N * W * R * b * (N * W * (n + 4 + (C + 1) * R)) ^ n := by gcongr
    _ = R * (n + 4 + (C + 1) * R) ^ n * b * (N * W) ^ (n + 1) := by rw [mul_pow (N * W), pow_succ (N * W)]; ring
    _ < _ := Nat.mul_lt_mul_of_pos_right h2 (pow_pos zero_pos_def _)

theorem real_linear_bound {a X s b h : ℝ} (ha : 1 ≤ a) (hX : 1 ≤ X) (hb : 0 ≤ b) (e : a * X * s ≤ b + a * h) :
    s ≤ h / X + b := by
  have schwarz_form_and_metric_smoothness : 0 < X := by linarith
  have h1 : 1 ≤ a * X := one_le_mul_of_one_le_of_one_le ha hX
  have h2 : a * X * (h / X + b) = a * h + a * X * b := by field_simp
  refine le_of_mul_le_mul_left ?_ (by linarith : 0 < a * X)
  rw [h2]
  nlinarith

theorem norm_le_total_norm {K L : Type} [Field K] [Field L] [Algebra K L] (E : IntermediateField K L) [FiniteDimensional K E]
    (x : E) : (minpoly K (x : L)).natDegree ≤ Module.finrank K E := by
  rw [← IntermediateField.minpoly_eq]
  exact minpoly.natDegree_le x

theorem index_type_constructor (h_mul_le_9 : linear_recurrence_and_polynomial_bounds.transcendence_degree_lower_bound_roth_type_height_bounds) (hST : linear_recurrence_and_polynomial_bounds.equivariance_valuation_approximation) (h_lv_zero : theta_abelian_variety_heights) (hH : intermediate_field_generation) (hD : cocycle_vanishing) (h_jet_ext_local : valuation_transfer_algebraically_closed) (h_val_galois_bound : valuation_bound_under_galois) (w_reduction_descent : main_axiom_system)
    (h_height_valuation : height_inequality_with_valuation_constraints) (hP : prime_nondivisor_existence) (g M m n : ℕ) (lv : OpSubgroupStructure g M) : ∃ c : ℕ, ∀ (L : Type) [Field L] [CharZero L] [IsAlgClosed L]
    (I : index_data_structure g M m) (c₀ : separating_model_data g M) (t : weight_decomposition_data g M) (τ τ' : triplet_structure g) (k : vector_field_and_frame_conditions) [NumberField k] (y : Fin m → k) (X Z : ℕ)
    (T : Fin (n + 1) → L) (ξ : Fin m → L) (ev : integral_closure_with_rationals T →+* ℂ) (N : ℕ) (𝔥 : Lie g) (N₀ : ℕ) (v : indexed_function g ℤ)
    (v' : ℕ → indexed_function g ℤ) (𝒬 : Finset ℕ), quaternion_structure I c₀ t τ τ' (fun i => y i) X Z T ξ ev N → X ^ c ≤ Z → y I.z ≠ 0 →
    unimodular_closure_property 𝔥 τ → projection_structure_step_filtration_projection 𝔥 N₀ v → Module.finrank ℚ k ≤ X → N₀ ≤ 2 ^ X →
    (∀ p ∈ 𝒬, p.Prime ∧ p ≠ 2 ∧ ∃ w : ValuationSubring k, w.valuation (p : k) < 1 ∧ (∀ i, y i ∈ w) ∧
      w.valuation (y I.z) < 1 ∧ ∀ O : ValuationSubring ℂ, O.comap (algebraMap k ℂ) = w → ∀ l : ℕ, l.Prime → X < l →
        l ≠ p → symplectic_family_condition l v (v' l) (y I.ζ : ℂ) (y I.z : ℂ) (pair_well_formed l c₀ τ) (pair_well_formed l c₀ τ') O t) →
    choice_admissibility τ (X ^ c) ∨
      ∑ p ∈ 𝒬, Real.log p ≤ Height.logHeight (fun o : Option (Fin m) => o.elim 1 y) / X + X ^ c := by
  classical
  obtain ⟨c2, h_lv_zero⟩ := h_lv_zero g M m n lv
  obtain ⟨abs_le_one_cases, hH⟩ := hH g M m n lv.1 (good_parameters_imply_positive_M lv)
  obtain ⟨main_result_step_three, hD⟩ := hD g M m n lv
  obtain ⟨linear_bound_coefficient, h_mul_le_9⟩ := h_mul_le_9 n
  obtain ⟨main_result_final, hP⟩ := hP
  obtain ⟨c, hc⟩ := exists_exponent_controlling_bound n c2 abs_le_one_cases main_result_step_three linear_bound_coefficient main_result_final
  refine ⟨c, fun L _ _ _ I c₀ t τ τ' k _ y X Z T ξ ev N 𝔥 N₀ v v' 𝒬 hd one_point_weighted_sum_probabilistic_independence_bounds hz block_sign_matrix hpr hk hN₀ hQ => ?_⟩
  have span_of_pair := hd.two
  have norm_inv_two_complex_le_one : X ^ c2 ≤ X ^ c := le_trans (Nat.le_add_left _ _) (hc X span_of_pair 0 0 (Nat.zero_le _) (Nat.zero_le _))
  rcases h_lv_zero L I c₀ t τ τ' _ X Z T ξ ev N 𝔥 N₀ v (vanishing_set_function_family n c2 X) hd (norm_inv_two_complex_le_one.trans one_point_weighted_sum_probabilistic_independence_bounds) block_sign_matrix hpr hN₀ with
    h | ⟨J, sc_reaches_class, left_kernel_of_one_minus_eps, matrix_j_def, h_class_reach, h_sc_reaches, hl⟩
  · exact .inl (monotone_in_Y_bound h (by exact_mod_cast norm_inv_two_complex_le_one))
  right
  obtain ⟨l, lp, x0_2, box_nat, lam_eq⟩ := hP (threshold_bound_height_bound_thue_siegel n c2 X) sc_reaches_class (span_of_pair.trans (Nat.le_add_left _ _)) h_class_reach
    (h_sc_reaches.trans (Nat.pow_le_pow_right two_pos ((Nat.le_add_right _ _).trans (Nat.le_add_right _ _))))
  have doubly_stoch_matrix_field : X < l := lt_of_le_of_lt (Nat.le_add_left _ _) x0_2
  obtain ⟨G, eval2_vanishing_specialized, O, hd', ok, hto, sep, matrix_compatibility_under_map, hex, hB⟩ := hl l lp lam_eq
    (lt_of_le_of_lt ((Nat.le_add_left _ _).trans (Nat.le_add_right _ _)) x0_2)
  obtain ⟨B, hBc, sat, hB⟩ := hB (v' l)
  have odd : Odd l := lp.odd_of_ne_two (by omega)
  obtain ⟨-, -, κ, _, x, hκ, hK, hx⟩ := hH L I c₀ _ X Z T ξ eval2_vanishing_specialized N l G hd'.mod span_of_pair odd ok
  obtain ⟨fd, hN⟩ := hD L I c₀ _ X Z T ξ eval2_vanishing_specialized N l G hd'.mod span_of_pair lp.pos ok
  have hF := hc X span_of_pair l _ box_nat hN
  have triangular_action_conditions : 0 < Module.finrank (kernel_sub T) (G.K T ξ) := Module.finrank_pos
  have vanishing_propagation : 0 < (X + l) ^ abs_le_one_cases := pow_pos (by omega) _
  have exists_bounded_array : X ^ abs_le_one_cases ≤ (X + l) ^ abs_le_one_cases := Nat.pow_le_pow_left (Nat.le_add_right _ _) _
  obtain ⟨ψ, combined_map_first_component, hψ, h_combined_map⟩ := h_mul_le_9 L T hd'.mod.basis κ x ((X + l) ^ abs_le_one_cases) (X ^ c2) _ _ _ J O (G.K T ξ) B hK rfl
    (hκ.trans Nat.lt_two_pow_self.le) (fun i => (hx i).mono exists_bounded_array (pow_le_pow_right₀ one_le_two exists_bounded_array)) left_kernel_of_one_minus_eps matrix_j_def sep matrix_compatibility_under_map sat
    (product_power_inequality_height_bound_thue_siegel triangular_action_conditions vanishing_propagation hBc)
  have total_coeff_degree : linear_recurrence_and_polynomial_bounds.degree_2 T (ψ : L) ≤ Module.finrank (kernel_sub T) (G.K T ξ) := norm_le_total_norm _ ψ
  generalize Module.finrank (kernel_sub T) (G.K T ξ) = N₁ at hF triangular_action_conditions hψ h_combined_map total_coeff_degree
  generalize (X + l) ^ abs_le_one_cases = W at hF vanishing_propagation hψ h_combined_map
  have def_adjoint_commutator : (n + 1) * (N₁ * W) + 2 * N₁ * W = (n + 3) * (N₁ * W) := by ring
  have derivation_mul_valuation_bound_valuation_quadratic_form_bounds : N₁ * W * cubic_polynomial_derivation_existence_localization n X = X * ((n + 3) * (N₁ * W)) * X := by unfold cubic_polynomial_derivation_existence_localization; ring
  rw [def_adjoint_commutator] at hψ
  change lattice_reindexing_linear_maps T (ψ : L) _ (2 ^ lift_to_zmod_p_pow n linear_bound_coefficient X W N₁) at hψ
  rw [derivation_mul_valuation_bound_valuation_quadratic_form_bounds] at h_combined_map
  unfold main_upper_bound_expression at hF
  have zero_pos_def : 0 < (n + 3) * (N₁ * W) := by positivity
  generalize (n + 3) * (N₁ * W) = D at hF hψ h_combined_map zero_pos_def
  generalize lift_to_zmod_p_pow n linear_bound_coefficient X W N₁ = E at hF hψ
  have x0 : val eval2_vanishing_specialized (ψ : L) ≠ 0 := fun e => combined_map_first_component (Subtype.ext
    (hST _ L T hd'.mod.basis ℂ eval2_vanishing_specialized ψ D E N₁ Z hd'.mod.indep hψ total_coeff_degree (by omega) (by omega) e))
  have germ_valuation_axioms : (1 : ℝ) ≤ 2 ^ E := one_le_pow₀ one_le_two
  obtain ⟨v1, v2, v3⟩ := w_reduction_descent m _ L _ X Z T ξ eval2_vanishing_specialized N ψ D _ hd'.mod germ_valuation_axioms hψ
  obtain ⟨Q, -, hT⟩ := hd'.div
  have hz' : ((y I.z : k) : ℂ) ≠ 0 := fun e => hz (Subtype.ext e)
  have main := h_height_valuation k (Fin m) y (y I.z) (val eval2_vanishing_specialized ψ) (X * D) (X * D * X) (2 ^ E * 2 ^ (X * D))
    (𝒬.filter fun p => ¬ p ∣ N * l) x0
    (v1 fun i => (Algebra.IsAlgebraic.isAlgebraic (R := ℚ) (y i)).algebraMap (A := ℂ))
    (one_le_mul_of_one_le_of_one_le germ_valuation_axioms (one_le_pow₀ one_le_two)) v2 v3 (by
      intro p hp
      obtain ⟨hp, transform_neg_I_smul_composition⟩ := Finset.mem_filter.1 hp
      obtain ⟨pp, p2, w, wp, rotated_exponential, wz, hM⟩ := hQ p hp
      refine ⟨pp, w, wp, wz, fun O' e => ?_⟩
      subst e
      have vp : O'.valuation (p : ℂ) < 1 := by simpa using (valuation_lt_one_comap_iff _ O' _).1 wp
      have h_not_dvd : ¬ p ∣ N := fun h => transform_neg_I_smul_composition (h.mul_right _)
      have infinite_place_nat_eq_id := valuation_nat_eq_one_when_coprime O' vp pp h_not_dvd
      have valuation_two_n : O'.valuation (2 * N : ℂ) = 1 := by
        have := valuation_nat_eq_one_when_coprime O' vp pp (n := 2 * N) fun h => ((Nat.Prime.dvd_mul pp).1 h).elim
          (fun h => p2 ((Nat.prime_dvd_prime_iff_eq pp Nat.prime_two).1 h)) h_not_dvd
        simpa using this
      have hM' := hM O' rfl l lp doubly_stoch_matrix_field (by rintro rfl; exact transform_neg_I_smul_composition (Dvd.intro_left _ rfl))
      refine h_val_galois_bound m n L _ X Z T ξ eval2_vanishing_specialized N I.z Q (G.K T ξ) O O' ψ _ hd'.mod hT
        (IntermediateField.subset_adjoin _ _ (.inl (.inl (.inl ⟨_, rfl⟩)))) ψ.2 hψ.1 matrix_compatibility_under_map infinite_place_nat_eq_id rotated_exponential fun σ h1 h2 => ?_
      exact h_combined_map _ (hB σ h1 (h_jet_ext_local g M m n lv L I c₀ t τ τ' _ X Z T ξ eval2_vanishing_specialized N l G v (v' l) O' (filter_add_step O σ) hd' lp odd ok hto
        hz' valuation_two_n rotated_exponential hM' (over_invariant_under_field_equiv matrix_compatibility_under_map σ) ((valuation_lt_one_comap_iff _ O _).2 h1) h2 fun ht => hex ht σ h1)))
  have choice_q_H_pi_bound : Real.log 2 ≤ 1 := by have := Real.log_two_lt_d9; linarith
  have nonvanishing_log_representation : Real.log (2 ^ E * 2 ^ (X * D)) ≤ (E + X * D : ℕ) := by
    rw [← pow_add, Real.log_pow]
    exact mul_le_of_le_one_right (Nat.cast_nonneg _) choice_q_H_pi_bound
  have hb : (Module.finrank ℚ k : ℝ) * Real.log (2 ^ E * 2 ^ (X * D)) ≤ (X * (E + X * D) : ℕ) := by
    rw [Nat.cast_mul X]
    exact (mul_le_mul_of_nonneg_left nonvanishing_log_representation (Nat.cast_nonneg _)).trans
      (mul_le_mul_of_nonneg_right (Nat.cast_le.2 hk) (Nat.cast_nonneg _))
  have s1 := real_linear_bound (a := (X * D : ℕ)) (X := X) (b := (X * (E + X * D) : ℕ))
    (Nat.one_le_cast.2 (Nat.mul_pos (by omega) zero_pos_def)) (Nat.one_le_cast.2 (by omega)) (Nat.cast_nonneg _)
    ((Nat.cast_mul (α := ℝ) (X * D) X ▸ main).trans (add_le_add_left hb _))
  have s2 := sum_log_weighted_monotone (𝒬.filter fun p => p ∣ N * l) (Nat.mul_pos hd'.mod.pos lp.pos) fun p hp =>
    ⟨(hQ p (Finset.mem_filter.1 hp).1).1, (Finset.mem_filter.1 hp).2⟩
  have cancellation_mod_three := log_le_pow_bound (a := X + l) (Nat.mul_pos hd'.mod.pos lp.pos)
    (by rw [pow_add]; exact Nat.mul_le_mul hd'.mod.le Nat.lt_two_pow_self.le)
  have existence_bound_nat_param : ((X * (E + X * D) : ℕ) : ℝ) + (X + l : ℕ) ≤ (X : ℝ) ^ c := by
    have : X * (E + X * D) + (X + l) ≤ X ^ c := by omega
    exact_mod_cast this
  rw [← Finset.sum_filter_add_sum_filter_not 𝒬 fun p => p ∣ N * l]
  linarith

theorem opaque_secondary_theorem_conclusion : secondary_theorem_implication := by
  intro h2 h_mul_le_9 hST h_filter_cond_2 h_lv_zero hH hD h_jet_ext_local h_val_galois_bound w_reduction_descent h_height_valuation hP g M m lv
  choose cn derivation_valuation_transfer_from_hypotheses using fun n => index_type_constructor h_mul_le_9 hST h_lv_zero hH hD h_jet_ext_local h_val_galois_bound w_reduction_descent h_height_valuation hP g M m n lv
  obtain ⟨c1, hR⟩ := h_filter_cond_2 g M m
  obtain ⟨C, spectrum_map_comp_3, hC⟩ : ∃ C, c1 ≤ C ∧ ∀ n < m, cn n ≤ C := ⟨c1 + ∑ n ∈ Finset.range m, cn n, Nat.le_add_right _ _,
    fun n hn => (Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_range.2 hn)).trans (Nat.le_add_left _ _)⟩
  obtain ⟨C', h2⟩ := h2 m C
  refine ⟨C' * (C + 1), fun I c₀ t τ τ' k _ y 𝔥 N P v v' 𝒬 hat his hz block_sign_matrix hpr lie_adjoint_and_bilinear_forms hk hN hQ => ?_⟩
  have h0 := Height.logHeight_nonneg fun o : Option (Fin m) => o.elim 1 y
  have P0 : (0 : ℝ) < P := Nat.cast_pos.2 (by omega)
  rcases h2 ℂ (fun i => y i) I.z P (fun e => hz (Subtype.ext e)) lie_adjoint_and_bilinear_forms with ⟨G, Q, germ_at_zero, hG, e⟩ |
    ⟨n, X, L, _, _, _, T, ξ, ev, N', nm, compose_polynomial_with_arg, adjoint_kernel_and_exponential_coordinate_bounds, mod, eval_homogeneous_division_equivalence⟩
  · right
    have e' : (G : k) = y I.z * MvPolynomial.aeval y Q := by
      apply (algebraMap k ℂ).injective
      rw [map_intCast, map_mul, e]
      congr 1
      exact (MvPolynomial.comp_aeval_apply y (algebraMap k ℂ).toIntAlgHom Q).symm
    have h_main_conjunction : 0 < G.natAbs := Int.natAbs_pos.2 germ_at_zero
    have s1 := sum_log_weighted_monotone 𝒬 h_main_conjunction fun p hp => by
      obtain ⟨pp, -, w, wp, rotated_exponential, wz, -⟩ := hQ p hp
      refine ⟨pp, by_contra fun hn => ?_⟩
      have a1 := valuation_nat_eq_one_when_coprime w wp pp hn
      have a2 : w.valuation (G : k) < 1 := by
        rw [e', map_mul]
        exact lt_of_le_of_lt (mul_le_of_le_one_right' ((w.valuation_le_one_iff _).2 (linear_recurrence_and_polynomial_bounds.aeval_in_subfield w rotated_exponential Q))) wz
      rcases Int.natAbs_eq G with h | h <;> rw [h] at a2 <;> simp only [Int.cast_neg, Int.cast_natCast,
        Valuation.map_neg, a1, lt_self_iff_false] at a2
    have s2 := log_le_pow_bound (a := P ^ C') h_main_conjunction (by rw [Int.abs_eq_natAbs] at hG; exact_mod_cast hG)
    have cancellation_mod_three : ((P ^ C' : ℕ) : ℝ) ≤ (P : ℝ) ^ (C' * (C + 1)) := by
      exact_mod_cast Nat.pow_le_pow_right (by omega) (Nat.le_mul_of_pos_right _ (by omega))
    have := div_nonneg h0 P0.le
    linarith
  have span_of_pair : 2 ≤ X := lie_adjoint_and_bilinear_forms.trans compose_polynomial_with_arg
  have up : ∀ a ≤ C, X ^ a ≤ X ^ C := fun a ha => Nat.pow_le_pow_right (by omega) ha
  have top : (X : ℝ) ^ cn n ≤ (P : ℝ) ^ (C' * (C + 1)) := by
    have : X ^ cn n ≤ P ^ (C' * (C + 1)) := by
      rw [pow_mul]
      exact (Nat.pow_le_pow_right (by omega) ((hC n nm).trans (Nat.le_succ C))).trans (Nat.pow_le_pow_left adjoint_kernel_and_exponential_coordinate_bounds _)
    exact_mod_cast this
  rcases derivation_valuation_transfer_from_hypotheses n L I c₀ t τ τ' k y X (X ^ C) T ξ ev N' 𝔥 N v v' 𝒬
    ⟨span_of_pair, mod, eval_homogeneous_division_equivalence, hat, hR _ L _ X _ T ξ ev N' I t mod span_of_pair (up _ spectrum_map_comp_3) (is_predicate_monotone_in_X (algebraMap k ℂ) his compose_polynomial_with_arg)⟩
    (up _ (hC n nm)) hz block_sign_matrix hpr (hk.trans compose_polynomial_with_arg) (hN.trans (Nat.pow_le_pow_right two_pos compose_polynomial_with_arg)) (fun p hp => by
      obtain ⟨pp, p2, w, wp, rotated_exponential, wz, hM⟩ := hQ p hp
      exact ⟨pp, p2, w, wp, rotated_exponential, wz, fun O e l lp hl => hM O e l lp (lt_of_le_of_lt compose_polynomial_with_arg hl)⟩) with h | h
  · exact .inl (monotone_in_Y_bound h top)
  · exact .inr (h.trans (add_le_add (div_le_div_of_nonneg_left h0 P0 (Nat.cast_le.2 compose_polynomial_with_arg)) top))
end matrix_quadratic_form_bounds.number_theoretic_transfer.height_bound_thue_siegel
