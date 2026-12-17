import Proofs.thue_siegel_growth_bounds
import Proofs.bounded_presentation_valuation
import Proofs.theta_approximation_bounds

set_option autoImplicit false
noncomputable section
namespace theta_series_lie_algebra.height_bounds_and_theta_series_approximation.K
open Matrix Complex matrix_quadratic_form_bounds matrix_quadratic_form_bounds.number_theoretic_transfer.height_bound_thue_siegel MvPolynomial
open matrix_quadratic_form_bounds.linear_recurrence_and_polynomial_bounds (over_element_in_subring integral_closure_with_rationals kernel_sub val eval_ring_hom_transcendence_valuation_bounds_3 presentation_data_descent_data_frobenius_lifting good_element_structure_valuation_integral_closure_convergence truncation_cone_approximation lattice_reindexing_linear_maps integer_matrix_properties)
open matrix_quadratic_form_bounds.number_theoretic_transfer.I (product_card_bound_analytic_combinatorics)
variable {g r M m : ℕ}

theorem bound_monotone_in_Y_valuation_equivalence_asymptotics {𝔲 : Sub r} {Y Y' : ℝ} {B B' : ℕ} {T T' : triplet_structure (g + r)} {t : padic_matrix_convergence g r M} (h : main_conjunction_structure 𝔲 Y B T T' t)
    (hY : Y ≤ Y') (hB : B ≤ B') : main_conjunction_structure 𝔲 Y' B' T T' t := by
  rcases t with a | a
  · obtain ⟨⟨q, N, h1, h2⟩, 𝔫, a1, a2, ⟨γ, bound_iterated, k_leq_R_bound⟩, a3⟩ := h
    exact ⟨⟨q, N, h1.trans hY, h2⟩, 𝔫, a1, a2, ⟨γ, bound_iterated, k_leq_R_bound.trans (Submodule.span_mono fun A ⟨c1, B₀, c2, abs_le_one_cases⟩ =>
      ⟨c1, B₀, fun i j => (c2 i j).trans (by exact_mod_cast hB), abs_le_one_cases⟩)⟩, a3⟩
  · obtain ⟨γ, N, h1, h2, h3⟩ := h
    exact ⟨γ, N, h1, h2.trans hY, h3⟩

theorem is_predicate_monotone_in_X {E F : Type} [CommRing E] [CommRing F] (φ : E →+* F) {I : extended_configuration_data g r M m} {C C' X X' : ℕ}
    {ξ : Fin m → E} {t : padic_matrix_convergence g r M} (h : Is I C X ξ t) (hC : C' ≤ C) (hX : X ≤ X') :
    Is I C' X' (fun i => φ (ξ i)) t := by
  rcases t with ⟨T, c₁⟩ | ⟨Z, a, c₁⟩
  · obtain ⟨h1, h2, h3, h4, h5⟩ := h
    refine ⟨h1, ?_, ?_, ?_, fun c => ?_⟩
    · simpa using congrArg φ h2
    · simpa using congrArg φ h3
    · simpa using congrArg φ h4
    · simpa using congrArg φ (h5 c)
  · obtain ⟨h1, h2, h3, h4, h5, reduction_coordinate_height_dichotomy, h7, z_sub_x_ne_zero, h_sub_ne_zero, N₀, h0⟩ := h
    refine ⟨h1, h2, fun c => (h3 c).trans hX, congrArg φ h4, fun c => congrArg φ (h5 c), fun c hc => ?_,
      fun c hc => ⟨?_, ?_⟩, z_sub_x_ne_zero, h_sub_ne_zero, N₀, fun c hc =>
        (mul_le_mul_of_nonneg_right (Nat.cast_le.2 hC) (abs_nonneg _)).trans (h0 c hc)⟩
    · simpa using congrArg φ (reduction_coordinate_height_dichotomy c hc)
    · simpa using congrArg φ (h7 c hc).1
    · simpa using congrArg φ (h7 c hc).2

theorem r_implies (h : matrix_quadratic_form_bounds.number_theoretic_transfer.definable_lattice_transfer) (g r M m : ℕ) : ∃ c : ℕ, ∀ (σ : Type) [Fintype σ] (L : Type) [Field L] [CharZero L]
    [IsAlgClosed L] (S : Fin m → ℂ) (C X Z : ℕ) (T : σ → L) ξ ev N (I : extended_configuration_data g r M m) t, presentation_data_descent_data_frobenius_lifting S X Z T ξ ev N → 2 ≤ X →
    X ^ c ≤ Z → Is I C X S t → Is I C X ξ t := by
  obtain ⟨c, H⟩ := h m
  obtain ⟨c', hc⟩ := ((rho_structure.identity_is_polynomial_growth.add (rho_structure.const (Fintype.card (coefficient_sum_type g r M) + 1))).pow c)
  refine ⟨c', fun σ _ L _ _ _ S C X Z T ξ ev N I t h c0_prime_bound one_point_weighted_sum_probabilistic_independence_bounds => ?_⟩
  obtain ⟨Y, one_le_y_x, h_zero_set_cover⟩ : ∃ Y, Y = X + (Fintype.card (coefficient_sum_type g r M) + 1) ∧ Y ^ c ≤ Z := ⟨_, rfl, (hc X c0_prime_bound).trans one_point_weighted_sum_probabilistic_independence_bounds⟩
  have K : ∀ {f f' : MvPolynomial (Fin m) ℤ} {D D' B B'}, integer_matrix_properties f D B → integer_matrix_properties f' D' B' → D ≤ Y → D' ≤ Y →
      B + B' ≤ 2 ^ 2 → aeval S f = aeval S f' → aeval ξ f = aeval ξ f' := fun p p' d d' b e => by
    rw [← sub_eq_zero, ← map_sub] at e ⊢
    exact H σ L S X Y Z T ξ ev N h (by omega) (by omega) h_zero_set_cover _ (((p.mono d le_rfl).sub_2 (p'.mono d' le_rfl)).mono
      le_rfl (b.trans (pow_le_pow_right₀ one_le_two (by omega)))) e
  have x := integer_matrix_properties.X (σ := Fin m)
  obtain ⟨T, c₁⟩ | ⟨Z, a, c₁⟩ := t
  · rintro ⟨q, h1, h2, h3, h4⟩
    have := Finset.card_le_univ T
    refine ⟨q, ?_, ?_, ?_, fun c => ?_⟩
    · simpa using K ((x I.χ).mul (product_card_bound_analytic_combinatorics T I.u)) integer_matrix_properties.one_2 (by omega) (by omega) (by norm_num) (by simpa using h1)
    · simpa using K ((x I.χ').mul (product_card_bound_analytic_combinatorics T I.u')) integer_matrix_properties.one_2 (by omega) (by omega) (by norm_num)
        (by simpa using h2)
    · simpa using K (x I.z) ((x (I.u c₁)).sub_2 (x (I.u' c₁))) (by omega) (by omega) (by norm_num)
        (by simpa using h3)
    · simpa using K ((x (I.u c)).sub_2 (x (I.u' c))) ((x I.z).mul (x (I.ρ c))) (by omega) (by omega)
        (by norm_num) (by simpa using h4 c)
  · rintro ⟨q_bracket_bound, pm_identity, ev_negation_identity, h1, h2, h3, h4, q⟩
    refine ⟨q_bracket_bound, pm_identity, ev_negation_identity, ?_, fun c => ?_, fun c hc => ?_, fun c hc => ⟨?_, ?_⟩, q⟩
    · simpa using K (x I.z) (x (I.u (none, c₁))) (by omega) (by omega) (by norm_num) (by simpa using h1)
    · simpa using K (x (I.u' c)) (x (I.u c)) (by omega) (by omega) (by norm_num) (by simpa using h2 c)
    · simpa using K (x (I.u c)) (integer_matrix_properties.C 0) (by omega) (by omega) (by norm_num) (by simpa using h3 c hc)
    · have := ev_negation_identity c
      have := ev_negation_identity (none, c₁)
      simpa using K ((x (I.u c)).pow (a (none, c₁))) (((x I.z).pow (a c)).mul (x (I.ρ c))) (by omega) (by omega)
        (by norm_num) (by simpa using (h4 c hc).1)
    · simpa using K ((x (I.ρ c)).mul (x (I.ρ' c))) integer_matrix_properties.one_2 (by omega) (by omega) (by norm_num)
        (by simpa using (h4 c hc).2)

theorem wt_monotone {k : vector_field_and_frame_conditions} [NumberField k] {P Q : ValuationSubring ℂ → Prop} {s t : ℝ} (h : p_adic_condition k P s)
    (h1 : ∀ O, Q O → P O) (h2 : s ≤ t) : p_adic_condition k Q t := fun S hS =>
  (h S fun v boolean_component_weight => (hS v boolean_component_weight).imp fun O a => ⟨h1 O a.1, a.2⟩).trans (mul_le_mul_of_nonneg_right h2 (Nat.cast_nonneg _))

theorem valuation_subring_additive (hW : flat_instance_indexed_norm_entropy_fiber) {k : vector_field_and_frame_conditions} [NumberField k] {P P' Q : ValuationSubring ℂ → Prop} {s s' : ℝ} (h : p_adic_condition k P s)
    (h' : p_adic_condition k P' s') (h1 : ∀ O, Q O → ¬ P O → P' O) : p_adic_condition k Q (s + s') := by
  simpa using (hW k).1 Bool Finset.univ (fun b => cond b P P') (fun b => cond b s s') Q
    (fun b _ => by cases b; exacts [h', h]) fun O _ q => by
      by_cases p : P O
      exacts [⟨true, Finset.mem_univ _, p⟩, ⟨false, Finset.mem_univ _, h1 O q p⟩]

theorem ht_nonneg_height_degree_bounds_3 {k : vector_field_and_frame_conditions} [NumberField k] {κ : Type} [Fintype κ] (y : κ → k) : 0 ≤ ht y :=
  div_nonneg (Finset.sum_nonneg fun i _ => by rw [Height.logHeight₁_eq_logHeight]; exact Height.logHeight_nonneg _)
    (Nat.cast_nonneg _)

def unit_inverse_in_group (n c X : ℕ) : ℕ := X ^ c * (cubic_polynomial_derivation_existence_localization n X * (n + 4 + (X ^ c + 1) * cubic_polynomial_derivation_existence_localization n X) ^ n) + 1
def shifted_power_bound (n c X : ℕ) : ℕ := (X + unit_inverse_in_group n c X) ^ c + X ^ c + X
def isomorphism_property_F (n c c' X l W N : ℕ) : ℕ := N * ((n + 3) * (N * W)) + N * (lift_to_zmod_p_pow n c' X W N + 1) +
  (lift_to_zmod_p_pow n c' X W N + X * ((n + 3) * (N * W)) + 2 * X + l) + X ^ c

theorem exists_polynomial_bound_composite (n c2 abs_le_one_cases linear_bound_coefficient main_result_final : ℕ) : ∃ c : ℕ, ∀ X, 2 ≤ X → ∀ l N, l ≤ shifted_power_bound n c2 X ^ main_result_final → N ≤ (X + l) ^ abs_le_one_cases →
    isomorphism_property_F n c2 linear_bound_coefficient X l ((X + l) ^ abs_le_one_cases) N ≤ X ^ c := by
  have hR : rho_structure (cubic_polynomial_derivation_existence_localization n) := ((rho_structure.const _).mul rho_structure.identity_is_polynomial_growth).mul rho_structure.identity_is_polynomial_growth
  have hK : rho_structure (unit_inverse_in_group n c2) := ((rho_structure.identity_is_polynomial_growth.pow c2).mul (hR.mul (((rho_structure.const (n + 4)).add
    (((rho_structure.identity_is_polynomial_growth.pow c2).add (rho_structure.const 1)).mul hR)).pow n))).add (rho_structure.const 1)
  have hY : rho_structure (shifted_power_bound n c2) := (((rho_structure.identity_is_polynomial_growth.add hK).pow c2).add (rho_structure.identity_is_polynomial_growth.pow c2)).add rho_structure.identity_is_polynomial_growth
  have hl : rho_structure fun X => shifted_power_bound n c2 X ^ main_result_final := hY.pow main_result_final
  have hW := (rho_structure.identity_is_polynomial_growth.add hl).pow abs_le_one_cases
  have hE := ((((hW.add hW).add (hW.mul hW)).add ((hW.mul hW).mul hR)).add (rho_structure.const 2)).pow linear_bound_coefficient
  have hD := (rho_structure.const (n + 3)).mul (hW.mul hW)
  obtain ⟨c, hc⟩ := (((hW.mul hD).add (hW.mul (hE.add (rho_structure.const 1)))).add
    (((hE.add (rho_structure.identity_is_polynomial_growth.mul hD)).add ((rho_structure.const 2).mul rho_structure.identity_is_polynomial_growth)).add hl)).add (rho_structure.identity_is_polynomial_growth.pow c2)
  refine ⟨c, fun X hX l N h1 h2 => le_trans ?_ (hc X hX)⟩
  have h4 : (X + l) ^ abs_le_one_cases ≤ (X + shifted_power_bound n c2 X ^ main_result_final) ^ abs_le_one_cases := by gcongr
  have h3 := h2.trans h4
  generalize (X + l) ^ abs_le_one_cases = W at h4
  unfold isomorphism_property_F lift_to_zmod_p_pow
  beta_reduce
  gcongr

theorem index_type_constructor (h_mul_le_9 : linear_recurrence_and_polynomial_bounds.transcendence_degree_lower_bound_roth_type_height_bounds) (hST : linear_recurrence_and_polynomial_bounds.equivariance_valuation_approximation) (h_lv_zero : main_existence_with_finite_set_bound) (hH : field_extension_bound_statement) (h_jet_ext_local : valuation_transfer_property_height_bounds_and_theta_series_approximation) (h_val_galois_bound : matrix_quadratic_form_bounds.number_theoretic_transfer.valuation_bound_under_galois) (w_reduction_descent : matrix_quadratic_form_bounds.number_theoretic_transfer.main_axiom_system)
    (h_good_element : schmidt_subspace_bound_height_bounds_and_theta_series_approximation) (hW : flat_instance_indexed_norm_entropy_fiber) (hP : matrix_quadratic_form_bounds.number_theoretic_transfer.prime_nondivisor_existence) (g r M m n : ℕ) (lv : Lw g M) (M0 : 0 < M) : ∃ C c : ℕ, ∀ X : ℕ, ∃ B : ℕ,
    ∀ (L : Type) [Field L] [CharZero L] [IsAlgClosed L] (I : extended_configuration_data g r M m) (c₀ : separating_model_data g M) (t : padic_matrix_convergence g r M)
    (T₁ T₂ : triplet_structure (g + r)) (𝔲 : Sub r) (k : vector_field_and_frame_conditions) [NumberField k] (y : Fin m → k) (Z : ℕ) (T : Fin (n + 1) → L)
    (ξ : Fin m → L) (ev : integral_closure_with_rationals T →+* ℂ) (N : ℕ), data_bundle_almost_complex_lattice_automorphic I C t (fun i => y i) X Z T ξ ev N → shift_le_x I c₀ T₁ T₂ (fun i => y i) →
    X ^ c ≤ Z → M ≤ X → automorphic_data_structure_automorphic_equivariance_bounds 𝔲 → Module.finrank ℚ (lie_subalgebra_construction 𝔲 T₁) = Module.finrank ℚ (lie_subalgebra_construction 𝔲 T₂) → main_conjunction_structure 𝔲 (X ^ c) B T₁ T₂ t ∨
    p_adic_condition k (fun O => (∀ i, (y i : ℂ) ∈ O) ∧ O.valuation (y I.z : ℂ) < 1 ∧ ∀ O' : ValuationSubring ℂ,
      O'.comap (algebraMap k ℂ) = O.comap (algebraMap k ℂ) → ∀ l n : ℕ, l.Prime → X < l → 0 < n →
        O'.valuation (l : ℂ) = 1 → symplectic_family_condition (l ^ n) (theta_submodule (l ^ n) 𝔲 T₁ T₂ t) (y I.ζ : ℂ) (y I.z : ℂ) (units_map_matrix (l ^ n) c₀ T₁)
          (units_map_matrix (l ^ n) c₀ T₂) O' t) (ht y / X + X ^ c) := by
  classical
  obtain ⟨C, c2, h_lv_zero⟩ := h_lv_zero g r M m n lv
  obtain ⟨abs_le_one_cases, hH⟩ := hH g r M m n lv
  obtain ⟨linear_bound_coefficient, h_mul_le_9⟩ := h_mul_le_9 n
  obtain ⟨main_result_final, hP⟩ := hP
  obtain ⟨c, hc⟩ := exists_polynomial_bound_composite n c2 abs_le_one_cases linear_bound_coefficient main_result_final
  refine ⟨C, c, fun X => ?_⟩
  obtain ⟨B₀, h_lv_zero⟩ := h_lv_zero X
  refine ⟨B₀, fun L _ _ _ I c₀ t T₁ T₂ 𝔲 k _ y Z T ξ ev N hd hat one_point_weighted_sum_probabilistic_independence_bounds MX witt_trunc_lift rk => ?_⟩
  have span_of_pair := hd.two
  have norm_inv_two_complex_le_one : X ^ c2 ≤ X ^ c := le_trans (Nat.le_add_left _ _) (hc X span_of_pair 0 0 (Nat.zero_le _) (Nat.zero_le _))
  rcases h_lv_zero L I c₀ t T₁ T₂ _ Z T ξ ev N 𝔲 (unit_inverse_in_group n c2 X) hd hat (norm_inv_two_complex_le_one.trans one_point_weighted_sum_probabilistic_independence_bounds) witt_trunc_lift rk with h | ⟨J, sc_reaches_class, left_kernel_of_one_minus_eps, matrix_j_def, h_class_reach, h_sc_reaches, hl⟩
  · exact .inl (bound_monotone_in_Y_valuation_equivalence_asymptotics h (by exact_mod_cast norm_inv_two_complex_le_one) le_rfl)
  right
  obtain ⟨l, lp, x0_2, box_nat, lam_eq⟩ := hP (shifted_power_bound n c2 X) sc_reaches_class (span_of_pair.trans (Nat.le_add_left _ _)) h_class_reach
    (h_sc_reaches.trans (Nat.pow_le_pow_right two_pos ((Nat.le_add_right _ _).trans (Nat.le_add_right _ _))))
  have doubly_stoch_matrix_field : X < l := lt_of_le_of_lt (Nat.le_add_left _ _) x0_2
  obtain ⟨n₀, e, G, eval2_vanishing_specialized, O, B, n0, hd', ok, hto, hU, sep, matrix_compatibility_under_map, hBc, sat, hB⟩ := hl l lp lam_eq
    (lt_of_le_of_lt ((Nat.le_add_left _ _).trans (Nat.le_add_right _ _)) x0_2)
  have odd : Odd l := lp.odd_of_ne_two (by omega)
  obtain ⟨-, -, fd, hN, -, κ, _, x, hκ, hK, hx⟩ := hH L I c₀ C t _ X Z T ξ eval2_vanishing_specialized N G l hd' odd ok
  obtain ⟨-, -, adjoin_finite_dim, -, up, -⟩ := hH L I c₀ C t _ X Z T ξ eval2_vanishing_specialized N G (l ^ n₀) hd' odd.pow ok
  replace up := up l (dvd_pow_self l n0.ne')
  have hF := hc X span_of_pair l _ box_nat hN
  have triangular_action_conditions : 0 < Module.finrank (kernel_sub T) (G.K l T ξ) := Module.finrank_pos
  have vanishing_propagation : 0 < (X + l) ^ abs_le_one_cases := pow_pos (by omega) _
  have exists_bounded_array : X ^ abs_le_one_cases ≤ (X + l) ^ abs_le_one_cases := Nat.pow_le_pow_left (Nat.le_add_right _ _) _
  obtain ⟨ψ, combined_map_first_component, hψ, h_combined_map⟩ := h_mul_le_9 L T hd'.mod.basis κ x ((X + l) ^ abs_le_one_cases) (X ^ c2) _ _ _ J O (G.K l T ξ) B hK rfl
    (hκ.trans Nat.lt_two_pow_self.le) (fun i => (hx i).mono exists_bounded_array (pow_le_pow_right₀ one_le_two exists_bounded_array)) left_kernel_of_one_minus_eps matrix_j_def sep matrix_compatibility_under_map sat
    (product_power_inequality_height_bound_thue_siegel triangular_action_conditions vanishing_propagation hBc)
  have total_coeff_degree : linear_recurrence_and_polynomial_bounds.degree_2 T (ψ : L) ≤ Module.finrank (kernel_sub T) (G.K l T ξ) := norm_le_total_norm _ ψ
  generalize Module.finrank (kernel_sub T) (G.K l T ξ) = N₁ at hF triangular_action_conditions hψ h_combined_map total_coeff_degree
  generalize (X + l) ^ abs_le_one_cases = W at hF vanishing_propagation hψ h_combined_map
  have def_adjoint_commutator : (n + 1) * (N₁ * W) + 2 * N₁ * W = (n + 3) * (N₁ * W) := by ring
  have derivation_mul_valuation_bound_valuation_quadratic_form_bounds : N₁ * W * cubic_polynomial_derivation_existence_localization n X = X * ((n + 3) * (N₁ * W)) * X := by unfold cubic_polynomial_derivation_existence_localization; ring
  rw [def_adjoint_commutator] at hψ
  change lattice_reindexing_linear_maps T (ψ : L) _ (2 ^ lift_to_zmod_p_pow n linear_bound_coefficient X W N₁) at hψ
  rw [derivation_mul_valuation_bound_valuation_quadratic_form_bounds] at h_combined_map
  unfold isomorphism_property_F at hF
  have zero_pos_def : 0 < (n + 3) * (N₁ * W) := by positivity
  generalize (n + 3) * (N₁ * W) = D at hF hψ h_combined_map zero_pos_def
  generalize lift_to_zmod_p_pow n linear_bound_coefficient X W N₁ = E at hF hψ
  have x0 : val eval2_vanishing_specialized (ψ : L) ≠ 0 := fun e => combined_map_first_component (Subtype.ext
    (hST _ L T hd'.mod.basis ℂ eval2_vanishing_specialized ψ D E N₁ Z hd'.mod.indep hψ total_coeff_degree (by omega) (by omega) e))
  have z0 : val eval2_vanishing_specialized (T 0) ≠ 0 := fun e => MvPolynomial.X_ne_zero (R := ℤ) (0 : Fin (n + 1))
    (hd'.mod.indep _ ((integer_matrix_properties.X 0).mono (by omega) (one_le_pow₀ one_le_two)) (by simpa using e))
  have germ_valuation_axioms : (1 : ℝ) ≤ 2 ^ E := one_le_pow₀ one_le_two
  obtain ⟨v1, v2, v3⟩ := w_reduction_descent m _ L _ X Z T ξ eval2_vanishing_specialized N ψ D _ hd'.mod germ_valuation_axioms hψ
  obtain ⟨Q, -, hT⟩ := hd'.div
  have x_d_pos : 0 < X * D := Nat.mul_pos (by omega) zero_pos_def
  have p0 : 0 < M * N * l := Nat.mul_pos (Nat.mul_pos M0 hd'.mod.pos) lp.pos
  refine wt_monotone (valuation_subring_additive hW ((hW k).2.1 _ p0) (h_good_element k (Fin m) y (y I.z) (val eval2_vanishing_specialized ψ) (X * D) (X * D * X)
    (2 ^ E * 2 ^ (X * D)) x0 (v1 fun i => (Algebra.IsAlgebraic.isAlgebraic (R := ℚ) (y i)).algebraMap (A := ℂ))
    (one_le_mul_of_one_le_of_one_le germ_valuation_axioms (one_le_pow₀ one_le_two)) (Nat.mul_pos x_d_pos (by omega)) v2 v3) ?_)
    (fun _ h => h) ?_
  · rintro h_valuation_subring_4 ⟨rotated_exponential, wz, hM⟩ hn
    refine ⟨wz, fun O' e => ?_⟩
    have u : ∀ a : ℕ, a ∣ M * N * l → O'.valuation (a : ℂ) = 1 := by
      rintro a ⟨b, hb⟩
      refine ((O'.valuation_le_one_iff _).2 (natCast_mem O' a)).eq_or_lt.resolve_right fun lt => hn ?_
      have : O'.valuation (algebraMap k ℂ (M * N * l : ℕ)) < 1 := by
        rw [map_natCast, hb, Nat.cast_mul, map_mul]
        exact lt_of_le_of_lt (mul_le_of_le_one_right' ((O'.valuation_le_one_iff _).2 (natCast_mem O' b))) lt
      rwa [← valuation_lt_one_comap_iff, e, valuation_lt_one_comap_iff, map_natCast] at this
    have h_y_in_o_2 : ∀ i, (y i : ℂ) ∈ O' := fun i => (show y i ∈ O'.comap (algebraMap k ℂ) from e ▸ rotated_exponential i)
    refine h_val_galois_bound m n L _ X Z T ξ eval2_vanishing_specialized N I.z Q (G.K (l ^ n₀) T ξ) O O' ψ _ hd'.mod hT
      (IntermediateField.subset_adjoin _ _ (.inl (.inl (.inl ⟨_, rfl⟩)))) (up ψ.2) hψ.1 matrix_compatibility_under_map
      (u N ((Dvd.intro_left _ rfl).mul_right _)) h_y_in_o_2 fun σ h1 h2 => ?_
    exact h_combined_map _ ((hB σ h1).2 (h_jet_ext_local g r M m n lv L I c₀ C t T₁ T₂ _ X Z T ξ eval2_vanishing_specialized N (l ^ n₀) _ G _ O' (matrix_quadratic_form_bounds.number_theoretic_transfer.filter_add_step O σ) hd'
      hat odd.pow ok hto hU z0 (by exact_mod_cast u (M * N) (Dvd.intro _ rfl)) h_y_in_o_2
      (hM O' e l n₀ lp doubly_stoch_matrix_field n0 (u l (Dvd.intro_left _ rfl))) (over_invariant_under_field_equiv matrix_compatibility_under_map σ) ((valuation_lt_one_comap_iff _ O _).2 h1) h2 (hB σ h1).1))
  have choice_q_H_pi_bound : Real.log 2 ≤ 1 := by have := Real.log_two_lt_d9; linarith
  have nonvanishing_log_representation : Real.log (2 ^ E * 2 ^ (X * D)) ≤ (E + X * D : ℕ) := by
    rw [← pow_add, Real.log_pow]
    exact mul_le_of_le_one_right (Nat.cast_nonneg _) choice_q_H_pi_bound
  have a1 : (1 : ℝ) ≤ (X * D : ℕ) := Nat.one_le_cast.2 x_d_pos
  have a2 : (1 : ℝ) ≤ X := Nat.one_le_cast.2 (by omega)
  have s1 := real_linear_bound (s := (Real.log (2 ^ E * 2 ^ (X * D)) + (X * D : ℕ) * ht y) / (X * D * X : ℕ)) (h := ht y)
    a1 a2 (Nat.cast_nonneg (E + X * D)) (by
      rw [Nat.cast_mul (X * D), mul_div_cancel₀ _ (by positivity)]; linarith)
  have cancellation_mod_three := log_le_pow_bound (a := X + X + l) p0 (by
    rw [pow_add, pow_add]
    exact Nat.mul_le_mul (Nat.mul_le_mul (MX.trans Nat.lt_two_pow_self.le) hd'.mod.le) Nat.lt_two_pow_self.le)
  have existence_bound_nat_param : ((E + X * D : ℕ) : ℝ) + (X + X + l : ℕ) ≤ (X : ℝ) ^ c := by
    have : E + X * D + (X + X + l) ≤ X ^ c := by omega
    exact_mod_cast this
  linarith

theorem main_result_from_positivity (pos : ∀ g M, Lw g M → 0 < M) : main_implication_chain_2_height_bounds_and_theta_series_approximation := by
  intro h2 h_mul_le_9 hST h_filter_cond_2 h_lv_zero hH h_jet_ext_local h_val_galois_bound w_reduction_descent h_good_element hW hP g r M m lv
  choose differential_matrix_data cn abs_val_le_pow derivation_valuation_transfer_from_hypotheses using fun n => index_type_constructor h_mul_le_9 hST h_lv_zero hH h_jet_ext_local h_val_galois_bound w_reduction_descent h_good_element hW hP g r M m n lv (pos g M lv)
  obtain ⟨c1, hR⟩ := r_implies h_filter_cond_2 g r M m
  obtain ⟨C, spectrum_map_comp_3, hC⟩ : ∃ C, c1 ≤ C ∧ ∀ n < m, cn n ≤ C := ⟨c1 + ∑ n ∈ Finset.range m, cn n, Nat.le_add_right _ _,
    fun n hn => (Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_range.2 hn)).trans (Nat.le_add_left _ _)⟩
  obtain ⟨C', h2⟩ := h2 m C
  obtain ⟨c, hc⟩ := (((rho_structure.identity_is_polynomial_growth.add (rho_structure.const M)).add (rho_structure.const (2 * (g + r)))).pow C').pow (C + 1)
  refine ⟨(Finset.range m).sup differential_matrix_data, c, fun P lie_adjoint_and_bilinear_forms => ⟨(Finset.range m ×ˢ Finset.range ((P + M + 2 * (g + r)) ^ C' + 1)).sup
    fun p => abs_val_le_pow p.1 p.2, fun I c₀ t T₁ T₂ 𝔲 k _ y hat his hz witt_trunc_lift rk => ?_⟩⟩
  replace hc : ((P + M + 2 * (g + r)) ^ C') ^ (C + 1) ≤ P ^ c := hc P lie_adjoint_and_bilinear_forms
  have h0 := ht_nonneg_height_degree_bounds_3 y
  have P0 : (0 : ℝ) < P := Nat.cast_pos.2 (by omega)
  have z0 : ((y I.z : k) : ℂ) ≠ 0 := fun e => hz (Subtype.ext e)
  rcases h2 ℂ (fun i => y i) I.z (P + M + 2 * (g + r)) z0 (by omega) with ⟨G, Q, germ_at_zero, hG, e⟩ |
    ⟨n, X, L, _, _, _, T, ξ, ev, N', nm, compose_polynomial_with_arg, adjoint_kernel_and_exponential_coordinate_bounds, mod, eval_homogeneous_division_equivalence⟩
  · have h_main_conjunction : 0 < G.natAbs := Int.natAbs_pos.2 germ_at_zero
    refine .inr (wt_monotone ((hW k).2.1 _ h_main_conjunction) (fun O ⟨rotated_exponential, wz, _⟩ => ?_) ?_)
    · have a2 : O.valuation (G : ℂ) < 1 := by
        rw [e, map_mul]
        exact lt_of_le_of_lt (mul_le_of_le_one_right' ((O.valuation_le_one_iff _).2 (linear_recurrence_and_polynomial_bounds.aeval_in_subfield O rotated_exponential Q))) wz
      rcases Int.natAbs_eq G with h | h <;> rw [h] at a2 <;> simpa only [Int.cast_neg, Int.cast_natCast,
        Valuation.map_neg] using a2
    · have s2 := log_le_pow_bound (a := P ^ c) h_main_conjunction (by
        rw [Int.abs_eq_natAbs] at hG
        exact le_trans (by exact_mod_cast hG) (Nat.pow_le_pow_right two_pos ((Nat.le_self_pow (by omega) _).trans hc)))
      have := div_nonneg h0 P0.le
      push_cast at s2 ⊢
      linarith
  have span_of_pair : 2 ≤ X := by omega
  have up : ∀ a ≤ C, X ^ a ≤ X ^ C := fun a ha => Nat.pow_le_pow_right (by omega) ha
  have top : (X : ℝ) ^ cn n ≤ (P : ℝ) ^ c := by
    exact_mod_cast ((Nat.pow_le_pow_right (by omega) ((hC n nm).trans (Nat.le_succ C))).trans
      (Nat.pow_le_pow_left adjoint_kernel_and_exponential_coordinate_bounds _)).trans hc
  rcases derivation_valuation_transfer_from_hypotheses n X L I c₀ t T₁ T₂ 𝔲 k y (X ^ C) T ξ ev N' ⟨span_of_pair, mod, eval_homogeneous_division_equivalence, hR _ L _ _ X _ T ξ ev N' I t mod span_of_pair (up _ spectrum_map_comp_3)
    (is_predicate_monotone_in_X (algebraMap k ℂ) his (Finset.le_sup (f := differential_matrix_data) (Finset.mem_range.2 nm)) (by omega)), z0⟩ hat
    (up _ (hC n nm)) (by omega) witt_trunc_lift rk with h | h
  · exact .inl (bound_monotone_in_Y_valuation_equivalence_asymptotics h top (Finset.le_sup (f := fun p : ℕ × ℕ => abs_val_le_pow p.1 p.2) (b := (n, X))
      (Finset.mem_product.2 ⟨Finset.mem_range.2 nm, Finset.mem_range.2 (Nat.lt_succ_of_le adjoint_kernel_and_exponential_coordinate_bounds)⟩)))
  · exact .inr (wt_monotone h (fun O ⟨a, b, d⟩ => ⟨a, b, fun O' e l n lp hl => d O' e l n lp (lt_of_le_of_lt compose_polynomial_with_arg hl)⟩)
      (add_le_add (div_le_div_of_nonneg_left h0 P0 (Nat.cast_le.2 (by omega))) top))

theorem lw_implies_positive_valuation_height_approximation {g M : ℕ} (h : Lw g M) : 0 < M := by
  obtain ⟨c, 𝒯, G, -⟩ := h.2.1 g (.inl rfl)
  exact G.compatible_structure_canonical_family.1

theorem main_result_unconditional_valuation_height_approximation : main_implication_chain_2_height_bounds_and_theta_series_approximation := main_result_from_positivity fun _ _ => lw_implies_positive_valuation_height_approximation

end theta_series_lie_algebra.height_bounds_and_theta_series_approximation.K
