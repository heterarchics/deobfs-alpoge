import Proofs.adjoin_centralizer_rho
import Proofs.inductive_bound_statement

set_option autoImplicit false
noncomputable section
namespace almost_complex_lattice_automorphic.centralizer_adjoin_approximation
open Matrix Finset almost_complex_lattice_automorphic.L
open W (integrality_conditions_main over_morphism_component_properties commutant_of_lie_element irreducibility_and_nonzero height_growth_structure Pair denominators_bounded_by theta_functoriality root_system_parameters)
open matrix_determinant_diophantine_approximation (map_int_to_rat admissible_automorphism quaternion_structure algebra_homomorphism_data map_ofReal_formula complex_matrix_linear_combination commutes_with_all_tovs good_action_structure)
open matrix_determinant_diophantine_approximation.A descent_approximation_framework descent_approximation_framework.transfer_data_structure_weight_decomposition_proximity
open descent_approximation_framework.matroid_structure_entropy_decomposition_determinant_4 hiding M

theorem last_active_index {D H : data_bundle_almost_complex_lattice_automorphic} {m : ℕ} {ρ : Fin D.n → sq_matrix m ℚ} {ψ a : sq_matrix m ℚ} {z : sq_matrix m ℝ} {t : Fin 2 → sq_matrix D.n ℚ} {e : Fin 2 → sq_matrix m ℚ}
    {φ : Matrix (Fin D.n) (Fin H.n) ℚ} {c : vec_2 D.n ℝ} (p : Pair D m ρ ψ a z t e) (u : lie_algebra_map_structure H D φ c) (inj : Function.Injective (continuous_linear_map_pi_proj ρ))
    {q N : ℕ} (triangular_action_conditions : 0 < N) (map_int_poly_to_rat : 2 * m < q) (dq : ∀ k, q • up ℝ (ρ k) ∈ Λ m) (seminorm_vanishes_on_j : (transpose_relation D.L ℤ).det ∣ q) (combine_tori : ∀ x ∈ Λ m, q • digit_weighted_with_piecewise_gamma ψ x ∈ Λ m)
    {L : sq_matrix D.n ℝ} (hL : parabolic_automorphism_structure D.L L) (height_of_nat_inv_le_two : L * L = 1) {E F g w G v : sq_matrix m ℝ} (cr : ∀ v, L *ᵥ v = v ↔ Commute E (continuous_linear_map_pi_proj ρ v)) (a_E_j_commute : Commute E (over_morphism_component_properties a))
    (e1 : E * E = E) (e2 : digit_weighted_with_piecewise_gamma ψ E = E) (g_inverse_lipschitz : q • E ∈ Λ m) (arithmetical_definability : E * F = F) (fa : ∀ v, continuous_linear_map_pi_proj ρ (map_to_real_x φ *ᵥ v) * F = 0 → v = 0) {x x' : vec_2 H.n ℝ}
    (hx : x ∈ H.X ∧ map_to_real_x φ *ᵥ x + c ∈ W.symplectic_structure D L) (hx' : x' ∈ H.X ∧ map_to_real_x φ *ᵥ x' + c ∈ W.symplectic_structure D L) (embed_to_r_vector : analytic_path_structure ψ (shifted_vector_descent_approximation_framework ρ z (map_to_real_x φ *ᵥ x + c)))
    (analytic_derivative_formula_analytic_quotient_approximant_construction_2 : Commute (shifted_vector_descent_approximation_framework ρ z (map_to_real_x φ *ᵥ x + c)) F) (eg : g = 1 + (q ^ 13 * N) • w) (hw : w ∈ Λ m) (g1 : digit_weighted_with_piecewise_gamma ψ g * g = 1) (g2 : g * (1 - E) = 1 - E)
    (eta2_over_eta3_cubed : g * (shifted_vector_descent_approximation_framework ρ z (map_to_real_x φ *ᵥ x + c) * E) = shifted_vector_descent_approximation_framework ρ z (map_to_real_x φ *ᵥ x' + c) * E * g) (isomorphism_property_F : Commute F g) (gb_result : G = 1 + (q ^ 4 * N) • v)
    (boolean_component_weight : v ∈ Λ m) (h_main_conjunction : digit_weighted_with_piecewise_gamma ψ G * G = 1) (aG : Commute (over_morphism_component_properties a) G) (G2 : G * F = g * F) (valuation_height_framework : Commute F G) (forcing_extension_basic : Commute E G)
    (Gc : Commute G (continuous_linear_map_pi_proj ρ c)) (ad_cubed_eq_ad : ∀ x, G * continuous_linear_map_pi_proj ρ x * digit_weighted_with_piecewise_gamma ψ G ∈ LinearMap.range (continuous_linear_map_pi_proj ρ))
    (form_preservation_diophantine : ∀ x, G * continuous_linear_map_pi_proj ρ (map_to_real_x φ *ᵥ x) * digit_weighted_with_piecewise_gamma ψ G ∈ LinearMap.range (continuous_linear_map_pi_proj ρ ∘ₗ (map_to_real_x φ).mulVecLin)) :
    ∃ γ ∈ D.tag_of N, gl_int_to_matrix_R ℝ γ * L = L * gl_int_to_matrix_R ℝ γ ∧ multiplicative_action_instance γ '' ((map_to_real_x φ *ᵥ · + c) '' H.X) = (map_to_real_x φ *ᵥ · + c) '' H.X ∧
      multiplicative_action_instance γ (map_to_real_x φ *ᵥ x + c) = map_to_real_x φ *ᵥ x' + c ∧ ∀ y, L *ᵥ y = y → g * (shifted_vector_descent_approximation_framework ρ z y * E) = shifted_vector_descent_approximation_framework ρ z (multiplicative_action_instance γ y) * E * g := by
  have sk := prove_x p
  have q0 : 0 < q := by omega
  obtain ⟨γ, cg, hm, hγ⟩ := group_element_as_matrix_action p inj q0 dq seminorm_vanishes_on_j combine_tori triangular_action_conditions boolean_component_weight gb_result h_main_conjunction ad_cubed_eq_ad
  have i := mul_eq_one_comm.1 h_main_conjunction
  have auxiliary_approximation_existence_transcendence_valuation_bounds := lift_intertwines_action p (g := gl_int_to_matrix_R ℝ γ) ⟨sk.teichm_ller_lift.2 h_main_conjunction, aG.symm, fun x => by rw [rho_linear_map_apply, rho_linear_map_apply, ← hγ, mul_assoc, h_main_conjunction, mul_one]⟩
  have gc : gl_int_to_matrix_R ℝ γ *ᵥ c = c := inj (by rw [← hγ, Gc.eq, mul_assoc, i, mul_one])
  have k : ∀ v, ∃ w, map_to_real_x φ *ᵥ w = gl_int_to_matrix_R ℝ γ *ᵥ map_to_real_x φ *ᵥ v := fun v => (form_preservation_diophantine v).imp fun _ r => inj (r.trans (hγ _))
  have kernel_component : ∀ {y}, L *ᵥ y = y → Commute E (shifted_vector_descent_approximation_framework ρ z y) := fun r => commute_with_z_from_a_and_rho p a_E_j_commute ((cr _).1 r)
  have s := mem_pow_mul_E sk g1 g2 e2
  have ex : gl_int_to_matrix_R ℝ γ *ᵥ (map_to_real_x φ *ᵥ x + c) = map_to_real_x φ *ᵥ x' + c := by
    obtain ⟨y, r⟩ := k x
    have j := auxiliary_approximation_existence_transcendence_valuation_bounds (map_to_real_x φ *ᵥ x + c)
    rw [mulVec_add, gc, ← r] at j ⊢
    have : (shifted_vector_descent_approximation_framework ρ z (map_to_real_x φ *ᵥ y + c) - shifted_vector_descent_approximation_framework ρ z (map_to_real_x φ *ᵥ x' + c)) * F * G = 0 := by
      generalize shifted_vector_descent_approximation_framework ρ z (map_to_real_x φ *ᵥ y + c) = J₁, shifted_vector_descent_approximation_framework ρ z (map_to_real_x φ *ᵥ x' + c) = J', shifted_vector_descent_approximation_framework ρ z (map_to_real_x φ *ᵥ x + c) = J at *
      linear_combination (norm := noncomm_ring) (J₁ - J') * valuation_height_framework.eq - j * F + G * analytic_derivative_formula_analytic_quotient_approximant_construction_2.eq + G2 * J - g * analytic_derivative_formula_analytic_quotient_approximant_construction_2.eq - g * J * arithmetical_definability + eta2_over_eta3_cubed * F -
        J' * E * isomorphism_property_F.eq + J' * arithmetical_definability * g + J' * isomorphism_property_F.eq - J' * G2
    rw [(IsUnit.of_mul_eq_one _ i).mul_left_eq_zero, shifted_vector_descent_approximation_framework, shifted_vector_descent_approximation_framework, add_sub_add_right_eq_sub, ← smul_sub, smul_mul_assoc, rho_linear_map_apply, rho_linear_map_apply, ← map_sub,
      add_sub_add_right_eq_sub, ← mulVec_sub, smul_eq_zero_iff_right two_ne_zero] at this
    rw [sub_eq_zero.1 (fa _ this)]
  have exponential_bound_k_bounded_field_degree_framework : G * E = g * E := by
    have j := auxiliary_approximation_existence_transcendence_valuation_bounds (map_to_real_x φ *ᵥ x + c)
    have b := kernel_component hx.2.2
    rw [ex] at j
    have l := trace_inequality_with_projection_centralizer_adjoin_approximation sk embed_to_r_vector e1 e2 (.one_right _) b.symm (.one_left _)
    have := equiv_fixed_point_identity sk embed_to_r_vector b.symm (k' := digit_weighted_with_piecewise_gamma ψ G * g * E) ((IsUnit.of_mul_eq_one _ i).mul_left_cancel (by
      generalize shifted_vector_descent_approximation_framework ρ z (map_to_real_x φ *ᵥ x' + c) = J', shifted_vector_descent_approximation_framework ρ z (map_to_real_x φ *ᵥ x + c) = J at *
      linear_combination (norm := noncomm_ring) j * digit_weighted_with_piecewise_gamma ψ G * g * E + J' * i * g * E + J' * s - eta2_over_eta3_cubed - g * b.eq - i * g * E * J))
      (N := q * N) (by simp only [sk.mul, sk.indicator_vec, mul_assoc]; rw [← mul_assoc G, i, one_mul, ← mul_assoc _ g, g1, one_mul])
      (?_ : _ = _ • -(q • E * (q • digit_weighted_with_piecewise_gamma ψ v * g + q ^ 10 • w) * q • E)) (neg_mem (mul_mem (mul_mem g_inverse_lipschitz (add_mem (mul_mem (combine_tori _ boolean_component_weight)
        (eg ▸ add_mem (one_mem _) (nsmul_mem hw _))) (nsmul_mem hw _))) g_inverse_lipschitz)) (by
        simp only [one_mul, sk.one_2, trace_one, Fintype.card_fin] at l
        exact (mul_le_mul_of_nonneg_left l two_pos.le).trans_lt (by exact_mod_cast map_int_poly_to_rat.trans_le (Nat.le_mul_of_pos_right _ triangular_action_conditions)))
    · simpa only [← mul_assoc, i, one_mul] using congrArg (G * ·) this
    rw [gb_result, map_add, sk.one_2, add_mul, add_mul, one_mul, congrArg (· * E) eg, e2]
    simp only [map_nsmul, mul_add, add_mul, one_mul, smul_mul_assoc, mul_smul_comm, mul_assoc]
    module
  refine ⟨γ, matrix_determinant_diophantine_approximation.U.lift_to_set_member hm hx.2.1 (ex ▸ hx'.2.1) cg, involution_commutes_with_fixed_element hm (gl_int_to_matrix_R_inv γ).1 hL height_of_nat_inv_le_two fun v => ?_, u.lift_zmod_equidistribution_approximation hm (mulVec_injective_iff_isUnit.2
    (.of_mul_eq_one _ (gl_int_to_matrix_R_inv γ).1)) k gc hx.1 hx'.1 ex, ex, fun y r => ?_⟩
  · rw [cr, cr, ← hγ, ← commute_conjugate_swap h_main_conjunction (x := E) (y := continuous_linear_map_pi_proj ρ v), ← forcing_extension_basic.eq, mul_assoc E, i, mul_one]
  rw [← (kernel_component r).eq, ← mul_assoc, ← exponential_bound_k_bounded_field_degree_framework, mul_assoc, (kernel_component r).eq, ← mul_assoc, auxiliary_approximation_existence_transcendence_valuation_bounds, mul_assoc, exponential_bound_k_bounded_field_degree_framework, s, mul_assoc]
  rfl

theorem divisor_existence_bounded {k n X m m' C derivation_of_cross_ratio_formula_derivation_elliptic_curve_identities r1 r2 minimum_exponential_sum_implies_zero_derivative etale_lifting_2 invariant_poly_extension valuation_growth_bound jacobian_wronskian_descent : ℕ} {fin24_to_fin4_integer_table : Fin k → ℕ} (hn : k ≤ n) (basis_product : m ≤ m') (C0 : 0 < C) (deriv_pos : 0 < derivation_of_cross_ratio_formula_derivation_elliptic_curve_identities)
    (bound_iterated : 0 < r1 ∧ r1 ≤ X) (k_leq_R_bound : 0 < r2 ∧ r2 ≤ X) (card_le_two_pow_T : 0 < minimum_exponential_sum_implies_zero_derivative ∧ minimum_exponential_sum_implies_zero_derivative ≤ X) (block_matrix_assembly : ∀ k, 0 < fin24_to_fin4_integer_table k ∧ fin24_to_fin4_integer_table k ≤ X) (le_two_pow_T : 0 < etale_lifting_2 ∧ etale_lifting_2 ≤ X)
    (poly_struct_invariance : 0 < invariant_poly_extension ∧ invariant_poly_extension ≤ X) (p_adic_quotient_comp : 0 < valuation_growth_bound ∧ valuation_growth_bound ≤ 1 * (X * X)) (h_bound_le_threshold : 0 < jacobian_wronskian_descent ∧ jacobian_wronskian_descent ≤ X) : ∃ q, 0 < q ∧
    q ≤ (X + 2) ^ ((C + derivation_of_cross_ratio_formula_derivation_elliptic_curve_identities + 2 * m' + 2 + 2) * (n + 9)) ∧ ∀ i, Sum.elim fin24_to_fin4_integer_table ![r1, r2, minimum_exponential_sum_implies_zero_derivative, derivation_of_cross_ratio_formula_derivation_elliptic_curve_identities * etale_lifting_2, invariant_poly_extension, valuation_growth_bound, jacobian_wronskian_descent, 2 * X + 2 * m + 1, C] i ∣ q := by
  generalize hK : C + derivation_of_cross_ratio_formula_derivation_elliptic_curve_identities + 2 * m' + 2 = K
  have l : 2 * X + 2 ≤ (X + 2) ^ 2 ∧ X * X ≤ (X + 2) ^ 2 := ⟨by nlinarith, by nlinarith⟩
  generalize hT : (X + 2) ^ 2 = T at l
  have l' : T ≤ K * T := Nat.le_mul_of_pos_left _ (by omega)
  have left_gap_positive_part_langlands_T_sequence_bounds : ∀ {r}, 0 < r ∧ r ≤ X → 0 < r ∧ r ≤ K * T := fun k => ⟨k.1, by omega⟩
  refine (sandwich_mul_distrib (T := K * T) _ (Sum.forall.2 ⟨fun k => left_gap_positive_part_langlands_T_sequence_bounds (block_matrix_assembly k), ?_⟩)).imp fun q h => ⟨h.1, h.2.1.trans ?_, h.2.2⟩
  · simp only [Sum.elim_inr, Fin.forall_fin_succ, cons_val_zero, cons_val_succ, IsEmpty.forall_iff, and_true]
    exact ⟨left_gap_positive_part_langlands_T_sequence_bounds bound_iterated, left_gap_positive_part_langlands_T_sequence_bounds k_leq_R_bound, left_gap_positive_part_langlands_T_sequence_bounds card_le_two_pow_T, ⟨mul_pos deriv_pos le_two_pow_T.1, Nat.mul_le_mul (by omega) (by omega)⟩, left_gap_positive_part_langlands_T_sequence_bounds poly_struct_invariance, ⟨p_adic_quotient_comp.1, by omega⟩, left_gap_positive_part_langlands_T_sequence_bounds h_bound_le_threshold,
      ⟨by omega, (by omega : _ ≤ K + T).trans (Nat.add_le_mul (by omega) (by omega))⟩, C0, (by omega : C ≤ K).trans
        (Nat.le_mul_of_pos_right _ (by omega))⟩
  rw [pow_mul]
  exact pow_le_pow (by rw [pow_add, hT]; exact Nat.mul_le_mul_right _ (power_ge_self K X)) (Nat.one_le_pow _ _ (by omega)) (by simpa using hn)

set_option maxHeartbeats 1000000 in
theorem main_result_wrapper_centralizer_adjoin_approximation (pos : antitone_cone_extension) (ld : lattice_reduction_property_descent_approximation_framework) : main_inductive_bound_statement := by
  intro D₀ m₀ ρ₀ h_iso_2 a₀ z₀ y₀ t₀ e₀ i H₀ φ₀ c₀ y' s₀ j H₁ φ₁ c₁ e₁ d₀ σ₀ cut σ₁ exp_decay_factor hc U n
  have p₀ := d₀.pair.1
  have U₀ := (prime_bound σ₀).comp (prime_bound σ₁)
  obtain ⟨y₁, -, hy₁⟩ := σ₁.g_S_bound.superset ⟨cut.exists_decomposition.2.2.2, (cut.inv j).2.2.2⟩
  obtain ⟨⟨Ψ, f⟩, hS, iso, fa⟩ := successor_x d₀ (pos _ _ _ _ _ _ _ _ _ d₀) (prime_bound σ₀) (σ₀.g_S_bound.subset ⟨y', cut.exists_decomposition.2.2.2, rfl⟩).1 hc U
  obtain ⟨c, c0, core⟩ := main_existence_theorem_centralizer_adjoin_approximation_2 f hS
  obtain ⟨_, _, ld⟩ := ld H₀ (s₀ j) H₁ φ₁ c₁ cut.exists_decomposition.1 (cut.inv j).1 (cut.inv j).2.1 σ₁ n
  obtain ⟨derivation_of_cross_ratio_formula_derivation_elliptic_curve_identities, deriv_pos, hda⟩ := span_element_scaling fun i : Fin m₀ × Fin m₀ => a₀ i.1 i.2
  have box_combined_bound := f.le.2.1
  have inverse_twelve_k_sq : e₀ i ∈ Subalgebra.centralizer ℚ (quadratic_form_bound_span ρ₀ a₀ (φ₀ * φ₁)) := Set.forall_mem_insert.2 ⟨(p₀.inv i).2.2.2.2.2.1,
    Set.forall_mem_range.2 fun k => ((p₀.inv i).2.2.2.2.2.2 _).1 (by rw [mulVec_mulVec, ← Matrix.mul_assoc, strong_intertwining_left_mul_identity σ₀])⟩
  refine ⟨(c.factorial + derivation_of_cross_ratio_formula_derivation_elliptic_curve_identities + 2 * (m₀ * n) + 2 + 2) * (n + 9) * 2 * c * 13, ?_⟩
  rintro D ι X t m ρ ψ a z e q₁ α l e' H φ ι' s l' hn quarter_min ex R ⟨infinite_place_coefficient_data, hκ, hm⟩ ⟨unit_embedding, h_decomp_15, -⟩ hl ⟨A, lambda_slope, eA⟩ de σ h_diff_2 hφ h_ceil_bound_6 ex' ⟨β, h_alg_independent, hβ⟩
  have p := R.pair.1
  have sk := prove_x p
  obtain ⟨H', φ', ι'', σ', -, hφ', h_rank_bound_3, -⟩ := ld H ι' X (s j) X β l' σ.hom.1 (σ.hom.2.1.ge.trans ((rank_le_height φ).trans hn)) h_ceil_bound_6
    (fun _ => ex' j) h_alg_independent hβ
  have U' := (prime_bound σ).comp (prime_bound σ')
  obtain ⟨h, transformed_cubic, A', strict_inequality_A_1, hh, combined_param⟩ := lift_compatibility_with_centralizer p (prime_bound σ) _ h_alg_independent.2.1
  have linear_poly_t := lift_mul_reflection_lift_homomorphism strict_inequality_A_1 lambda_slope
  have exponential_bound_k_bounded_field_degree_framework : A * up ℝ (e i) * digit_weighted_with_piecewise_gamma ψ A = up ℝ e' := (congrArg (· * _) eA.symm).trans (by rw [mul_assoc, (lift_is_two_sided_inverse p lambda_slope).2.1, mul_one]; rfl)
  have cr := exponential_bound_k_bounded_field_degree_framework ▸ fixed_point_iff_commute_lift p unit_embedding hl lambda_slope
  have prime_property_type : A' * A * up ℝ (e i) * digit_weighted_with_piecewise_gamma ψ (A' * A) = up ℝ e' := by
    rw [sk.mul, mul_assoc A', mul_assoc A', ← mul_assoc _ (digit_weighted_with_piecewise_gamma ψ A), exponential_bound_k_bounded_field_degree_framework, ← mul_assoc,
      ← (combined_param _ fun v => (cr _).1 (by rw [mulVec_mulVec, ← rat_det_mul, strong_intertwining_left_mul_identity σ])).eq, mul_assoc, (lift_is_two_sided_inverse p strict_inequality_A_1).2.1, mul_one]
  generalize A' * A = P at linear_poly_t prime_property_type
  obtain ⟨poly_q, lie_adjoint_and_bilinear_forms, gaussian_sum_period_domain⟩ := lift_is_two_sided_inverse p linear_poly_t
  obtain ⟨κ, derivation_vanishes_on_k0, a1_2⟩ : ∃ κ : sq_matrix m₀ ℚ →ₗ[ℚ] sq_matrix m ℚ, (∀ x, Commute a (κ x)) ∧ ∀ {x} (r : x ∈ B a₀), κ x = infinite_place_coefficient_data ⟨x, hS.le r⟩ := by
    obtain ⟨pr, r⟩ := (Algebra.adjoin ℚ (insert a₀ (Set.range ρ₀))).val.toLinearMap.exists_leftInverse_of_injective
      (LinearMap.ker_eq_bot.2 Subtype.val_injective)
    exact ⟨infinite_place_coefficient_data.toLinearMap ∘ₗ pr, fun x => (hκ _).1.symm, fun k => congrArg infinite_place_coefficient_data (LinearMap.congr_fun r ⟨_, hS.le k⟩)⟩
  have matrix_right_inverse : κ 1 = 1 := (a1_2 (one_mem _)).trans (map_one infinite_place_coefficient_data)
  have km : ∀ {x y}, x ∈ B a₀ → y ∈ B a₀ → κ (x * y) = κ x * κ y := fun r s => by rw [a1_2 r, a1_2 s, a1_2 (mul_mem r s), ← map_mul]; rfl
  have global_lift_condition : ∀ {x}, x ∈ B a₀ → κ (digit_weighted_with_piecewise_gamma h_iso_2 x) = digit_weighted_with_piecewise_gamma ψ (κ x) := fun r => by
    rw [a1_2 r, a1_2 (f.fx.sk.mapped_G_satisfies_condition f.fx.as r)]
    exact (sk.iff.2 ((hκ _).2.2.2.2.1 _ (f.fx.sk.iff.1 rfl))).symm
  have h_result_21 : ∀ v, κ (rational_linear_combination_map ρ₀ v) = rational_linear_combination_map ρ (ι *ᵥ v) := LinearMap.congr_fun (f := κ ∘ₗ rational_linear_combination_map ρ₀) (g := rational_linear_combination_map ρ ∘ₗ ι.mulVecLin)
    ((Pi.basisFun ℚ _).ext fun k => by
      simpa only [Pi.basisFun_apply, LinearMap.comp_apply, mulVecLin_apply, mulVec_single_one] using!
        (a1_2 (rho_image_in_ball p₀ _)).trans ((hκ _).2.2.1 k (one_power_is_identity k)))
  have mem_bot_filter : a₀ ∈ B a₀ := Commute.refl a₀
  obtain ⟨θ, hθ⟩ : ∃ θ : sq_matrix m₀ ℚ → sq_matrix m ℝ, ∀ x, P * up ℝ (κ x) * digit_weighted_with_piecewise_gamma ψ P = θ x := ⟨_, fun _ => rfl⟩
  have h_theta_rho_eq : ∀ v, θ (rational_linear_combination_map ρ₀ v) = continuous_linear_map_pi_proj ρ (h *ᵥ map_to_real_x (α * ι) *ᵥ int_to_rat_coe v) := fun v => by
    rw [← hθ, h_result_21, choice_bound_r_component, gaussian_sum_period_domain, rat_det_mul, ← coe_matrix_vecMul_commute, ← mulVec_mulVec, ← mulVec_mulVec]; rfl
  have x_max : ∀ {x y}, x ∈ B a₀ → y ∈ B a₀ → θ (x * y) = θ x * θ y := fun r s => by
    simp only [← hθ, km r s, map_mul, mul_assoc]; rw [← mul_assoc _ P, poly_q, one_mul]
  have n_dim : ∀ {x y}, x ∈ B a₀ → y ∈ B a₀ → Commute x y → Commute (θ x) (θ y) := fun r s k =>
    (x_max r s).symm.trans ((congrArg θ k).trans (x_max s r))
  have da' : digit_weighted_with_piecewise_gamma ψ (up ℝ a) = -up ℝ a := by rw [twisted_transpose_commutes_with_rational_up, psi_negation_on_scalars p, map_neg]
  have coefficient_with_base : Commute (up ℝ a) P := linear_poly_t.2.1.symm
  have commute_theta : ∀ x, Commute (up ℝ a) (θ x) := fun x => hθ x ▸ (coefficient_with_base.mul_right ((derivation_vanishes_on_k0 x).map (up ℝ))).mul_right (sk.mapped_G_satisfies_condition da' coefficient_with_base)
  have gamma_fixed_point : ∀ {x}, x ∈ B a₀ → digit_weighted_with_piecewise_gamma h_iso_2 x = x → digit_weighted_with_piecewise_gamma ψ (θ x) = θ x := fun r s => by
    rw [← hθ, sk.mul, sk.mul, sk.indicator_vec, twisted_transpose_commutes_with_rational_up, ← global_lift_condition r, s, ← mul_assoc]
  have h_exp_conj_bounds : θ (e₀ i) = up ℝ e' := by rw [← hθ, a1_2 (box_combined_bound inverse_twelve_k_sq), (hκ _).2.2.2.1 i rfl, prime_property_type]
  have eta_pos : ∀ v, h *ᵥ map_to_real_x (α * ι) *ᵥ map_to_real_x φ₀ *ᵥ v = map_to_real_x φ *ᵥ map_to_real_x (β * ι') *ᵥ v := fun v => by
    rw [map_submodule_by_linear (show _ = map_to_real_x φ * map_to_real_x ι' by rw [← rat_det_mul, ← hφ, rat_det_mul]), map_submodule_by_linear hh, rat_det_mul, ← mulVec_mulVec]; rfl
  have h_eta_ne_one : ∀ v, h *ᵥ map_to_real_x (α * ι) *ᵥ map_to_real_x (φ₀ * φ₁) *ᵥ v = map_to_real_x (φ * φ') *ᵥ map_to_real_x ι'' *ᵥ v := fun v => by
    rw [rat_det_mul φ₀, ← mulVec_mulVec, eta_pos, map_submodule_by_linear (show map_to_real_x (β * ι') * _ = map_to_real_x φ' * map_to_real_x ι'' by rw [← rat_det_mul, ← hφ', rat_det_mul]), rat_det_mul, ← mulVec_mulVec]
  have final_main_theorem_galois_congruence_uniqueness : ∀ {G G'} {W : Submodule ℝ (sq_matrix m ℝ)}, Commute (up ℝ a) G → (∀ y ∈ W, up ℝ a * up ℝ a * y ∈ W) →
      ∀ y ∈ W.comap (LinearMap.mulLeftRight ℝ (G, G')), up ℝ a * up ℝ a * y ∈ W.comap (LinearMap.mulLeftRight ℝ (G, G')) :=
    fun r k y s => by simpa only [Submodule.mem_comap, LinearMap.mulLeftRight_apply, ← mul_assoc, (r.mul_left r).eq] using k _ s
  have span_bilinear_closure : ∀ {x}, Commute (up ℝ a) x → ∀ y ∈ (real_span_of_B x).toSubmodule, up ℝ a * up ℝ a * y ∈ (real_span_of_B x).toSubmodule :=
    fun r y s => (r.symm.mul_right r.symm).mul_right s
  have nilpotent_index_existence : ∀ W : Submodule ℝ (sq_matrix m ℝ), (∀ y ∈ W, up ℝ a * up ℝ a * y ∈ W) → (∀ x, θ (rational_linear_combination_map ρ₀ x) ∈ W) → ∀ v, continuous_linear_map_pi_proj ρ v ∈ W := fun W k r v => by
    have := submodule_membership_via_phi p (intertwining_data_trivial R.cut.1) quarter_min (final_main_theorem_galois_congruence_uniqueness (G' := digit_weighted_with_piecewise_gamma ψ P) coefficient_with_base k) (fun x => by
      simpa only [coe_matrix_one, one_mulVec, ← hθ, h_result_21, choice_bound_r_component, coe_matrix_vecMul_commute] using! r x) ((h * over_morphism_component_properties α)⁻¹ *ᵥ v)
    rwa [Submodule.mem_comap, LinearMap.mulLeftRight_apply, gaussian_sum_period_domain, coe_matrix_one, one_mulVec, mulVec_mulVec,
      mul_nonsing_inv _ (implies_central_idempotent_decomposition (subgroup_closed_under_mul transformed_cubic h_decomp_15)).1.1, one_mulVec] at this
  have vanishing_of_homogeneous_polynomial_at_point : ∀ W : Submodule ℝ (sq_matrix m ℝ), (∀ y ∈ W, up ℝ a * up ℝ a * y ∈ W) → (∀ x, θ (rational_linear_combination_map ρ₀ ((φ₀ * φ₁) *ᵥ x)) ∈ W) →
      ∀ v, continuous_linear_map_pi_proj ρ (map_to_real_x (φ * φ') *ᵥ v) ∈ W := fun W k r => submodule_membership_via_phi p U' h_rank_bound_3 k fun x => by simpa only [h_theta_rho_eq, ← coe_matrix_vecMul_commute, h_eta_ne_one] using r x
  obtain ⟨r1, bound_iterated, integer_matrix_one⟩ := mk_derivative_from_leibniz R.den.2.1
  obtain ⟨r2, k_leq_R_bound, total_scale⟩ := mk_derivative_from_leibniz R.den.2.2.1
  obtain ⟨minimum_exponential_sum_implies_zero_derivative, card_le_two_pow_T, power_p_minus_one_in_closure⟩ := mk_derivative_from_leibniz de
  choose fin24_to_fin4_integer_table block_matrix_assembly four_vector_interleave using fun k => mk_derivative_from_leibniz (R.den.1 k)
  obtain ⟨etale_lifting_2, le_two_pow_T, convexity_bound⟩ := mk_derivative_from_leibniz ((hκ ⟨_, hS.le (nsmul_mem mem_bot_filter derivation_of_cross_ratio_formula_derivation_elliptic_curve_identities)⟩).2.1 ⟨1, one_pos, le_rfl, fun i j => (hda (i, j)).elim fun w r =>
    (congrArg Rat.den r).dvd⟩)
  obtain ⟨invariant_poly_extension, poly_struct_invariance, value_preservation⟩ := mk_derivative_from_leibniz quarter_min.1
  obtain ⟨valuation_growth_bound, p_adic_quotient_comp, h_value_pres⟩ := mk_derivative_from_leibniz (den_cocycle_identity h_diff_2 (den_cocycle_identity h_alg_independent.2.2 h_ceil_bound_6.1))
  have basis_product : m ≤ m₀ * n := (Nat.le_mul_of_pos_right _ (Nat.pos_of_ne_zero fun z => d₀.cut.exists_decomposition.1.1 (funext fun i =>
    (Fin.cast z i).elim0))).trans (hm.trans_le (Nat.mul_le_mul_left _ hn))
  have h_bound_le_threshold : 0 < (transpose_relation D.L ℤ).det.natAbs ∧ (transpose_relation D.L ℤ).det.natAbs ≤ X := ⟨Int.natAbs_pos.2 fun z => M_nonsingular (R := ℚ) D.mem (by
    rw [real_inner_product_compatibility, ← Int.cast_det, z, Int.cast_zero]), by have := R.cut.2.2.1; rw [Int.abs_eq_natAbs] at this; exact_mod_cast this⟩
  obtain ⟨q, q0, q_bracket_bound, dvd_map⟩ := divisor_existence_bounded hn basis_product c.factorial_pos deriv_pos bound_iterated k_leq_R_bound card_le_two_pow_T block_matrix_assembly le_two_pow_T poly_struct_invariance p_adic_quotient_comp h_bound_le_threshold
  have monomial_to_poly : ∀ {x : sq_matrix m ℝ} {r k}, k ≠ 0 → r • x ∈ Λ m → r ^ k • x ∈ Λ m := fun {x r k} kappa_injective w => by
    simpa only [smul_smul, ← pow_succ, Nat.sub_one_add_one kappa_injective] using nsmul_mem w (r ^ (k - 1))
  have dq := fun k => zeta_eval_triple (four_vector_interleave k q (dvd_map (.inl k)))
  have combine_tori : ∀ x ∈ Λ m, q ^ 2 • digit_weighted_with_piecewise_gamma ψ x ∈ Λ m := fun x w => by
    simpa only [as_sup, smul_mul_assoc, mul_smul_comm, smul_smul, sq] using
      mul_mem (mul_mem (zeta_eval_triple (total_scale q (dvd_map (.inr 1)))) (lam w).2.2.1) (zeta_eval_triple (integer_matrix_one q (dvd_map (.inr 0))))
  have dA : q ^ 2 • up ℝ (κ a₀) ∈ Λ m := monomial_to_poly two_ne_zero (by
    obtain ⟨w, r⟩ : derivation_of_cross_ratio_formula_derivation_elliptic_curve_identities * etale_lifting_2 ∣ q := dvd_map (.inr 3)
    have := zeta_eval_triple (convexity_bound _ (dvd_mul_right etale_lifting_2 w))
    rwa [← a1_2 (nsmul_mem mem_bot_filter derivation_of_cross_ratio_formula_derivation_elliptic_curve_identities), map_nsmul, map_nsmul, smul_smul, mul_comm, ← mul_assoc, ← r] at this)
  have lq : 2 * X + 2 * m + 1 ≤ q := Nat.le_of_dvd q0 (dvd_map (.inr 7))
  have choice_q_H_pi_bound := Nat.le_self_pow two_ne_zero q
  obtain ⟨h_core, core⟩ := core m ψ a κ P (q ^ 2) θ ⟨⟨sk, psi_negation_on_scalars p, R.pair.2.1⟩, matrix_right_inverse, km, global_lift_condition, derivation_vanishes_on_k0, fun x r w => double_centralizer_in_adjoin_singleton R.eventually_bounded_equiv r.symm
    (nilpotent_index_existence _ (span_bilinear_closure r) fun v => hθ _ ▸ (w _ (rho_image_in_ball p₀ v)).symm), fun x r => pair_action_identity p.cm.2.2.2.1 (R.eventually_bounded_equiv x (Commute.of_map up_injective_centralizer_adjoin_approximation (commute_with_adjoin_element rfl r).symm)
      fun k => Commute.of_map up_injective_centralizer_adjoin_approximation (commute_with_adjoin_element (Commute.map (p.lie k k).2.2.symm (up ℝ)) r).symm), ⟨poly_q, coefficient_with_base⟩, pow_pos q0 2, by omega, combine_tori,
    Set.forall_mem_insert.2 ⟨dA, Set.forall_mem_range.2 fun k => by rw [← one_power_is_identity (ρ := ρ₀), h_result_21]; exact int_to_real_matrix_map dq (value_preservation q (dvd_map (.inr 4))) k⟩,
    Set.forall_mem_insert.2 ⟨by
      rwa [(Algebra.commute_of_mem_adjoin_singleton_of_commute (R := ℚ) (c := up ℝ (κ a₀)) (by
        simpa [← AlgHom.map_adjoin_singleton] using ⟨_, a1_2 mem_bot_filter ▸ ((hκ _).2.2.2.2.2 rfl).1, rfl⟩) coefficient_with_base.symm).eq, mul_assoc, lie_adjoint_and_bilinear_forms, mul_one],
      Set.forall_mem_range.2 fun k => by
        rw [hθ, h_theta_rho_eq, ← coe_matrix_vecMul_commute, eta_pos, coe_matrix_vecMul_commute, coe_matrix_vecMul_commute, mulVec_mulVec, ← choice_bound_r_component]; exact int_to_real_matrix_map dq (h_value_pres q (dvd_map (.inr 5))) k⟩⟩
    ((dvd_map (.inr 8)).pow two_ne_zero) hθ
  have m_divisible_by_three := Nat.le_self_pow c0.ne' (q ^ 2)
  refine ⟨((q ^ 2) ^ c) ^ 13, by positivity, ?_, ?_⟩
  · rw [pow_mul, pow_mul, pow_mul]
    exact Nat.pow_le_pow_left (Nat.pow_le_pow_left (Nat.pow_le_pow_left q_bracket_bound 2) c) 13
  replace combine_tori := fun x w => monomial_to_poly c0.ne' (combine_tori x w)
  replace dq := fun k => monomial_to_poly c0.ne' (monomial_to_poly two_ne_zero (dq k))
  have lifted_point_value := monomial_to_poly c0.ne' (monomial_to_poly two_ne_zero (zeta_eval_triple (power_p_minus_one_in_closure q (dvd_map (.inr 2)))))
  have seminorm_vanishes_on_j : (transpose_relation D.L ℤ).det ∣ ((q ^ 2) ^ c : ℕ) := Int.natAbs_dvd.1 (Int.natCast_dvd_natCast.2 (((dvd_map (.inr 6)).pow two_ne_zero).pow c0.ne'))
  generalize (q ^ 2) ^ c = Q at *
  obtain ⟨e1, e2, const_in_poly_filtration⟩ := f.exp_decay_factor
  obtain ⟨F, hF⟩ : ∃ F, up ℝ F = θ e₁ := (lam h_core).2.2.2.elim fun w r => ⟨(Q : ℚ)⁻¹ • w, by
    rw [map_smul, r, ← Nat.cast_smul_eq_nsmul ℚ, inv_smul_smul₀ (Nat.cast_ne_zero.2 (by omega))]⟩
  have adjoin_range_c : ∀ b ∈ Subalgebra.centralizer ℚ (quadratic_form_bound_span ρ₀ a₀ (φ₀ * φ₁)), ∀ v, Commute (θ b) (continuous_linear_map_pi_proj ρ (map_to_real_x (φ * φ') *ᵥ v)) := fun b r =>
    vanishing_of_homogeneous_polynomial_at_point _ (span_bilinear_closure (commute_theta b)) fun x => n_dim (box_combined_bound r) (rho_image_in_ball p₀ _) (evaluate_symmetric_form r x)
  have nz : continuous_linear_map_pi_proj ρ (map_to_real_x (φ * φ') *ᵥ int_to_rat_coe (ι'' *ᵥ 1)) * up ℝ F ≠ 0 := fun r => σ₁.hom.1.1 (funext fun k => by
    haveI : Nontrivial (sq_matrix m ℚ) := ⟨⟨_, _, R.pair.2.1⟩⟩
    rw [← coe_matrix_vecMul_commute, ← h_eta_ne_one, coe_matrix_vecMul_commute, ← h_theta_rho_eq, hF, ← x_max (rho_image_in_ball p₀ _) (box_combined_bound const_in_poly_filtration), ← hθ, (IsUnit.of_mul_eq_one _ poly_q).mul_left_eq_zero,
      (IsUnit.of_mul_eq_one _ lie_adjoint_and_bilinear_forms).mul_right_eq_zero, map_eq_zero_iff _ up_injective_centralizer_adjoin_approximation] at r
    exact (one_ne_zero (congrFun (fa _ (multiplicative_map_injective_on_B f.fx matrix_right_inverse km (mul_mem (rho_image_in_ball p₀ _) (box_combined_bound const_in_poly_filtration)) r)) k)).elim)
  have vanishing_implies_first_zero := hF ▸ fixed_point_membership p U' (hF ▸ adjoin_range_c _ const_in_poly_filtration) nz
  have inj : Function.Injective (continuous_linear_map_pi_proj ρ) := (injective_iff_map_eq_zero _).2 fun v r => fixed_point_membership p (intertwining_data_trivial R.cut.1) (f := 1)
    (fun _ => by simp) (x := (φ * φ') *ᵥ ι'' *ᵥ 1) (by simpa only [coe_matrix_one, one_mulVec, map_one, mul_one, coe_matrix_vecMul_commute] using left_ne_zero_of_mul nz)
    v (by simp [coe_matrix_one, r])
  have eta_castAdd_zero : h *ᵥ map_to_real_x (α * ι) *ᵥ (map_to_real_x φ₀ *ᵥ c₁ + c₀) = map_to_real_x φ *ᵥ integrality_conditions_main (β * ι') c₁ + integrality_conditions_main (α * ι) c₀ := by
    rw [mulVec_add, mulVec_add, eta_pos]
    refine congrArg _ (inj ?_)
    rw [← (lift_is_two_sided_inverse p strict_inequality_A_1).2.2, ← show _ = A' * continuous_linear_map_pi_proj ρ (map_to_real_x _ *ᵥ _) from combined_param _ (commute_rho_c_rho_phi_v p (prime_bound σ)), mul_assoc, (lift_is_two_sided_inverse p strict_inequality_A_1).2.1, mul_one]; rfl
  have main_result_step_one : ∀ {S v y}, (∀ b ∈ S, Commute (up ℝ b) (continuous_linear_map_pi_proj ρ₀ v)) → (∀ x, (∀ b ∈ S, Commute b (rational_linear_combination_map ρ₀ x)) → Commute y (θ (rational_linear_combination_map ρ₀ x))) →
      Commute y (continuous_linear_map_pi_proj ρ (h *ᵥ map_to_real_x (α * ι) *ᵥ v)) := fun r k => commuting_lift_mem_submodule r (W := (real_span_of_B _).toSubmodule.comap
    (continuous_linear_map_pi_proj ρ ∘ₗ h.mulVecLin ∘ₗ (map_to_real_x (α * ι)).mulVecLin)) fun x w => (h_theta_rho_eq x ▸ k x w :)
  have hA : (fun x => integrality_conditions_main φ x + integrality_conditions_main (α * ι) c₀) '' W.symplectic_structure H (over_morphism_component_properties l') = (map_to_real_x (φ * φ') *ᵥ · + (map_to_real_x φ *ᵥ integrality_conditions_main (β * ι') c₁ + integrality_conditions_main (α * ι) c₀)) '' H'.X := by
    rw [← σ'.g_S_bound, Set.image_image]
    exact Set.image_congr fun x _ => by rw [rat_det_mul, ← mulVec_mulVec, ← add_assoc, ← mulVec_add]; rfl
  have fx := hA.superset.trans ((Set.image_mono (Set.sep_subset _ _)).trans σ.g_S_bound.subset)
  rw [hA]
  generalize map_to_real_x φ *ᵥ integrality_conditions_main (β * ι') c₁ + integrality_conditions_main (α * ι) c₀ = c' at *
  have is_special_element_def : ∀ b ∈ Subalgebra.centralizer ℚ (quadratic_form_bound_span ρ₀ a₀ (φ₀ * φ₁)), e₁ * b * e₁ = b → ∀ w, Commute (shifted_vector_descent_approximation_framework ρ z (map_to_real_x (φ * φ') *ᵥ w + c')) (θ b) :=
    fun b r k w => (commute_with_z_from_a_and_rho p (commute_theta b).symm (by
      have := main_result_step_one (S := {b}) (by rintro _ rfl; exact iso _ r k) fun x w => n_dim (box_combined_bound r) (rho_image_in_ball p₀ _) (w b rfl)
      rw [← hy₁, show map_to_real_x φ₀ *ᵥ _ + c₀ = map_to_real_x (φ₀ * φ₁) *ᵥ y₁ + (map_to_real_x φ₀ *ᵥ c₁ + c₀) by
        rw [rat_det_mul, ← mulVec_mulVec, ← add_assoc, ← mulVec_add]; rfl, mulVec_add, mulVec_add, h_eta_ne_one, eta_castAdd_zero] at this
      simpa only [← map_add, mulVec_sub, ← add_assoc, sub_add_cancel] using! (adjoin_range_c b r (w - map_to_real_x ι'' *ᵥ y₁)).add_right this)).symm
  rintro N g₀ _ triangular_action_conditions rfl _ ⟨x, hx, rfl⟩ _ ⟨x', hx', rfl⟩ cg g1 g2 eta2_over_eta3_cubed
  choose w hw using cg
  have eg : up ℝ (frobenius_lift_framework.map_int_to_rat g₀) = 1 + (Q ^ 13 * N) • (Int.castRingHom ℝ).mapMatrix (of w) := by
    rw [← map_nsmul, ← map_one (Int.castRingHom ℝ).mapMatrix, ← map_add, ← sub_eq_iff_eq_add'.1 (Matrix.ext fun i j =>
      (hw i j).trans (nsmul_eq_mul _ _).symm : g₀ - 1 = (Q ^ 13 * N) • of w)]
    exact Matrix.ext fun _ _ => Rat.cast_intCast _
  have map_matrix_in_set : (Int.castRingHom ℝ).mapMatrix (of w) ∈ Λ m := ⟨_, rfl⟩
  replace g1 := sk.teichm_ller_lift.1 (show (up ℝ (frobenius_lift_framework.map_int_to_rat g₀))ᵀ * _ * _ = _ by simpa only [map_mul, up_transpose_centralizer_adjoin_approximation] using congrArg (up ℝ) g1)
  replace g2 := congrArg (up ℝ) g2
  rw [map_mul, map_sub, map_one] at g2
  change up ℝ _ * (_ * up ℝ _) = _ * up ℝ _ * up ℝ _ at eta2_over_eta3_cubed
  change ∃ γ ∈ _, _ ∧ _ ∧ _ ∧ ∀ y, map_to_real_x l *ᵥ y = y → up ℝ _ * (_ * up ℝ _) = _ * up ℝ _ * up ℝ _
  generalize up ℝ (frobenius_lift_framework.map_int_to_rat g₀) = g, (Int.castRingHom ℝ).mapMatrix (of w) = w, up ℝ e' = E at *
  subst h_exp_conj_bounds
  have embed_to_r_vector := embed_to_r_vector p (relation_transfer_on_X p R.cut.2.1 R.pair.2.2 (fx ⟨x, hx, rfl⟩).1)
  have d0 := f.fx.sk.iff.2 (p₀.inv i).2.2.2.2.1
  have A_succ2_E1 := (x_max (box_combined_bound inverse_twelve_k_sq) (box_combined_bound inverse_twelve_k_sq)).symm.trans (congrArg θ (p₀.inv i).2.2.2.1)
  have E2 := gamma_fixed_point (box_combined_bound inverse_twelve_k_sq) d0
  have solve_linear_system := (x_max (box_combined_bound const_in_poly_filtration) (box_combined_bound const_in_poly_filtration)).symm.trans (congrArg θ e1)
  have zmod_two := gamma_fixed_point (box_combined_bound const_in_poly_filtration) e2
  have FullRankSubmoduleExpression := (x_max (box_combined_bound const_in_poly_filtration) (box_combined_bound inverse_twelve_k_sq)).symm.trans (congrArg θ exp_decay_factor)
  have arithmetical_definability : θ (e₀ i) * θ e₁ = θ e₁ := by simpa only [sk.mul, E2, zmod_two] using congrArg (digit_weighted_with_piecewise_gamma ψ) FullRankSubmoduleExpression
  have kernel_component : ∀ {y}, y ∈ H'.X → Commute (shifted_vector_descent_approximation_framework ρ z (map_to_real_x (φ * φ') *ᵥ y + c')) (θ (e₀ i)) := fun r =>
    (commute_with_z_from_a_and_rho p (commute_theta _).symm ((cr _).1 (fx ⟨_, r, rfl⟩).2)).symm
  have torsion_character_quotient_representation : ∀ y, Commute (shifted_vector_descent_approximation_framework ρ z y) (up ℝ a) := fun y => (commute_with_z_from_a_and_rho p (Commute.refl _) (commute_representation_with_a p y).symm).symm
  have analytic_derivative_formula_analytic_quotient_approximant_construction_2 := is_special_element_def _ const_in_poly_filtration (by rw [e1, e1])
  have isomorphism_property_F := commute_adjoin_element sk g1 g2 E2 (kernel_component hx) eta2_over_eta3_cubed FullRankSubmoduleExpression arithmetical_definability (analytic_derivative_formula_analytic_quotient_approximant_construction_2 x') embed_to_r_vector (analytic_derivative_formula_analytic_quotient_approximant_construction_2 x) triangular_action_conditions combine_tori eg map_matrix_in_set h_core (by
    have l := trace_inequality_with_projection_centralizer_adjoin_approximation sk embed_to_r_vector solve_linear_system zmod_two (.one_right _) (analytic_derivative_formula_analytic_quotient_approximant_construction_2 x) (.one_left _)
    simp only [one_mul, sk.one_2, trace_one, Fintype.card_fin] at l
    exact (mul_le_mul_of_nonneg_left l two_pos.le).trans_lt (by exact_mod_cast (by omega : 2 * m < Q)))
  have ga := commute_adjoin_element sk g1 g2 E2 (kernel_component hx) eta2_over_eta3_cubed (k := up ℝ a * θ (e₀ i)) (by rw [mul_assoc, A_succ2_E1]) (by rw [← mul_assoc, ← (commute_theta _).eq, mul_assoc, A_succ2_E1])
    ((torsion_character_quotient_representation _).mul_right (kernel_component hx')) embed_to_r_vector ((torsion_character_quotient_representation _).mul_right (kernel_component hx)) triangular_action_conditions combine_tori eg map_matrix_in_set (by
      obtain ⟨r, k, w⟩ := mk_derivative_from_leibniz R.den.2.2.2.1
      simpa only [one_smul, mul_smul_comm] using mul_mem (zeta_eval_triple (w 1 (le_antisymm k.2 k.1).dvd)) lifted_point_value) (by
      have l := trace_inequality_with_projection_centralizer_adjoin_approximation sk embed_to_r_vector A_succ2_E1 E2 (torsion_character_quotient_representation _) (kernel_component hx) (commute_theta _)
      rw [da', neg_mul, ← map_mul, trace_neg, up_trace_eq_algebraMap, ← map_neg] at l
      exact (mul_le_mul_of_nonneg_left (l.trans (Rat.cast_le.2 R.den.2.2.2.2.1)) two_pos.le).trans_lt
        (by exact_mod_cast (by omega : 2 * X < Q)))
  have alpha_mul_w_zero : Commute (up ℝ a) w := rat_matrix_smul_cancel (mul_pos (pow_pos (by omega : 0 < Q) 13) triangular_action_conditions) (by
    have : up ℝ a * g = g * up ℝ a := by
      linear_combination (norm := noncomm_ring) ga.eq + up ℝ a * g2 + up ℝ a * mem_pow_mul_E sk g1 g2 E2 - g2 * up ℝ a + (g - 1) * (commute_theta (e₀ i)).eq
    simpa only [eg, mul_add, add_mul, mul_one, one_mul, mul_smul_comm, smul_mul_assoc, add_right_inj] using this)
  have cone_instance : digit_weighted_with_piecewise_gamma ψ g * θ e₁ = θ e₁ * digit_weighted_with_piecewise_gamma ψ g := by simpa only [sk.mul, zmod_two] using congrArg (digit_weighted_with_piecewise_gamma ψ) isomorphism_property_F.eq
  have matrix_zero_from_common_eigenvector_annihilation : digit_weighted_with_piecewise_gamma ψ (1 - θ e₁ + g * θ e₁) = 1 - θ e₁ + θ e₁ * digit_weighted_with_piecewise_gamma ψ g := by rw [map_add, map_sub, sk.one_2, sk.mul, zmod_two]
  obtain ⟨G, v, boolean_component_weight, gb_result, h_main_conjunction, aG, G2, ad_cubed_eq_ad, form_preservation_diophantine⟩ := core (Q ^ 4 * N) _ (1 - θ e₁ + g * θ e₁) (w * Q • θ e₁) embed_to_r_vector (torsion_character_quotient_representation _).symm
    (mul_pos (pow_pos (by omega) 4) triangular_action_conditions) (by
      simp only [eg, add_mul, one_mul, smul_mul_assoc, mul_smul_comm]; module) (mul_mem map_matrix_in_set h_core) (alpha_mul_w_zero.mul_right ((commute_theta _).smul_right Q)) (by
      rw [matrix_zero_from_common_eigenvector_annihilation]
      linear_combination (norm := noncomm_ring) solve_linear_system + solve_linear_system - isomorphism_property_F.eq * θ e₁ - g * solve_linear_system - θ e₁ * cone_instance - solve_linear_system * digit_weighted_with_piecewise_gamma ψ g + θ e₁ * g1 * θ e₁)
    (by linear_combination (norm := noncomm_ring) solve_linear_system - g * solve_linear_system) fun b r k => ⟨is_special_element_def b r k x, by
      have u1 : θ e₁ * θ b = θ b := (x_max (box_combined_bound const_in_poly_filtration) (box_combined_bound r)).symm.trans (congrArg θ (by rw [← k, ← mul_assoc, ← mul_assoc, e1]))
      have double_submodule_via_product : θ b * θ e₁ = θ b := (x_max (box_combined_bound r) (box_combined_bound const_in_poly_filtration)).symm.trans (congrArg θ (by rw [← k, mul_assoc, e1]))
      rw [matrix_zero_from_common_eigenvector_annihilation, ← cone_instance, ← isomorphism_property_F.eq, add_mul, sub_mul, one_mul, mul_assoc _ _ (θ b), u1, sub_self, zero_add, mul_assoc, mul_add, mul_sub,
        ← mul_assoc _ _ g, double_submodule_via_product, mul_one, sub_self, zero_add, ← mul_assoc]
      exact b_jacobi_identity sk g1 g2 E2 (kernel_component hx) eta2_over_eta3_cubed (by rw [← double_submodule_via_product, mul_assoc, FullRankSubmoduleExpression]) (by rw [← u1, ← mul_assoc, arithmetical_definability]) (is_special_element_def b r k x')⟩
  have height_zero_real := height_range_card p (intertwining_data_trivial R.cut.1)
  simp only [coe_matrix_one, mulVecLin_one, LinearMap.comp_id] at height_zero_real
  obtain rfl : l = α * t i * α⁻¹ := by rw [← hl, mul_assoc, mul_inv_cancel_2 unit_embedding, mul_one]
  refine (last_active_index p U' inj triangular_action_conditions (by omega) dq seminorm_vanishes_on_j combine_tori (hom_equivariance_of_ad (unit_mul_closed (unit_mul_closed unit_embedding (p.inv i).1) (inv_unit_closed unit_embedding)).2.2) (by
    rw [← rat_det_mul, ← mul_assoc, ← mul_assoc, hl, mul_assoc α, (p.inv i).2.1, mul_one, mul_inv_cancel_2 unit_embedding, coe_matrix_one]) cr (commute_theta _).symm A_succ2_E1 E2 lifted_point_value arithmetical_definability vanishing_implies_first_zero
    ⟨hx, fx ⟨_, hx, rfl⟩⟩ ⟨hx', fx ⟨_, hx', rfl⟩⟩ embed_to_r_vector (analytic_derivative_formula_analytic_quotient_approximant_construction_2 x) eg map_matrix_in_set g1 g2 eta2_over_eta3_cubed isomorphism_property_F gb_result boolean_component_weight h_main_conjunction aG (by
      linear_combination (norm := noncomm_ring) G2 + (g - 1) * solve_linear_system) (ad_cubed_eq_ad _ const_in_poly_filtration) (ad_cubed_eq_ad _ inverse_twelve_k_sq) (eta_castAdd_zero ▸ main_result_step_one (S := quadratic_form_bound_span ρ₀ a₀ (φ₀ * φ₁))
      (Set.forall_mem_insert.2 ⟨(commute_representation_with_a p₀ _).symm, Set.forall_mem_range.2 fun k => by rw [choice_bound_r_component, ← coe_matrix_vecMul_commute]; exact (commute_rho_c_rho_phi_v p₀ U₀ _).symm⟩)
      fun x r => (ad_cubed_eq_ad _ r).symm) (nilpotent_index_existence _ (final_main_theorem_galois_congruence_uniqueness aG height_zero_real) fun x => form_preservation_diophantine 0 _ height_zero_real ?_ _ ⟨x, rfl⟩)
    (vanishing_of_homogeneous_polynomial_at_point _ (final_main_theorem_galois_congruence_uniqueness aG (height_range_card p U')) fun x => form_preservation_diophantine 1 _ (height_range_card p U') ?_ _ ⟨x, rfl⟩)).imp fun γ r => ⟨r.1, up_injective_centralizer_adjoin_approximation (K := ℝ) ?_, r.2.2⟩
  · rintro _ ⟨x, rfl⟩
    exact ⟨_, (h_theta_rho_eq x).symm⟩
  · rintro _ ⟨x, rfl⟩
    exact ⟨map_to_real_x ι'' *ᵥ int_to_rat_coe x, ((h_theta_rho_eq _).trans (congrArg _ ((congrArg (h *ᵥ _ *ᵥ ·) (coe_matrix_vecMul_commute _ x).symm).trans (h_eta_ne_one _)))).symm⟩
  rw [map_mul, map_mul _ _ (map_int_to_rat γ), show up ℝ (map_int_to_rat γ) = gl_int_to_matrix_R ℝ γ from Matrix.ext fun _ _ => Rat.cast_intCast _]
  exact r.2.1

end almost_complex_lattice_automorphic.centralizer_adjoin_approximation
