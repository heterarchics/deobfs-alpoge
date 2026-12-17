import Proofs.group_action_matrix
import Proofs.valuation_property_template

set_option synthInstance.maxSize 9999
set_option synthInstance.maxHeartbeats 200000
open fast_growing_bounds_algebraic.X
set_option autoImplicit false
noncomputable section
namespace almost_complex_lattice_automorphic.weight_decomposition_proximity.independent_set_and_group_action_invariance
open Matrix Finset galois_valuation_matrix_polynomial p_adic_norm_denominator_and_twist_reduction valuation_filtration_and_conjugate_bounds matrix_valuation_torsion almost_complex_lattice_automorphic.L
open matrix_determinant_diophantine_approximation (map_ofReal_formula evaluation_norm_bound)
open W (integrality_conditions_main over_morphism_component_properties)
open frobenius_lift_framework (is_clearable_by_scaling)
variable {D D' : data_bundle_almost_complex_lattice_automorphic} {i : monotone_predicate_le D D'} {c q c₁ C C' q₁ : ℕ} {s : braid_structure i c q} {τ : auxiliary_data_weight_decomposition_proximity s} (κ : approximation_data_weight_decomposition_proximity τ c₁ C C' q₁)
set_option maxHeartbeats 800000 in
theorem universal_equivalence_and_implication_from_opaque_hypotheses [fast_growing_bounds_algebraic.T.Sc] (property_B_monotone_in_R : almost_complex_lattice_automorphic.weight_decomposition_proximity.T.hat_predicate) (block_extract_lower_right : almost_complex_lattice_automorphic.weight_decomposition_proximity.T.bounded_quadratic_form_condition_main_reduction_assembly) (sc : almost_complex_lattice_automorphic.weight_decomposition_proximity.T.linear_recurrence_and_polynomial_bounds) (entropy_bound_m : almost_complex_lattice_automorphic.weight_decomposition_proximity.T.orbit_growth_bound) (q_properties_instance : q_properties) (ex : algebra_extension_step) (eq_on_X_from_aeq : main_covering_bound_weight_decomposition_proximity) : almost_complex_lattice_automorphic.weight_decomposition_proximity.T.universal_equivalence_and_implication_subgroup_valuation_equivalence := by
  intro c c₁
  obtain ⟨a₁, property_B_monotone_in_R⟩ := property_B_monotone_in_R c c₁
  obtain ⟨a₂, block_extract_lower_right⟩ := block_extract_lower_right c c₁
  obtain ⟨a₃, sc⟩ := sc c c₁
  obtain ⟨cm, entropy_bound_m⟩ := entropy_bound_m (c₁ + 1)
  refine ⟨a₁ + a₂ + a₃, fun C C' hC => ?_⟩
  obtain ⟨preserves_mem, property_B_monotone_in_R⟩ := property_B_monotone_in_R C C' (by omega)
  obtain ⟨bound_composed, block_extract_lower_right⟩ := block_extract_lower_right C C' (by omega)
  obtain ⟨derivation_vanishes_on_k0, sc⟩ := sc C C' (by omega)
  obtain ⟨e₁, h₁⟩ : ∃ x, x = 1 + (C' + 2) + 1 := ⟨_, rfl⟩
  have shift_le_monotone_2 := fast_growing_bounds_algebraic.T.shift_le_x.relation_monotone_zero_level h₁.le
  refine ⟨(e₁ + cm + 1) * preserves_mem + (e₁ * derivation_vanishes_on_k0 + 1 + 1 + 1 + 1) * cm + ((1 + ((C' + 2) * 2 + 4)) * bound_composed + 0 + 1),
    fun D D' i q s τ q₁ κ hf E Z r R R' r1 ⟨r2, minimum_exponential_sum_implies_zero_derivative⟩ tower_one_lower_bound one_point_weighted_sum_probabilistic_independence_bounds hr g hg => ?_⟩
  replace property_B_monotone_in_R := property_B_monotone_in_R D D' i q s τ q₁ κ hf
  replace entropy_bound_m := entropy_bound_m κ.D₁ (by have := κ.num.2.1; omega)
  obtain ⟨-, -, -, pp, h_idempotent_5, -, -, -, ⟨triangular_action_conditions, -⟩, -⟩ := s.hy
  have q0 := κ.b.quarter_min.2.1
  have M0 := κ.g.pos.2.1
  have mu_prime_at_base : 0 < E := let ⟨_, _, h, _⟩ := hg 0; (pow_pos pp.pos _).trans_le h
  have gl_lift_valuation_cover : 2 ≤ q₁ + E := by omega
  obtain ⟨P, hP⟩ : ∃ x, x = i.p ^ Nat.log i.p E * i.p' ^ Nat.log i.p' E := ⟨_, rfl⟩
  have P0 : 0 < P := hP ▸ mul_pos (pow_pos pp.pos _) (pow_pos h_idempotent_5.pos _)
  have b₂ : q₁ ^ C' * P ≤ (q₁ + E) ^ (C' + 2) := by
    rw [pow_add, hP, sq]
    exact Nat.mul_le_mul (Nat.pow_le_pow_left (by omega) _) (Nat.mul_le_mul ((Nat.pow_log_le_self _ mu_prime_at_base.ne').trans (by omega))
      ((Nat.pow_log_le_self _ mu_prime_at_base.ne').trans (by omega)))
  have b₁ : q₁ ≤ (q₁ + E) ^ 1 := by rw [pow_one]; omega
  have b₃ := h₁ ▸ sum_bounded_by_pow gl_lift_valuation_cover b₁ b₂
  choose g₁ g1 g2 eta2_over_eta3_cubed using fun a : algebraic_group_decomposition κ.D₁.n => let ⟨x, y, hx, hy, h, d, e⟩ := hg (a⁻¹.1 * matrix_int_cast ℚ κ.b.ι)
    mul_preservation κ q_properties_instance ex h (denominator_divisibility_upward d ((mul_dvd_mul (pow_dvd_pow _ (Nat.le_log_of_pow_le pp.one_lt hx))
      (pow_dvd_pow _ (Nat.le_log_of_pow_le h_idempotent_5.one_lt hy))).trans hP.symm.dvd) P0) e fun l h => ((Nat.Prime.dvd_mul l.2).1 (hP ▸ h)).elim
        (fun h => (l.2.dvd_of_dvd_pow h).mul_right _) fun h => (l.2.dvd_of_dvd_pow h).mul_left _
  obtain ⟨A, hA⟩ : ∃ A : algebraic_group_decomposition κ.D₁.n → gl_int κ.D₁.n → algebraic_group_decomposition κ.D₁.n, ∀ a γ, A a γ = (g₁ a)⁻¹ * a * parameterized_level_map γ := ⟨_, fun _ _ => rfl⟩
  have lv := fun γ (m : γ ∈ κ.g.Γ) => (((q_properties_instance κ.D₁).2.1 3 _ three_pos).2 dvd_rfl).1 ⟨γ, m.1, rfl⟩
  have integral_closure_with_rationals : ∀ a ∈ R', ∀ γ ∈ κ.g.Γ, A a γ ∈ Q κ.D₁ := fun a m γ k => hA a γ ▸ mul_mem (mul_mem (inv_mem (g1 a)) (r2 m).1) (lv γ k).1
  have Ab : ∀ a ∈ R', ∀ γ ∈ κ.g.Γ, ∀ l : e7_structure, shift_le_out (p_adic_val l) ‖((P * κ.M : ℕ) : ℚ_[l])‖⁻¹ (shifted_finsupp_construction l (A a γ)) := fun a m γ k l => by
    rw [hA, map_mul, map_mul, map_inv, Nat.cast_mul, norm_mul, mul_inv, ← mul_one (_ * _ : ℝ)]
    exact mul_closed_in (mul_closed_in ⟨(eta2_over_eta3_cubed a l).1.2, (eta2_over_eta3_cubed a l).1.1⟩ (((q_properties_instance _).2.1 _ a M0).1.2 ((eq_on_X_from_aeq _ _ _ _ κ.g).2.1 a (r2 m)) l) (by positivity)
      (by positivity)) ((group_membership_valuation_characterization (norm_nonneg _)).1 ((lv γ k).2 l)).2.1 (by positivity) one_pos.le
  have h_annihilator_div : ∀ a ∈ R', ∀ γ ∈ κ.g.Γ, ∀ l : e7_structure, ¬ l.1 ∣ i.p * i.p' → (shifted_finsupp_construction l a)⁻¹ * shifted_finsupp_construction l (A a γ) ∈ κ.g.K' l := fun a m γ k l o => by
    obtain ⟨x, x1, c0_prime_bound⟩ := (r2 m).2 l
    simpa [hA, mul_assoc] using mul_mem (mul_mem (mul_mem (inv_mem c0_prime_bound) (fourteen_over_lo_bound κ.g l x1 (inv_mem ((eta2_over_eta3_cubed a l).2 o)))) c0_prime_bound)
      (show shifted_finsupp_construction l (parameterized_level_map γ) ∈ _ from Subgroup.mem_iInf.1 k.2 l)
  have le_mul_pow_four : ∀ a ∈ R', ∀ γ ∈ κ.g.Γ, κ.structure_morphism_data (q₁ ^ C' * P) (A a γ) := fun a m γ k => ⟨integral_closure_with_rationals a m γ k, by positivity, fun l => ⟨fun o =>
    bound_mono_real (Ab a m γ k l) (by
      rw [Nat.cast_mul, Nat.cast_mul, norm_mul, norm_mul, mul_inv, mul_inv, mul_comm, p_adic_norm_formula l M0, Nat.cast_pow, norm_pow, p_adic_norm_formula l q0,
        inv_pow, inv_inv, inv_inv, ← pow_mul']
      exact mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (height_one_inv_le_two l).le (factorization_bound_at_non_special_prime κ o)) (by positivity)), fun o =>
    let ⟨x, x1, c0_prime_bound⟩ := (r2 m).2 l; ⟨x, x1, by simpa [mul_assoc] using mul_mem c0_prime_bound (h_annihilator_div a m γ k l (τ.pl l o).1)⟩⟩⟩
  have one_le_I_one := one_mem κ.g.Γ
  have pa : ∀ a ∈ R', ∀ a' ∈ R', ∀ γ ∈ κ.g.Γ, has_transition κ.D₁ κ.x' (A a γ * (A a' 1)⁻¹) ≤ cm → κ.valuation_derivation_degree (A a γ * (A a' 1)⁻¹).1 :=
    fun a m a' m' γ k h => property_B_monotone_in_R _ cm _ _ (le_mul_pow_four a m γ k) (le_mul_pow_four a' m' 1 one_le_I_one) h (((two_pow_q_leq_C (sum_bounded_by_pow gl_lift_valuation_cover b₃ (le_A_V_K gl_lift_valuation_cover cm)) _).trans
      (Nat.pow_le_pow_right (by omega) (by omega))).trans_lt tower_one_lower_bound)
  have combined_left_adjustment : κ.x' ∈ κ.D₁.X := κ.b.quarter_min.2.2.1.2.2.2.1 _ s.scaling_factor_existence.2.1.pt.1.1
  have hom := fun a (m : a ∈ Q κ.D₁) => (((q_properties_instance _).1 a m.1).2.1.1 m).2.2
  have submatrix_2 : ∀ (Y : ℕ) (x : ℝ), Y ≤ Z → Z * x < 1 → Y * x < 1 := fun Y x h k => (le_total 0 x).elim (fun p =>
    (mul_le_mul_of_nonneg_right (Nat.cast_le.2 h) p).trans_lt k) fun p => (mul_nonpos_of_nonneg_of_nonpos Y.cast_nonneg p).trans_lt one_pos
  have nb : ∀ a ∈ R', ∀ a' ∈ R', ∀ γ ∈ κ.g.Γ, Z * evaluation_norm_bound _ (integrality_conditions_main (A a 1)⁻¹.1 κ.x') (multiplicative_action_instance γ (integrality_conditions_main (A a' 1)⁻¹.1 κ.x') - integrality_conditions_main (A a 1)⁻¹.1 κ.x') < 1 →
      ∀ j ≤ c₁ + 1, has_transition κ.D₁ κ.x' ((A a γ * (A a' 1)⁻¹) ^ j) ≤ cm := fun a m a' m' γ k h =>
    (entropy_bound_m _ combined_left_adjustment _ (hom _ (mul_mem (integral_closure_with_rationals a m γ k) (inv_mem (integral_closure_with_rationals a' m' 1 one_le_I_one))))).1 (by
      have := (submatrix_2 1 _ ((Nat.one_le_pow _ _ (by omega)).trans one_point_weighted_sum_probabilistic_independence_bounds) h).le
      rwa [← bilinear_form_invariant_under_group (integral_closure_with_rationals a m 1 one_le_I_one).1, inverse_matrix_apply_cancel, Nat.cast_one, one_mul, show integrality_conditions_main _ (_ - _) = integrality_conditions_main _ _ - integrality_conditions_main _ _ from mulVec_sub _ _ _,
        inverse_matrix_apply_cancel, ← action_eq_scalar_map, ← matrix_product_composition_filtered_ring_approximation, ← matrix_product_composition_filtered_ring_approximation, ← Units.val_mul, ← Units.val_mul, show A a 1 * parameterized_level_map γ = A a γ by simp [hA]] at this)
  obtain ⟨T, t1, t2, sum_bounded_by_next_growth⟩ := independent_set_extraction R' (fun a a' => ∃ γ ∈ κ.g.Γ, has_transition κ.D₁ κ.x' (A a γ * (A a' 1)⁻¹) ≤ cm) (fun a a' ⟨γ, k, h⟩ =>
    ⟨γ⁻¹, inv_mem k, by
      rwa [show A a' γ⁻¹ * (A a 1)⁻¹ = (A a γ * (A a' 1)⁻¹)⁻¹ by simp [hA, mul_assoc], has_transition, inv_inv, mul_assoc (_ * _), trace_mul_comm,
        ← mul_assoc]⟩) (Δ := (2 * (P * κ.M * (P * κ.M)).divisors.card) ^ bound_composed) fun a' m' T int_to_real_matrix h => by
    choose! γ h_gamma_lt h_intro_104 using h
    refine Nat.cast_le.1 ((Set.encard_coe_eq_coe_finsetCard T).ge.trans ((block_extract_lower_right D D' i q s τ q₁ κ _ (by positivity)).trans'
      (Set.encard_le_encard_of_injOn
      (f := fun a => map_ofReal_formula (A a (γ a) * (A a' 1)⁻¹)⁻¹.1 * κ.b.J * i.e) (fun a m => ⟨_, mul_mem (integral_closure_with_rationals a (int_to_real_matrix m) _ (h_gamma_lt a m))
        (inv_mem (integral_closure_with_rationals a' m' 1 one_le_I_one)), ((q_properties_instance _).2.1 _ _ (by positivity)).1.1 fun l => ?_, pa a (int_to_real_matrix m) a' m' _ (h_gamma_lt a m) (h_intro_104 a m), rfl⟩)
      fun a m b k e => minimum_exponential_sum_implies_zero_derivative a (int_to_real_matrix m) b (int_to_real_matrix k) fun l hl => ?_)))
    · rw [map_mul, map_inv, Nat.cast_mul, norm_mul, mul_inv]
      exact mul_closed_in (Ab a (int_to_real_matrix m) _ (h_gamma_lt a m) l) ⟨(Ab a' m' 1 one_le_I_one l).2, (Ab a' m' 1 one_le_I_one l).1⟩ (by positivity) (by positivity)
    have o : ¬ l.1 ∣ i.p * i.p' := fun o => l.2.ne_one (Nat.eq_one_of_dvd_coprimes κ.num.2.2.2.1 ((κ.g.pos.2.2.2 l).1 hl) o)
    refine ⟨shifted_finsupp_construction l (A b (γ b) * (A a (γ a))⁻¹), ((q_properties_instance _).1 _ (mul_mem (integral_closure_with_rationals b (int_to_real_matrix k) _ (h_gamma_lt b k)) (inv_mem (integral_closure_with_rationals a (int_to_real_matrix m) _ (h_gamma_lt a m)))).1).1 l,
      scaled_element_fixes_vector κ ?_ l, (κ.g.lo l).tag_of.1 (by
        simpa [mul_assoc] using mul_mem (h_annihilator_div b (int_to_real_matrix k) _ (h_gamma_lt b k) l o) (inv_mem (h_annihilator_div a (int_to_real_matrix m) _ (h_gamma_lt a m) l o)))⟩
    have := congrArg (map_ofReal_formula (A b (γ b) * (A a' 1)⁻¹).1 * ·) e
    simp only [← Matrix.mul_assoc, ← mapMatrix_mul, ← Units.val_mul, mul_inv_cancel, Units.val_one, rational_matrix_map_one, Matrix.one_mul] at this
    rwa [_root_.mul_inv_rev, inv_inv, ← mul_assoc, inv_mul_cancel_right] at this
  have eq : ∀ a ∈ T, ∀ a' ∈ T, ∀ γ ∈ κ.g.Γ, _ → a = a' := fun a m a' m' γ k h =>
    sum_bounded_by_next_growth a m a' m' ⟨γ, k, pow_one (A a γ * _) ▸ nb a (t1 m) a' (t1 m') γ k h 1 (by omega)⟩
  classical
  refine ⟨T.image fun a => integrality_conditions_main (A a 1)⁻¹.1 κ.x', ?_, forall_mem_image.2 fun a m => ⟨(hom _ (inv_mem (integral_closure_with_rationals a (t1 m) 1 one_le_I_one))).2 _ combined_left_adjustment,
    forall_mem_image.2 fun a' m' γ k h => ?_⟩, forall_mem_image.2 fun a m => ⟨_, mem_image_of_mem _ (r1 (t1 m)), by
      rw [Matrix.mul_assoc, ← g2, ← Matrix.mul_assoc, matrix_product_composition_filtered_ring_approximation, ← Units.val_mul, hA]; simp [approximation_data_weight_decomposition_proximity.x']⟩⟩
  · rw [card_image_of_injOn fun a m a' m' e => eq a m a' m' 1 one_le_I_one (by
      rw [show integrality_conditions_main (A a' 1)⁻¹.1 κ.x' = _ from e.symm]; simp [multiplicative_action_instance, evaluation_norm_bound])]
    have spec_condition_a : 0 < i.N.divisors.card := card_pos.2 ⟨1, Nat.one_mem_divisors.2 triangular_action_conditions.ne'⟩
    have u1 := Nat.le_mul_of_pos_right (q₁ + E) spec_condition_a
    have double_submodule_via_product := gl_lift_valuation_cover.trans u1
    refine Nat.le_of_mul_le_mul_right (hr.trans (t2.trans (Nat.mul_le_mul_left _ ((sum_bounded_by_pow double_submodule_via_product (two_pow_q_leq_C (a := 1 + ((C' + 2) * 2 + 4)) ?_ _)
      (pow_zero _).ge).trans (Nat.pow_le_pow_right (by omega) (by omega)))))) (by positivity)
    have dvd_map := mul_dvd_mul_left P (κ.num.2.2.2.2.trans (mul_dvd_mul_left _ (pow_dvd_pow_of_dvd
      (finset_prod_dvd_of_each_dvd _ _ fun l m => (τ.pl l m).2.2.1) 2)))
    have := kronecker_product_multiplicative i.N i.N
    rw [pow_add, pow_one, pow_add]
    refine Nat.mul_le_mul double_submodule_via_product ((card_le_card (Nat.divisors_subset_of_dvd (n := (q₁ ^ C' * P) ^ 2 * (i.N * i.N * (i.N * i.N)))
      (by positivity) ((mul_dvd_mul dvd_map dvd_map).trans (dvd_of_eq (by ring))))).trans ((kronecker_product_multiplicative _ _).trans (Nat.mul_le_mul
        ((Nat.card_divisors_le_self _).trans (two_pow_q_leq_C (b₂.trans (Nat.pow_le_pow_left u1 _)) 2)) ((kronecker_product_multiplicative _ _).trans
          ((Nat.mul_le_mul this this).trans (le_trans (le_of_eq (by ring))
            (Nat.pow_le_pow_left (Nat.le_mul_of_pos_left _ (by omega)) 4)))))))
  obtain rfl := eq a m a' m' γ k h
  have aQ := integral_closure_with_rationals a (t1 m) 1 one_le_I_one
  obtain ⟨v, v1, v2, v3, bound_g_by_beta_J⟩ := (entropy_bound_m (integrality_conditions_main (A a 1)⁻¹.1 κ.x') ((hom _ (inv_mem aQ)).2 _ combined_left_adjustment) _ (hom _ (lv γ k).1)).2 ((q₁ + q₁ ^ C' * P) ^ derivation_vanishes_on_k0) ⟨γ, k.1, rfl⟩ (by
    rw [action_eq_scalar_map]
    exact_mod_cast submatrix_2 _ _ (((two_pow_q_leq_C (sum_bounded_by_pow gl_lift_valuation_cover (sum_bounded_by_pow gl_lift_valuation_cover (two_pow_q_leq_C b₃ derivation_vanishes_on_k0) ((Nat.le_of_dvd q0 (Int.natAbs_dvd_natAbs.2
      κ.b.quarter_min.2.2.2.1)).trans b₁)) (gl_lift_valuation_cover.trans_eq (pow_one _).symm)) cm).trans (Nat.pow_le_pow_right (by omega) (by omega))).trans one_point_weighted_sum_probabilistic_independence_bounds) h)
  have ae := parabolic_automorphism_structure.ad_linear_expansion (show parabolic_automorphism_structure κ.D₁.L (A a 1).1 from aQ.1.1.1) (A a 1).mul_inv (cast_vec_int_to_rat v)
  refine ⟨Units.ext (Matrix.map_injective (Int.cast_injective (α := ℚ)) ((congrArg Units.val (bound_g_by_beta_J (sc D D' i q s τ q₁ κ _ _ v _
    (le_mul_pow_four a (t1 m) 1 one_le_I_one) rfl (v1.imp fun j e => by rw [ae, Units.conj_pow, e, mul_zero, zero_mul]) ?_ (by
      rw [← bilinear_form_invariant_under_group aQ.1, inverse_matrix_apply_cancel] at v3
      rw [← coe_matrix_vecMul_commute]; exact_mod_cast v3)))).trans (Matrix.map_one _ Int.cast_zero Int.cast_one).symm)), rfl⟩
  rw [ae]
  refine Submodule.span_induction (p := fun X _ => κ.valuation_derivation_degree ((A a 1).1 * X * (A a 1)⁻¹.1)) ?_ (fun j _ b _ => by simp [map_ofReal_formula])
    (fun X Y _ _ p p' j o b u => ?_) (fun z X _ p j o b u => ?_) v2
  · rintro _ ⟨j, hj, rfl⟩
    have e : A a (γ ^ j) = A a 1 * parameterized_level_map γ ^ j := by simp [hA]
    have := pa a (t1 m) a (t1 m) _ (pow_mem k j) (by
      rw [e, ← conj_pow, show A a 1 * parameterized_level_map γ = A a γ by simp [hA]]; exact nb a (t1 m) a (t1 m) γ k h j hj)
    rwa [e] at this
  · rw [mul_add, add_mul, show map_ofReal_formula (_ + _) = map_ofReal_formula _ + map_ofReal_formula _ from Matrix.map_add _ Rat.cast_add _ _, Matrix.mul_add, Matrix.add_mul,
      add_mulVec, p j o b u, p' j o b u, add_zero]
  · rw [mul_smul_comm, smul_mul_assoc, show map_ofReal_formula (z • _) = (z : ℂ) • map_ofReal_formula _ from ext fun _ _ => Rat.cast_mul _ _, Matrix.mul_smul,
      Matrix.smul_mul, smul_mulVec, p j o b u, smul_zero]
end almost_complex_lattice_automorphic.weight_decomposition_proximity.independent_set_and_group_action_invariance
