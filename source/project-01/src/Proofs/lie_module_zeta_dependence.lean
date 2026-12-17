import Proofs.monotone_growth_specialization
import Proofs.matrix_congruence_height
import Proofs.matrix_submodule_closure

set_option autoImplicit false
noncomputable section
namespace matrix_quadratic_form_bounds.matrix_bound_from_data
open Matrix Complex
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
variable {g : ℕ}

theorem lie_module_property (counting_function_upper_bound_choice_cardinality_bounds : gram_matrix_determinant) {𝔩 : Lie g} {τ : valuation_ring_structure g} (h : compatible_tau_lie 𝔩 τ) : bilinear_form_shift_operator.nondegenerate_set (succ_from_bound 𝔩) := fun x hx H =>
  bilinear_form_shift_operator.rat_to_real_matrix_injective_bilinear_form_shift_operator (((counting_function_upper_bound_choice_cardinality_bounds g 𝔩 τ h).2.1 _ (Submodule.subset_span ⟨x, hx, rfl⟩) fun Z morphism_evaluation_at_points =>
    (bilinear_form_shift_operator.real_matrix_orthogonality_char 𝔩.toSubmodule Z).1 morphism_evaluation_at_points x H).trans bilinear_form_shift_operator.rat_matrix_to_real_matrix.map_zero.symm)

theorem auxiliary_lie_divisor_coefficient_bound (counting_function_upper_bound_choice_cardinality_bounds : gram_matrix_determinant) (phi_one_is_lift : def_integral_approximation_bound) (term_one_x : bilinear_form_shift_operator.bounded_height_and_index) : polynomial_bound_lie_element := by
  intro g c c0
  obtain ⟨C, phi_one_is_lift⟩ := phi_one_is_lift g c c0
  obtain ⟨a, term_one_x⟩ := term_one_x (fin_g_coproduct g)
  obtain ⟨A, hA⟩ := exists_nat_ge C
  refine ⟨A + 2 + a, fun 𝔩 τ h => ⟨fun N hr hd => ?_, fun X zero_not_in_domain_I hs => ?_⟩⟩
  · obtain ⟨v, ratio_le_sum_cross, option_elim_selector⟩ := phi_one_is_lift 𝔩 τ N hr h hd
    have theta_nonvanishing_bound : (N : ℚ) ≠ 0 := by exact_mod_cast hd.1.ne'
    have e : ∀ i j a b, (N : ℚ) * ((N : ℚ)⁻¹ • bilinear_form_shift_operator.term_app (bilinear_form_shift_operator.int_matrix_to_rat_bilinear_form_shift_operator v)) (single i j 1) a b = v (a, b) (i, j) := by
      intro i j a b
      simp [bilinear_form_shift_operator.term_app, bilinear_form_shift_operator.element_family_pullback_morphism, bilinear_form_shift_operator.int_matrix_to_rat_bilinear_form_shift_operator, mulVec, dotProduct, Fintype.sum_prod_type, single, ite_and, theta_nonvanishing_bound,
        -Fintype.sum_sum_type]
    refine bilinear_form_shift_operator.main_theorem_dim_one (C := 𝔩.toSubmodule) hd.1 (fun x => Submodule.smul_mem _ _ ?_) (fun x hx => ?_)
      (fun i j a b => ?_) fun i j a b => ⟨_, e i j a b⟩
    · rw [bilinear_form_shift_operator.constraint_edge_eval]
      refine Submodule.sum_mem _ fun i _ => Submodule.sum_mem _ fun j _ => Submodule.smul_mem _ _ ?_
      rw [← bilinear_form_shift_operator.single_id, ← bilinear_form_shift_operator.pair_matrix_int_reduction]
      exact (option_elim_selector _).1
    · obtain ⟨e, z, e0, hz⟩ := bilinear_form_shift_operator.rational_matrix_integer_clearing_bilinear_form_shift_operator x
      have : (N : ℚ) • bilinear_form_shift_operator.int_matrix_to_rat_bilinear_form_shift_operator z = bilinear_form_shift_operator.int_matrix_to_rat_bilinear_form_shift_operator (bilinear_form_shift_operator.term_app v z) := sub_eq_zero.1 (lie_module_property counting_function_upper_bound_choice_cardinality_bounds h _
        (sub_mem (𝔩.smul_mem _ (hz ▸ 𝔩.smul_mem _ hx)) (option_elim_selector z).1) (option_elim_selector z).2)
      rw [bilinear_form_shift_operator.pair_matrix_int_reduction, ← hz, map_smul, smul_comm] at this
      rw [LinearMap.smul_apply, ← smul_right_injective _ (show (e : ℚ) ≠ 0 by positivity) this, inv_smul_smul₀ theta_nonvanishing_bound]
    · have p2 : (2 : ℝ) ≤ N + 2 := by simp
      rw [← Nat.abs_cast N, ← abs_mul, Nat.abs_cast, ← Rat.cast_natCast N, ← Rat.cast_mul, e, Rat.cast_intCast,
        Rat.cast_natCast]
      refine (ratio_le_sum_cross _ _).trans (le_trans ?_ (pow_le_pow_right₀ (by linarith) (Nat.le_add_right _ _)))
      rw [pow_add]
      exact mul_le_mul (hA.trans (bilinear_form_shift_operator.nat_le_pow_of_two_le_bilinear_form_shift_operator p2 A)) (by gcongr; linarith) (by positivity) (by positivity)
  · obtain ⟨N, h1, h2⟩ := (term_one_x 𝔩.toSubmodule X zero_not_in_domain_I hs).2 (lie_module_property counting_function_upper_bound_choice_cardinality_bounds h)
    exact ⟨N, h1, h2.trans (pow_le_pow_right₀ (by linarith) (by omega))⟩

theorem primitive_root_exp_one_over_n {n : ℕ} (h : 0 < n) : IsPrimitiveRoot (ex (1 / n)) n := by
  convert isPrimitiveRoot_exp n h.ne' using 1
  rw [ex, mul_one_div]

theorem primitive_root_exp_one_over_8M2 {M : ℕ} (h : 0 < M) : IsPrimitiveRoot (ex (1 / (8 * M ^ 2))) (8 * M ^ 2) := by
  exact_mod_cast primitive_root_exp_one_over_n (n := 8 * M ^ 2) (by positivity)

theorem root_of_unity_in_k {M : ℕ} (h : 0 < M) {k : field_structure_def} (hk : ex (1 / (8 * M ^ 2)) ∈ k) {z : ℂ} (hz : z ^ (8 * M ^ 2) = 1) :
    z ∈ k := by
  have : NeZero (8 * M ^ 2) := ⟨by positivity⟩
  obtain ⟨i, -, rfl⟩ := (primitive_root_exp_one_over_8M2 h).eq_pow_of_pow_eq_one hz
  exact pow_mem hk i

theorem conjugation_surjective (γ : multiplicative_submultiplicative g) (Y : real_matrix g ℚ) : ∃ A, int_to_rat_matrix γ.1 * A * (int_to_rat_matrix γ.1)⁻¹ = Y := by
  have term_inv : int_to_rat_matrix γ.1 * int_to_rat_matrix γ⁻¹.1 = 1 := mul_eq_one_comm.1 (norm_inv_unit γ)
  exact ⟨int_to_rat_matrix γ⁻¹.1 * Y * int_to_rat_matrix γ.1, by
    rw [inv_eq_right_inv term_inv, ← mul_assoc, ← mul_assoc, term_inv, one_mul, mul_assoc, term_inv, mul_one]⟩

theorem conjugate_mul_matrix_conjugation_fixed_points (γ : multiplicative_submultiplicative g) (A B : real_matrix g ℚ) : int_to_rat_matrix γ.1 * A * (int_to_rat_matrix γ.1)⁻¹ * (int_to_rat_matrix γ.1 * B * (int_to_rat_matrix γ.1)⁻¹) =
    int_to_rat_matrix γ.1 * (A * B) * (int_to_rat_matrix γ.1)⁻¹ := by
  rw [inv_eq_left_inv (norm_inv_unit γ)]
  simp only [mul_assoc]
  rw [← mul_assoc (int_to_rat_matrix γ⁻¹.1), norm_inv_unit, one_mul]

theorem analytic_zeta_polynomial_dependence_result (sum_type_cardinality_bound : inductive_hypothesis) (action_preserves_subspace_and_rank : axiom_equivariance) : form_preservation_diophantine := by
  intro g γ τ
  have sp := ((sum_type_cardinality_bound g).2.1 γ).1
  refine ⟨fun N ⟨𝔥, ⟨a, single_element⟩, D⟩ => ?_, fun M c 𝒯 k B hM hk => ?_⟩
  · obtain ⟨e1, e2, phi_preserves_sum_condition⟩ := action_preserves_subspace_and_rank g _ sp
    obtain ⟨witness_lie, conjugate_clm⟩ := e1 𝔥
    rw [(sum_type_cardinality_bound g).1]
    refine ⟨witness_lie, ⟨((phi_preserves_sum_condition _ _ conjugate_clm).2.2 τ a.1).2.2.1 a, fun A hA B hB => ?_⟩, (phi_preserves_sum_condition _ _ conjugate_clm).2.1 γ rfl N D⟩
    obtain ⟨A, rfl⟩ := conjugation_surjective γ A
    obtain ⟨B, rfl⟩ := conjugation_surjective γ B
    rw [conjugate_mul_matrix_conjugation_fixed_points, conjugate_mul_matrix_conjugation_fixed_points, ← sub_mul, ← mul_sub]
    exact ((e2 τ a.1).1 _).1 (single_element A ((conjugate_clm A).2 hA) B ((conjugate_clm B).2 hB))
  obtain ⟨π, ζ, term_one_x, -, h⟩ := B.mono γ
  obtain ⟨s, s1, h⟩ := h τ hk.1
  have s0 : s ≠ 0 := by
    rintro rfl
    exact pow_ne_zero _ (((sum_type_cardinality_bound g).2.1 γ).2 τ hk.1).1 (s1.symm.trans (zero_pow (by positivity)))
  have section_existence_from_universal := fun i => root_of_unity_in_k hM hk.2.2.1 (term_one_x i)
  refine ⟨⟨(sum_type_cardinality_bound g).1 _ _ ▸ (((sum_type_cardinality_bound g).2.2.2 _ sp).2 τ hk.1).1, hk.2.1, hk.2.2.1, π.surjective.forall₂.2 fun i j => ?_⟩,
    fun η ⟨eta_pos, t, t0, ht⟩ => ⟨eta_pos, t / s, div_ne_zero t0 s0, π.surjective.forall.2 fun i => ?_⟩⟩
  · rw [boltzmann_factor, h, h, mul_div_mul_comm, mul_div_mul_left _ _ s0]
    exact mul_mem (div_mem (section_existence_from_universal j) (section_existence_from_universal i)) (hk.2.2.2 i j)
  · rw [h, show t / s * (s * ζ i * rational_theta_series M τ i) = ζ i * (t * rational_theta_series M τ i) by field_simp]
    refine ⟨mul_mem (section_existence_from_universal i) (ht i).1, (IsIntegral.of_pow (by positivity) (term_one_x i ▸ isIntegral_one)).mul (ht i).2.1,
      fun σ => ?_⟩
    rw [map_mul, norm_mul, norm_eq_one_of_pow_eq_one (n := 8 * M ^ 2) (by rw [← map_pow, term_one_x, map_one])
      (by positivity), one_mul]
    exact (ht i).2.2 σ

theorem integer_null_vector_existence_result (main_theorem_chain_3_main_implication_chains : root_counting_bound) (f2 : bilinear_form_shift_operator.zmod_two) : dvr_uniformizer_order := by
  intro g M c 𝒯 B c0
  obtain ⟨c', c1, main_theorem_chain_3_main_implication_chains⟩ := main_theorem_chain_3_main_implication_chains g c c0
  obtain ⟨C, δ, δ0, de⟩ := B.decay
  refine ⟨1 / c' + (|Real.log C - (4 ^ g : ℕ) * Real.log δ| + (4 ^ g : ℕ)) / δ / c,
    fun τ k η hr hk ⟨eta_pos, s, s0, hs⟩ i j => ?_⟩
  obtain ⟨⟨l, hl⟩, -, de⟩ := de τ hr
  obtain ⟨T, hT, spec_condition_a⟩ := B.chi_extended τ hk.1
  have := hk.2.1
  have x0 : (0 : ℝ) ≤ (Module.finrank ℚ k + 1) * η := by positivity
  have h1 : ∀ i ∈ T, δ * Real.exp (-((Module.finrank ℚ k + 1) * η)) ≤ ‖rational_theta_series M τ i‖ := fun i hi => by
    have a := f2 k _ η (hs i).1 (mul_ne_zero s0 (Finset.prod_ne_zero_iff.1 spec_condition_a i hi)) eta_pos (hs i).2.1 (hs i).2.2
    have b : ‖s * rational_theta_series M τ l‖ ≤ _ := (hs l).2.2 (RingEquiv.refl ℂ)
    rw [norm_mul] at a b
    rw [add_one_mul, neg_add', Real.exp_sub, ← mul_div_assoc, div_le_iff₀ (Real.exp_pos η)]
    calc _ ≤ ‖rational_theta_series M τ l‖ * (‖s‖ * ‖rational_theta_series M τ i‖) := mul_le_mul hl a (Real.exp_pos _).le (norm_nonneg _)
      _ = ‖rational_theta_series M τ i‖ * (‖s‖ * ‖rational_theta_series M τ l‖) := by ring
      _ ≤ _ := by gcongr
  generalize (Module.finrank ℚ k + 1) * η = x at x0 h1 ⊢
  have h2 := (Finset.prod_le_prod₀ (fun _ _ => by positivity) h1).trans ((norm_prod _ _).symm.trans_le (de T hT))
  rw [Finset.prod_const, B.card T hT] at h2
  have C0 : 0 < C := (mul_pos_iff_of_pos_right (Real.exp_pos _)).1 (lt_of_lt_of_le (by positivity) h2)
  replace h2 := Real.log_le_log (by positivity) h2
  rw [Real.log_pow, Real.log_mul δ0.ne' (Real.exp_ne_zero _), Real.log_mul C0.ne' (Real.exp_ne_zero _), Real.log_exp,
    Real.log_exp] at h2
  have residual_vector := fun i (_ : i ∈ Finset.univ) => c0.le.trans (hr.2.1 i)
  have h3 : |nil_list (τ.map im) i j| ≤ (∑ i, (τ i i).im) / c := by
    have := div_nonneg (Finset.sum_nonneg residual_vector) c0.le
    obtain i | i := i <;> obtain j | j := j
    exacts [abs_zero.trans_le this, (le_div_iff₀' c0).2 ((hr.2.2.1 i j).trans
      (Finset.single_le_sum residual_vector (Finset.mem_univ i))), abs_zero.trans_le this, abs_zero.trans_le this]
  have h4 := (le_div_iff₀' c1).2 ((main_theorem_chain_3_main_implication_chains τ hr).2 i j)
  have h5 := abs_sub (cast_to_complex τ i j + nil_list (τ.map im) i j) (nil_list (τ.map im) i j)
  rw [add_sub_cancel_right] at h5
  rw [add_mul]
  refine h5.trans (add_le_add (h4.trans (le_mul_of_one_le_right (by positivity) (by linarith))) (h3.trans ?_))
  rw [div_mul_eq_mul_div, div_mul_eq_mul_div]
  gcongr
  rw [le_div_iff₀' δ0]
  nlinarith [le_abs_self (Real.log C - (4 ^ g : ℕ) * Real.log δ), Nat.cast_nonneg (α := ℝ) (4 ^ g),
    mul_nonneg (abs_nonneg (Real.log C - (4 ^ g : ℕ) * Real.log δ)) x0]

open IntermediateField in
theorem esymm_small_valuation_identity_gaussian_sum_period_domain : degree_bound_and_log_growth := by
  refine ⟨fun g M d τ hM hτ ⟨L, fL, lie_algebra_map_abbrev, hL⟩ => ⟨Module.finrank_pos.trans_le lie_algebra_map_abbrev, ?_⟩, fun a =>
    ⟨(2 + (2 * (a + 1) + 1) * (a + 1)) * 2, fun d N h => ?_⟩⟩
  · let k : field_structure_def := L.toSubfield.toIntermediateField fun q => SubfieldClass.ratCast_mem _ q
    have e : Module.finrank ℚ k = Module.finrank (⊥ : Subfield ℂ) L := Algebra.finrank_eq_of_equiv_equiv
      (.ofBijective (Rat.castHom (⊥ : Subfield ℂ)) ⟨RingHom.injective _, fun x => by
        obtain ⟨q, hq⟩ := (bot_le (a := (Rat.castHom ℂ).fieldRange)) x.2
        exact ⟨q, Subtype.ext (by simpa using hq)⟩⟩) (.refl _) (Subsingleton.elim _ _)
    have : FiniteDimensional ℚ k := Module.finite_of_finrank_pos (e ▸ Module.finrank_pos)
    have z := primitive_root_exp_one_over_8M2 hM
    have integer_iterate : IsIntegral ℚ _ := (z.isIntegral (by positivity)).tower_top
    have := adjoin.finiteDimensional integer_iterate
    refine ⟨ℚ⟮ex (1 / (8 * M ^ 2))⟯ ⊔ k, ⟨hτ, inferInstance, le_sup_left (b := k) (mem_adjoin_simple_self _ _),
      fun i j => le_sup_right (b := k) (hL i j)⟩, (finrank_sup_le _ _).trans (Nat.mul_le_mul ?_ (e ▸ lie_algebra_map_abbrev))⟩
    rw [adjoin.finrank integer_iterate, ← Polynomial.cyclotomic_eq_minpoly_rat z (by positivity), Polynomial.natDegree_cyclotomic]
    exact Nat.totient_le _
  obtain rfl | theta_nonvanishing_bound := N.eq_zero_or_pos
  · exact Nat.zero_le _
  have n1 : (1 : ℝ) ≤ N := by exact_mod_cast theta_nonvanishing_bound
  have d0 : (0 : ℝ) ≤ d := Nat.cast_nonneg _
  obtain ⟨y, parameter_y_at_least_one, hy⟩ : ∃ y : ℝ, 1 ≤ y ∧ y ^ (2 * (a + 1)) = 3 * N :=
    ⟨_, Real.one_le_rpow (by linarith) (by positivity), Real.rpow_inv_natCast_pow (by positivity) (by omega)⟩
  have integral_operator_analytic := Real.log_nonneg parameter_y_at_least_one
  have l1 := Real.log_le_self (zero_le_one.trans parameter_y_at_least_one)
  have p2 : (2 : ℝ) ≤ d + 2 := by linarith
  have m1 := bilinear_form_shift_operator.nat_le_pow_of_two_le_bilinear_form_shift_operator p2 (2 * (a + 1))
  have rho_inv_mul_eq_one : (1 : ℝ) ≤ (2 * (a + 1) : ℕ) := by exact_mod_cast (by omega)
  rw [← hy, Real.log_pow] at h
  have h1 : d * ((2 * (a + 1) : ℕ) * Real.log y) + 2 ≤ (d + 2) ^ (2 * (a + 1) + 1) * y := by
    refine le_trans ?_ (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right m1 (by linarith)) (by linarith))
    generalize ((2 * (a + 1) : ℕ) : ℝ) = m at rho_inv_mul_eq_one
    nlinarith [mul_le_mul_of_nonneg_left l1 (mul_nonneg d0 (zero_le_one.trans rho_inv_mul_eq_one)), one_le_mul_of_one_le_of_one_le rho_inv_mul_eq_one parameter_y_at_least_one]
  replace h := h.trans ((pow_le_pow_right₀ (by nlinarith [mul_nonneg d0 (mul_nonneg (zero_le_one.trans rho_inv_mul_eq_one) integral_operator_analytic)])
    a.le_succ).trans (pow_le_pow_left₀ (by positivity) h1 _))
  rw [mul_pow, ← pow_mul] at h
  rw [pow_mul'] at hy
  have h2 : y ^ (a + 1) ≤ (d + 2) ^ (2 + (2 * (a + 1) + 1) * (a + 1)) := by
    refine le_of_mul_le_mul_right ?_ (show 0 < y ^ (a + 1) by positivity)
    rw [← sq, hy, pow_add, mul_assoc]
    exact mul_le_mul (by nlinarith) h (by linarith) (by positivity)
  exact_mod_cast (show (N : ℝ) ≤ _ by linarith).trans (hy.symm.trans_le (pow_le_pow_of_le_pow (by positivity) h2 2))

end matrix_quadratic_form_bounds.matrix_bound_from_data
