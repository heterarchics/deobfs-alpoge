import Proofs.lie_algebra_det_bounds
import Proofs.log_power_extension
import Proofs.ideal_divisor_count_bound
import Proofs.algebraic_integer_bounds
import Proofs.galois_normal_closure
import Proofs.lie_algebra_complex_vector
import Proofs.spectral_weight_eigenvalue

set_option autoImplicit false
set_option linter.all false
noncomputable section
namespace almost_complex_lattice_automorphic.E
open Pointwise
theorem exists_bound_for_property_c {normalized_valuation_ratio_diophantine_approximation_and_valuation : ℕ} (f_preserves_bound : fast_growing_bounds_algebraic.growth_param_conditions normalized_valuation_ratio_diophantine_approximation_and_valuation) {c : ℕ} (_ : c ≤ normalized_valuation_ratio_diophantine_approximation_and_valuation) : ∃ e ≤ fast_growing_bounds_algebraic.A 9 normalized_valuation_ratio_diophantine_approximation_and_valuation, fast_growing_bounds_algebraic.gl_scaling_invariance.apply_E_to_n c e := ⟨2 * c + 2 * ((c + 1).factorial * 2 ^ c) * c, by repeat' first | exact fast_growing_bounds_algebraic.gl_scaling_invariance.base_three_property_automorphism_valuation_transfer ‹_› | exact fast_growing_bounds_algebraic.gl_scaling_invariance.up ‹_› | exact fast_growing_bounds_algebraic.gl_scaling_invariance.ring_hom_agreement_on_vanishing_elements f_preserves_bound (by decide) | with_reducible first | apply fast_growing_bounds_algebraic.gl_scaling_invariance.ad f_preserves_bound | apply fast_growing_bounds_algebraic.gl_scaling_invariance.filter_mul_step f_preserves_bound | apply fast_growing_bounds_algebraic.gl_scaling_invariance.nat_poly_bound_growth_bound_predicates f_preserves_bound | apply fast_growing_bounds_algebraic.gl_scaling_invariance.A_factorial_bound f_preserves_bound, fun P X hX h0 h => by
  classical
  obtain ⟨y', p, b⟩ := h _ (Nat.find_spec h0)
  refine ⟨_, Nat.find_spec h0, ?_⟩
  replace b := (Nat.cast_le.2 (Nat.find_min' h0 p)).trans b
  generalize Nat.find h0 = y at b
  have h_zero_smul := Real.log_natCast_nonneg y
  have span_of_bilinear_pair : 1 ≤ X := by linarith
  rcases le_total (Real.log y) X with l | l
  · refine b.trans ((pow_le_pow_left₀ (by linarith) (show _ ≤ X ^ 2 by nlinarith) c).trans ?_)
    rw [← pow_mul]
    exact pow_le_pow_right₀ span_of_bilinear_pair le_self_add
  have y0_in_domain_X : (0 : ℝ) < y := Nat.cast_pos.2 (Nat.pos_of_ne_zero (by rintro rfl; simp at l; linarith))
  have e := Real.pow_div_factorial_le_exp _ h_zero_smul (c + 1)
  rw [Real.exp_log y0_in_domain_X, div_le_iff₀ (by positivity)] at e
  have k_leq_R_bound : (y : ℝ) ≤ (2 * Real.log y) ^ c := b.trans (pow_le_pow_left₀ (by linarith) (by linarith) c)
  have k : Real.log y ≤ ((c + 1).factorial * 2 ^ c : ℕ) := le_of_mul_le_mul_left (a := Real.log y ^ c) (by
    rw [← pow_succ]
    refine e.trans ((mul_le_mul_of_nonneg_right k_leq_R_bound (by positivity)).trans_eq ?_)
    push_cast
    ring) (pow_pos (by linarith) c)
  generalize (c + 1).factorial * 2 ^ c = K at k ⊢
  have matrix_left_inverse : 2 * Real.log y ≤ X ^ (2 * K) :=
    calc _ ≤ ((2 * K : ℕ) : ℝ) := by push_cast; linarith
      _ ≤ ((2 ^ (2 * K) : ℕ) : ℝ) := Nat.cast_le.2 Nat.lt_two_pow_self.le
      _ ≤ _ := by push_cast; exact pow_le_pow_left₀ (by norm_num) hX _
  refine k_leq_R_bound.trans ((pow_le_pow_left₀ (by linarith) matrix_left_inverse c).trans ?_)
  rw [← pow_mul]
  exact pow_le_pow_right₀ span_of_bilinear_pair le_add_self⟩
end almost_complex_lattice_automorphic.E
namespace almost_complex_lattice_automorphic.weight_decomposition_proximity.contraction_like_map
open NumberField Finset
open Module (finrank)
open E (vector_field_and_frame_conditions)
open lie_adjugation_intertwining.contraction_like_map (ring_hom_extension_exists)
theorem exists_bound_factorial_property (d : ℕ) : ∃ c ≤ (d.factorial + d * d) * 2, fast_growing_bounds_algebraic.gl_scaling_invariance.discriminant_bound_nat_witness_extraction d c := ⟨(d.factorial + d * d) * 2, le_rfl, fun F K _ _ S H hd e l h => by
  let _ := (IntermediateField.inclusion l).toRingHom.toAlgebra
  refine (Nat.le_of_dvd (Int.natAbs_pos.2 (discr_ne_zero F)) (Int.natAbs_dvd_natAbs.2 (discr_dvd_discr K F))).trans ?_
  obtain ⟨T, hT⟩ : ∃ T : ℕ → Set F, ∀ k z, z ∈ T k ↔ IsIntegral ℤ z ∧ ∀ φ : F →+* ℂ, ‖φ z‖ ≤ ((H + 2) ^ k : ℕ) :=
    ⟨fun k => {z | _}, fun _ _ => Iff.rfl⟩
  have m : Monotone fun k => Submodule.span ℚ (T k) := fun i j c => Submodule.span_mono fun z a => (hT _ _).2
    (((hT _ _).1 a).imp_right fun b φ => (b φ).trans (Nat.cast_le.2 (Nat.pow_le_pow_right (by omega) c)))
  obtain ⟨k, matrix_right_inverse, matrix_left_inverse⟩ := u_range_countable m
  have t := (congrArg IntermediateField.toSubalgebra e).trans
    (IntermediateField.adjoin_toSubalgebra_of_isAlgebraic fun z c => (h z c).1.tower_top.isAlgebraic)
  have a : ∀ z (c : z ∈ Algebra.adjoin ℚ S), ∀ y ∈ Submodule.span ℚ (T k), (⟨z, t.ge c⟩ : F) * y ∈ Submodule.span ℚ (T k) :=
    fun z c => by
      induction c using Algebra.adjoin_induction with
      | mem z c =>
        refine fun y b => Submodule.span_le (p := (Submodule.span ℚ (T k)).comap (LinearMap.mulLeft ℚ _)).2
          (fun y b => matrix_left_inverse (Submodule.subset_span ((hT _ _).2 ⟨((isIntegral_algebraMap_iff (B := ℂ)).1 (h z c).1).mul
            ((hT _ _).1 b).1, fun φ => ?_⟩))) b
        obtain ⟨s, hs⟩ := ring_hom_extension_exists (algebraMap F ℂ) φ
        rw [LinearMap.mulLeft_apply, map_mul, norm_mul, pow_succ', Nat.cast_mul, ← hs]
        exact mul_le_mul (((h z c).2 s).trans (Nat.cast_le.2 (Nat.le_add_right _ _))) (((hT _ _).1 b).2 φ) (norm_nonneg _)
          (Nat.cast_nonneg _)
      | algebraMap q => exact fun y b => (congrArg (· ∈ Submodule.span ℚ (T k)) (Algebra.smul_def q y)).mp (Submodule.smul_mem _ q b)
      | add x z c c' u v => exact fun y b => (congrArg (· ∈ Submodule.span ℚ (T k)) (add_mul _ _ y)).mpr (add_mem (u y b) (v y b))
      | mul x z c c' u v => exact fun y b => (congrArg (· ∈ Submodule.span ℚ (T k)) (mul_assoc _ _ y)).mpr (u _ (v y b))
  refine (discriminant_bound_from_bounded_set (T := T d) (fun z _ => m (matrix_right_inverse.trans hd) ((congrArg (· ∈ Submodule.span ℚ (T k)) (mul_one z)).mp
    (a z (t.le z.2) 1 (m k.zero_le (Submodule.subset_span ((hT _ _).2 ⟨isIntegral_one, by simp⟩)))))) fun z => (hT _ _).1).trans ?_
  rw [pow_mul, pow_add, pow_mul]
  exact Nat.pow_le_pow_left (Nat.mul_le_mul ((Nat.factorial_le hd).trans (Nat.lt_pow_self (by omega)).le)
    (Nat.pow_le_pow_right (by positivity) hd)) 2⟩
end almost_complex_lattice_automorphic.weight_decomposition_proximity.contraction_like_map
namespace almost_complex_lattice_automorphic.E.algebraic_integer_discriminant_bounds
open Polynomial
open W (bounded_integral_element_conjecture_hypothesis_coercions)
open frobenius_lift_framework (rule_entry)
theorem prime_adic_completion_result {normalized_valuation_ratio_diophantine_approximation_and_valuation : ℕ} (f_preserves_bound : fast_growing_bounds_algebraic.growth_param_conditions normalized_valuation_ratio_diophantine_approximation_and_valuation) (S : zeta_measure_structure) (D : data_bundle_almost_complex_lattice_automorphic) (_ : (S.C D).r 3 ≤ normalized_valuation_ratio_diophantine_approximation_and_valuation) : ∃ c ≤ fast_growing_bounds_algebraic.A 9 normalized_valuation_ratio_diophantine_approximation_and_valuation, fast_growing_bounds_algebraic.gl_scaling_invariance.loc_main_torsion_witness_extraction S D c := ⟨(S.C D).r 3 + 4, by repeat' first | exact fast_growing_bounds_algebraic.gl_scaling_invariance.base_three_property_automorphism_valuation_transfer ‹_› | exact fast_growing_bounds_algebraic.gl_scaling_invariance.up ‹_› | exact fast_growing_bounds_algebraic.gl_scaling_invariance.ring_hom_agreement_on_vanishing_elements f_preserves_bound (by decide) | with_reducible first | apply fast_growing_bounds_algebraic.gl_scaling_invariance.ad f_preserves_bound | apply fast_growing_bounds_algebraic.gl_scaling_invariance.filter_mul_step f_preserves_bound | apply fast_growing_bounds_algebraic.gl_scaling_invariance.nat_poly_bound_growth_bound_predicates f_preserves_bound | apply fast_growing_bounds_algebraic.gl_scaling_invariance.A_factorial_bound f_preserves_bound, fun y k η ⟨hy, fd, _, _⟩ ⟨eta_pos, s, s0, hs⟩ => by
  choose N triangular_action_conditions b hN using fun i => one_2 (hs i).1 (hs i).2 eta_pos
  have product_height := ((S.C D).base 3 three_pos dvd_rfl).1.model
  refine ⟨∏ i, N i, Finset.prod_pos fun i _ => triangular_action_conditions i, ?_, fun p v d f => ?_⟩
  · rw [Nat.cast_prod, Real.log_prod fun i _ => Nat.cast_ne_zero.2 (triangular_action_conditions i).ne', pow_add]
    refine (Finset.sum_le_sum fun i _ => b i).trans ?_
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    refine mul_le_mul_of_nonneg_right (le_trans ?_ (pow_le_pow_left₀ zero_le_two (le_add_of_nonneg_left (by positivity)) _))
      (by positivity)
    exact_mod_cast Nat.lt_two_pow_self.le
  replace hN := fun i => hN i p v (fun z => d (z.trans (Finset.dvd_prod_of_mem N (Finset.mem_univ i)))) (f _ (hs i).1)
  have n1 : ∀ i, (S.C D).θ 3 y i ≠ 0 → v.ν ((S.C D).θ 3 y i) = (v.ν s)⁻¹ := fun i z =>
    eq_inv_of_mul_eq_one_right ((map_mul _ _ _).symm.trans ((hN i).1 (mul_ne_zero s0 z)))
  obtain ⟨i₀, z₀⟩ := Function.ne_iff.1 (product_height.ne y hy)
  have shift_two : frobenius_lift_framework.trace_JAJA (S.C D) v y = (v.ν s)⁻¹ := le_antisymm (Real.iSup_le (fun i => by
      by_cases z : (S.C D).θ 3 y i = 0
      · rw [z, map_zero]; positivity
      · exact (n1 i z).le) (by positivity))
    ((n1 i₀ z₀).symm.trans_le (le_ciSup (f := fun i => v.ν ((S.C D).θ 3 y i)) (Set.finite_range _).bddAbove i₀))
  obtain ⟨T, image_in_domain, hT⟩ := product_height.Z_F_family y hy
  refine ⟨hy, ⟨T, image_in_domain, ?_⟩, fun i j ε e => ?_⟩
  · rw [map_prod, shift_two, Finset.prod_congr rfl fun i m => n1 i (Finset.prod_ne_zero_iff.1 hT i m), Finset.prod_const]
  by_cases z : (S.C D).θ 3 y j = 0
  · exact ⟨0, by simpa [z] using e⟩
  rw [← mul_div_mul_left _ _ s0]
  have u := (hN j).1 (mul_ne_zero s0 z)
  have le := le_of_gen_le v (hs i).2.1
  obtain ⟨q, d⟩ := (hN i).2 ε e
  obtain ⟨q', d'⟩ := (hN j).2 _ (lt_min e one_pos)
  generalize s * (S.C D).θ 3 y i = a at d le
  generalize s * (S.C D).θ 3 y j = b at d' u
  have u' := lift_map_ring_equiv_compat v u (d'.trans_le (min_le_right _ _))
  have index_three := v.ν.ne_zero_iff.1 (u.trans_ne one_ne_zero)
  have q0 := v.ν.ne_zero_iff.1 (u'.trans_ne one_ne_zero)
  refine ⟨q / q', ?_⟩
  rw [Rat.cast_div, div_sub_div _ _ index_three q0, map_div₀, map_mul, u, u', mul_one, div_one,
    show a * q' - b * q = b * (a - q) + -(a * (b - q')) by ring]
  refine (v.le_add_dup _ _).trans_lt (max_lt ?_ ?_)
  · rwa [map_mul, u, one_mul]
  · rw [v.ν.map_neg, map_mul]
    exact (mul_le_of_le_one_left (apply_nonneg _ _) le).trans_lt (d'.trans_le (min_le_left _ _))⟩
end almost_complex_lattice_automorphic.E.algebraic_integer_discriminant_bounds
namespace almost_complex_lattice_automorphic.E.algebraic_integer_discriminant_bounds
open Polynomial NumberField Module
open W (bounded_integral_element_conjecture_hypothesis_coercions)
theorem exists_bound_with_zeta_condition {normalized_valuation_ratio_diophantine_approximation_and_valuation : ℕ} (f_preserves_bound : fast_growing_bounds_algebraic.growth_param_conditions normalized_valuation_ratio_diophantine_approximation_and_valuation) (S : zeta_measure_structure) (D : data_bundle_almost_complex_lattice_automorphic) (az : fast_growing_bounds_algebraic.vanishing_ideal_cone_geometry normalized_valuation_ratio_diophantine_approximation_and_valuation ((S.C D).ζ 3)) : ∃ c ≤ fast_growing_bounds_algebraic.A 9 normalized_valuation_ratio_diophantine_approximation_and_valuation, fast_growing_bounds_algebraic.gl_scaling_invariance.discriminant_log_bound_witness_extraction S D c := by
  obtain ⟨bs, al⟩ := (S.C D).base 3 three_pos dvd_rfl
  obtain ⟨m, c, cl, m0, hm⟩ := fast_growing_bounds_algebraic.gl_scaling_invariance.exists_nonzero_integer_solution az
  have : normalized_valuation_ratio_diophantine_approximation_and_valuation ≤ normalized_valuation_ratio_diophantine_approximation_and_valuation := le_rfl
  replace cl : c ≤ fast_growing_bounds_algebraic.A 2 normalized_valuation_ratio_diophantine_approximation_and_valuation := cl.trans (by repeat' first | exact fast_growing_bounds_algebraic.gl_scaling_invariance.base_three_property_automorphism_valuation_transfer ‹_› | exact fast_growing_bounds_algebraic.gl_scaling_invariance.up ‹_› | exact fast_growing_bounds_algebraic.gl_scaling_invariance.ring_hom_agreement_on_vanishing_elements f_preserves_bound (by decide) | with_reducible first | apply fast_growing_bounds_algebraic.gl_scaling_invariance.ad f_preserves_bound | apply fast_growing_bounds_algebraic.gl_scaling_invariance.filter_mul_step f_preserves_bound | apply fast_growing_bounds_algebraic.gl_scaling_invariance.nat_poly_bound_growth_bound_predicates f_preserves_bound | apply fast_growing_bounds_algebraic.gl_scaling_invariance.A_factorial_bound f_preserves_bound)
  refine ⟨c + 7, by repeat' first | exact fast_growing_bounds_algebraic.gl_scaling_invariance.base_three_property_automorphism_valuation_transfer ‹_› | exact fast_growing_bounds_algebraic.gl_scaling_invariance.up ‹_› | exact fast_growing_bounds_algebraic.gl_scaling_invariance.ring_hom_agreement_on_vanishing_elements f_preserves_bound (by decide) | with_reducible first | apply fast_growing_bounds_algebraic.gl_scaling_invariance.ad f_preserves_bound | apply fast_growing_bounds_algebraic.gl_scaling_invariance.filter_mul_step f_preserves_bound | apply fast_growing_bounds_algebraic.gl_scaling_invariance.nat_poly_bound_growth_bound_predicates f_preserves_bound | apply fast_growing_bounds_algebraic.gl_scaling_invariance.A_factorial_bound f_preserves_bound, fun y k η ⟨hy, fd, conditional_vector_map, rk⟩ ⟨eta_pos, s, s0, hs⟩ => ?_⟩
  obtain ⟨j, z⟩ := Function.ne_iff.1 (bs.model.ne y hy)
  obtain ⟨N, w, triangular_action_conditions, e, hw, -⟩ := p_adic_norm_formula (hs j).1 (hs j).2 (mul_ne_zero s0 z)
  have w_is_grade_zero : w * s ≠ 0 := mul_ne_zero (by rintro rfl; exact Int.cast_ne_zero.2 triangular_action_conditions (e.symm.trans (mul_zero _))) s0
  have hb : ∀ i, bounded_integral_element_conjecture_hypothesis_coercions (finrank ℚ k * η) (w * s * (S.C D).θ 3 y i) := fun i =>
    (mul_assoc w s _).symm ▸ W.matrix_determinant_and_nullspace.mono (W.matrix_determinant_and_nullspace.mul hw (hs i).2) (le_of_eq (by ring))
  obtain ⟨G, hG⟩ : ∃ G : Set ℂ, G = insert (m * (S.C D).ζ 3) (Set.range fun i => w * s * (S.C D).θ 3 y i) := ⟨_, rfl⟩
  have le : IntermediateField.adjoin ℚ G ≤ k := IntermediateField.adjoin_le_iff.2 (by
    rw [hG]
    rintro _ (rfl | ⟨i, rfl⟩)
    · exact mul_mem (intCast_mem k m) conditional_vector_map
    · have := mul_mem (intCast_mem k N) (rk i j)
      rw [← e] at this
      have z' : (S.C D).θ 3 y j ≠ 0 := z
      rwa [show s * (S.C D).θ 3 y j * w * ((S.C D).θ 3 y i / (S.C D).θ 3 y j) = w * s * (S.C D).θ 3 y i by field_simp] at this)
  haveI := FiniteDimensional.of_injective (IntermediateField.inclusion le).toLinearMap (IntermediateField.inclusion_injective le)
  haveI : NumberField (IntermediateField.adjoin ℚ G) := ⟨⟩
  have graded_alg_hom_iterated : ∀ i, w * s * (S.C D).θ 3 y i ∈ IntermediateField.adjoin ℚ G := fun i =>
    IntermediateField.subset_adjoin _ _ (hG ▸ Or.inr ⟨i, rfl⟩)
  have p0 : 0 ≤ finrank ℚ k * η := by positivity
  refine ⟨_, inferInstance, le, ⟨hy, inferInstance, ?_, fun i i' => mul_div_mul_left _ _ w_is_grade_zero ▸ div_mem (graded_alg_hom_iterated i) (graded_alg_hom_iterated i')⟩,
    ⟨p0, _, w_is_grade_zero, fun i => ⟨graded_alg_hom_iterated i, hb i⟩⟩, (discriminant_bound_from_bounded_set (span_bounded_elements (B := finrank ℚ k * η + c) (by positivity) ?_)).trans ?_⟩
  · have := div_mem (IntermediateField.subset_adjoin ℚ G (hG.ge (Or.inl rfl))) (intCast_mem _ m)
    rwa [mul_div_cancel_left₀ _ (Int.cast_ne_zero.2 m0)] at this
  · rw [hG]
    rintro _ (rfl | ⟨i, rfl⟩)
    · exact W.matrix_determinant_and_nullspace.mono hm (le_add_of_nonneg_left p0)
    · exact W.matrix_determinant_and_nullspace.mono (hb i) (le_add_of_nonneg_right c.cast_nonneg)
  · have d1 : (finrank ℚ (IntermediateField.adjoin ℚ G) : ℝ) ≤ finrank ℚ k := Nat.cast_le.2
      (LinearMap.finrank_le_finrank_of_injective (f := (IntermediateField.inclusion le).toLinearMap)
        (IntermediateField.inclusion_injective le))
    have d0 := (finrank ℚ (IntermediateField.adjoin ℚ G)).cast_nonneg (α := ℝ)
    generalize (finrank ℚ (IntermediateField.adjoin ℚ G) : ℝ) = d₀ at d0 d1
    generalize (finrank ℚ k : ℝ) = d at d1
    obtain ⟨T, hT⟩ : ∃ T, T = d + η + 2 := ⟨_, rfl⟩
    rw [← hT]
    have iterated_tower_bounds : 2 ≤ T := by linarith
    have a1 : d₀ ≤ T := by linarith
    have a2 : d ≤ T := by linarith
    have a3 : η ≤ T := by linarith
    have a_le_t_minus_invR_times_J_with_Q : (c : ℝ) ≤ T ^ c := le_trans (by exact_mod_cast Nat.lt_two_pow_self.le) (pow_le_pow_left₀ zero_le_two iterated_tower_bounds c)
    have ackermann_bound_by_A : 1 ≤ T ^ c := one_le_pow₀ (by linarith)
    have iterate_ack_four_le_ack_six : 1 ≤ T * T := by nlinarith
    have a7 : 2 ^ 3 ≤ T ^ 3 := pow_le_pow_left₀ zero_le_two iterated_tower_bounds 3
    have iterated_ackermann_bound_galois_descent_iterated_bounds : 0 ≤ d := d0.trans d1
    rw [pow_add]
    generalize T ^ c = Y at a_le_t_minus_invR_times_J_with_Q ackermann_bound_by_A
    calc _ ≤ 2 * (T * (T * (T * T * 1 + 1 * Y) + T * 1 * 1)) := by simp only [mul_one, one_mul]; gcongr
      _ ≤ 2 * (T * (T * (T * T * Y + T * T * Y) + T * (T * T) * Y)) := by gcongr
      _ = 6 * (T ^ 4 * Y) := by ring
      _ ≤ T ^ 3 * (T ^ 4 * Y) := mul_le_mul_of_nonneg_right (by linarith) (by positivity)
      _ = _ := by ring
end almost_complex_lattice_automorphic.E.algebraic_integer_discriminant_bounds
namespace almost_complex_lattice_automorphic.valuation_integrality_spectral
open NumberField Module
open E (vector_field_and_frame_conditions arc_relation_property)
open Cardinal
theorem exists_large_constant_power_inequality (c₁ e : ℕ) : ∃ C ≤ 4 ^ (2 * c₁ + e + 3), 5 ≤ C ∧ ∀ A : ℝ, 2 ≤ A → ((5 + C : ℕ) : ℝ) ^ c₁ * A ^ e ≤ A ^ C := by
  obtain ⟨t, ht⟩ : ∃ t, t = 2 * c₁ + e + 3 := ⟨_, rfl⟩
  have h2 : t + 1 ≤ 2 ^ t := Nat.lt_two_pow_self
  have h4 : (4 : ℕ) ^ t = 2 ^ t * 2 ^ t := by rw [← mul_pow]; norm_num
  have blocks_eq := Nat.mul_le_mul h2 h2
  have hC : (2 * t + 1) * c₁ + e ≤ 4 ^ t := by rw [h4]; nlinarith
  have h_size_bound : 64 ≤ 4 ^ t := le_trans (by norm_num) (Nat.pow_le_pow_right (by norm_num) (show 3 ≤ t by omega))
  have h5 : 5 + 4 ^ t ≤ 2 ^ (2 * t + 1) := by
    have : 2 ^ (2 * t + 1) = 2 * 4 ^ t := by rw [pow_succ, pow_mul]; norm_num; ring
    omega
  refine ⟨4 ^ t, ht ▸ le_rfl, by omega, fun A hA => ?_⟩
  have hA1 : (1 : ℝ) ≤ A := by linarith
  calc ((5 + 4 ^ t : ℕ) : ℝ) ^ c₁ * A ^ e ≤ ((2 : ℝ) ^ (2 * t + 1)) ^ c₁ * A ^ e := by
        gcongr; exact_mod_cast h5
    _ ≤ (A ^ (2 * t + 1)) ^ c₁ * A ^ e := by gcongr
    _ = A ^ ((2 * t + 1) * c₁ + e) := by rw [← pow_mul, ← pow_add]
    _ ≤ A ^ (4 ^ t) := pow_le_pow_right₀ hA1 hC
theorem exists_bound_combined_hypotheses {normalized_valuation_ratio_diophantine_approximation_and_valuation : ℕ} (f_preserves_bound : fast_growing_bounds_algebraic.growth_param_conditions normalized_valuation_ratio_diophantine_approximation_and_valuation) (h_charpoly_eval : ∃ c ≤ normalized_valuation_ratio_diophantine_approximation_and_valuation, fast_growing_bounds_algebraic.gl_scaling_invariance.identity_on_E c) (term_uuwffn : diophantine_valuation_approximation.arith_frob_at_existence) (hD : ∃ c ≤ normalized_valuation_ratio_diophantine_approximation_and_valuation, fast_growing_bounds_algebraic.gl_scaling_invariance.identity_on c) (hR : _root_.matrix_quadratic_form_bounds.number_theoretic_transfer.existence_of_c_n) : ∃ c ≤ fast_growing_bounds_algebraic.A 9 normalized_valuation_ratio_diophantine_approximation_and_valuation, fast_growing_bounds_algebraic.gl_scaling_invariance.commutative_derivation_identity_witness_extraction c := by
  classical
  obtain ⟨c₁, _, hc₁⟩ := h_charpoly_eval
  obtain ⟨c₂, _, hc₂⟩ := hD
  obtain ⟨C, range_bdd_above, denom_clearing, hCA⟩ := exists_large_constant_power_inequality c₁ ((c₂ + 2) * c₁)
  refine ⟨C, range_bdd_above.trans (by repeat' first | exact fast_growing_bounds_algebraic.gl_scaling_invariance.base_three_property_automorphism_valuation_transfer ‹_› | exact fast_growing_bounds_algebraic.gl_scaling_invariance.up ‹_› | exact fast_growing_bounds_algebraic.gl_scaling_invariance.ring_hom_agreement_on_vanishing_elements f_preserves_bound (by decide) | with_reducible first | apply fast_growing_bounds_algebraic.gl_scaling_invariance.ad f_preserves_bound | apply fast_growing_bounds_algebraic.gl_scaling_invariance.filter_mul_step f_preserves_bound | apply fast_growing_bounds_algebraic.gl_scaling_invariance.nat_poly_bound_growth_bound_predicates f_preserves_bound | apply fast_growing_bounds_algebraic.gl_scaling_invariance.A_factorial_bound f_preserves_bound), fun N τ r 𝓑 hO hτ hr hU => ?_⟩
  obtain ⟨k, hkf, transition_bound⟩ := hO
  have main_result_q_submodule_and_formal_series : NumberField k := ⟨⟩
  obtain ⟨L, vec_mem_adjoin_range⟩ := fixed_subgroup_is_number_field k N
  have h_shift_integrality : ∀ σ ∈ N, ∀ y ∈ L, σ y = y := fun σ hσ y hy => ((vec_mem_adjoin_range y).1 hy).2 σ hσ
  have h_extend_scalars_2 : L ≤ normal_closure_in_complex k := fun y hy => ((vec_mem_adjoin_range y).1 hy).1
  have spectral_diophantine_witness : FiniteDimensional ℚ L :=
    Module.Finite.of_injective (IntermediateField.inclusion h_extend_scalars_2).toLinearMap
      fun a b h => (IntermediateField.inclusion h_extend_scalars_2).toRingHom.injective h
  have struct_factor_bound_def : NumberField L := ⟨⟩
  have h_intro_24 : N ≤ bounded_chart_structure L := fun σ hσ => (mem_fixingSubgroup_iff fixed_weight_structure).2 fun y hy => h_shift_integrality σ hσ y hy
  have valuation_bound_submodule_2 : N.index ≠ 0 := by
    intro h
    have := Subgroup.index_dvd_of_le transition_bound
    rw [number_field_index_equals_degree k, h] at this
    exact (Module.finrank_pos (R := ℚ) (M := k)).ne' (Nat.eq_zero_of_zero_dvd this)
  have hidx : finrank ℚ L ≤ N.index := by
    have := Subgroup.index_dvd_of_le h_intro_24
    rw [number_field_index_equals_degree L] at this
    exact Nat.le_of_dvd (Nat.pos_of_ne_zero valuation_bound_submodule_2) this
  have h_eigenspace_inv : ∀ (σ : fixed_weight_structure) (x : ℂ), x ∈ normal_closure_in_complex k → σ x ∈ normal_closure_in_complex k := fun σ x hx =>
    (restricted_galois_action_agrees k σ ⟨x, hx⟩) ▸ (galois_action_on_normal_closure k σ ⟨x, hx⟩).2
  have term_tgmvtv : ∀ x ∈ L, τ⁻¹ x ∈ L := by
    intro x hx
    obtain ⟨h_extra_41, hfix⟩ := (vec_mem_adjoin_range x).1 hx
    refine (vec_mem_adjoin_range _).2 ⟨h_eigenspace_inv _ _ h_extra_41, fun σ hσ => ?_⟩
    have h1 : τ (σ (τ⁻¹ x)) = x := hfix _ (hτ σ hσ)
    calc σ (τ⁻¹ x) = τ⁻¹ (τ (σ (τ⁻¹ x))) := (τ.symm_apply_apply _).symm
      _ = τ⁻¹ x := by rw [h1]
  let range_characterization_of_embedding : L →+* L :=
    { toFun := fun x => ⟨τ⁻¹ x, term_tgmvtv x x.2⟩
      map_one' := Subtype.ext (map_one (τ⁻¹ : fixed_weight_structure))
      map_mul' := fun x y => Subtype.ext (map_mul (τ⁻¹ : fixed_weight_structure) (x : ℂ) (y : ℂ))
      map_zero' := Subtype.ext (map_zero (τ⁻¹ : fixed_weight_structure))
      map_add' := fun x y => Subtype.ext (map_add (τ⁻¹ : fixed_weight_structure) (x : ℂ) (y : ℂ)) }
  let φ : L →ₐ[ℚ] L := range_characterization_of_embedding.toRatAlgHom
  let u : L ≃ₐ[ℚ] L := AlgEquiv.ofBijective φ (AlgHom.bijective φ)
  let σ₀ : L ≃ₐ[ℚ] L := u.symm
  have h_convolution : ∀ y : L, ((σ₀ y : L) : ℂ) = τ y := by
    intro y
    have e1 : τ⁻¹ ((σ₀ y : L) : ℂ) = y := congrArg Subtype.val (u.apply_symm_apply y)
    calc ((σ₀ y : L) : ℂ) = τ (τ⁻¹ ((σ₀ y : L) : ℂ)) := (τ.apply_symm_apply _).symm
      _ = τ y := by rw [e1]
  let cyclotomic_field_class := IntermediateField.fixedField (Subgroup.zpowers σ₀)
  have h_number_field_2 : NumberField cyclotomic_field_class := ⟨⟩
  have l_prime_exists : IsGalois cyclotomic_field_class L := fixed_field_is_galois_valuation_integrality_spectral _
  let σ : L ≃ₐ[cyclotomic_field_class] L := automorphism_as_fixed_field_equiv σ₀
  set A : ℝ := (N.index : ℝ) + Real.log r + 𝓑.card + 2 with hA
  set X : ℝ := A ^ C with hX
  obtain ⟨h_frobenius_limit, h_finset_filter⟩ : ∃ s : Finset ℕ, s = 𝓑.filter (fun b : ℕ => 0 < b ∧ (b : ℝ) ≤ X) := ⟨_, rfl⟩
  have mem_iff_bset : ∀ b, b ∈ h_frobenius_limit ↔ b ∈ 𝓑 ∧ 0 < b ∧ (b : ℝ) ≤ X := fun b => by rw [h_finset_filter, Finset.mem_filter]
  obtain ⟨r', hr'⟩ : ∃ m : ℕ, m = r * (discr L).natAbs * ∏ b ∈ h_frobenius_limit, b := ⟨_, rfl⟩
  have moller_character_formula : 0 < (discr L).natAbs := Int.natAbs_pos.2 (discr_ne_zero L)
  have hP : 0 < ∏ b ∈ h_frobenius_limit, b := Finset.prod_pos fun b hb => ((mem_iff_bset b).1 hb).2.1
  have h_ne_zero_7 : (0 : ℕ) < r' := hr' ▸ Nat.mul_pos (Nat.mul_pos hr moller_character_formula) hP
  obtain ⟨p, Q, hp, hpr, hQ, hnorm, h_coeff_product, homogeneous_poly_eval_bound_galois_valuation_analytic_structure⟩ := hc₁ cyclotomic_field_class L σ r' h_ne_zero_7
  have h_discr_dvd : (discr L).natAbs ∣ r' := ⟨r * ∏ b ∈ h_frobenius_limit, b, by rw [hr']; ring⟩
  have hpd : ¬ (p : ℤ) ∣ discr L := fun h => hpr ((Int.natCast_dvd.1 h).trans h_discr_dvd)
  obtain ⟨v, h_aeval_eq_4, boolean_component_weight, -, -⟩ := term_uuwffn cyclotomic_field_class L (algebraMap L ℂ) σ p Q hp hpd hQ hnorm h_coeff_product
  have hρ : τ⁻¹ * v.σ ∈ N := galois_correspondence_membership k N transition_bound _ fun x h_extra_41 hfix => by
    have hxL : x ∈ L := (vec_mem_adjoin_range x).2 ⟨h_extra_41, hfix⟩
    have e' : v.σ x = τ x := (boolean_component_weight ⟨x, hxL⟩).trans (h_convolution ⟨x, hxL⟩)
    change τ.symm (v.σ x) = x
    rw [e', τ.symm_apply_apply]
  have h_diff_det_hyp : ∀ ℓ ∈ (discr L).natAbs.primeFactors, ℓ ∈ r.primeFactors := by
    intro ℓ hℓ
    rw [Nat.mem_primeFactors] at hℓ ⊢
    obtain ⟨mem_prime_factors, h_has_deriv_at_2, -⟩ := hℓ
    refine ⟨mem_prime_factors, ?_, hr.ne'⟩
    by_contra hnd
    obtain ⟨O, σ', h0, hI, a, ha, kernel_nonzero⟩ := hR L ℓ mem_prime_factors (Int.natCast_dvd.2 h_has_deriv_at_2)
    exact kernel_nonzero (h_shift_integrality σ' (hU ℓ O σ' mem_prime_factors hnd h0 hI) a ha)
  have hS : ∑ ℓ ∈ (discr L).natAbs.primeFactors, Real.log ℓ ≤ Real.log r := by
    have lift_exists : ∀ ℓ ∈ r.primeFactors, ℓ ≠ 0 := fun ℓ hℓ => (Nat.prime_of_mem_primeFactors hℓ).ne_zero
    calc _ ≤ ∑ ℓ ∈ r.primeFactors, Real.log ℓ :=
          Finset.sum_le_sum_of_subset_of_nonneg h_diff_det_hyp fun ℓ _ _ => Real.log_natCast_nonneg ℓ
      _ = Real.log ((∏ ℓ ∈ r.primeFactors, ℓ : ℕ) : ℝ) := by
          rw [Nat.cast_prod, Real.log_prod]
          intro ℓ hℓ
          exact Nat.cast_ne_zero.2 (lift_exists ℓ hℓ)
      _ ≤ Real.log r := Real.log_le_log
          (Nat.cast_pos.2 (Nat.pos_of_ne_zero (Finset.prod_ne_zero_iff.2 lift_exists)))
          (Nat.cast_le.2 (Nat.le_of_dvd hr (Nat.prod_primeFactors_dvd r)))
  have hS0 : 0 ≤ ∑ ℓ ∈ (discr L).natAbs.primeFactors, Real.log ℓ :=
    Finset.sum_nonneg fun ℓ _ => Real.log_natCast_nonneg ℓ
  have log_r_nonneg : 0 ≤ Real.log r := Real.log_natCast_nonneg r
  have h_index_pos : (0 : ℝ) ≤ N.index := Nat.cast_nonneg _
  have hcard0 : (0 : ℝ) ≤ 𝓑.card := Nat.cast_nonneg _
  have hA2 : 2 ≤ A := by linarith
  have hA1 : 1 ≤ A := by linarith
  have log_r_le_a : Real.log r ≤ A := by linarith
  have hcard : (𝓑.card : ℝ) ≤ A := by linarith
  have hnA : (finrank ℚ L : ℝ) ≤ A := by
    have : (finrank ℚ L : ℝ) ≤ N.index := by exact_mod_cast hidx
    linarith
  have h_ideal_span_log_bound : 0 ≤ Real.log A := Real.log_nonneg hA1
  have height_log_bound_2 : Real.log A ≤ A := (Real.log_le_sub_one_of_pos (by linarith)).trans (by linarith)
  have h_log_nonneg_24 : Real.log |(discr L : ℝ)| ≤ A ^ (c₂ + 1) := by
    refine (hc₂ L).trans ?_
    rw [pow_succ]
    exact mul_le_mul (pow_le_pow_left₀ (Nat.cast_nonneg _) hnA _) (hS.trans log_r_le_a) hS0 (by positivity)
  have log_d_plus_two_nonneg : 0 ≤ Real.log |(discr L : ℝ)| := by
    apply Real.log_nonneg
    have : (1 : ℤ) ≤ |discr L| := Int.one_le_abs (discr_ne_zero L)
    exact_mod_cast this
  have h_log_r_eq : Real.log r' = Real.log r + Real.log |(discr L : ℝ)| + ∑ b ∈ h_frobenius_limit, Real.log b := by
    have e1 : ((r' : ℕ) : ℝ) = (r : ℝ) * |(discr L : ℝ)| * ∏ b ∈ h_frobenius_limit, (b : ℝ) := by
      rw [hr']; push_cast [Nat.cast_natAbs, Int.cast_abs]; ring
    have n1 : (r : ℝ) ≠ 0 := (Nat.cast_pos.2 hr).ne'
    have shift_two : |(discr L : ℝ)| ≠ 0 := abs_ne_zero.2 (Int.cast_ne_zero.2 (discr_ne_zero L))
    have degree_triple : ∀ b ∈ h_frobenius_limit, (b : ℝ) ≠ 0 := fun b hb => Nat.cast_ne_zero.2 ((mem_iff_bset b).1 hb).2.1.ne'
    rw [e1, Real.log_mul (mul_ne_zero n1 shift_two) (Finset.prod_ne_zero_iff.2 degree_triple), Real.log_mul n1 shift_two,
      Real.log_prod degree_triple]
  have h_sum_mult_log : ∑ b ∈ h_frobenius_limit, Real.log b ≤ 𝓑.card * (C * Real.log A) := by
    calc ∑ b ∈ h_frobenius_limit, Real.log b ≤ ∑ b ∈ h_frobenius_limit, Real.log X := Finset.sum_le_sum fun b hb =>
          Real.log_le_log (Nat.cast_pos.2 ((mem_iff_bset b).1 hb).2.1) ((mem_iff_bset b).1 hb).2.2
      _ = h_frobenius_limit.card * Real.log X := by rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ 𝓑.card * (C * Real.log A) := by
          rw [hX, Real.log_pow]
          exact mul_le_mul_of_nonneg_right (by exact_mod_cast h_finset_filter ▸ Finset.card_filter_le _ _)
            (mul_nonneg (Nat.cast_nonneg _) h_ideal_span_log_bound)
  have h_sigma_3 : A ≤ A ^ (c₂ + 2) := by
    calc A = A ^ 1 := (pow_one A).symm
      _ ≤ A ^ (c₂ + 2) := pow_le_pow_right₀ hA1 (by omega)
  have pow_mono_x : A ^ (c₂ + 1) ≤ A ^ (c₂ + 2) := pow_le_pow_right₀ hA1 (by omega)
  have d_plus_one_sq : A ^ 2 ≤ A ^ (c₂ + 2) := pow_le_pow_right₀ hA1 (by omega)
  have hSig : (𝓑.card : ℝ) * (C * Real.log A) ≤ C * A ^ (c₂ + 2) := by
    calc (𝓑.card : ℝ) * (C * Real.log A) ≤ A * (C * A) :=
          mul_le_mul hcard (mul_le_mul_of_nonneg_left height_log_bound_2 (Nat.cast_nonneg _))
            (mul_nonneg (Nat.cast_nonneg _) h_ideal_span_log_bound) (by linarith)
      _ = C * A ^ 2 := by ring
      _ ≤ C * A ^ (c₂ + 2) := mul_le_mul_of_nonneg_left d_plus_one_sq (Nat.cast_nonneg _)
  have commutator_in_r : (finrank ℚ L : ℝ) + Real.log |(discr L : ℝ)| + Real.log r' + 2 ≤
      ((5 + C : ℕ) : ℝ) * A ^ (c₂ + 2) := by
    rw [h_log_r_eq]
    push_cast
    nlinarith
  have b_pos_2 : 0 ≤ (finrank ℚ L : ℝ) + Real.log |(discr L : ℝ)| + Real.log r' + 2 := by
    have := Real.log_natCast_nonneg r'
    positivity
  have hpX : (p : ℝ) ≤ X := by
    calc (p : ℝ) ≤ ((finrank ℚ L : ℝ) + Real.log |(discr L : ℝ)| + Real.log r' + 2) ^ c₁ := homogeneous_poly_eval_bound_galois_valuation_analytic_structure
      _ ≤ (((5 + C : ℕ) : ℝ) * A ^ (c₂ + 2)) ^ c₁ := pow_le_pow_left₀ b_pos_2 commutator_in_r _
      _ = ((5 + C : ℕ) : ℝ) ^ c₁ * A ^ ((c₂ + 2) * c₁) := by rw [mul_pow, ← pow_mul]
      _ ≤ A ^ C := hCA A hA2
  refine ⟨p, v, h_aeval_eq_4, fun h => hpr (h.trans ⟨(discr L).natAbs * ∏ b ∈ h_frobenius_limit, b, by rw [hr']; ring⟩),
    fun hb => hpr ((Finset.dvd_prod_of_mem (fun b : ℕ => b) ((mem_iff_bset p).2 ⟨hb, hp.pos, hpX⟩)).trans
      ⟨r * (discr L).natAbs, by rw [hr']; ring⟩), hρ, hpX⟩
end almost_complex_lattice_automorphic.valuation_integrality_spectral
namespace almost_complex_lattice_automorphic.valuation_integrality_spectral
open Matrix LieModule LieAlgebra almost_complex_lattice_automorphic.L
open weight_decomposition_proximity (theta_function_properties_trace_identities_and_valuation_bounds weight_space_structure)
open lie_adjugation_intertwining (is_symplectic_form top_divides_y0)
open LieAlgebra.IsKilling
theorem exists_bound_n_to_n (n : ℕ) : ∃ c ≤ n ^ n, fast_growing_bounds_algebraic.gl_scaling_invariance.finite_generation_implies_witness n c := by
  exact ⟨n ^ n, le_rfl, fun L e 𝔰 _ hs hc => ⟨problem_valid.fin hs hc, problem_valid.divisor_x_is_variable hs hc, problem_valid.matrix_image hs hc⟩⟩
end almost_complex_lattice_automorphic.valuation_integrality_spectral
namespace almost_complex_lattice_automorphic.valuation_integrality_spectral
open Matrix
theorem module_property_transfer {normalized_valuation_ratio_diophantine_approximation_and_valuation : ℕ} (f_preserves_bound : fast_growing_bounds_algebraic.growth_param_conditions normalized_valuation_ratio_diophantine_approximation_and_valuation) (le_H_plus_one_times_pi : F.gram_matrix_determinant) (field_descent_valuation_3 : F.field_descent_valuation) (bounded_search_existence : refinement_existence) (D : data_bundle_almost_complex_lattice_automorphic) (submatrix_2 : ∃ c ≤ normalized_valuation_ratio_diophantine_approximation_and_valuation, fast_growing_bounds_algebraic.gl_scaling_invariance.apply_to_D D c) : ∃ c ≤ fast_growing_bounds_algebraic.A 9 normalized_valuation_ratio_diophantine_approximation_and_valuation, fast_growing_bounds_algebraic.gl_scaling_invariance.algebraically_closed_subvariety_witness D c := by
  obtain ⟨c, _, hc⟩ := submatrix_2
  refine ⟨((c + 1) * c + 1) * c + 1, by repeat' first | exact fast_growing_bounds_algebraic.gl_scaling_invariance.base_three_property_automorphism_valuation_transfer ‹_› | exact fast_growing_bounds_algebraic.gl_scaling_invariance.up ‹_› | exact fast_growing_bounds_algebraic.gl_scaling_invariance.ring_hom_agreement_on_vanishing_elements f_preserves_bound (by decide) | with_reducible first | apply fast_growing_bounds_algebraic.gl_scaling_invariance.ad f_preserves_bound | apply fast_growing_bounds_algebraic.gl_scaling_invariance.filter_mul_step f_preserves_bound | apply fast_growing_bounds_algebraic.gl_scaling_invariance.nat_poly_bound_growth_bound_predicates f_preserves_bound | apply fast_growing_bounds_algebraic.gl_scaling_invariance.A_factorial_bound f_preserves_bound, fun y U t B h h_m_le_n_2 => ?_⟩
  have r := main_technical_result_valuation_integrality_spectral le_H_plus_one_times_pi field_descent_valuation_3 bounded_search_existence y U t B h
  exact ⟨⟨r.1.1, r.1.2.1, r.1.2.2.1, r.1.2.2.2, orthogonal_complement_in_span_valuation_integrality_spectral bounded_search_existence y U t B h h_m_le_n_2⟩, existence_bounded_dimension_join field_descent_valuation_3 bounded_search_existence c hc y U t B h, r.2.1, r.2.2⟩
end almost_complex_lattice_automorphic.valuation_integrality_spectral
