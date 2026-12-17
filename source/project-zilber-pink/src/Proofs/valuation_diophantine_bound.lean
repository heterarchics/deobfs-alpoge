import Proofs.valuation_approximation_ratio
set_option autoImplicit false
noncomputable section
namespace almost_complex_lattice_automorphic.transfer_data_structure_lie_adjugation_intertwining.is_symplectic_form
open Matrix almost_complex_lattice_automorphic.filtration_structure_module_map_teichmuller_2 almost_complex_lattice_automorphic.filtration_structure_module_map_teichmuller_2.K almost_complex_lattice_automorphic.transfer_data_structure_lie_adjugation_intertwining.Q Filter Topology
open frobenius_lift_framework (rule_entry trace_JAJA)
open matrix_degree_bounded (multiplier_structure transpose_2 le_pow_base_bound)
open W (bounded_integral_element_conjecture_hypothesis_coercions paired_relation_structure theta_functoriality structure_ambient_group_axioms)
open schwarz_vanishing_approximation.Q (le_pointwise_from_family valuation_bound_from_le schmidt_subspace_bound_quadratic_form_packing_bounds)
variable {D : data_bundle_almost_complex_lattice_automorphic} {p N : ℕ} {α : sq_matrix D.n ℚ}

theorem valuation_inequality_from_polynomial_relation (v : rule_entry p) {A κ κ' : Type} [Fintype κ] [Fintype κ'] {X : Set A} {B : ℝ} {d : ℂ} {w w' : ℕ} {a : A → κ → ℂ} {b : A → κ' → ℂ}
    (h : ∀ i, structure_ambient_group_axioms X B w' (fun y => d * a y i ^ w) b) (w_is_grade_zero : 0 < w) (w_of_EE_identity : 0 < w') {y} (m : y ∈ X) :
    v.ν d * (⨆ i, v.ν (a y i)) ^ w ≤ (⨆ i, v.ν (b y i)) ^ w' := by
  have n := pow_nonneg (_root_.Real.iSup_nonneg fun i => v.ν.nonneg (b y i)) w'
  cases isEmpty_or_nonempty κ
  · rwa [_root_.Real.iSup_of_isEmpty, zero_pow w_is_grade_zero.ne', mul_zero]
  obtain ⟨i, e⟩ := exists_eq_ciSup_of_finite (f := fun i => v.ν (a y i))
  rw [← e, ← map_pow, ← map_mul]
  by_cases z : b y = 0
  · obtain ⟨P, -, -, r, l⟩ := h i
    have := l (.refl ℂ) _ _ (r y m)
    rw [z, norm_zero, zero_pow w_of_EE_identity.ne', mul_zero] at this
    rwa [show d * a y i ^ w = 0 from norm_le_zero_iff.1 this, map_zero]
  · exact valuation_bound_from_le v (le_pointwise_from_family (h i) m) z
theorem valuation_scalar_mul_sup (v : rule_entry p) {κ : Type} (s : ℂ) (z : κ → ℂ) : ⨆ i, v.ν ((s • z) i) = v.ν s * ⨆ i, v.ν (z i) := by
  simp only [Pi.smul_apply, smul_eq_mul, map_mul, _root_.Real.mul_iSup_of_nonneg (v.ν.nonneg s)]
theorem quarter_min (h : multiplier_structure D D N α) : theta_functoriality D D α N ((transpose_relation D.L ℤ).det.natAbs + 3) ∧ ∀ i j, (α i j).den ∣ N := by
  have d : ∀ i j, (α i j).den ∣ N := fun i j => by
    have := Rat.den_dvd (N * α i j).num N
    rwa [Rat.divInt_eq_div, (Rat.den_eq_one_iff _).1 (den_one_iff_int_mul.2 (iff_integral_extension_automorphism.1 h).2.2.2.2.1 i j), Int.cast_natCast,
      mul_div_cancel_left₀ _ (Nat.cast_ne_zero.2 h.1.ne'), Int.natCast_dvd_natCast] at this
  exact ⟨⟨⟨N, h.1, le_rfl, d⟩, (scaled_hom_implies_lattice_hom h).1, h.2.1.1, h.2.1.2, by push_cast; omega, fun v _ => Submodule.subset_span
    ⟨1, α⁻¹ *ᵥ v, fun _ => (one_mul _).trans (mul_one _).symm, by rw [one_mulVec, mulVec_mulVec, right_inv_2 h, one_mulVec]⟩⟩, d⟩
theorem nat_poly_bound_growth_bound_predicates {t : ℝ} (h : 2 ≤ t) (a b c : ℕ) : b * (t + a) ^ c ≤ t ^ (b + (a + 1) * c) := by
  have k : ∀ a : ℕ, (a : ℝ) + 1 ≤ t ^ a := fun a => by
    linarith [one_add_mul_sub_le_pow (show -1 ≤ t by linarith) a, le_mul_of_one_le_right a.cast_nonneg (show 1 ≤ t - 1 by linarith)]
  rw [pow_add, pow_mul]
  refine mul_le_mul (by linarith [k b]) (pow_le_pow_left₀ (by positivity) ?_ c) (by positivity) (by positivity)
  rw [pow_succ]
  nlinarith [k a, a.cast_nonneg (α := ℝ)]
theorem twisted_gl_map (v : rule_entry p) (σ : ℂ ≃+* ℂ) : ∃ v' : rule_entry p, ∀ a, v'.ν a = v.ν (σ a) :=
  ⟨⟨v.ν.comp (f := σ.toRingHom) σ.injective, σ.trans (v.σ.trans σ.symm), fun a b => (congrArg v.ν (map_add σ a b)).trans_le (v.le_add_dup _ _),
    ⟨v.hp.1, (congrArg v.ν (map_natCast σ p)).trans v.hp.2⟩, fun a => ⟨(congrArg v.ν (σ.apply_symm_apply _)).trans (v.fr _).1, fun h =>
      (congrArg v.ν (show σ (σ.symm (v.σ (σ a)) - a ^ p) = _ by rw [map_sub, map_pow, σ.apply_symm_apply]; rfl)).trans_lt ((v.fr _).2 h)⟩⟩,
    fun _ => rfl⟩

theorem conjugate_height_bound (aut : matrix_quadratic_form_bounds.F.structural_axioms) (property_N : matrix_quadratic_form_bounds.F.countable_subfield_galois_property_irreducible_component_dimension_3) (field_special_element_in_closure : F.special_element_in_closure) (combined_symplectic_specialization_result : F.product_ideal_membership_ideal_membership_bounds) (cn : matrix_entrywise_analytic_complex_structure_analytic_matrices.image_density_property) (sl : transfer_structure_congruence.SL) (f_preserves_bound : smoothness_elimination_density.m_def_5) (epsilon_M : schwarz_vanishing_approximation.prop_step_bound_20_to_9) :
    algebraic_element_prop := fun S coefficient_true_branch nm' fn cr fiber_norm_scaling D ite_choice eventually_bounded_equiv => by
  have cs := cr D ite_choice eventually_bounded_equiv
  obtain ⟨c, r, z, coefficient_true_branch⟩ := coefficient_true_branch D cs D.n
  obtain ⟨_, _, _, _, _, _, _, _, exists_decomposition⟩ := cs
  have bound_iterated := (quarter_min (norm_one_is_unit (D := D) (Nat.succ_pos ((transpose_relation D.L ℤ).det.natAbs + 2)))).1
  obtain ⟨⟨w₀, em, span_inclusion⟩, -, t⟩ := coefficient_true_branch D 1 _ 3 exists_decomposition.cut.exists_decomposition.1 le_rfl bound_iterated three_pos dvd_rfl (Nat.le_add_left _ _)
  obtain ⟨w, w', w_is_grade_zero, w_of_EE_identity, -, t⟩ := t D 1 3 exists_decomposition.cut.exists_decomposition.1 bound_iterated three_pos dvd_rfl (Nat.le_add_left _ _)
  obtain ⟨ρ, d₀, k', B₀, product_triple_homomorphism, d0, kappa_injective, u1, double_submodule_via_product⟩ := epsilon_M D _ _ w₀ _ _ (integrality_transfer_through_injective_map property_N field_special_element_in_closure combined_symplectic_specialization_result _) em span_inclusion
  replace span_inclusion := span_inclusion.1
  clear em coefficient_true_branch
  generalize S.C D = C at *
  obtain ⟨k, wt⟩ := (C.base 3 three_pos dvd_rfl).1.full
  obtain ⟨ζ, integer_matrix_one, total_scale⟩ := trace_nonneg_from_posdef cn fn nm' (coordinate_projection_preserves_bound wt)
  haveI : FiniteDimensional ℚ (IntermediateField.adjoin ℚ {ζ, C.ζ 3}) := IntermediateField.finiteDimensional_adjoin (by
    rintro _ (rfl | rfl)
    exacts [integer_matrix_one.isIntegral, (C.base 3 three_pos dvd_rfl).2.isIntegral])
  generalize hn : Module.finrank ℚ (IntermediateField.adjoin ℚ {ζ, C.ζ 3}) = n
  refine ⟨2 * k' * (n + 1) + d₀ + 2 + ((transpose_relation D.L ℤ).det.natAbs + 3 + 1) * c, fun p _ v j l => ⟨k, coordinate_projection_preserves_bound wt, fun β h y m y' m' => ?_⟩⟩
  obtain ⟨d, d1, d2, t⟩ := t _ h.1
  have two_pow_le_ack_three : (3 : ℝ) ≤ p := by exact_mod_cast (by omega : 3 ≤ p)
  have num := nat_poly_bound_growth_bound_predicates (t := j * p + 2) (le_add_of_nonneg_left (by positivity)) ((transpose_relation D.L ℤ).det.natAbs + 3) (2 * k' * (n + 1) + d₀ + 2) c
  have hB : (((transpose_relation D.L ℤ).det.natAbs + 3 : ℕ) + _root_.Real.log (p ^ j : ℕ) + 2) ^ c ≤ ((j * p + 2 : ℝ) + ((transpose_relation D.L ℤ).det.natAbs + 3 : ℕ)) ^ c :=
    pow_le_pow_left₀ (add_nonneg (add_nonneg (Nat.cast_nonneg _) (_root_.Real.log_natCast_nonneg _)) zero_le_two) (by
      rw [Nat.cast_pow, _root_.Real.log_pow]
      linarith [mul_le_mul_of_nonneg_left (_root_.Real.log_le_self p.cast_nonneg) (j.cast_nonneg (α := ℝ))]) c
  have germ_valuation_axioms : 1 ≤ ((j * p + 2 : ℝ) + ((transpose_relation D.L ℤ).det.natAbs + 3 : ℕ)) ^ c :=
    one_le_pow₀ (le_add_of_le_of_nonneg (le_add_of_nonneg_of_le (by positivity) one_le_two) (Nat.cast_nonneg _))
  replace d2 := W.matrix_determinant_and_nullspace.mono d2 hB
  generalize ((j * p + 2 : ℝ) + _) ^ c = B at num d2 germ_valuation_axioms
  obtain ⟨σ, s1, s2⟩ : ∃ σ : ℂ ≃+* ℂ, (∀ x ∈ IntermediateField.adjoin ℚ {ζ, C.ζ 3}, σ x = x) ∧ _root_.Real.exp (-(n * B + 1)) < v.ν (σ d) := by
    by_contra q
    have := schmidt_subspace_bound_quadratic_form_packing_bounds aut _ v d1 d2 fun σ a => not_lt.1 fun b => q ⟨σ, a, b⟩
    rw [hn] at this; linarith
  obtain ⟨v', boolean_component_weight⟩ := twisted_gl_map v σ
  obtain ⟨α, a, top_level_sigma_equals_base⟩ := total_scale σ.symm _ β (σ.symm_apply_eq.2 (s1 _ (IntermediateField.subset_adjoin _ _ (.inl rfl))).symm)
    (σ.symm_apply_eq.2 (s1 _ (IntermediateField.subset_adjoin _ _ (.inr rfl))).symm) h
  obtain ⟨x, q, e⟩ := top_level_sigma_equals_base y m
  obtain ⟨x', q', e'⟩ := top_level_sigma_equals_base y' m'
  obtain ⟨J, left_kernel_of_one_minus_eps, t1, t2⟩ := t α (quarter_min a).1 (quarter_min a).2
  obtain ⟨A, hA⟩ := extract_witness_from_existential_bounded_field_degree_framework (v := v') cn sl fiber_norm_scaling wt a
  have integer_matrix_norm_bound : ∀ x ∈ D.X, trace_JAJA C v' x ^ w₀ = (v'.ν ρ * ⨆ i, v'.ν (z D 3 x i)) ^ k' := fun x q => by
    have i_two_ge_one := valuation_inequality_from_polynomial_relation v' u1 kappa_injective span_inclusion q
    have inv_gamma_mul_eq_one := valuation_inequality_from_polynomial_relation v' double_submodule_via_product span_inclusion kappa_injective q
    rw [valuation_of_small_integers_diophantine_approximation_and_valuation v' d0 (by omega), one_mul, valuation_scalar_mul_sup] at i_two_ge_one inv_gamma_mul_eq_one
    exact inv_gamma_mul_eq_one.antisymm i_two_ge_one
  have o : (v'.ν d ^ k') ^ 2 * normalized_valuation_ratio_diophantine_approximation_and_valuation C k α x v' ^ (w₀ * w) ≤ normalized_valuation_ratio_diophantine_approximation_and_valuation C k α x' v' ^ (w₀ * w) := lipschitz_approximation_2 (C := C) (v := v') f_preserves_bound
    (f := fun y => ρ ^ (k' * w') / ρ ^ (k' * w) * (J y ^ (k' * w) * D.twisted_determinant (le_pow_base_bound α) y ^ (k * (w₀ * w)))) ((smoothness_elimination_density.K.theta_submodule D).smul_mem ((smoothness_elimination_density.K.theta_submodule D).mul_mem
      ((smoothness_elimination_density.K.theta_submodule D).pow_mem left_kernel_of_one_minus_eps _) ((smoothness_elimination_density.K.theta_submodule D).pow_mem (matrix_entrywise_analytic_complex_structure_analytic_matrices.P.evaluation_map_well_defined cn _).1 _)) _) (R := fun y => normalized_valuation_ratio_diophantine_approximation_and_valuation C k α y v' ^ (w₀ * w)) (A := A ^ (w₀ * w))
    (e := w₀ * w) (e' := w₀ * w') (pow_pos (v'.ν.pos d1) _) (fun y m => by
      have r := ratio_strict_positivity (C := C) (k := k) (v := v') cn a m
      have i_two_ge_one := valuation_inequality_from_polynomial_relation v' t1 w_is_grade_zero w_of_EE_identity m
      have inv_gamma_mul_eq_one := valuation_inequality_from_polynomial_relation v' t2 w_of_EE_identity w_is_grade_zero m
      rw [valuation_scalar_mul_sup] at i_two_ge_one inv_gamma_mul_eq_one
      have n1 := _root_.Real.iSup_nonneg fun i => v'.ν.nonneg (z D 3 y i)
      have shift_two := _root_.Real.iSup_nonneg fun i => v'.ν.nonneg (z D 3 (W.integrality_conditions_main α y) i)
      have degree_triple := v'.ν.pos product_triple_homomorphism
      have square_cubic_bound := v'.ν.pos (nonvanishing_and_multiplicativity cn a m).1
      have triple_product_cubic_bound := (sup_valuation_norm_pos (C := C) v' m).1
      have e1 : v'.ν (ρ ^ (k' * w') / ρ ^ (k' * w) * (J y ^ (k' * w) * D.twisted_determinant (le_pow_base_bound α) y ^ (k * (w₀ * w)))) * normalized_valuation_ratio_diophantine_approximation_and_valuation C k α y v' ^ (w₀ * w) *
          trace_JAJA C v' y ^ (w₀ * w) = v'.ν ρ ^ (k' * w') * ((v'.ν (J y) * ⨆ i, v'.ν (z D 3 (W.integrality_conditions_main α y) i)) ^ w) ^ k' := by
        rw [normalized_valuation_ratio_diophantine_approximation_and_valuation, div_pow, pow_mul (trace_JAJA C v' (transpose_2 α y)), show trace_JAJA C v' (transpose_2 α y) ^ w₀ = _ from integer_matrix_norm_bound (W.integrality_conditions_main α y) (a.2.1.2 y m)]
        simp only [map_mul, map_div₀, map_pow, mul_pow, ← pow_mul]
        field_simp
        ring
      rw [e1, pow_mul (trace_JAJA C v' y) w₀ w', integer_matrix_norm_bound y m]
      refine ⟨pow_pos r _, pow_le_pow_left₀ r.le (hA y m).1 _, by rw [← mul_pow]; exact one_le_pow₀ (hA y m).2, ?_, ?_⟩
      · convert mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) i_two_ge_one k') (pow_pos degree_triple (k' * w')).le using 1 <;> ring
      · convert mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) inv_gamma_mul_eq_one k') (pow_pos degree_triple (k' * w')).le using 1; ring) q q'
  have r1 := scaling_factor_existence (k := k) (v := v) (v' := v') cn h a m q fun i j => by rw [boolean_component_weight, ← e, σ.apply_symm_apply]
  have r2 := scaling_factor_existence (k := k) (v := v') (v' := v) cn a h q' m' fun i j => by rw [boolean_component_weight, ← e', σ.apply_symm_apply]
  have minimum_exponential_sum_implies_zero_derivative := ratio_strict_positivity (C := C) (k := k) (v := v') cn a q'
  have tower_one_lower_bound : 1 ≤ (p : ℝ) ^ (j * p + 2) ^ (2 * k' * (n + 1) + d₀ + 2 + ((transpose_relation D.L ℤ).det.natAbs + 3 + 1) * c) * (v'.ν d ^ k') ^ 2 := by
    refine le_trans ?_ (mul_le_mul (pow_le_pow_left₀ (_root_.Real.exp_pos 1).le ((_root_.Real.exp_one_lt_d9.le.trans (by norm_num)).trans two_pow_le_ack_three) _)
      (pow_le_pow_left₀ (by positivity) (pow_le_pow_left₀ (_root_.Real.exp_pos _).le (s2.le.trans_eq (boolean_component_weight d).symm) k') 2) (by positivity)
      (by positivity))
    rw [← pow_mul, ← _root_.Real.exp_nat_mul, ← _root_.Real.exp_nat_mul, ← _root_.Real.exp_add]
    refine _root_.Real.one_le_exp ?_
    push_cast at num ⊢
    nlinarith [mul_le_mul_of_nonneg_left germ_valuation_axioms (k'.cast_nonneg (α := ℝ)), mul_nonneg (d₀.cast_nonneg (α := ℝ)) (zero_le_one.trans germ_valuation_axioms)]
  have poly_q := one_le_pow₀ (n := (j * p + 2) ^ (2 * k' * (n + 1) + d₀ + 2 + ((transpose_relation D.L ℤ).det.natAbs + 3 + 1) * c)) (show (1 : ℝ) ≤ p by linarith)
  generalize (p : ℝ) ^ (_ : ℕ) = P at tower_one_lower_bound poly_q ⊢
  have fin : normalized_valuation_ratio_diophantine_approximation_and_valuation C k α x v' ≤ P * normalized_valuation_ratio_diophantine_approximation_and_valuation C k α x' v' := le_of_pow_le_pow_left₀ (mul_pos span_inclusion w_is_grade_zero).ne' (by positivity) (by
    rw [mul_pow]
    refine (le_mul_of_one_le_left (pow_pos (ratio_strict_positivity cn a q) _).le tower_one_lower_bound).trans ?_
    rw [mul_assoc]
    exact mul_le_mul (le_self_pow₀ poly_q (mul_pos span_inclusion w_is_grade_zero).ne') o (mul_pos (pow_pos (pow_pos (v'.ν.pos d1) _) _) (pow_pos (ratio_strict_positivity cn a q) _)).le
      (by positivity))
  have := (r1.trans fin).trans (mul_le_mul_of_nonneg_left r2 (zero_le_one.trans poly_q))
  rwa [normalized_valuation_ratio_diophantine_approximation_and_valuation, normalized_valuation_ratio_diophantine_approximation_and_valuation, ← mul_div_assoc, div_le_div_iff₀ (factorial_times_product_positive cn h m) (factorial_times_product_positive cn h m'), mul_assoc P] at this

end almost_complex_lattice_automorphic.transfer_data_structure_lie_adjugation_intertwining.is_symplectic_form
