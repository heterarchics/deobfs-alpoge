import Proofs.valuation_diophantine_bound
import Proofs.fast_growing_bounds_algebraic
set_option autoImplicit false
noncomputable section
namespace almost_complex_lattice_automorphic.transfer_data_structure_lie_adjugation_intertwining.is_symplectic_form
open Matrix almost_complex_lattice_automorphic.filtration_structure_module_map_teichmuller_2 almost_complex_lattice_automorphic.filtration_structure_module_map_teichmuller_2.K almost_complex_lattice_automorphic.transfer_data_structure_lie_adjugation_intertwining.Q Filter Topology IntermediateField
open frobenius_lift_framework (rule_entry trace_JAJA)
open matrix_degree_bounded (multiplier_structure transpose_2 le_pow_base_bound)
open W (bounded_integral_element_conjecture_hypothesis_coercions paired_relation_structure theta_functoriality structure_ambient_group_axioms)
open schwarz_vanishing_approximation.Q (le_pointwise_from_family valuation_bound_from_le schmidt_subspace_bound_quadratic_form_packing_bounds)
open fast_growing_bounds_algebraic (vanishing_ideal_cone_geometry)
variable {D : data_bundle_almost_complex_lattice_automorphic} {C : D.galois_descent_data_approximation_admissibility} {k R c : ℕ}

theorem field_degree_bound_from_case_9 {z : ℂ} (h : vanishing_ideal_cone_geometry R z) : FiniteDimensional ℚ ℚ⟮z⟯ ∧ Module.finrank ℚ ℚ⟮z⟯ ≤ R := by
  obtain ⟨P, p0, d, -, e⟩ := h
  have n : P.map (algebraMap ℤ ℚ) ≠ 0 := (Polynomial.map_ne_zero_iff (algebraMap ℤ ℚ).injective_int).2 p0
  have r : Polynomial.aeval z (P.map (algebraMap ℤ ℚ)) = 0 := (Polynomial.aeval_map_algebraMap ℚ z P).trans e
  have i : IsIntegral ℚ z := IsAlgebraic.isIntegral ⟨_, n, r⟩
  exact ⟨adjoin.finiteDimensional i, (adjoin.finrank i).trans_le
    ((Polynomial.natDegree_le_of_dvd (minpoly.dvd ℚ z r) n).trans (Polynomial.natDegree_map_le.trans d))⟩
variable (C k) in
def sc_reaches_class (ζ : ℂ) : Prop := IsAlgebraic ℚ ζ ∧
  ∀ σ x x' x'' u u'' α β, σ ζ = ζ → D.matroid_isomorphism D α → D.matroid_isomorphism D β → C.is_Galois_equivariant_pair σ x x' u → C.is_Galois_equivariant_pair σ (H.map_submodule_by_linear D α x) x'' u'' → canonical_submodule_pair u u'' α β →
    ∀ i j, σ (C.θ 3 (H.map_submodule_by_linear D α x) i / (D.twisted_determinant (α.map Rat.cast) x ^ k * C.θ 3 x j)) =
      C.θ 3 (H.map_submodule_by_linear D β x') i / (D.twisted_determinant (β.map Rat.cast) x' ^ k * C.θ 3 x' j)
theorem automorphism_ratio_existence (cn : matrix_entrywise_analytic_complex_structure_analytic_matrices.image_density_property) (fn : homomorphism_compatibility) (w : ∀ i, D.symplectic_change_of_basis 3 k fun y => C.θ 3 y i) {ζ : ℂ} (z : sc_reaches_class C k ζ) (τ : ℂ ≃+* ℂ) (d β) (t : τ ζ = ζ)
    (t' : τ (C.ζ 3) = C.ζ 3) (h : multiplier_structure D D d β) : ∃ α, multiplier_structure D D d α ∧ ∀ y ∈ D.X, ∃ x ∈ D.X, ∀ i j,
      τ (Q.e_is_idempotent k β (C.θ 3 · i) y / C.θ 3 y j) = Q.e_is_idempotent k α (C.θ 3 · i) x / C.θ 3 x j := by
  obtain ⟨B, b⟩ := (iff_integral_extension_automorphism.1 h).2.2.2.2.1
  have M0 : 0 < 3 * d ^ 2 := mul_pos three_pos (pow_pos h.1 2)
  obtain ⟨x₀, u, m, -⟩ := (C.ex 3 τ three_pos dvd_rfl t').1 _ matrix_entrywise_analytic_complex_structure_analytic_matrices.P.zero_mem_V
  obtain ⟨A₀, -, l⟩ := C.lin _ _ _ _ _ M0 (dvd_mul_right _ _) m
  obtain ⟨u', -, i⟩ := C.inv _ _ _ _ m
  have k : ∀ y ∈ D.X, ∃ α A, multiplier_structure D D d α ∧ frobenius_lift_framework.map_int_to_rat A = (d : ℚ) • α ∧ congruent_mod_n (3 * d ^ 2) A (u (3 * d ^ 2) * B * u' (3 * d ^ 2)) ∧ ∃ x ∈ D.X, ∀ i j,
      τ (Q.e_is_idempotent k β (C.θ 3 · i) y / C.θ 3 y j) = Q.e_is_idempotent k α (C.θ 3 · i) x / C.θ 3 x j := fun y q => by
    obtain ⟨x, s, s1, s2⟩ := (l y q).1
    obtain ⟨x', r, r1, r2⟩ := (l (transpose_2 β y) (h.2.1.2 y q)).1
    obtain ⟨α, A, a1, a2, a3, a_le_t_minus_invR_times_J_with_Q⟩ := span_of_algebra_map_image fn h b s1 r1
    refine ⟨α, A, a1, a3, ?_, x, (C.wf _ _ _ _ s1).2.1, fun i j => by
      simp only [Q.e_is_idempotent, div_div]; exact z.2 τ y x x' s r β α t (scaled_hom_implies_lattice_hom h) (scaled_hom_implies_lattice_hom a1) s1 r1 a2 i j⟩
    have e1 := transfer_structure_congruence.congruent_mod_N_iff_map_zmod.1 (a_le_t_minus_invR_times_J_with_Q _ M0)
    have e2 := transfer_structure_congruence.congruent_mod_N_iff_map_zmod.1 (i _ M0)
    simp only [Matrix.map_mul, transfer_structure_congruence.congruent_mod_N_iff_map_zmod.1 s2, transfer_structure_congruence.congruent_mod_N_iff_map_zmod.1 r2, transfer_structure_congruence.congruent_mod_N_iff_map_zmod, Matrix.map_one _ (map_zero _) (map_one _)] at e1 e2 ⊢
    rw [e1, mul_assoc, mul_eq_one_comm.1 e2, mul_one]
  obtain ⟨α, A, a1, a2, a3, -⟩ := k _ matrix_entrywise_analytic_complex_structure_analytic_matrices.P.zero_mem_V
  refine ⟨α, a1, fun y q => ?_⟩
  obtain ⟨α', A', c1, c2, abs_le_one_cases, x, main_result_step_three, linear_bound_coefficient⟩ := k y q
  obtain ⟨γ, g, rfl⟩ := Z_satisfies_relation c1 a1 c2 a2 (transfer_structure_congruence.relation_M_transitive abs_le_one_cases (transfer_structure_congruence.relation_M_symmetric a3))
  exact ⟨x, main_result_step_three, fun i j => by rw [linear_bound_coefficient, twist_valuation_invariance cn (w i) g a1 main_result_step_three]⟩

theorem main_diophantine_approximation_diophantine_approximation_and_valuation (aut : matrix_quadratic_form_bounds.F.structural_axioms) (cn : matrix_entrywise_analytic_complex_structure_analytic_matrices.image_density_property) (sl : transfer_structure_congruence.SL) (f_preserves_bound : smoothness_elimination_density.m_def_5) (fn : homomorphism_compatibility) (fiber_norm_scaling : function_space_approximation_property)
    (coefficient_true_branch : ∃ e w w' : ℕ, 0 < e ∧ 0 < w ∧ 0 < w' ∧ e + w + w' ≤ c ∧ ∀ N : ℕ, 0 < N → ∃ d, d ≠ 0 ∧
      bounded_integral_element_conjecture_hypothesis_coercions ((_root_.Real.log N + 2) ^ c) d ∧ ∀ α, theta_functoriality D D α N ((transpose_relation D.L ℤ).det.natAbs + 3) → (∀ i k, (α i k).den ∣ N) → ∃ j, D.smooth_decay_condition j ∧
        paired_relation_structure D.X ((_root_.Real.log N + 2) ^ c) d w w' (fun y i => j y * C.θ 3 (W.integrality_conditions_main α y) i ^ e) (C.θ 3))
    (power_p_minus_one_in_closure : vanishing_ideal_cone_geometry R (C.ζ 3)) (nm' : ∀ k, (∀ i, D.symplectic_change_of_basis 3 k fun y => C.θ 3 y i) → ∃ ζ, vanishing_ideal_cone_geometry R ζ ∧ sc_reaches_class C k ζ)
    (p : ℕ) [Fact p.Prime] (v : rule_entry p) (j : ℕ) (l : 2 < p) : height_bound_condition_valuation_equivalence_asymptotics C v j ((j * p + 2) ^ (2 * (R * R) + 2 + c)) := by
  obtain ⟨e₀, w, w', e0, w_is_grade_zero, w_of_EE_identity, -, t⟩ := coefficient_true_branch
  obtain ⟨k, wt⟩ := (C.base 3 three_pos dvd_rfl).1.full
  obtain ⟨ζ, integer_matrix_one, total_scale⟩ := nm' k (coordinate_projection_preserves_bound wt)
  obtain ⟨f1, n1⟩ := field_degree_bound_from_case_9 integer_matrix_one
  obtain ⟨f2, shift_two⟩ := field_degree_bound_from_case_9 power_p_minus_one_in_closure
  have hn : (Module.finrank ℚ ↥(ℚ⟮ζ⟯ ⊔ ℚ⟮C.ζ 3⟯) : ℝ) ≤ R * R := by
    exact_mod_cast (finrank_sup_le _ _).trans (Nat.mul_le_mul n1 shift_two)
  refine ⟨k, coordinate_projection_preserves_bound wt, fun β h y m y' m' => ?_⟩
  obtain ⟨d, d1, d2, t⟩ := t _ h.1
  have two_pow_le_ack_three : (3 : ℝ) ≤ p := by exact_mod_cast (by omega : 3 ≤ p)
  have num := nat_poly_bound_growth_bound_predicates (t := j * p + 2) (le_add_of_nonneg_left (by positivity)) 0 (2 * (R * R) + 2) c
  rw [Nat.cast_zero, add_zero, zero_add, one_mul] at num
  have hB : (_root_.Real.log (p ^ j : ℕ) + 2) ^ c ≤ (j * p + 2 : ℝ) ^ c :=
    pow_le_pow_left₀ (add_nonneg (_root_.Real.log_natCast_nonneg _) zero_le_two) (by
      rw [Nat.cast_pow, _root_.Real.log_pow]
      linarith [mul_le_mul_of_nonneg_left (_root_.Real.log_le_self p.cast_nonneg) (j.cast_nonneg (α := ℝ))]) c
  have germ_valuation_axioms : 1 ≤ (j * p + 2 : ℝ) ^ c := one_le_pow₀ (le_add_of_nonneg_of_le (by positivity) one_le_two)
  replace d2 := W.matrix_determinant_and_nullspace.mono d2 hB
  generalize (j * p + 2 : ℝ) ^ c = B at num d2 germ_valuation_axioms
  obtain ⟨σ, s1, s2⟩ : ∃ σ : ℂ ≃+* ℂ, (∀ x ∈ ℚ⟮ζ⟯ ⊔ ℚ⟮C.ζ 3⟯, σ x = x) ∧ _root_.Real.exp (-(R * R * B + 1)) < v.ν (σ d) := by
    by_contra q
    have := schmidt_subspace_bound_quadratic_form_packing_bounds aut _ v d1 d2 fun σ a => not_lt.1 fun b => q ⟨σ, a, b⟩
    linarith [mul_le_mul_of_nonneg_right hn (zero_le_one.trans germ_valuation_axioms)]
  obtain ⟨v', boolean_component_weight⟩ := twisted_gl_map v σ
  obtain ⟨α, a, top_level_sigma_equals_base⟩ := automorphism_ratio_existence cn fn (coordinate_projection_preserves_bound wt) total_scale σ.symm _ β
    (σ.symm_apply_eq.2 (s1 _ (le_sup_left (a := ℚ⟮ζ⟯) (mem_adjoin_simple_self _ _))).symm)
    (σ.symm_apply_eq.2 (s1 _ (le_sup_right (a := ℚ⟮ζ⟯) (mem_adjoin_simple_self _ _))).symm) h
  obtain ⟨x, q, e⟩ := top_level_sigma_equals_base y m
  obtain ⟨x', q', e'⟩ := top_level_sigma_equals_base y' m'
  obtain ⟨J, left_kernel_of_one_minus_eps, t1, t2⟩ := t α (quarter_min a).1 (quarter_min a).2
  obtain ⟨A, hA⟩ := extract_witness_from_existential_bounded_field_degree_framework (v := v') cn sl fiber_norm_scaling wt a
  have trace_zero_sl2_subalgebra : ∀ (s : ℂ), ∀ y ∈ D.X, ⨆ i, v'.ν (s * C.θ 3 y i ^ e₀) = v'.ν s * trace_JAJA C v' y ^ e₀ := fun s y m => by
    obtain ⟨-, i, r⟩ := sup_valuation_norm_pos (C := C) v' m
    have : Nonempty (Fin (C.r 3)) := ⟨i⟩
    simp only [map_mul, map_pow]
    exact le_antisymm (ciSup_le fun i => mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (v'.ν.nonneg _) (valuation_le_threshold v' y i) _) (v'.ν.nonneg _))
      (r ▸ le_ciSup (f := fun i => v'.ν s * v'.ν (C.θ 3 y i) ^ e₀) (Set.finite_range _).bddAbove i)
  have o : v'.ν d ^ 2 * normalized_valuation_ratio_diophantine_approximation_and_valuation C k α x v' ^ (e₀ * w) ≤ normalized_valuation_ratio_diophantine_approximation_and_valuation C k α x' v' ^ (e₀ * w) := lipschitz_approximation_2 (C := C) (v := v') f_preserves_bound
    (f := fun y => J y ^ w * D.twisted_determinant (le_pow_base_bound α) y ^ (k * (e₀ * w))) ((smoothness_elimination_density.K.theta_submodule D).mul_mem
      ((smoothness_elimination_density.K.theta_submodule D).pow_mem left_kernel_of_one_minus_eps _) ((smoothness_elimination_density.K.theta_submodule D).pow_mem (matrix_entrywise_analytic_complex_structure_analytic_matrices.P.evaluation_map_well_defined cn _).1 _)) (R := fun y => normalized_valuation_ratio_diophantine_approximation_and_valuation C k α y v' ^ (e₀ * w)) (A := A ^ (e₀ * w))
    (e := e₀ * w) (e' := w') (v'.ν.pos d1) (fun y m => by
      have r := ratio_strict_positivity (C := C) (k := k) (v := v') cn a m
      have i_two_ge_one := valuation_inequality_from_polynomial_relation v' t1 w_is_grade_zero w_of_EE_identity m
      have inv_gamma_mul_eq_one := valuation_inequality_from_polynomial_relation v' t2 w_of_EE_identity w_is_grade_zero m
      rw [trace_zero_sl2_subalgebra _ (W.integrality_conditions_main α y) (a.2.1.2 y m)] at i_two_ge_one inv_gamma_mul_eq_one
      have square_cubic_bound := v'.ν.pos (nonvanishing_and_multiplicativity cn a m).1
      have triple_product_cubic_bound := (sup_valuation_norm_pos (C := C) v' m).1
      have e1 : v'.ν (J y ^ w * D.twisted_determinant (le_pow_base_bound α) y ^ (k * (e₀ * w))) * normalized_valuation_ratio_diophantine_approximation_and_valuation C k α y v' ^ (e₀ * w) * trace_JAJA C v' y ^ (e₀ * w) =
          (v'.ν (J y) * trace_JAJA C v' (transpose_2 α y) ^ e₀) ^ w := by
        rw [normalized_valuation_ratio_diophantine_approximation_and_valuation, div_pow]
        simp only [map_mul, map_pow, mul_pow, ← pow_mul]
        field_simp
      rw [e1]
      exact ⟨pow_pos r _, pow_le_pow_left₀ r.le (hA y m).1 _, by rw [← mul_pow]; exact one_le_pow₀ (hA y m).2, i_two_ge_one, inv_gamma_mul_eq_one⟩) q q'
  have r1 := scaling_factor_existence (k := k) (v := v) (v' := v') cn h a m q fun i j => by rw [boolean_component_weight, ← e, σ.apply_symm_apply]
  have r2 := scaling_factor_existence (k := k) (v := v') (v' := v) cn a h q' m' fun i j => by rw [boolean_component_weight, ← e', σ.apply_symm_apply]
  have minimum_exponential_sum_implies_zero_derivative := ratio_strict_positivity (C := C) (k := k) (v := v') cn a q'
  have tower_one_lower_bound : 1 ≤ (p : ℝ) ^ (j * p + 2) ^ (2 * (R * R) + 2 + c) * v'.ν d ^ 2 := by
    refine le_trans ?_ (mul_le_mul (pow_le_pow_left₀ (_root_.Real.exp_pos 1).le ((_root_.Real.exp_one_lt_d9.le.trans (by norm_num)).trans two_pow_le_ack_three) _)
      (pow_le_pow_left₀ (_root_.Real.exp_pos _).le (s2.le.trans_eq (boolean_component_weight d).symm) 2) (by positivity) (by positivity))
    rw [← _root_.Real.exp_nat_mul, ← _root_.Real.exp_nat_mul, ← _root_.Real.exp_add]
    refine _root_.Real.one_le_exp ?_
    push_cast at num ⊢
    linarith
  have poly_q := one_le_pow₀ (n := (j * p + 2) ^ (2 * (R * R) + 2 + c)) (show (1 : ℝ) ≤ p by linarith)
  generalize (p : ℝ) ^ (_ : ℕ) = P at tower_one_lower_bound poly_q ⊢
  have fin : normalized_valuation_ratio_diophantine_approximation_and_valuation C k α x v' ≤ P * normalized_valuation_ratio_diophantine_approximation_and_valuation C k α x' v' := le_of_pow_le_pow_left₀ (mul_pos e0 w_is_grade_zero).ne' (by positivity) (by
    rw [mul_pow]
    refine (le_mul_of_one_le_left (pow_pos (ratio_strict_positivity cn a q) _).le tower_one_lower_bound).trans ?_
    rw [mul_assoc]
    exact mul_le_mul (le_self_pow₀ poly_q (mul_pos e0 w_is_grade_zero).ne') o (mul_pos (pow_pos (v'.ν.pos d1) _) (pow_pos (ratio_strict_positivity cn a q) _)).le
      (by positivity))
  have := (r1.trans fin).trans (mul_le_mul_of_nonneg_left r2 (zero_le_one.trans poly_q))
  rwa [normalized_valuation_ratio_diophantine_approximation_and_valuation, normalized_valuation_ratio_diophantine_approximation_and_valuation, ← mul_div_assoc, div_le_div_iff₀ (factorial_times_product_positive cn h m) (factorial_times_product_positive cn h m'), mul_assoc P] at this

end almost_complex_lattice_automorphic.transfer_data_structure_lie_adjugation_intertwining.is_symplectic_form
