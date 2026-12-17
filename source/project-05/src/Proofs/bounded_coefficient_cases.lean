import Proofs.computable_factorization
import Proofs.matrix_factorization_height

open multivariate_polynomial_homogeneous.proper_integral_group_scheme multivariate_polynomial_homogeneous.galois_scheme_definitions multivariate_polynomial_homogeneous.computable_height_bounds multivariate_polynomial_homogeneous.galois_automorphisms_alg_closure multivariate_polynomial_homogeneous.gaussian_sum_identities
    multivariate_polynomial_homogeneous.discriminant_bound_number_field
namespace matrix_quadratic_forms

open NumberField Module

variable {g M d m B : ℕ} {C : ℕ → ℕ}

theorem log_height_bound_matrix_quadratic_forms_4.bounded_coefficient_case_8g (h : log_height_bound_matrix_quadratic_forms_4 (8 * g) M C) (hM : M ≠ 0) (z_sub_x_ne_zero : 8 ∣ M)
    (hB : ∀ n ≤ aux_n_double_function (g + M + d), C n ≤ B) :
    height_bound_existence_matrix_quadratic_forms_4 g M d (aux_n_double_function (g + M + d)) (aux_n_double_function (g + M + d) * B) := by
  rintro K _ A S σ U t u hK rfl good x
  obtain ⟨e, rfl⟩ : ∃ e : alg_closure_Q →+* ℂ, e.comp (algebraMap K alg_closure_Q) = σ := by
    let _ := σ.toAlgebra
    have : Algebra.IsAlgebraic ℚ alg_closure_Q := AlgebraicClosure.isAlgebraic ℚ
    have : Algebra.IsAlgebraic K alg_closure_Q := .tower_top (K := ℚ) K
    exact ⟨_, (IsAlgClosed.lift : alg_closure_Q →ₐ[K] ℂ).comp_algebraMap⟩
  obtain ⟨ε, hε⟩ := multivariate_ideal_membership.exists_rational_section e
  obtain ⟨_, _, X, ρ, k⟩ :=
    hensel_lift_transcendence.existence_of_shimura_datum (g := topological_krull_dim A) (hensel_lift_transcendence.extract_abelian_variety_from_morphism A) hε rfl
  obtain ⟨W, φ, l, ψ, χ, z, z₁, z₂, z₃, h_sl2_point, h_evaluation, sl2_eval_result⟩ :=
    hensel_lift_transcendence.matrix_factorization_and_linear_maps_existence (n := Fin (8 * topological_krull_dim A)) k
    (Fintype.equivOfCardEq (by simp))
  obtain ⟨N, P, p₁, p₂, p₃⟩ :=
    hensel_lift_transcendence.matrix_projection_and_kernel_characterization k z.sg z₂ z₃ h_evaluation h_sl2_point sl2_eval_result (U := U) (t := t) (u := u)
    ⟨x.1, x.2, x.3, x.4⟩
  obtain ⟨L, _, y, rfl, deg, abbrev_polynomial_in_X⟩ :=
    construct_number_field_with_discriminant_bound (n := topological_krull_dim A + M + d) (hK.trans (by omega))
    (by omega) hM (by omega) z_sub_x_ne_zero good z (by omega) one_ne_zero (by omega) fun γ a b => z₁ γ ⟨b, a⟩
  exact ⟨L, inferInstance, y, N, P, deg.trans le_self_add, p₁, p₂, p₃, h.le hB y deg (by
    positivity) abbrev_polynomial_in_X⟩

theorem log_height_bound_matrix_quadratic_forms_4.bounded_coefficient_case_general (h : log_height_bound_matrix_quadratic_forms_4 g M C) (hM : M ≠ 0) (z_sub_x_ne_zero : 8 ∣ M) (hm : m ≠ 0)
    (hB : ∀ n ≤ aux_n_double_function (g + M + d + m), C n ≤ B) :
    torsion_point_height_bound_matrix_quadratic_forms g M d m (aux_n_double_function (g + M + d + m)) (aux_n_double_function (g + M + d + m) * B) := by
  rintro K _ A S σ U t u Ω N hK rfl good x sym_implies hN ker exp
  obtain ⟨e, ε, _, _, X, ρ, b, rfl, -, q⟩ :=
    hensel_lift_transcendence.existence_with_torsion_condition (A := hensel_lift_transcendence.extract_abelian_variety_from_morphism A) (g := topological_krull_dim A)
    (u := u) rfl
    ⟨x.1, x.2, x.3, x.4⟩ sym_implies hN hm ker exp
  obtain ⟨L, _, y, e, deg, abbrev_polynomial_in_X⟩ :=
    construct_number_field_with_discriminant_bound (n := topological_krull_dim A + M + d + m) (hK.trans (by omega))
    (by omega) hM (by omega) z_sub_x_ne_zero good (b.trivial_lift_construction hm q) (by omega) hm (by
      omega) fun _ => b.trivial_lift_galois_compatibility hm q
  exact ⟨L, inferInstance, y, e, deg.trans le_self_add, h.le hB y deg (by positivity) abbrev_polynomial_in_X⟩

attribute [local irreducible] Computable aux_n_double_function specialized_composite_bound factorial_bound_product in
theorem computable_composition_matrix_quadratic_forms_3 {e : ℕ → ℕ} {C : ℕ → ℕ →
    ℕ} (he : Computable e) (hC : Computable₂ C) :
    Computable (combined_growth_bound_matrix_quadratic_forms e C) := by
  have hM := computable_divisor_function he
  have hP : Computable fun x : ℕ × ℕ => aux_n_double_function x.2 := auxiliary_function_computability.comp .snd
  have hB : Computable₂ (aux_ecgn_expression e C) :=
    computable_function_closure_alt.computable_add_computable_function_closure_alt hP (computable_function_closure_alt.computable_mul_computable_function_closure_alt hP
    (computable_function_closure_alt.computable_list_sum_computable_function_closure_alt (computable_function_closure_alt.computable_list_map_computable_function_closure_alt
    (computable_function_closure_alt.computable_list_range_computable_function_closure_alt (Computable.succ.comp hP)) (h := fun x n =>
      specialized_composite_bound e C x.1 n)
      ((computable_binary_function_from_enum he hC).comp (Computable.fst.comp .fst) .snd))))
  exact computable_function_closure_alt.computable_add_computable_function_closure_alt (hB.comp (by fun_prop) (by fun_prop)) (hB.comp .fst (by
    fun_prop))

end matrix_quadratic_forms
