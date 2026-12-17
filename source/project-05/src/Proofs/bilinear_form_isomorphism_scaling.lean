import Proofs.gauss_sum_nonvanishing
import Proofs.lattice_congruence_mod

section

open multivariate_polynomial_homogeneous.gaussian_sum_identities
namespace matrix_quadratic_forms

open Matrix Complex

variable {ν : Type} [Fintype ν] [DecidableEq ν] {Ω W : Matrix ν ν ℂ} {T : symmetry_data_matrix_quadratic_forms_3 ν} {κ : ℂ}

theorem symmetry_data_matrix_quadratic_forms_3.scaled_congruence_condition.bilinear_form_scaling_under_isomorphism (h : T.scaled_congruence_condition Ω W κ) (c a : phase_space_pair ν) :
    gauss_kernel_twist 1 c (gauss_sum_shifted Ω) a =
    κ * complex_exponential_factor (symplectic_form_gaussian_sum_identities (scaled_lattice_vector_matrix_quadratic_forms_3 2 T.pair_to_index) (T.map c)) * gauss_kernel_twist 1
      (T.map c + scaled_lattice_vector_matrix_quadratic_forms_3 2 T.pair_to_index) (gauss_sum_shifted W) (T.map a) := by
  rw [gauss_kernel_twist, h.2.2, gauss_kernel_twist, gauss_kernel_twist, map_add, add_assoc, ← T.sym_map,
    bilinear_add_left_gaussian_sum_identities, bilinear_add_right_gaussian_sum_identities]
  simp only [ofReal_one, one_mul, ofReal_add, is_additive_to_multiplicative]
  ring

theorem det_option_extension_equals_original (A : Matrix ν ν ℂ) :
    (of fun j k : Option ν => j.elim (k.elim 1 fun _ => 0) fun j =>
      k.elim 0 (A j)).det = A.det := by
  rw [← det_reindex_self (Equiv.optionEquivSumPUnit.{0} ν)]
  convert det_fromBlocks_zero₂₁ A (0 : Matrix ν PUnit.{1} ℂ) 1 using 2
  · ext (i | i) (j | j) <;> simp
  · simp

theorem symmetry_data_matrix_quadratic_forms_3.scaled_congruence_condition.existence_of_matrix_with_det_power_condition (h : T.scaled_congruence_condition Ω W κ) (sym_implies : valid_kahler_potential Ω)
    (hW : valid_kahler_potential W) :
    ∃ B : Matrix (Option ν) (Option ν) ℂ, B.det ^ 4 = κ ^ 8 ∧ ∀ c,
      gaussian_sum_kernel Ω c = (κ * complex_exponential_factor (symplectic_form_gaussian_sum_identities (scaled_lattice_vector_matrix_quadratic_forms_3 2 T.pair_to_index) (T.map c))) • gaussian_sum_kernel W
        (T.map c + scaled_lattice_vector_matrix_quadratic_forms_3 2 T.pair_to_index) ᵥ* B := by
  obtain ⟨A, hA, hper⟩ := h.2.1
  refine ⟨_, by rw [det_option_extension_equals_original A, hA], fun c => funext fun j => ?_⟩
  cases j with
  | none =>
    have := h.bilinear_form_scaling_under_isomorphism c 0
    simp only [gauss_kernel_twist, map_zero, zero_add, symplectic_form_gaussian_sum_identities, Prod.fst_zero, Prod.snd_zero,
      dotProduct_zero, sub_zero,
      ofReal_zero, mul_zero, complex_exp_zero, one_mul] at this
    simp [vecMul, dotProduct, Fintype.sum_option, theta_none_identity sym_implies.1, theta_none_identity hW.1, this,
      symplectic_form_gaussian_sum_identities]
  | some j =>
    obtain ⟨P, hP⟩ := sym_implies.hermitian_positive_definite_diagonalization
    obtain ⟨a, ha⟩ := P.surjective (Pi.single j 1)
    have h1 := theta_real_directional_derivative sym_implies c a
    have h2 := (theta_real_directional_derivative hW (T.map c + scaled_lattice_vector_matrix_quadratic_forms_3 2 T.pair_to_index) (T.map a)).const_mul
      (κ * complex_exponential_factor (symplectic_form_gaussian_sum_identities (scaled_lattice_vector_matrix_quadratic_forms_3 2 T.pair_to_index) (T.map c)))
    simp only [h.bilinear_form_scaling_under_isomorphism c, map_smul] at h1
    have h3 := h1.unique h2
    rw [hper, ← hP, ha, dotProduct_single_one, mul_left_comm, mul_right_inj' two_pi_I_ne_zero] at h3
    simp [h3, vecMul, dotProduct, Fintype.sum_option]

theorem symmetry_data_matrix_quadratic_forms_3.gamma_exists_for_related_forms (T : symmetry_data_matrix_quadratic_forms_3 ν) :
    ∃ γ : phase_map_structure_matrix_quadratic_forms_3 ν, ∀ Ω W κ, valid_kahler_potential Ω → valid_kahler_potential W → T.scaled_congruence_condition Ω W κ →
      γ.perm_preserves_agreement_sets Ω W := by
  have key : ∀ (n : ℕ) l, ∃ l', T.map (scaled_lattice_vector_matrix_quadratic_forms_3 n l) = scaled_lattice_vector_matrix_quadratic_forms_3 n l' := fun n l =>
    (T.h_energy_surjective l).imp fun l' e => by rw [scaled_lattice_vector_matrix_quadratic_forms_3, scaled_lattice_vector_matrix_quadratic_forms_3, map_smul, e]
  refine ⟨⟨T.map.toEquiv.trans (Equiv.addRight (scaled_lattice_vector_matrix_quadratic_forms_3 2 T.pair_to_index)),
    fun a => complex_exponential_factor (symplectic_form_gaussian_sum_identities (scaled_lattice_vector_matrix_quadratic_forms_3 2 T.pair_to_index) (T.map a)), fun n a a' => ?_, ⟨T.pair_to_index, by
      simp⟩,
    fun a => norm_eq_one_matrix_quadratic_forms _, fun M l _ => ?_⟩, fun Ω W κ sym_implies hW h => ⟨κ, h.1, fun a => ?_,
      fun A => ?_⟩⟩
  · simp only [congruent_mod_lattice_matrix_quadratic_forms_3, Equiv.trans_apply, LinearEquiv.coe_toEquiv, Equiv.coe_addRight,
      add_sub_add_right_eq_sub, ← map_sub]
    refine ⟨fun ⟨l, e⟩ => (T.sym_inv_x l).imp fun l' e' => ?_, fun ⟨l, e⟩ => e ▸ key n l⟩
    rw [← T.map.symm_apply_apply (a - a'), e, scaled_lattice_vector_matrix_quadratic_forms_3, scaled_lattice_vector_matrix_quadratic_forms_3, map_smul, e']
  · rcases eq_or_ne M 0 with rfl | hM
    · simp
    obtain ⟨l', e⟩ := key M l
    have M0 : (M : ℂ) ≠ 0 := Nat.cast_ne_zero.2 hM
    rw [e, scaled_lattice_vector_matrix_quadratic_forms_3, scaled_lattice_vector_matrix_quadratic_forms_3, bilinear_smul_left, bilinear_smul_right,
      bilinear_on_lattice_components, complex_exponential_factor, ← exp_nat_mul,
      ← exp_int_mul_two_pi_mul_I (T.pair_to_index.1 ⬝ᵥ l'.2 - T.pair_to_index.2 ⬝ᵥ l'.1)]
    generalize T.pair_to_index.1 ⬝ᵥ l'.2 - T.pair_to_index.2 ⬝ᵥ l'.1 = k
    congr 1
    push_cast
    field_simp
    ring
  · simp [h.2.2 a, gauss_kernel_twist, mul_assoc]
  · obtain ⟨B, hB, hj⟩ := h.existence_of_matrix_with_det_power_condition sym_implies hW
    have e : (of fun i j => gaussian_sum_kernel Ω (A i) j) = of (fun i j =>
      (κ * complex_exponential_factor (symplectic_form_gaussian_sum_identities (scaled_lattice_vector_matrix_quadratic_forms_3 2 T.pair_to_index) (T.map (A i)))) *
        ((of fun i j => gaussian_sum_kernel W (T.map (A i) + scaled_lattice_vector_matrix_quadratic_forms_3 2 T.pair_to_index) j) * B) i j) := by
      ext i j
      rw [of_apply, hj]
      rfl
    rw [determinant_of_submatrix, e, det_mul_column, det_mul, Finset.prod_mul_distrib, Finset.prod_const,
      Finset.card_univ,
      Fintype.card_option, mul_pow, mul_pow _ B.det, hB, determinant_of_submatrix]
    simp only [Equiv.trans_apply, LinearEquiv.coe_toEquiv, Equiv.coe_addRight]
    ring

theorem symmetry_data_matrix_quadratic_forms_3.scaled_congruence_condition.norm_scaling_under_isomorphism (h : T.scaled_congruence_condition Ω W κ) (c : phase_space_pair ν) :
    ∃ a, ‖gauss_sum_shifted Ω a‖ = ‖κ‖ * ‖gauss_sum_shifted W c‖ := by
  refine ⟨T.map.symm (c - scaled_lattice_vector_matrix_quadratic_forms_3 2 T.pair_to_index), ?_⟩
  rw [h.2.2, gauss_kernel_twist, T.map.apply_symm_apply, sub_add_cancel, norm_mul, norm_mul, ofReal_one,
    one_mul,
    norm_eq_one_matrix_quadratic_forms, one_mul]

end matrix_quadratic_forms

end

section

open multivariate_polynomial_homogeneous.gaussian_sum_identities
namespace matrix_quadratic_forms

open Matrix Complex

variable {ν : Type} [Fintype ν] [DecidableEq ν] {Ω W : Matrix ν ν ℂ}

theorem matrix_reduction_step.symmetric_implies (s : matrix_reduction_step Ω W) (h : valid_kahler_potential Ω) : valid_kahler_potential W := by
  cases s with
  | translate S hS => exact add_symm_integer_preserves_positive_definite h hS
  | rotate U hU => exact conjugate_unimodular_preserves_positive_definite h hU
  | invert i => exact minor_preserves_positive_definite h i

theorem norm_preserved_under_symmetric_integer_shift (h : valid_kahler_potential Ω) (S : Matrix ν ν ℤ) (hS : S.IsSymm)
    (c : phase_space_pair ν) :
    ∃ a, ‖gauss_sum_shifted (Ω + S.map (↑)) c‖ = ‖gauss_sum_shifted Ω a‖ := by
  obtain ⟨T, hT⟩ := exists_tame_bound_symm_shift hS
  obtain ⟨a, ha⟩ := (hT Ω h).norm_scaling_under_isomorphism c
  exact ⟨a, by simp [ha]⟩

theorem norm_preserved_under_unimodular_congruence (h : valid_kahler_potential Ω) (U : Matrix ν ν ℤ) (hU : IsUnit U.det)
    (c : phase_space_pair ν) :
    ∃ a, ‖gauss_sum_shifted ((U.map (↑))ᵀ * Ω * U.map (↑)) c‖ = ‖gauss_sum_shifted Ω a‖ := by
  obtain ⟨T, hT⟩ := exists_tame_bound_unimodular_congruence hU
  obtain ⟨a, ha⟩ := (hT Ω h).norm_scaling_under_isomorphism c
  exact ⟨a, by simp [ha]⟩

theorem norm_relation_for_row_operation (h : valid_kahler_potential Ω) (i : ν) (c : phase_space_pair ν) :
    ∃ a, ‖gauss_sum_shifted (matrix_invert_step i Ω) c‖ ^ 2 = ‖Ω i i‖ * ‖gauss_sum_shifted Ω a‖ ^ 2 := by
  obtain ⟨a, ha⟩ := (minor_modular_transform h i).norm_scaling_under_isomorphism c
  have h0 : Ω i i ≠ 0 := fun e => by simpa [e] using diagonal_imaginary_positive h i
  have h1 : ‖(-I * Ω i i) ^ (1 / 2 : ℂ)‖ ^ 2 = ‖Ω i i‖ := by
    rw [← norm_pow, one_div, cpow_ofNat_inv_pow]
    simp
  refine ⟨a, ?_⟩
  rw [ha, mul_pow, norm_div, div_pow, h1, norm_one, one_pow, ← mul_assoc,
    mul_one_div_cancel (norm_ne_zero_iff.2 h0),
    one_mul]

end matrix_quadratic_forms

end

section

open multivariate_polynomial_homogeneous.gaussian_sum_identities
namespace matrix_quadratic_forms

open Matrix Complex

variable {ν : Type} [Fintype ν] [DecidableEq ν] {Ω W : Matrix ν ν ℂ}

theorem gamma_exists_for_bilinear_form_map (T : symmetry_data_matrix_quadratic_forms_3 ν) {f : Matrix ν ν ℂ → Matrix ν ν ℂ} (h₁ : ∀ Z,
    valid_kahler_potential Z → valid_kahler_potential (f Z))
    (h₂ : ∀ Z, valid_kahler_potential Z → ∃ Y, valid_kahler_potential Y ∧ f Y = Z) (h₃ : ∀ Z, valid_kahler_potential Z →
      ∃ κ, T.scaled_congruence_condition Z (f Z) κ) (h : valid_kahler_potential Ω) :
    ∃ γ : phase_map_structure_matrix_quadratic_forms_3 ν, γ.bidirectional_relation ∧ γ.perm_preserves_agreement_sets Ω (f Ω) := by
  obtain ⟨γ, hγ⟩ := T.gamma_exists_for_related_forms
  have k : ∀ Z, valid_kahler_potential Z → γ.perm_preserves_agreement_sets Z (f Z) :=
    fun Z morphism_evaluation_at_points => (h₃ Z morphism_evaluation_at_points).elim fun κ => hγ _ _ κ morphism_evaluation_at_points (h₁ Z morphism_evaluation_at_points)
  refine ⟨γ, ⟨fun Z morphism_evaluation_at_points => ⟨_, h₁ Z morphism_evaluation_at_points, k Z morphism_evaluation_at_points⟩, fun Z morphism_evaluation_at_points => ?_⟩, k Ω h⟩
  obtain ⟨Y, hY, rfl⟩ := h₂ Z morphism_evaluation_at_points
  exact ⟨Y, hY, k Y hY⟩

theorem matrix_reduction_step.gamma_exists_for_related_forms (s : matrix_reduction_step Ω W) (h : valid_kahler_potential Ω) :
    ∃ γ : phase_map_structure_matrix_quadratic_forms_3 ν, γ.bidirectional_relation ∧ γ.perm_preserves_agreement_sets Ω W := by
  cases s with
  | translate S hS =>
    obtain ⟨T, hT⟩ := exists_tame_bound_symm_shift hS
    have := gamma_exists_for_bilinear_form_map T (f := fun Z => Z + S.map (Int.cast : ℤ → ℂ)) (fun _ k =>
      add_symm_integer_preserves_positive_definite k hS)
      (fun _ k => exists_positive_definite_decomposition_symm k hS) (fun Z k => ⟨_, hT Z k⟩) h
    exact this
  | rotate U hU =>
    obtain ⟨T, hT⟩ := exists_tame_bound_unimodular_congruence hU
    have := gamma_exists_for_bilinear_form_map T (f := fun Z =>
      (U.map (Int.cast : ℤ → ℂ))ᵀ * Z * U.map (Int.cast : ℤ → ℂ))
      (fun _ k => conjugate_unimodular_preserves_positive_definite k hU) (fun _ k => exists_positive_definite_decomposition_congruence k hU) (fun Z k => ⟨_, hT Z k⟩) h
    exact this
  | invert i =>
    exact gamma_exists_for_bilinear_form_map _ (fun _ k => minor_preserves_positive_definite k i)
      (fun _ k => minor_surjective_on_positive_definite k i) (fun Z k => ⟨_, minor_modular_transform k i⟩) h

theorem nondegeneracy_preserved_by_transitive_closure (c : Relation.ReflTransGen matrix_reduction_step Ω W) (h : valid_kahler_potential Ω) :
    valid_kahler_potential W := by
  induction c with
  | refl => exact h
  | tail _ s ih => exact s.symmetric_implies ih

theorem reduction_implies_equivalence_holds : reduction_preserves_phase_equivalence := by
  intro g Ω W h c
  induction c with
  | refl =>
    obtain ⟨γ, hγ⟩ := phase_map_structure_matrix_quadratic_forms_3.exists_special_relation (ν := Fin g)
    exact ⟨γ, ⟨fun Z k => ⟨Z, k, hγ Z⟩, fun Z k => ⟨Z, k, hγ Z⟩⟩, hγ Ω⟩
  | tail c s ih =>
    obtain ⟨γ, γ₁, γ₂⟩ := ih
    obtain ⟨δ, δ₁, δ₂⟩ := s.gamma_exists_for_related_forms (nondegeneracy_preserved_by_transitive_closure c h)
    obtain ⟨ε, hε⟩ := γ.special_relation_composition δ
    refine ⟨ε, ⟨fun X hX => ?_, fun Z morphism_evaluation_at_points => ?_⟩, hε _ _ _ γ₂ δ₂⟩
    · obtain ⟨Y, hY, k⟩ := γ₁.1 X hX
      obtain ⟨Z, morphism_evaluation_at_points, k'⟩ := δ₁.1 Y hY
      exact ⟨Z, morphism_evaluation_at_points, hε _ _ _ k k'⟩
    · obtain ⟨Y, hY, k'⟩ := δ₁.2 Z morphism_evaluation_at_points
      obtain ⟨X, hX, k⟩ := γ₁.2 Y hY
      exact ⟨X, hX, hε _ _ _ k k'⟩

theorem theta_function_multiplicative_recurrence : theta_function_recurrence := fun _ _ h a =>
  ⟨theta_none_identity h.1 a, fun m j => by rw [theta_shift_law, add_comm]⟩

theorem theta_series_nonvanishing_entry : nonvanishing_theta_entry := by
  intro g Ω h q
  obtain ⟨b, hb⟩ :=
    Function.ne_iff.1 (h.even_degree_nonvanishing (m := 2) even_two two_ne_zero ((2 : ℝ)⁻¹ • q))
  refine ⟨q + scale_lattice_point b, ⟨(fun i => (b.1 i : ℕ), fun i => (b.2 i : ℕ)), ?_⟩, fun e =>
    hb ?_⟩
  · ext i <;> simp [scale_lattice_point, scaled_lattice_vector_matrix_quadratic_forms_3, cast_integer_to_real_pair, div_eq_inv_mul]
  · simp [gauss_sum_eval_scaled, gauss_kernel_twist, smul_smul, e]

end matrix_quadratic_forms

end
