import Proofs.evaluation_proportionality
import Proofs.adjoin_finite_dimensional_2
import Proofs.theta_series_quadratic_forms_2

namespace matrix_quadratic_forms_2

open ring_automorphism_lifting.K Matrix Complex bounded_height_framework_2.gaussian_theta_transformations NumberField Module MvPolynomial

variable {g M k : ℕ} {Ω : Matrix (Fin g) (Fin g) ℂ}

theorem bounded_degree_extension_exists (hL : def_factorial_power_bound g ≤ M) (h₄ : 4 ∣ M) (hk : k ≠ 0) : ∃ m : ℕ,
    ∀ Ω : Matrix (Fin g) (Fin g) ℂ, symmetric_positive_definite_complex_matrix Ω → ∀ (L : Type) [Field L] [NumberField L] (i : L →+* ℂ)
      (y : derivation_rank_kernel_structure g M → L), proportional_to_embedding i (theta_series_zero_linear_term M Ω) y →
      ∃ (L' : Type) (_ : Field L') (_ : NumberField L') (_ : Algebra L L') (z : theta_data_structure g (M * k) L'),
        z.Ω = Ω ∧ z.i.comp (algebraMap L L') = i ∧ finrank L L' ≤ m := by
  have M₀ : M ≠ 0 := (lt_of_lt_of_le (by unfold def_factorial_power_bound; positivity) hL).ne'
  have N₀ : M * k ≠ 0 := mul_ne_zero M₀ hk
  have even : Even M := even_iff_two_dvd.2 (dvd_trans (by norm_num) h₄)
  choose q monic root using fun r => divisibility_evaluation_relation hL h₄ hk r
  refine ⟨(2 * (M * k) ^ 2) ^ Fintype.card (Option (extended_index_type_sieve_bilinear_intersection_axioms (Fin g) M)) *
    (Finset.univ.sup fun r => (q r).natDegree) ^ Fintype.card (extended_index_type_sieve_bilinear_intersection_axioms (Fin g) (M * k)), ?_⟩
  rintro Ω h L _ _ i y ⟨κ, hκ⟩
  have value : ∀ b, bilinear_form_evaluation_matrix_quadratic_forms b * evaluate_quadratic_form M Ω b = κ * i (y b) := fun b =>
    (twisted_eval_symmetric_case h.1 b).symm.trans (congrFun hκ b)
  have phase : ∀ b : extended_index_type_sieve_bilinear_intersection_axioms (Fin g) M, bilinear_form_evaluation_matrix_quadratic_forms b ≠ 0 := fun b => exp_ne_zero _
  have infinite_place_coefficient_data : κ ≠ 0 := by
    rintro rfl
    refine symmetric_positive_definite_imaginary.vector_x_one_ne_zero (Ω := Ω) h even M₀ 0 (funext fun b => ?_)
    have e : relation_data_fast_growing_bounds_algebraic Ω (scaled_y0 b) = 0 := (mul_eq_zero.1 ((value b).trans (zero_mul _))).resolve_left (phase b)
    rw [ring_automorphism_lifting.K.to_int_finsupp, sqrt_eight_lambda_eta, smul_zero, zero_add, e, mul_zero, Pi.zero_apply]
  let := i.toAlgebra
  let u : Option (extended_index_type_sieve_bilinear_intersection_axioms (Fin g) M) → ℂ := fun o => o.elim (ex (1 / (M * k : ℕ) ^ 2)) bilinear_form_evaluation_matrix_quadratic_forms
  have unit : ∀ o, u o ^ (2 * (M * k) ^ 2) = 1 := by
    rintro (_ | b)
    · have : ((M * k : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.2 N₀
      change ex _ ^ _ = 1
      rw [ex, ← exp_nat_mul, Nat.cast_mul 2, Nat.cast_pow]
      refine (congrArg exp ?_).trans exp_two_pi_mul_I
      field_simp
      norm_num
    · change bilinear_form_evaluation_matrix_quadratic_forms b ^ _ = 1
      rw [mul_pow, ← mul_assoc, pow_mul, root_of_unity_order_bound_matrix_quadratic_forms, one_pow]
  obtain ⟨vanishing_eventually, le₁⟩ := adjoin_finite_dimensional_bound_matrix_quadratic_forms (E := L) (D := 2 * (M * k) ^ 2) (x := u) fun o =>
    ⟨Polynomial.X ^ (2 * (M * k) ^ 2) - Polynomial.C 1, Polynomial.X_pow_sub_C_ne_zero (by positivity) _,
      Polynomial.natDegree_X_pow_sub_C.le, by simp [unit]⟩
  set E := IntermediateField.adjoin L (Set.range u)
  have mem : ∀ o, u o ∈ E := fun o => IntermediateField.subset_adjoin _ _ ⟨o, rfl⟩
  let s : extended_index_type_sieve_bilinear_intersection_axioms (Fin g) M → E := fun b => algebraMap L E (y b) / ⟨_, mem (some b)⟩
  have hs : ∀ b, algebraMap E ℂ (s b) = κ⁻¹ * evaluate_quadratic_form M Ω b := fun b => by
    have := phase b
    rw [map_div₀]
    change i (y b) / bilinear_form_evaluation_matrix_quadratic_forms b = _
    field_simp
    linear_combination -value b
  let x : extended_index_type_sieve_bilinear_intersection_axioms (Fin g) (M * k) → ℂ := fun r => κ⁻¹ * evaluate_quadratic_form (M * k) Ω r
  obtain ⟨h_nonzero_vanishing, le₂⟩ := adjoin_finite_dimensional_bound_matrix_quadratic_forms (E := E) (D := Finset.univ.sup fun r => (q r).natDegree) (x := x)
    fun r => ⟨(q r).map (eval₂Hom (algebraMap ℚ E) s), ((monic r).map _).ne_zero,
      Polynomial.natDegree_map_le.trans (Finset.le_sup (f := fun r => (q r).natDegree) (Finset.mem_univ r)), by
        rw [Polynomial.aeval_def, Polynomial.eval₂_map, ← root r (Ω, (Units.mk0 κ infinite_place_coefficient_data)⁻¹) h]
        congr 1
        refine MvPolynomial.ringHom_ext' (Subsingleton.elim _ _) fun b => ?_
        simpa using hs b⟩
  set F := IntermediateField.adjoin E (Set.range x)
  have : FiniteDimensional L F := FiniteDimensional.trans L E F
  refine ⟨F, inferInstance, NumberField.of_module_finite L F, inferInstance,
    ⟨Ω, algebraMap F ℂ, fun r => ⟨x r, IntermediateField.subset_adjoin _ _ ⟨r, rfl⟩⟩, h,
      ⟨algebraMap E F ⟨_, mem none⟩, ?_⟩, κ, infinite_place_coefficient_data, funext fun r => (mul_inv_cancel_left₀ infinite_place_coefficient_data _).symm⟩, rfl, rfl, ?_⟩
  · rfl
  · have := Module.Free.of_divisionRing E F
    rw [← finrank_mul_finrank L E F]
    exact Nat.mul_le_mul le₁ le₂

end matrix_quadratic_forms_2
