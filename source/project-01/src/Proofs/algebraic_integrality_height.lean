import Proofs.voronoi_lattice_morphism
import Proofs.height_proportionality_relation
import Proofs.height_integer_relations
import Proofs.height_embedding_product

namespace matrix_quadratic_forms_2.height_approximation_main

namespace root_of_unity_height_bounds

open ring_automorphism_lifting.K NumberField Height Module IntermediateField

variable {L : Type} [Field L] [NumberField L]

theorem ex_one_over_64_pow_64_eq_neg_one : ex (1 / 64) ^ 64 = -1 := by
  rw [ex, ← Complex.exp_nat_mul]
  convert Complex.exp_pi_mul_I using 2
  push_cast
  ring

theorem ex_one_over_64_is_integral : IsIntegral ℚ (ex (1 / 64)) :=
  ⟨Polynomial.X ^ 64 + Polynomial.C 1, Polynomial.monic_X_pow_add_C 1 (by norm_num), by
    simp only [Polynomial.eval₂_add, Polynomial.eval₂_X_pow, map_one, Polynomial.eval₂_one, ex_one_over_64_pow_64_eq_neg_one,
      neg_add_cancel]⟩

theorem ex_one_over_64_finrank_bound : finrank ℚ ℚ⟮ex (1 / 64)⟯ ≤ 64 := by
  rw [IntermediateField.adjoin.finrank ex_one_over_64_is_integral]
  have h := minpoly.min ℚ (ex (1 / 64)) (Polynomial.monic_X_pow_add_C (1 : ℚ) (n := 64) (by norm_num))
    (by rw [map_add, map_pow, Polynomial.aeval_X, Polynomial.aeval_C, map_one, ex_one_over_64_pow_64_eq_neg_one, neg_add_cancel])
  rw [Polynomial.degree_X_pow_add_C (by norm_num)] at h
  exact Polynomial.natDegree_le_of_degree_le h

theorem exists_number_field_extension_with_ex_one_over_64 (i : L →+* ℂ) : ∃ (K : Type) (_ : Field K) (_ : NumberField K) (j : K →+* ℂ)
    (f : L →+* K) (ζ : K), (∀ a, j (f a) = i a) ∧ j ζ = ex (1 / 64) ∧ finrank ℚ K ≤ 64 * finrank ℚ L := by
  let R := i.toRatAlgHom.fieldRange
  have modular_e6 : L ≃ₗ[ℚ] R := (AlgEquiv.ofInjectiveField i.toRatAlgHom).toLinearEquiv
  have := modular_e6.finiteDimensional
  have := IntermediateField.adjoin.finiteDimensional ex_one_over_64_is_integral
  let E := R ⊔ ℚ⟮ex (1 / 64)⟯
  have lift_to_zmod_p_pow : finrank ℚ E ≤ 64 * finrank ℚ L := by
    refine (IntermediateField.finrank_sup_le _ _).trans ?_
    rw [← modular_e6.finrank_eq, mul_comm]
    exact Nat.mul_le_mul_right _ ex_one_over_64_finrank_bound
  refine ⟨E, inferInstance, .of_module_finite ℚ _, E.val.toRingHom,
    i.codRestrict E fun a => (le_sup_left : R ≤ E) ⟨a, rfl⟩,
    ⟨ex (1 / 64), (le_sup_right : ℚ⟮ex (1 / 64)⟯ ≤ E) (IntermediateField.mem_adjoin_simple_self ℚ _)⟩,
    fun _ => rfl, rfl, lift_to_zmod_p_pow⟩

theorem log_height_invariant_under_field_iso {K F ι : Type} [Field K] [NumberField K] [Field F] [NumberField F] [Fintype ι]
    (e : K ≃ₐ[ℚ] F) (y : ι → K) : logHeight (fun c => e (y c)) = logHeight y := by
  have k := number_field_discriminant_height_bounds.height_axiom_structure.log_height_ratio_invariant e.toRingEquiv.toRingHom y
  rw [← e.toLinearEquiv.finrank_eq] at k
  have : (finrank ℚ K : ℝ) ≠ 0 := Nat.cast_ne_zero.2 finrank_pos.ne'
  exact (div_left_inj' this).1 k

theorem log_height_bound_under_ring_map {K ι : Type} [Field K] [NumberField K] [Fintype ι] (f : L →+* K) (y : ι → L)
    (hK : finrank ℚ K ≤ 64 * finrank ℚ L) : logHeight (fun c => f (y c)) ≤ 64 * logHeight y := by
  have k := number_field_discriminant_height_bounds.height_axiom_structure.log_height_ratio_invariant f y
  have d₀ : (0 : ℝ) < finrank ℚ L := Nat.cast_pos.2 finrank_pos
  have d₁ : (0 : ℝ) < finrank ℚ K := Nat.cast_pos.2 finrank_pos
  have h₀ : 0 ≤ logHeight y := Real.log_nonneg (one_le_mulHeight y)
  rw [div_eq_div_iff d₁.ne' d₀.ne'] at k
  have hK' : (finrank ℚ K : ℝ) ≤ 64 * finrank ℚ L := by exact_mod_cast hK
  refine le_of_mul_le_mul_right ?_ d₀
  rw [k]
  have := mul_le_mul_of_nonneg_right hK' h₀
  linarith

end root_of_unity_height_bounds

open root_of_unity_height_bounds Module Height

theorem height_bound_from_algebraic_independence_height_approximation_main_2 : root_of_unity_height_bounds := by
  intro g Ω L _ _ i y hy
  obtain ⟨K, _, _, j, f, ζ, hf, hζ, hK⟩ := exists_number_field_extension_with_ex_one_over_64 i
  obtain ⟨κ, infinite_place_coefficient_data, e⟩ := hy
  let z : theta_data_structure g 8 K := ⟨Ω.1, j, fun c => f (y c), Ω.2, ⟨ζ, by rw [hζ]; norm_num⟩,
    ⟨κ, infinite_place_coefficient_data, by rw [e]; ext c; simp [hf]⟩⟩
  obtain ⟨y', κ', e', hy'⟩ := z.exists_scaled_period_lattice (by norm_num) dvd_rfl
  let φ : K →ₐ[ℚ] abelian_variety_computability.algebraic_closure_Q_abelian_variety_classification := IsAlgClosed.lift
  let F : abelian_variety_computability.intermediate_field_Q_abelian_variety_classification := φ.fieldRange
  let lift_upper_half_plane : K ≃ₐ[ℚ] F := AlgEquiv.ofInjectiveField φ
  have := lift_upper_half_plane.toLinearEquiv.finiteDimensional
  have : NumberField F := { }
  refine ⟨F, this, j.comp lift_upper_half_plane.symm.toRingEquiv.toRingHom, fun c => lift_upper_half_plane (y' c), κ', ?_, ?_, ?_⟩
  · change matrix_quadratic_forms_2.theta_series_with_characteristic Ω.1 = _
    rw [e']
    ext c
    simp [z]
  · rw [← lift_upper_half_plane.toLinearEquiv.finrank_eq]
    omega
  · rw [log_height_invariant_under_field_iso]
    refine hy'.trans ((log_height_bound_under_ring_map f y hK).trans ?_)
    have : 0 ≤ logHeight y := Real.log_nonneg (one_le_mulHeight y)
    linarith

end matrix_quadratic_forms_2.height_approximation_main
