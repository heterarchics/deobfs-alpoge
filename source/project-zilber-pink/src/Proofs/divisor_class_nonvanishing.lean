import Proofs.diophantine_approximation

set_option autoImplicit false
noncomputable section
namespace almost_complex_lattice_automorphic.H.U
open Matrix Complex matrix_quadratic_form_bounds.linear_recurrence_and_polynomial_bounds matrix_quadratic_form_bounds.number_theoretic_transfer.height_bound_thue_siegel
open MvPolynomial (aeval eval monomial)
open matrix_quadratic_form_bounds.F (proportional_entries_from)
open matrix_quadratic_form_bounds.number_theoretic_transfer (bounded_prime_ideal valuation_ring_contraction filter_add_step)
open scoped IntermediateField
open NumberField

theorem p_adic_lift_bound {D : data_bundle_almost_complex_lattice_automorphic} (C : D.galois_descent_data_approximation_admissibility) {y} (h : y ∈ D.X) (O : ValuationSubring ℂ) :
    ∃ c₀, C.θ 3 y c₀ ≠ 0 ∧ ∀ c, proportional_entries_from (C.θ 3) c₀ y c ∈ O := by
  obtain ⟨i, hi⟩ := Function.ne_iff.1 ((C.base 3 three_pos dvd_rfl).1.model.ne y h)
  have : Nonempty (Fin (C.r 3)) := ⟨i⟩
  obtain ⟨c₀, hc⟩ := Finite.exists_max fun c => O.valuation (C.θ 3 y c)
  exact ⟨c₀, fun e => hi (by simpa [e] using hc i), fun c => by
    rw [← O.valuation_le_one_iff, proportional_entries_from, map_div₀]; exact div_le_one_of_le₀ (hc c) zero_le⟩
theorem root_property_holds : true_case_hypothesis_bundle := by
  intro field_automorphism_transfer_instance fr left_kernel_of_one_minus_eps hH D C ζ z m₀ eval_shift_hom
  classical
  obtain ⟨a, a0, ho, fx, pair_action_identity⟩ := zeta z.1
  obtain ⟨c, cl⟩ := main_bad_prime_application (m₀ := m₀) field_automorphism_transfer_instance fr left_kernel_of_one_minus_eps hH z eval_shift_hom (Fintype.equivFin _).toEmbedding ho
  generalize Fintype.card (extended_configuration_data (C.r 3) Empty) = m at cl
  have pa := matrix_quadratic_form_bounds.number_theoretic_transfer.height_bound_thue_siegel.rho_structure.identity_is_polynomial_growth.mul (.const a)
  obtain ⟨d, hd⟩ := (((matrix_quadratic_form_bounds.number_theoretic_transfer.height_bound_thue_siegel.rho_structure.const (m * ((C.r 3 + 6) * (a + 1)) + 1)).mul (pa.pow 2)).add
    ((matrix_quadratic_form_bounds.number_theoretic_transfer.height_bound_thue_siegel.rho_structure.const (C.r 3)).mul ((matrix_quadratic_form_bounds.number_theoretic_transfer.height_bound_thue_siegel.rho_structure.const (2 ^ C.r 3)).mul (pa.mul (.const (C.r 3)))))).add (.const a)
  refine ⟨m, d + c, fun y k η U N P v 𝒬 opaque_X_property_from_group_data hs block_sign_matrix hpr lie_adjoint_and_bilinear_forms hk hQ => ?_⟩
  have := opaque_X_property_from_group_data.2.1
  have : NumberField k := NumberField.of_module_finite ℚ _
  obtain ⟨k₁, _, le, conditional_vector_map, r⟩ := pair_action_identity k
  replace r := r.trans (Nat.mul_le_mul_right a hk)
  replace hd := (hd P lie_adjoint_and_bilinear_forms).trans (Nat.pow_le_pow_right (by omega) (Nat.le_add_right d c))
  beta_reduce at hd
  rw [← Nat.cast_pow]
  generalize P ^ (d + c) = B at hd ⊢
  refine (main_conjunction_structure.inst_or (W := compatible_subring_structure C ζ m₀ m c B η y v) (· ∣ a) a.cast_nonneg (mul_nonneg (Nat.cast_nonneg _) le_rfl)
    (fun s h => sum_log_primes_bound_diophantine_approximation_valuation_3_2 a0 s fun p b => ⟨(hQ p (h p b).1).1, (h p b).2⟩) fun s _ h => main_conjunction_structure.covers_log_bound_uniform_additive
      (ι := Fin (C.r 3) × Finset (Fin (C.r 3)) × (k₁ →+* ℂ) × Fin (C.r 3)) (fun i p => C.θ 3 y i.1 ≠ 0 ∧ i.2.1 ∈ C.𝒯 3 ∧
        bad_prime_condition ζ (proportional_entries_from (C.θ 3) i.1 y) i.2.1 i.2.2.1 i.2.2.2 p) le_rfl (fun p b => ?_) fun i t ⟨p, b⟩ g => .one_2
      (cl y k k₁ η U N v _ _ _ _ t B opaque_X_property_from_group_data hs le conditional_vector_map block_sign_matrix hpr (g p b).1 (g p b).2.1 ((Nat.mul_le_mul_left _
        (Nat.pow_le_pow_left r 2)).trans (by omega)) ⟨p, b⟩ fun p b => (g p b).2.2)).mono
    (W' := compatible_subring_structure C ζ m₀ m (d + c) B η y v) (fun s h => h.mono hs.1 le_rfl (Nat.le_add_left _ _)) ?_ ?_
  · obtain ⟨pp, O, vp, option_condition, g⟩ := hQ p (h p b).1
    obtain ⟨σ, iterated_f_final_property, x, bounded_eigenvector_unit_properties, mv, gen⟩ := g rfl
    obtain ⟨c₀, n0, mem⟩ := p_adic_lift_bound C opaque_X_property_from_group_data.1 O
    have f := fx O σ (valuation_nat_eq_one_when_coprime O vp pp (h p b).2) iterated_f_final_property
    obtain ⟨T, hT, un⟩ : ∃ T ∈ C.𝒯 3, O.valuation (∏ c ∈ T, proportional_entries_from (C.θ 3) c₀ y c) = 1 := by
      by_contra! q
      exact option_condition.1 ⟨c₀, mem, n0, fun T t => ((O.valuation_le_one_iff _).2 (prod_mem fun c _ => mem c)).lt_of_ne (q T t)⟩ rfl
    have : Nonempty (Fin (C.r 3)) := ⟨c₀⟩
    obtain ⟨c₁, max_bound_bounded_arithmetic_instances_3_2⟩ := Finite.exists_max fun c => O.valuation (proportional_entries_from (C.θ 3) c₀ y c - σ (proportional_entries_from (C.θ 3) c₀ y c))
    refine ⟨(c₀, T, (σ : ℂ →+* ℂ).comp (algebraMap k₁ ℂ), c₁), n0, hT, pp, O, σ, vp, iterated_f_final_property, f, fun _ => rfl, fun e => mv ?_, un, mem, max_bound_bounded_arithmetic_instances_3_2⟩
    have q : ∀ c, σ (proportional_entries_from (C.θ 3) c₀ y c) = proportional_entries_from (C.θ 3) c₀ y c := fun c => by
      have := max_bound_bounded_arithmetic_instances_3_2 c
      rw [e, sub_self, map_zero, le_zero_iff, map_eq_zero, sub_eq_zero] at this
      exact this.symm
    let F : vector_field_and_frame_conditions := ((σ : ℂ →+* ℂ).eqLocusField (RingHom.id ℂ)).toIntermediateField fun q => map_ratCast σ q
    refine (gen.2 (k ⊓ F) ⟨opaque_X_property_from_group_data.1, FiniteDimensional.of_injective (IntermediateField.inclusion (inf_le_left : k ⊓ F ≤ k)).toLinearMap
      (IntermediateField.inclusion_injective (inf_le_left : k ⊓ F ≤ k)), ⟨opaque_X_property_from_group_data.2.2.1, ring_aut_fixes_primitive_root z f⟩, fun i j => ⟨opaque_X_property_from_group_data.2.2.2 i j, ?_⟩⟩ bounded_eigenvector_unit_properties).2
    rw [← div_div_div_cancel_right₀ n0]
    exact F.div_mem (q i) (q j)
  · simp only [Fintype.card_prod, Fintype.card_fin, Fintype.card_finset, NumberField.Embeddings.card, mul_one]
    exact le_trans (by gcongr) (le_trans (by omega) hd : C.r 3 * (2 ^ C.r 3 * (P * a * C.r 3)) ≤ B)
  · have : (a : ℝ) ≤ B := Nat.cast_le.2 (by omega)
    have := div_nonneg hs.1 P.cast_nonneg
    linarith

end almost_complex_lattice_automorphic.H.U
