module
public import Proofs.cyclotomic_integrality
public import Proofs.integral_ring_hom_extension

@[expose] public section

noncomputable section

namespace bounded_height_framework.gaussian_theta_transformations

open MvPolynomial

variable {g M : ℕ}

theorem structure_weighted_generators.bounded_point_existence (P : structure_weighted_generators g M) {τ : Matrix (Fin g) (Fin g) ℂ}
    (hτ : symmetric_positive_definite_imag τ) : ∃ v : P.η → ℂ, ∀ (G : MvPolynomial P.witt_polynomial_data_index_type ℤ) (F : mv_polynomial_over_mv g),
      aeval P.eval_map_cyclotomic_quotient_ring_construction G = algebraMap (mv_polynomial_over_mv g) (fraction_ring_of_integral_domain g) F → ∀ x : invertible_matrix_opens g, x.1 none = 1 →
        matrix_from_extended_function x.1 = τ → aeval (Sum.elim (theta_series_zero_linear_term M τ) v) G = F.1 x := by
  classical
  have hC : ∀ {σ S : Type} [CommRing S] (f f' : MvPolynomial σ ℤ →+* S) (n : ℤ), f (C n) = f' (C n) :=
    fun f f' n => RingHom.congr_fun (RingHom.ext_int (f.comp C) (f'.comp C)) n
  obtain ⟨x₀, h_inv_matrix, term_ykskus⟩ := extend_invertible_matrix hτ 1
  let j := algebraMap (mv_polynomial_over_mv g) (fraction_ring_of_integral_domain g)
  have hj : Function.Injective j := IsFractionRing.injective (mv_polynomial_over_mv g) (fraction_ring_of_integral_domain g)
  let ι : MvPolynomial P.witt_polynomial_data_index_type ℤ ⧸ P.homogeneous_vanishing_ideal_matrix_quadratic_forms →+* fraction_ring_of_integral_domain g :=
    Ideal.Quotient.lift P.homogeneous_vanishing_ideal_matrix_quadratic_forms (aeval P.eval_map_cyclotomic_quotient_ring_construction).toRingHom fun a ha => ha
  have hι : Function.Injective ι := RingHom.lift_injective_of_ker_le_ideal _ _ le_rfl
  have h_quotient_eval_eq : ∀ G, ι (Ideal.Quotient.mk P.homogeneous_vanishing_ideal_matrix_quadratic_forms G) = aeval P.eval_map_cyclotomic_quotient_ring_construction G := fun G => rfl
  let e : mv_polynomial_over_mv g ≃+* j.range :=
    RingEquiv.ofBijective j.rangeRestrict
      ⟨fun a b h => hj (congrArg Subtype.val h), j.rangeRestrict_surjective⟩
  let A : Subring (MvPolynomial P.witt_polynomial_data_index_type ℤ ⧸ P.homogeneous_vanishing_ideal_matrix_quadratic_forms) := j.range.comap ι
  let φ : A →+* ℂ := (bounded_height_framework.ring_localization_derivation.smooth_function_subalgebra_ring_localization_derivation.branch_scalar x₀).toRingHom.comp
    (e.symm.toRingHom.comp ((ι.comp A.subtype).codRestrict j.range fun a => a.2))
  have hφ : ∀ (r : A) (F : mv_polynomial_over_mv g), ι r = j F → φ r = F.1 x₀ := by
    intro r F h
    have he : e.symm ⟨ι r, r.2⟩ = F := e.symm_apply_eq.mpr (Subtype.ext h)
    change bounded_height_framework.ring_localization_derivation.smooth_function_subalgebra_ring_localization_derivation.branch_scalar x₀ (e.symm ⟨ι r, r.2⟩) = F.1 x₀
    rw [he]
    rfl
  have intermediate_field_element_is_algebraic : ∀ a, Ideal.Quotient.mk P.homogeneous_vanishing_ideal_matrix_quadratic_forms (X (Sum.inl a)) ∈ A := fun a =>
    ⟨scaled_matrix_function M a, by simp [h_quotient_eval_eq, structure_weighted_generators.eval_map_cyclotomic_quotient_ring_construction, embed_into_ring_of_integers, j]⟩
  let ring_hom_eval_2 : MvPolynomial (derivation_rank_kernel_structure g M) ℤ →+* A :=
    eval₂Hom (Int.castRingHom A) fun a => ⟨_, intermediate_field_element_is_algebraic a⟩
  have theta_le_ssup : ι.comp ((algebraMap A (MvPolynomial P.witt_polynomial_data_index_type ℤ ⧸ P.homogeneous_vanishing_ideal_matrix_quadratic_forms)).comp ring_hom_eval_2) =
      eval₂Hom (Int.castRingHom (fraction_ring_of_integral_domain g)) (embed_into_ring_of_integers M) := by
    refine MvPolynomial.ringHom_ext (fun n => ?_) (fun a => ?_)
    · exact hC _ _ n
    · simp only [RingHom.comp_apply, ring_hom_eval_2, eval₂Hom_X']
      exact (h_quotient_eval_eq (X (Sum.inl a))).trans (by simp [structure_weighted_generators.eval_map_cyclotomic_quotient_ring_construction])
  have hX : ∀ i, Ideal.Quotient.mk P.homogeneous_vanishing_ideal_matrix_quadratic_forms (X i) ∈
      integralClosure A (MvPolynomial P.witt_polynomial_data_index_type ℤ ⧸ P.homogeneous_vanishing_ideal_matrix_quadratic_forms) := by
    rintro (a | y)
    · exact (integralClosure A _).algebraMap_mem ⟨_, intermediate_field_element_is_algebraic a⟩
    · obtain ⟨q, hq, zero_character_bounded_denominator⟩ := P.integral y
      refine ⟨q.map ring_hom_eval_2, hq.map ring_hom_eval_2, hι ?_⟩
      rw [Polynomial.eval₂_map, Polynomial.hom_eval₂, theta_le_ssup, map_zero, h_quotient_eval_eq]
      simpa [structure_weighted_generators.eval_map_cyclotomic_quotient_ring_construction] using zero_character_bounded_denominator
  have : Algebra.IsIntegral A (MvPolynomial P.witt_polynomial_data_index_type ℤ ⧸ P.homogeneous_vanishing_ideal_matrix_quadratic_forms) := by
    refine ⟨fun r => ?_⟩
    obtain ⟨G, rfl⟩ := Ideal.Quotient.mk_surjective r
    change Ideal.Quotient.mk P.homogeneous_vanishing_ideal_matrix_quadratic_forms G ∈ integralClosure A _
    induction G using MvPolynomial.induction_on with
    | C n =>
      rw [show Ideal.Quotient.mk P.homogeneous_vanishing_ideal_matrix_quadratic_forms (C n) = (n : MvPolynomial P.witt_polynomial_data_index_type ℤ ⧸ P.homogeneous_vanishing_ideal_matrix_quadratic_forms) from
        eq_intCast ((Ideal.Quotient.mk P.homogeneous_vanishing_ideal_matrix_quadratic_forms).comp C) n]
      exact intCast_mem _ n
    | add p q hp hq => rw [map_add]; exact add_mem hp hq
    | mul_X p i hp => rw [map_mul]; exact mul_mem hp (hX i)
  obtain ⟨ψ, hψ⟩ := bounded_height_framework.ring_localization_derivation.integral_extension_of_ring_hom
    (B := MvPolynomial P.witt_polynomial_data_index_type ℤ ⧸ P.homogeneous_vanishing_ideal_matrix_quadratic_forms) φ (by
    intro a ha
    rw [RingHom.mem_ker] at ha ⊢
    rw [show a = 0 from Subtype.ext ha, map_zero])
  refine ⟨fun y => ψ (Ideal.Quotient.mk P.homogeneous_vanishing_ideal_matrix_quadratic_forms (X (Sum.inr y))), ?_⟩
  intro G F h_option_equiv_eq x hx1 h_decomposition_5
  have hx : x = x₀ := by
    refine Subtype.ext (funext fun o => ?_)
    rcases o with _ | p
    · exact hx1.trans term_ykskus.symm
    · exact congrFun (symmetric_matrix_construction_injective (h_decomposition_5.trans h_inv_matrix.symm)) p
  subst hx
  have h_psi_eq_phi : ∀ r : A, ψ r = φ r := fun r => RingHom.congr_fun hψ r
  have key : (aeval (Sum.elim (theta_series_zero_linear_term M τ) fun y =>
      ψ (Ideal.Quotient.mk P.homogeneous_vanishing_ideal_matrix_quadratic_forms (X (Sum.inr y))))).toRingHom =
      ψ.comp (Ideal.Quotient.mk P.homogeneous_vanishing_ideal_matrix_quadratic_forms) := by
    refine MvPolynomial.ringHom_ext (fun n => ?_) (fun i => ?_)
    · exact hC _ _ n
    · rcases i with a | y
      · have h := h_psi_eq_phi ⟨_, intermediate_field_element_is_algebraic a⟩
        rw [hφ _ (scaled_matrix_function M a) (by simp [h_quotient_eval_eq, structure_weighted_generators.eval_map_cyclotomic_quotient_ring_construction, embed_into_ring_of_integers, j]),
          eval_of_single_coefficient, hx1, h_decomposition_5, one_mul] at h
        simpa using h.symm
      · simp
  have hmem : Ideal.Quotient.mk P.homogeneous_vanishing_ideal_matrix_quadratic_forms G ∈ A := ⟨F, by rw [h_quotient_eval_eq, h_option_equiv_eq]⟩
  exact (RingHom.congr_fun key G).trans ((h_psi_eq_phi ⟨_, hmem⟩).trans (hφ _ F (by rw [h_quotient_eval_eq, h_option_equiv_eq])))

end bounded_height_framework.gaussian_theta_transformations
