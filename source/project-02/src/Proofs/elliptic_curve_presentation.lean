import Proofs.derivation_presentation_structure

noncomputable section

namespace bounded_height_framework.smooth_proper_integral_curve.derivation_interpolation_data



namespace curve_presentation_derivations
open MvPolynomial

section
variable {A : Type} [CommRing A]

def algebra_presentation_from_quadratic (f : MvPolynomial (Fin 2) A) : Algebra.Presentation A (quotient_by_polynomial f) (Fin 2) (Fin 1) where
  __ := Algebra.Generators.naive (I := Ideal.span {f})
  relation := ![f]
  span_range_relation_eq_ker := by
    rw [Algebra.Generators.ker_naive]
    simp

theorem aeval_equals_quotient_mk (f p : MvPolynomial (Fin 2) A) :
    aeval (algebra_presentation_from_quadratic f).val p = Ideal.Quotient.mk (Ideal.span {f}) p := by
  rw [← Ideal.Quotient.mkₐ_eq_mk A, aeval_unique (Ideal.Quotient.mkₐ A (Ideal.span {f}))]
  rfl

theorem jacobian_identity_curve_presentation_derivations (f p : MvPolynomial (Fin 2) A) :
    jacobian_determinant_field_extension_valuation (algebra_presentation_from_quadratic f).relation p = pderiv 0 p * pderiv 1 f - pderiv 1 p * pderiv 0 f := by
  simp [jacobian_determinant_field_extension_valuation, Matrix.det_fin_two, algebra_presentation_from_quadratic]

end

section
variable {A : Type} [CommRing A]

abbrev elliptic_curve_poly_curve_presentation_derivations (a : A) : MvPolynomial (Fin 2) A :=
  MvPolynomial.X 0 * MvPolynomial.X 1 - MvPolynomial.C a

def choose_transition (a : A) : quotient_by_polynomial (elliptic_curve_poly_curve_presentation_derivations a) →ₐ[A] A ⧸ Ideal.span {a} :=
  Ideal.Quotient.liftₐ _ (aeval fun _ => 0) fun x hx => by
    obtain ⟨c, rfl⟩ := Ideal.mem_span_singleton'.mp hx
    simp

theorem quotient_eval_mk_eq_aeval (a : A) (p : MvPolynomial (Fin 2) A) :
    choose_transition a (Ideal.Quotient.mk _ p) = aeval (fun _ => 0) p := rfl

theorem pair_index_to_nat (left_kernel_of_one_minus_eps : every_presentation_admits_compatible_derivation) (a : A) :
    ∃ δ : Derivation A (quotient_by_polynomial (elliptic_curve_poly_curve_presentation_derivations a)) (quotient_by_polynomial (elliptic_curve_poly_curve_presentation_derivations a)), derivation_is_jacobian δ ∧ derivation_formally_unramified δ ∧
      (Ideal.span (Set.range δ) = ⊤ ↔ IsUnit a) := by
  obtain ⟨δ, hδ⟩ := left_kernel_of_one_minus_eps A (quotient_by_polynomial (elliptic_curve_poly_curve_presentation_derivations a)) 1 (algebra_presentation_from_quadratic (elliptic_curve_poly_curve_presentation_derivations a))
  have key : ∀ p, δ (Ideal.Quotient.mk _ p) = Ideal.Quotient.mk _
      (pderiv 0 p * MvPolynomial.X 0 - pderiv 1 p * MvPolynomial.X 1) := by
    intro p
    have := hδ p
    rw [aeval_equals_quotient_mk, aeval_equals_quotient_mk, jacobian_identity_curve_presentation_derivations] at this
    rw [this]
    simp
  have hx : ∀ i, Ideal.Quotient.mk _ (MvPolynomial.X i) ∈ Ideal.span (Set.range δ) := by
    have h0 := Ideal.subset_span (s := Set.range δ) ⟨Ideal.Quotient.mk _ (MvPolynomial.X 0), rfl⟩
    have h1 := Ideal.subset_span (s := Set.range δ) ⟨Ideal.Quotient.mk _ (MvPolynomial.X 1), rfl⟩
    rw [key] at h0 h1
    have h_coeff_eq_15 := (Ideal.span (Set.range δ)).neg_mem h1
    intro i
    fin_cases i
    · simpa using h0
    · simpa using h_coeff_eq_15
  refine ⟨δ, ⟨1, algebra_presentation_from_quadratic (elliptic_curve_poly_curve_presentation_derivations a), hδ⟩, ?_, ?_⟩
  · have hcomp : (Ideal.Quotient.mkₐ A (Ideal.span (Set.range δ))).comp
        (Ideal.Quotient.mkₐ A (Ideal.span {elliptic_curve_poly_curve_presentation_derivations a})) =
        (Algebra.ofId A _).comp (aeval fun _ => (0 : A)) := by
      ext i
      simpa [Ideal.Quotient.eq_zero_iff_mem] using hx i
    refine Algebra.FormallyUnramified.of_surjective (Algebra.ofId A _) ?_
    intro z
    obtain ⟨b, rfl⟩ := Ideal.Quotient.mk_surjective z
    obtain ⟨p, rfl⟩ := Ideal.Quotient.mk_surjective b
    exact ⟨aeval (fun _ => (0 : A)) p, (AlgHom.congr_fun hcomp p).symm⟩
  · constructor
    · intro h
      have hle : Ideal.span (Set.range δ) ≤ RingHom.ker (choose_transition a).toRingHom := by
        rw [Ideal.span_le]
        rintro _ ⟨b, rfl⟩
        obtain ⟨p, rfl⟩ := Ideal.Quotient.mk_surjective b
        rw [SetLike.mem_coe, RingHom.mem_ker, key]
        change choose_transition a _ = 0
        rw [quotient_eval_mk_eq_aeval]
        simp
      have h1 := hle (h ▸ Submodule.mem_top : (1 : quotient_by_polynomial (elliptic_curve_poly_curve_presentation_derivations a)) ∈ Ideal.span (Set.range δ))
      rw [RingHom.mem_ker, map_one] at h1
      rw [← Ideal.span_singleton_eq_top, ← Ideal.Quotient.zero_eq_one_iff, h1]
    · intro hu
      apply Ideal.eq_top_of_isUnit_mem _ (hx 0)
      have hm : Ideal.Quotient.mk (Ideal.span {elliptic_curve_poly_curve_presentation_derivations a}) (MvPolynomial.X 0) *
          Ideal.Quotient.mk _ (MvPolynomial.X 1) = Ideal.Quotient.mk _ (MvPolynomial.C a) := by
        rw [← map_mul, Ideal.Quotient.eq]
        exact Ideal.subset_span rfl
      have hu' := hu.map ((Ideal.Quotient.mk (Ideal.span {elliptic_curve_poly_curve_presentation_derivations a})).comp MvPolynomial.C)
      rw [RingHom.comp_apply, ← hm] at hu'
      exact isUnit_of_mul_isUnit_left hu'
end

section

abbrev weierstrass_y2_x3 : MvPolynomial (Fin 2) ℚ := MvPolynomial.X 0 ^ 2 - MvPolynomial.X 1 ^ 3

def global_map (c : ℚ) : MvPolynomial (Fin 2) ℚ →ₐ[ℚ] DualNumber ℚ := aeval ![0, c • DualNumber.eps]

theorem eps_squared_zero (c : ℚ) : (c • DualNumber.eps : DualNumber ℚ) ^ 2 = 0 := by
  rw [sq, smul_mul_smul_comm, DualNumber.eps_mul_eps, smul_zero]

theorem dual_eval_X1 (c : ℚ) : global_map c (MvPolynomial.X 1) = c • DualNumber.eps := by
  simp [global_map]

theorem weierstrass_maps_to_zero (c : ℚ) : global_map c weierstrass_y2_x3 = 0 := by
  simp [global_map, weierstrass_y2_x3, pow_succ]

theorem partial_x_weierstrass_maps_to_zero (c : ℚ) : global_map c (pderiv 0 weierstrass_y2_x3) = 0 := by
  simp [global_map, weierstrass_y2_x3]

theorem partial_y_weierstrass_maps_to_zero (c : ℚ) : global_map c (pderiv 1 weierstrass_y2_x3) = 0 := by
  simp [global_map, weierstrass_y2_x3, eps_squared_zero]

def weierstrass_quotient_to_dual (c : ℚ) : quotient_by_polynomial weierstrass_y2_x3 →ₐ[ℚ] DualNumber ℚ :=
  Ideal.Quotient.liftₐ _ (global_map c) fun x hx => by
    obtain ⟨d, rfl⟩ := Ideal.mem_span_singleton'.mp hx
    rw [map_mul, weierstrass_maps_to_zero, mul_zero]

theorem weierstrass_quotient_mk_eq_eval (c : ℚ) (p : MvPolynomial (Fin 2) ℚ) :
    weierstrass_quotient_to_dual c (Ideal.Quotient.mk _ p) = global_map c p := rfl

theorem derivation_existence_weierstrass (left_kernel_of_one_minus_eps : every_presentation_admits_compatible_derivation) :
    ∃ δ : Derivation ℚ (quotient_by_polynomial weierstrass_y2_x3) (quotient_by_polynomial weierstrass_y2_x3), derivation_is_jacobian δ ∧ ¬ derivation_formally_unramified δ := by
  obtain ⟨δ, hδ⟩ := left_kernel_of_one_minus_eps ℚ (quotient_by_polynomial weierstrass_y2_x3) 1 (algebra_presentation_from_quadratic weierstrass_y2_x3)
  have key : ∀ p, δ (Ideal.Quotient.mk _ p) = Ideal.Quotient.mk _
      (pderiv 0 p * pderiv 1 weierstrass_y2_x3 - pderiv 1 p * pderiv 0 weierstrass_y2_x3) := by
    intro p
    have := hδ p
    rw [aeval_equals_quotient_mk, aeval_equals_quotient_mk, jacobian_identity_curve_presentation_derivations] at this
    exact this
  refine ⟨δ, ⟨1, algebra_presentation_from_quadratic weierstrass_y2_x3, hδ⟩, fun hN => ?_⟩
  have hle : ∀ c, Ideal.span (Set.range δ) ≤ RingHom.ker (weierstrass_quotient_to_dual c).toRingHom := by
    intro c
    rw [Ideal.span_le]
    rintro _ ⟨b, rfl⟩
    obtain ⟨p, rfl⟩ := Ideal.Quotient.mk_surjective b
    rw [SetLike.mem_coe, RingHom.mem_ker, key]
    change weierstrass_quotient_to_dual c _ = 0
    rw [weierstrass_quotient_mk_eq_eval, map_sub, map_mul, map_mul, partial_x_weierstrass_maps_to_zero, partial_y_weierstrass_maps_to_zero, mul_zero, mul_zero, sub_zero]
  let g : ℚ → (quotient_by_polynomial weierstrass_y2_x3 ⧸ Ideal.span (Set.range δ)) →ₐ[ℚ] DualNumber ℚ := fun c =>
    Ideal.Quotient.liftₐ _ (weierstrass_quotient_to_dual c) fun x hx => hle c hx
  let I : Ideal (DualNumber ℚ) := Ideal.span {DualNumber.eps}
  have hI : IsNilpotent I := ⟨2, by
    rw [Ideal.span_singleton_pow, sq, DualNumber.eps_mul_eps, Ideal.zero_eq_bot,
      Ideal.span_singleton_eq_bot]⟩
  have hmem : ∀ c : ℚ, c • DualNumber.eps ∈ I := fun c => by
    rw [Algebra.smul_def]
    exact Ideal.mul_mem_left _ _ (Ideal.mem_span_singleton_self _)
  have hcomp : (Ideal.Quotient.mkₐ ℚ I).comp (global_map 1) = (Ideal.Quotient.mkₐ ℚ I).comp (global_map 2) := by
    ext i
    fin_cases i
    · simp [global_map]
    · change Ideal.Quotient.mk I (global_map 1 (MvPolynomial.X 1)) =
        Ideal.Quotient.mk I (global_map 2 (MvPolynomial.X 1))
      rw [dual_eval_X1, dual_eval_X1, Ideal.Quotient.eq_zero_iff_mem.mpr (hmem 1),
        Ideal.Quotient.eq_zero_iff_mem.mpr (hmem 2)]
  have : Algebra.FormallyUnramified ℚ (quotient_by_polynomial weierstrass_y2_x3 ⧸ Ideal.span (Set.range δ)) := hN
  have heq : g 1 = g 2 := by
    refine Algebra.FormallyUnramified.ext (I := I) hI fun z => ?_
    obtain ⟨b, rfl⟩ := Ideal.Quotient.mk_surjective z
    obtain ⟨p, rfl⟩ := Ideal.Quotient.mk_surjective b
    exact AlgHom.congr_fun hcomp p
  have h12 := congrArg TrivSqZeroExt.snd
    (AlgHom.congr_fun heq (Ideal.Quotient.mk _ (Ideal.Quotient.mk _ (MvPolynomial.X 1))))
  change TrivSqZeroExt.snd (global_map 1 (MvPolynomial.X 1)) =
    TrivSqZeroExt.snd (global_map 2 (MvPolynomial.X 1))
    at h12
  rw [dual_eval_X1, dual_eval_X1] at h12
  norm_num at h12

end
end curve_presentation_derivations

theorem curve_presentation_derivations : implies_scheme_function_field_main_construction_13 := by
  intro _ left_kernel_of_one_minus_eps
  refine ⟨fun A _ a f hf => ?_, fun f hf => ?_⟩
  · subst hf
    exact curve_presentation_derivations.pair_index_to_nat left_kernel_of_one_minus_eps a
  · subst hf
    exact curve_presentation_derivations.derivation_existence_weierstrass left_kernel_of_one_minus_eps

end bounded_height_framework.smooth_proper_integral_curve.derivation_interpolation_data
