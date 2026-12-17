import Proofs.cone_existence_chain
import Proofs.finite_gen_preservation
import Proofs.projective_vanishing_ideal

noncomputable section

open MvPolynomial bounded_height_framework_2.V.extended_scheme_height_properties

namespace bounded_height_framework_2.main_multivariable_approximation.cone_bound_implication_chain.polynomial_embedding_extension

section Spread

variable {σ τ : Type} (ι : τ → σ)

def lift_to_QD {L : Type} [Zero L] (y : τ → L) : σ → L := Function.extend ι y 0

def restrict_mv_polynomial_polynomial_embedding_extension {R : Type} [CommRing R] (P : MvPolynomial σ R) : MvPolynomial τ R :=
  aeval (lift_to_QD ι X) P

variable {ι}

theorem extend_agrees_on_range {L : Type} [Zero L] (hι : Function.Injective ι) (y : τ → L) (j : τ) :
    lift_to_QD ι y (ι j) = y j :=
  hι.extend_apply y 0 j

theorem extend_zero_outside_range {L : Type} [Zero L] (y : τ → L) {i : σ}
    (hi : i ∉ Set.range ι) :
    lift_to_QD ι y i = 0 := by
  rw [lift_to_QD, Function.extend_apply' _ _ _ hi, Pi.zero_apply]

theorem extend_left_inverse_of_vanishing {L : Type} [Zero L] (hι : Function.Injective ι) (x : σ → L)
    (hx : ∀ i ∉ Set.range ι, x i = 0) : lift_to_QD ι (x ∘ ι) = x := by
  funext i
  by_cases hi : i ∈ Set.range ι
  · obtain ⟨j, rfl⟩ := hi
    exact extend_agrees_on_range hι _ j
  · rw [extend_zero_outside_range _ hi, hx i hi]

theorem weighted_eval_smul {L : Type} [MulZeroClass L] (hι : Function.Injective ι) (c : L)
    (y : τ → L) :
    lift_to_QD ι (c • y) = c • lift_to_QD ι y := by
  funext i
  by_cases hi : i ∈ Set.range ι
  · obtain ⟨j, rfl⟩ := hi
    simp only [Pi.smul_apply, extend_agrees_on_range hι]
  · simp only [Pi.smul_apply, extend_zero_outside_range _ hi, smul_zero]

theorem extend_injective_polynomial_embedding_extension {L : Type} [Zero L] (hι : Function.Injective ι) :
    Function.Injective (lift_to_QD (L := L) ι) := by
  intro y y' h
  funext j
  rw [← extend_agrees_on_range hι y j, ← extend_agrees_on_range hι y' j, h]

theorem aeval_restrict_commutes {R L : Type} [CommRing R] [CommRing L] [Algebra R L]
    (hι : Function.Injective ι) (y : τ → L) (P : MvPolynomial σ R) :
    aeval y (restrict_mv_polynomial_polynomial_embedding_extension ι P) = aeval (lift_to_QD ι y) P := by
  change aeval y (bind₁ (lift_to_QD ι X) P) = _
  rw [aeval_bind₁]
  congr 2
  funext i
  by_cases hi : i ∈ Set.range ι
  · obtain ⟨j, rfl⟩ := hi
    rw [extend_agrees_on_range hι, extend_agrees_on_range hι, aeval_X]
  · rw [extend_zero_outside_range _ hi, extend_zero_outside_range _ hi, map_zero]

theorem rename_preserves_homogeneity {R : Type} [CommRing R] (hι : Function.Injective ι)
    {P : MvPolynomial σ R} {e : ℕ} (hP : P.IsHomogeneous e) :
    (restrict_mv_polynomial_polynomial_embedding_extension ι P).IsHomogeneous e := by
  have h := hP.aeval (lift_to_QD ι X) (n := 1) fun i => by
    by_cases hi : i ∈ Set.range ι
    · obtain ⟨j, rfl⟩ := hi
      rw [extend_agrees_on_range hι]
      exact isHomogeneous_X R j
    · rw [extend_zero_outside_range _ hi]
      exact isHomogeneous_zero _ _ _
  simpa [restrict_mv_polynomial_polynomial_embedding_extension] using h

theorem rename_injective_id {R : Type} [CommRing R] (hι : Function.Injective ι)
    (G : MvPolynomial τ R) :
    restrict_mv_polynomial_polynomial_embedding_extension ι (rename ι G) = G := by
  rw [restrict_mv_polynomial_polynomial_embedding_extension, aeval_rename]
  have : (lift_to_QD ι X ∘ ι : τ → MvPolynomial τ R) = X := funext fun j => extend_agrees_on_range hι _ j
  rw [this, aeval_X_left_apply]

end Spread

section Model

variable {F : Type} [Field F] (V : projective_scheme_data F)

theorem eval_eq_zero_iff_mem_ideal (i : Fin (V.M + 1)) : V.coeff_in_W_of_sum_mem i = 0 ↔ X i ∈ V.ideal := by
  rw [projective_scheme_data.coeff_in_W_of_sum_mem, map_eq_zero_iff _ (IsFractionRing.injective _ _),
    Ideal.Quotient.eq_zero_iff_mem]

theorem aeval_via_quotient (P : MvPolynomial (Fin (V.M + 1)) F) :
    aeval V.coeff_in_W_of_sum_mem P = algebraMap _ V.homogeneous_fraction_ring (Ideal.Quotient.mk V.ideal P) := by
  induction P using MvPolynomial.induction_on with
  | C a =>
    rw [aeval_C, IsScalarTower.algebraMap_apply F (MvPolynomial (Fin (V.M + 1)) F ⧸ V.ideal)
      V.homogeneous_fraction_ring]
    rfl
  | add p q hp hq => rw [map_add, hp, hq, map_add, map_add]
  | mul_X p i hp => rw [map_mul, hp, aeval_X, projective_scheme_data.coeff_in_W_of_sum_mem, map_mul, map_mul]

theorem aeval_eq_zero_iff_mem_ideal (P : MvPolynomial (Fin (V.M + 1)) F) :
    aeval V.coeff_in_W_of_sum_mem P = 0 ↔ P ∈ V.ideal := by
  rw [aeval_via_quotient, map_eq_zero_iff _ (IsFractionRing.injective _ _), Ideal.Quotient.eq_zero_iff_mem]

variable {m : ℕ} {ι : Fin (m + 1) → Fin (V.M + 1)}

variable (ι) in
def boltzmann_factor : Fin (V.M + 1) → V.homogeneous_fraction_ring := fun i => V.coeff_in_W_of_sum_mem i / V.coeff_in_W_of_sum_mem (ι 0)

variable (hS : ∀ i, X i ∉ V.ideal ↔ i ∈ Set.range ι)
include hS

theorem eval_nonzero_on_range (j : Fin (m + 1)) : V.coeff_in_W_of_sum_mem (ι j) ≠ 0 := fun h =>
  (hS (ι j)).2 ⟨j, rfl⟩ ((eval_eq_zero_iff_mem_ideal V _).1 h)

theorem eval_zero_off_range {i : Fin (V.M + 1)} (hi : i ∉ Set.range ι) : V.coeff_in_W_of_sum_mem i = 0 :=
  (eval_eq_zero_iff_mem_ideal V i).2 (not_not.1 fun h => hi ((hS i).1 h))

theorem aeval_normalized_vanishes_iff_ideal {P : MvPolynomial (Fin (V.M + 1)) F} {e : ℕ}
    (hP : P.IsHomogeneous e) :
    aeval (boltzmann_factor V ι) P = 0 ↔ P ∈ V.ideal := by
  have hr : boltzmann_factor V ι = (V.coeff_in_W_of_sum_mem (ι 0))⁻¹ • V.coeff_in_W_of_sum_mem := funext fun i => by
    simp [boltzmann_factor, div_eq_inv_mul]
  rw [hr, vanishing_ideal_projective.aeval_homogeneous_scaling_extension hP, mul_eq_zero, aeval_eq_zero_iff_mem_ideal]
  simp [eval_nonzero_on_range V hS 0]

def adjoin_generators : Fin (m + 1) → V.function_field_adjoin := fun j =>
  ⟨boltzmann_factor V ι (ι j),
    IntermediateField.subset_adjoin F _ ⟨ι j, ι 0, (hS (ι 0)).2 ⟨0, rfl⟩, rfl⟩⟩

theorem adjoin_generators_coe (j : Fin (m + 1)) : (adjoin_generators V hS j : V.homogeneous_fraction_ring) = boltzmann_factor V ι (ι j) := rfl

theorem adjoin_generators_span_top : IntermediateField.adjoin F (Set.range (adjoin_generators V hS)) = ⊤ := by
  set A := IntermediateField.adjoin F (Set.range (adjoin_generators V hS)) with hA
  have hle : V.function_field_adjoin ≤ A.map V.function_field_adjoin.val := by
    refine IntermediateField.adjoin_le_iff.2 ?_
    rintro _ ⟨i, j, hj, rfl⟩
    obtain ⟨b, rfl⟩ := (hS j).1 hj
    by_cases hi : i ∈ Set.range ι
    · obtain ⟨a, rfl⟩ := hi
      refine (IntermediateField.mem_map _).2 ⟨adjoin_generators V hS a / adjoin_generators V hS b,
        A.div_mem (IntermediateField.subset_adjoin F _ ⟨a, rfl⟩)
          (IntermediateField.subset_adjoin F _ ⟨b, rfl⟩), ?_⟩
      have h0 := eval_nonzero_on_range V hS 0
      have hb := eval_nonzero_on_range V hS b
      rw [map_div₀]
      change boltzmann_factor V ι (ι a) / boltzmann_factor V ι (ι b) = _
      simp only [boltzmann_factor]
      field_simp
    · rw [eval_zero_off_range V hS hi, zero_div]
      exact zero_mem _
  rw [eq_top_iff]
  intro y _
  obtain ⟨y', hy', h_eval_pair⟩ := (IntermediateField.mem_map _).1 (hle y.2)
  rwa [show y' = y from Subtype.ext h_eval_pair] at hy'

abbrev make_instance : cone_data_transcendence_cone_existence F V.function_field_adjoin where
  M := m
  x := adjoin_generators V hS
  x_zero := by
    apply Subtype.ext
    rw [adjoin_generators_coe]
    simp [boltzmann_factor, eval_nonzero_on_range V hS 0]
  x_ne b h := by
    have h' := congrArg Subtype.val h
    rw [adjoin_generators_coe, ZeroMemClass.coe_zero] at h'
    exact div_ne_zero (eval_nonzero_on_range V hS b) (eval_nonzero_on_range V hS 0) h'
  adjoin_eq_top_2 := adjoin_generators_span_top V hS

theorem aeval_rename_compat (hι : Function.Injective ι) (P : MvPolynomial (Fin (V.M + 1)) F) :
    ((aeval (make_instance V hS).x (restrict_mv_polynomial_polynomial_embedding_extension ι P) : V.function_field_adjoin) : V.homogeneous_fraction_ring) =
      aeval (boltzmann_factor V ι) P := by
  have h := congrArg (fun f => f (restrict_mv_polynomial_polynomial_embedding_extension ι P))
    (MvPolynomial.comp_aeval (f := (make_instance V hS).x) V.function_field_adjoin.val)
  simp only [AlgHom.comp_apply] at h
  refine h.trans ?_
  change aeval (boltzmann_factor V ι ∘ ι) (restrict_mv_polynomial_polynomial_embedding_extension ι P) = _
  rw [aeval_restrict_commutes hι, extend_left_inverse_of_vanishing hι]
  intro i hi
  simp [boltzmann_factor, eval_zero_off_range V hS hi]

theorem aeval_rename_vanishes_iff_ideal (hι : Function.Injective ι)
    {P : MvPolynomial (Fin (V.M + 1)) F} {e : ℕ} (hP : P.IsHomogeneous e) :
    aeval (make_instance V hS).x (restrict_mv_polynomial_polynomial_embedding_extension ι P) = 0 ↔ P ∈ V.ideal := by
  rw [← aeval_normalized_vanishes_iff_ideal V hS hP, ← aeval_rename_compat V hS hι P]
  simp

theorem aeval_vanishes_iff_rename_in_ideal (hι : Function.Injective ι) {G : MvPolynomial (Fin (m + 1)) F}
    {e : ℕ}
    (hG : G.IsHomogeneous e) : aeval (make_instance V hS).x G = 0 ↔ rename ι G ∈ V.ideal := by
  rw [← aeval_rename_vanishes_iff_ideal V hS hι hG.rename_isHomogeneous,
    rename_injective_id hι]

variable {L : Type} [Field L] [Algebra F L]

omit hS in
theorem vanishes_on_ideal_implies_in_variety {x : Fin (V.M + 1) → L} (hx : x ≠ 0)
    (h : ∀ (P : MvPolynomial (Fin (V.M + 1)) F) (e : ℕ), P.IsHomogeneous e → P ∈ V.ideal →
      aeval x P = 0) : V.frame_structure_ideal_saturation_main_theorems x := by
  refine ⟨hx, fun p hp => ?_⟩
  rw [← sum_homogeneousComponent p, map_sum]
  exact Finset.sum_eq_zero fun i _ =>
    h _ i (homogeneousComponent_isHomogeneous i p) (V.homogeneous p hp i)

theorem coordinates_zero_outside_embedding {x : Fin (V.M + 1) → L} (hx : V.frame_structure_ideal_saturation_main_theorems x) {i : Fin (V.M + 1)}
    (hi : i ∉ Set.range ι) : x i = 0 := by
  have h := hx.2 (X i) (not_not.1 fun h => hi ((hS i).1 h))
  rwa [aeval_X] at h

theorem restrict_preserves_variety_membership (hι : Function.Injective ι) {y : Fin (m + 1) → L}
    (hy : schneider_transcendence_height.prime_avoids_spec_image (make_instance V hS) y) : V.frame_structure_ideal_saturation_main_theorems (lift_to_QD ι y) := by
  refine vanishes_on_ideal_implies_in_variety V (fun h => hy.1 ?_) fun P e hP local_hyp_2 => ?_
  · funext j
    rw [← extend_agrees_on_range hι y j, h]
    rfl
  · rw [← aeval_restrict_commutes hι]
    exact hy.2 _ e (rename_preserves_homogeneity hι hP)
      ((aeval_rename_vanishes_iff_ideal V hS hι hP).2 local_hyp_2)

theorem extend_restrict_identity (hι : Function.Injective ι) {x : Fin (V.M + 1) → L}
    (hx : V.frame_structure_ideal_saturation_main_theorems x) :
    lift_to_QD ι (x ∘ ι) = x :=
  extend_left_inverse_of_vanishing hι x fun _ hi => coordinates_zero_outside_embedding V hS hx hi

theorem restrict_to_smaller_variety (hι : Function.Injective ι) {x : Fin (V.M + 1) → L} (hx : V.frame_structure_ideal_saturation_main_theorems x) :
    schneider_transcendence_height.prime_avoids_spec_image (make_instance V hS) (x ∘ ι) := by
  refine ⟨fun h => hx.1 ?_, fun G e hG scaled_denominator_result => ?_⟩
  · rw [← extend_restrict_identity V hS hι hx, h]
    funext i
    by_cases hi : i ∈ Set.range ι
    · obtain ⟨j, rfl⟩ := hi
      exact extend_agrees_on_range hι _ j
    · exact extend_zero_outside_range _ hi
  · rw [← aeval_rename]
    exact hx.2 _ ((aeval_vanishes_iff_rename_in_ideal V hS hι hG).1 scaled_denominator_result)

end Model

end bounded_height_framework_2.main_multivariable_approximation.cone_bound_implication_chain.polynomial_embedding_extension
