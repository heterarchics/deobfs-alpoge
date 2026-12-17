import Proofs.schanuel_height_framework
import Mathlib.FieldTheory.IntermediateField.Adjoin.Algebra
import Mathlib.RingTheory.AlgebraicIndependent.TranscendenceBasis

noncomputable section

namespace bounded_height_framework.computable_polynomial_axioms_and_schanuel

open MvPolynomial bounded_height_framework.V.extended_scheme_height_properties bounded_height_framework.main_multivariable_approximation

namespace prop_implication_j

theorem step_sequence_is_monotone {N : ℕ} {S S' : Set (complex_vector_main_multivariable_approximation N)} (h : S ⊆ S') {L : ℝ} {p q : complex_vector_main_multivariable_approximation N}
    (hc : shift_admissible_point S L p q) : shift_admissible_point S' L p q := by
  induction hc with
  | refl p c hc0 => exact .refl p c hc0
  | step L p X a c hX h_step_cond ha hc0 _ ih =>
    exact .step L p X a c hX (fun z hz => h (h_step_cond z hz)) ha hc0 ih

theorem pair_relation_antitone {N : ℕ} {S S' Δ Δ' : Set (complex_vector_main_multivariable_approximation N)} (hS : S' ⊆ S) (hΔ : Δ ⊆ Δ')
    (h : separated_set_condition S Δ) : separated_set_condition S' Δ' := by
  intro p hp q hq hpq
  rcases h p (hS hp) q (hS hq) fun ε hε =>
      (hpq ε hε).imp fun L hL => ⟨hL.1, step_sequence_is_monotone hS hL.2⟩ with h | h
  · exact Or.inl h
  · exact Or.inr ⟨hΔ h.1, hΔ h.2⟩

variable (k : IntermediateField ℚ ℂ) {M : ℕ} (y : Fin (M + 1) → ℂ)

def span_set : MvPolynomial (Fin (M + 1)) k →ₐ[k] Polynomial ℂ :=
  aeval fun i => Polynomial.C (y i) * Polynomial.X

theorem homogeneous_maps_to_constant_times_x_pow {q : MvPolynomial (Fin (M + 1)) k} {d : ℕ} (hq : q.IsHomogeneous d) :
    span_set k y q = Polynomial.C (aeval y q) * Polynomial.X ^ d := by
  conv_lhs => rw [q.as_sum]
  conv_rhs => rw [q.as_sum]
  rw [map_sum, map_sum, map_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun v boolean_component_weight => ?_
  have total_coeff_degree : ∑ i ∈ v.support, v i = d := by
    simpa [Finsupp.weight_apply, Finsupp.sum] using hq (mem_support_iff.mp boolean_component_weight)
  simp only [span_set, aeval_monomial, Finsupp.prod, mul_pow, Finset.prod_mul_distrib,
    Finset.prod_pow_eq_pow_sum, total_coeff_degree, map_mul, map_prod, map_pow, Polynomial.algebraMap_apply]
  ring

theorem homogeneous_component_maps_to_constant_times_x_pow (p : MvPolynomial (Fin (M + 1)) k) (i : ℕ) :
    span_set k y (homogeneousComponent i p) =
      Polynomial.C (aeval y (homogeneousComponent i p)) * Polynomial.X ^ i :=
  homogeneous_maps_to_constant_times_x_pow k y (homogeneousComponent_isHomogeneous i p)

theorem coeff_equals_homogeneous_component_evaluation (p : MvPolynomial (Fin (M + 1)) k) (d : ℕ) :
    (span_set k y p).coeff d = aeval y (homogeneousComponent d p) := by
  conv_lhs => rw [← sum_homogeneousComponent p]
  rw [map_sum, Polynomial.finsetSum_coeff]
  simp only [homogeneous_component_maps_to_constant_times_x_pow, Polynomial.coeff_C_mul_X_pow]
  rw [Finset.sum_ite_eq]
  split_ifs with h
  · rfl
  · rw [homogeneousComponent_eq_zero _ _ (by simp only [Finset.mem_range] at h; omega), map_zero]

theorem homogeneous_vanishing_implies_in_kernel {f : MvPolynomial (Fin (M + 1)) k} {a : ℕ} (hf : f.IsHomogeneous a)
    (hy : aeval y f = 0) : f ∈ RingHom.ker (span_set k y) := by
  rw [RingHom.mem_ker, homogeneous_maps_to_constant_times_x_pow k y hf, hy, map_zero, zero_mul]

theorem kernel_closed_under_homogeneous_components {p : MvPolynomial (Fin (M + 1)) k}
    (hp : p ∈ RingHom.ker (span_set k y)) (d : ℕ) : homogeneousComponent d p ∈ RingHom.ker (span_set k y) := by
  refine homogeneous_vanishing_implies_in_kernel k y (homogeneousComponent_isHomogeneous d p) ?_
  rw [← coeff_equals_homogeneous_component_evaluation, RingHom.mem_ker.mp hp, Polynomial.coeff_zero]

theorem nonvanishing_homogeneous_not_in_kernel {f : MvPolynomial (Fin (M + 1)) k} {a : ℕ} (hf : f.IsHomogeneous a)
    (hy : aeval y f ≠ 0) : f ∉ RingHom.ker (span_set k y) := by
  rw [RingHom.mem_ker, homogeneous_maps_to_constant_times_x_pow k y hf]
  exact mul_ne_zero (Polynomial.C_ne_zero.mpr hy) (pow_ne_zero _ Polynomial.X_ne_zero)

variable {y} {b : Fin (M + 1)}

theorem variable_with_unit_value_not_in_kernel (hb : y b = 1) : X b ∉ RingHom.ker (span_set k y) :=
  nonvanishing_homogeneous_not_in_kernel k y (isHomogeneous_X k b) (by simp [hb])

def prime_homogeneous_ideal_from_evaluation (hb : y b = 1) : projective_scheme_data k where
  M := M
  ideal := RingHom.ker (span_set k y)
  isPrime := RingHom.ker_isPrime _
  homogeneous _ hp d := kernel_closed_under_homogeneous_components k y hp d
  relevant := ⟨b, variable_with_unit_value_not_in_kernel k hb⟩


abbrev complex_rational_function_field : Type := FractionRing (Polynomial ℂ)

variable {k}

def quotient_to_alg_hom (hb : y b = 1) :
    MvPolynomial (Fin ((prime_homogeneous_ideal_from_evaluation k hb).M + 1)) k ⧸ (prime_homogeneous_ideal_from_evaluation k hb).ideal →ₐ[k] complex_rational_function_field :=
  (IsScalarTower.toAlgHom k (Polynomial ℂ) complex_rational_function_field).comp (Ideal.kerLiftAlg (span_set k y))

theorem quotient_to_alg_hom_injective (hb : y b = 1) : Function.Injective (quotient_to_alg_hom (k := k) hb) :=
  (IsFractionRing.injective (Polynomial ℂ) complex_rational_function_field).comp (Ideal.kerLiftAlg_injective _)

def lift (hb : y b = 1) : (prime_homogeneous_ideal_from_evaluation k hb).homogeneous_fraction_ring →ₐ[k] complex_rational_function_field :=
  IsFractionRing.liftAlgHom (quotient_to_alg_hom_injective (k := k) hb)

variable (k) in
def complex_to_target_alg_hom : ℂ →ₐ[k] complex_rational_function_field :=
  (IsScalarTower.toAlgHom k (Polynomial ℂ) complex_rational_function_field).comp (Polynomial.CAlgHom)

theorem complex_alg_hom_eq_algebra_map (z : ℂ) : complex_to_target_alg_hom k z = algebraMap (Polynomial ℂ) complex_rational_function_field (Polynomial.C z) := rfl

theorem lift_on_T_of_e (hb : y b = 1) (i : Fin (M + 1)) : lift hb ((prime_homogeneous_ideal_from_evaluation k hb).mv_polynomial_var_image i) =
    algebraMap (Polynomial ℂ) complex_rational_function_field (Polynomial.C (y i) * Polynomial.X) := by
  unfold lift projective_scheme_data.mv_polynomial_var_image
  refine (IsFractionRing.lift_algebraMap (g := (quotient_to_alg_hom (k := k) hb).toRingHom)
    (quotient_to_alg_hom_injective (k := k) hb) _).trans ?_
  change algebraMap (Polynomial ℂ) complex_rational_function_field
    (Ideal.kerLiftAlg (span_set k y) (Ideal.Quotient.mk (RingHom.ker (span_set k y)) (X i))) = _
  rw [Ideal.kerLiftAlg_mk]
  simp [span_set]

theorem lift_of_quotient_generators (hb : y b = 1) (i j : Fin (M + 1)) :
    lift hb ((prime_homogeneous_ideal_from_evaluation k hb).mv_polynomial_var_image i / (prime_homogeneous_ideal_from_evaluation k hb).mv_polynomial_var_image j) = complex_to_target_alg_hom k (y i) / complex_to_target_alg_hom k (y j) := by
  have hX : algebraMap (Polynomial ℂ) complex_rational_function_field Polynomial.X ≠ 0 := by
    rw [Ne, map_eq_zero_iff _ (IsFractionRing.injective _ _)]
    exact Polynomial.X_ne_zero
  rw [map_div₀, lift_on_T_of_e, lift_on_T_of_e, complex_alg_hom_eq_algebra_map, complex_alg_hom_eq_algebra_map, map_mul, map_mul,
    mul_div_mul_right _ _ hX]

theorem image_equals_adjoin_map (hb : y b = 1) : (prime_homogeneous_ideal_from_evaluation k hb).function_field_adjoin.map (lift hb) =
    (IntermediateField.adjoin k (Set.range y)).map (complex_to_target_alg_hom k) := by
  rw [projective_scheme_data.function_field_adjoin, IntermediateField.adjoin_map, IntermediateField.adjoin_map]
  apply le_antisymm
  · rw [IntermediateField.adjoin_le_iff]
    rintro _ ⟨_, ⟨i, j, -, rfl⟩, rfl⟩
    erw [lift_of_quotient_generators]
    exact div_mem (IntermediateField.subset_adjoin _ _ ⟨y i, ⟨i, rfl⟩, rfl⟩)
      (IntermediateField.subset_adjoin _ _ ⟨y j, ⟨j, rfl⟩, rfl⟩)
  · rw [IntermediateField.adjoin_le_iff]
    rintro _ ⟨_, ⟨i, rfl⟩, rfl⟩
    refine IntermediateField.subset_adjoin _ _ ⟨_, ⟨i, b, variable_with_unit_value_not_in_kernel k hb, rfl⟩, ?_⟩
    erw [lift_of_quotient_generators]
    rw [hb, map_one, div_one]

def lift_equiv_unique (hb : y b = 1) : (prime_homogeneous_ideal_from_evaluation k hb).function_field_adjoin ≃ₐ[k] IntermediateField.adjoin k (Set.range y) :=
  ((IntermediateField.equivMap _ (lift hb)).trans
    (IntermediateField.equivOfEq (image_equals_adjoin_map hb))).trans
    (IntermediateField.equivMap _ (complex_to_target_alg_hom k)).symm

open scoped IntermediateField.algebraAdjoinAdjoin in
variable (k y) in
theorem adjoin_is_finite_degree : ∃ n, has_transcendence_basis k (IntermediateField.adjoin k (Set.range y)) n := by
  have : Algebra.FiniteType k (Algebra.adjoin k (Set.range y)) :=
    (Subalgebra.fg_iff_finiteType _).mp (Subalgebra.fg_def.mpr ⟨_, Set.finite_range y, rfl⟩)
  have : FaithfulSMul k (Algebra.adjoin k (Set.range y)) :=
    (faithfulSMul_iff_algebraMap_injective _ _).mpr (algebraMap k _).injective
  obtain ⟨s, hs⟩ := exists_isTranscendenceBasis k (Algebra.adjoin k (Set.range y))
  have hfin : Finite s := Cardinal.lt_aleph0_iff_finite.mp
    (hs.cardinalMk_eq_trdeg ▸ trdeg_lt_aleph0_of_finiteType)
  exact ⟨Nat.card s, _,
    (hs.algebraMap_comp (A := IntermediateField.adjoin k (Set.range y))).comp_equiv
      (Finite.equivFin s).symm⟩

end prop_implication_j

theorem main_result_prop_implication_chain_computable_polynomial_axioms_and_schanuel : prop_implication_j := by
  intro hMod intro_hypothesis_2 k _ N S Δ y b e h valuation_quadratic_bounds hb hS hh hΔ hyh
  obtain ⟨M, rfl⟩ : ∃ M, N = M + 1 := ⟨N - 1, by have := b.pos; omega⟩
  open prop_implication_j in
  obtain ⟨n, s, hs⟩ := adjoin_is_finite_degree k y
  have hV : has_transcendence_basis k (prop_implication_j.prime_homogeneous_ideal_from_evaluation k hb).function_field_adjoin n :=
    ⟨_, (prop_implication_j.lift_equiv_unique hb).symm.isTranscendenceBasis hs⟩
  have : CharZero (prop_implication_j.prime_homogeneous_ideal_from_evaluation k hb).function_field_adjoin :=
    charZero_of_injective_algebraMap (algebraMap k _).injective
  have hG : 0 < n → property_v_valuation_subring_cover k (prop_implication_j.prime_homogeneous_ideal_from_evaluation k hb).function_field_adjoin n :=
    fun quadratic_form_real_part_nonnegativity => hMod k (prop_implication_j.prime_homogeneous_ideal_from_evaluation k hb) n e h quadratic_form_real_part_nonnegativity hV hh
      (prop_implication_j.nonvanishing_homogeneous_not_in_kernel k y hh hyh)
      (prop_implication_j.pair_relation_antitone
        (fun x hx => hS x hx.1 fun _ f hf hfy => hx.2 f (prop_implication_j.homogeneous_vanishing_implies_in_kernel k y hf hfy))
        (fun x hx => hΔ x hx) valuation_quadratic_bounds)
  exact intro_hypothesis_2.2 _ _ (prop_implication_j.lift_equiv_unique hb).toRingEquiv (intro_hypothesis_2.1 k _ n hV hG)

end bounded_height_framework.computable_polynomial_axioms_and_schanuel
