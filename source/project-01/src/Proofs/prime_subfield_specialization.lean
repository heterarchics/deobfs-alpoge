module
public import Proofs.gaussian_theta_ideals
public import Proofs.complex_poly_evaluation
public import Proofs.analytic_poly_eval
public import Proofs.analytic_zero_set_measure
public import Proofs.gaussian_summability_theta_3
public import Proofs.gaussian_theta_summability_2
public import Proofs.gaussian_theta_differentiability
public import Mathlib.NumberTheory.Cyclotomic.PrimitiveRoots
public import Mathlib.RingTheory.Trace.Basic
public import Mathlib.FieldTheory.IsAlgClosed.Basic

@[expose] public section

noncomputable section

namespace bounded_height_framework_2.gaussian_theta_transformations

open MvPolynomial MeasureTheory

private lemma specialized_equals_general {g : ℕ} (L : Type) [Field L] (i : L →+* ℂ)
    (τ : Matrix (Fin g) (Fin g) ℂ) (M : ℕ) :
    evaluation_ideal_gaussian_theta_transformations_4 L i τ M (Equiv.refl _) (fun _ => 1) = extended_vanishing_ideal L i τ M := by
  unfold evaluation_ideal_gaussian_theta_transformations_4 extended_vanishing_ideal
  congr 2
  funext c z
  simp

private lemma specialization_preserves_property_gaussian_theta_transformations {g M : ℕ} {τ : Matrix (Fin g) (Fin g) ℂ} (hτ : symmetric_positive_definite_complex_matrix τ)
    {L : Type} [Field L] {i : L →+* ℂ} {F : Type} [Field F] [Algebra L F]
    {ρ : MvPolynomial (derivation_rank_kernel_structure g M) L →ₐ[L] F} (hρ : kernel_equals_evaluation_ideal L i τ M F ρ) :
    complex_poly_evaluation.torsion_valuation_setup i τ ρ :=
  ⟨hρ, fun c => differentiableOn_univ.mp (theta_function_analytic_on_univ g M τ hτ c).differentiableOn,
    lindemann_weierstrass_zero_set_and_aeval theta_function_analytic_on_univ zero_set_of_analytic_function_is_null g M τ hτ L i⟩

section Lift

variable {g M : ℕ} {τ : Matrix (Fin g) (Fin g) ℂ} {L L' : Type} [Field L] [Field L']
  [Algebra L L'] {i : L →+* ℂ} {i' : L' →+* ℂ} {F F' : Type} [Field F] [Field F'] [Algebra L F]
  [Algebra L' F'] {ρ : MvPolynomial (derivation_rank_kernel_structure g M) L →ₐ[L] F}
  {ρ' : MvPolynomial (derivation_rank_kernel_structure g M) L' →ₐ[L'] F'}

private lemma evaluation_invariant_under_algebra_map (hi : i'.comp (algebraMap L L') = i)
    (P : MvPolynomial (derivation_rank_kernel_structure g M) L) (z : Fin g → ℂ) :
    complex_poly_evaluation.poly_eval_complex i' τ (MvPolynomial.map (algebraMap L L') P) z =
      complex_poly_evaluation.poly_eval_complex i τ P z := by
  simp only [complex_poly_evaluation.poly_eval_complex, twisted_polynomial_eval, MvPolynomial.eval₂_map, hi]

private lemma mem_prime_iff_map_mem_prime (hi : i'.comp (algebraMap L L') = i)
    (P : MvPolynomial (derivation_rank_kernel_structure g M) L) :
    MvPolynomial.map (algebraMap L L') P ∈ extended_vanishing_ideal L' i' τ M ↔
      P ∈ extended_vanishing_ideal L i τ M := by
  simp only [extended_vanishing_ideal, RingHom.mem_ker, MvPolynomial.coe_eval₂Hom, MvPolynomial.eval₂_map,
    RingHom.comp_assoc, hi]

private lemma eval_zero_iff_map_eval_zero (hi : i'.comp (algebraMap L L') = i)
    (hρ : kernel_equals_evaluation_ideal L i τ M F ρ) (h_one_le_rho : kernel_equals_evaluation_ideal L' i' τ M F' ρ')
    (P : MvPolynomial (derivation_rank_kernel_structure g M) L) :
    ρ' (MvPolynomial.map (algebraMap L L') P) = 0 ↔ ρ P = 0 := by
  rw [← RingHom.mem_ker, ← RingHom.mem_ker, show RingHom.ker ρ' = _ from h_one_le_rho,
    show RingHom.ker ρ = _ from hρ]
  exact mem_prime_iff_map_mem_prime hi P

private def lift_to_prime_subfield (hM : 0 < M) (ρ : MvPolynomial (derivation_rank_kernel_structure g M) L →ₐ[L] F)
    (ρ' : MvPolynomial (derivation_rank_kernel_structure g M) L' →ₐ[L'] F') (k : intermediate_field_from_ratio hM ρ) : F' :=
  ρ' (MvPolynomial.map (algebraMap L L') (complex_poly_evaluation.field_element_as_fraction k).choose) /
    ρ' (MvPolynomial.map (algebraMap L L') (complex_poly_evaluation.field_element_as_fraction k).choose_spec.choose)

private lemma lift_to_prime_subfield_eq_ratio {hM : 0 < M} (hi : i'.comp (algebraMap L L') = i)
    (hρ : kernel_equals_evaluation_ideal L i τ M F ρ) (h_one_le_rho : kernel_equals_evaluation_ideal L' i' τ M F' ρ')
    (k : intermediate_field_from_ratio hM ρ) {P Q : MvPolynomial (derivation_rank_kernel_structure g M) L} (hQ : ρ Q ≠ 0)
    (hk : (k : F) = ρ P / ρ Q) :
    lift_to_prime_subfield hM ρ ρ' k = ρ' (MvPolynomial.map (algebraMap L L') P) /
      ρ' (MvPolynomial.map (algebraMap L L') Q) := by
  unfold lift_to_prime_subfield
  generalize_proofs h
  obtain ⟨prod_monic, hk₀⟩ := h.choose_spec.choose_spec
  have eval_zero_iff_neg := (eval_zero_iff_map_eval_zero hi hρ h_one_le_rho h.choose_spec.choose).not.mpr prod_monic
  have hQ' := (eval_zero_iff_map_eval_zero hi hρ h_one_le_rho Q).not.mpr hQ
  rw [div_eq_div_iff eval_zero_iff_neg hQ']
  have h1 : ρ (h.choose * Q - P * h.choose_spec.choose) = 0 := by
    have h2 := hk₀.symm.trans hk
    rw [div_eq_div_iff prod_monic hQ] at h2
    rw [map_sub, map_mul, map_mul, h2, sub_self]
  have h3 := (eval_zero_iff_map_eval_zero hi hρ h_one_le_rho _).mpr h1
  simp only [map_sub, map_mul, sub_eq_zero] at h3
  exact h3

private def prime_subfield_ring_hom {hM : 0 < M} (hi : i'.comp (algebraMap L L') = i)
    (hρ : kernel_equals_evaluation_ideal L i τ M F ρ) (h_one_le_rho : kernel_equals_evaluation_ideal L' i' τ M F' ρ') :
    intermediate_field_from_ratio hM ρ →+* F' where
  toFun := lift_to_prime_subfield hM ρ ρ'
  map_one' := by
    change lift_to_prime_subfield hM ρ ρ' 1 = 1
    rw [lift_to_prime_subfield_eq_ratio hi hρ h_one_le_rho 1 (P := 1) (Q := 1) (by simp) (by simp)]
    simp
  map_mul' a b := by
    change lift_to_prime_subfield hM ρ ρ' (a * b) = lift_to_prime_subfield hM ρ ρ' a * lift_to_prime_subfield hM ρ ρ' b
    obtain ⟨P, Q, hQ, ha⟩ := complex_poly_evaluation.field_element_as_fraction a
    obtain ⟨P', Q', hQ', hb⟩ := complex_poly_evaluation.field_element_as_fraction b
    rw [lift_to_prime_subfield_eq_ratio hi hρ h_one_le_rho a hQ ha, lift_to_prime_subfield_eq_ratio hi hρ h_one_le_rho b hQ' hb,
      lift_to_prime_subfield_eq_ratio hi hρ h_one_le_rho (a * b) (P := P * P') (Q := Q * Q') (by simpa using mul_ne_zero hQ hQ')
        (by rw [IntermediateField.coe_mul, ha, hb, map_mul, map_mul, mul_div_mul_comm])]
    simp only [map_mul, mul_div_mul_comm]
  map_zero' := by
    change lift_to_prime_subfield hM ρ ρ' 0 = 0
    rw [lift_to_prime_subfield_eq_ratio hi hρ h_one_le_rho 0 (P := 0) (Q := 1) (by simp) (by simp)]
    simp
  map_add' a b := by
    change lift_to_prime_subfield hM ρ ρ' (a + b) = lift_to_prime_subfield hM ρ ρ' a + lift_to_prime_subfield hM ρ ρ' b
    obtain ⟨P, Q, hQ, ha⟩ := complex_poly_evaluation.field_element_as_fraction a
    obtain ⟨P', Q', hQ', hb⟩ := complex_poly_evaluation.field_element_as_fraction b
    have h_witness_exists_2 := (eval_zero_iff_map_eval_zero hi hρ h_one_le_rho Q).not.mpr hQ
    have eval_zero_not_mem := (eval_zero_iff_map_eval_zero hi hρ h_one_le_rho Q').not.mpr hQ'
    rw [lift_to_prime_subfield_eq_ratio hi hρ h_one_le_rho a hQ ha, lift_to_prime_subfield_eq_ratio hi hρ h_one_le_rho b hQ' hb,
      lift_to_prime_subfield_eq_ratio hi hρ h_one_le_rho (a + b) (P := P * Q' + P' * Q) (Q := Q * Q')
        (by simpa using mul_ne_zero hQ hQ')
        (by rw [IntermediateField.coe_add, ha, hb, div_add_div _ _ hQ hQ']; simp only [map_add,
          map_mul]; ring),
      div_add_div _ _ h_witness_exists_2 eval_zero_not_mem]
    simp only [map_add, map_mul]
    ring

private lemma prime_subfield_hom_compat_algebra_map {hM : 0 < M} (hi : i'.comp (algebraMap L L') = i)
    (hρ : kernel_equals_evaluation_ideal L i τ M F ρ) (h_one_le_rho : kernel_equals_evaluation_ideal L' i' τ M F' ρ') (a : L) :
    prime_subfield_ring_hom (hM := hM) hi hρ h_one_le_rho (algebraMap L (intermediate_field_from_ratio hM ρ) a) =
      algebraMap L' F' (algebraMap L L' a) := by
  change lift_to_prime_subfield hM ρ ρ' _ = _
  rw [lift_to_prime_subfield_eq_ratio hi hρ h_one_le_rho _ (P := C a) (Q := 1) (by simp) (by simp [MvPolynomial.algHom_C])]
  simp [MvPolynomial.algHom_C]

private lemma prime_subfield_hom_on_generator {hM : 0 < M} (hi : i'.comp (algebraMap L L') = i)
    (hρ : kernel_equals_evaluation_ideal L i τ M F ρ) (h_one_le_rho : kernel_equals_evaluation_ideal L' i' τ M F' ρ') (c : derivation_rank_kernel_structure g M)
    (hx : ρ (X c) / ρ (X (fun _ => ⟨0, hM⟩, fun _ => ⟨0, hM⟩)) ∈ intermediate_field_from_ratio hM ρ) :
    prime_subfield_ring_hom (hM := hM) hi hρ h_one_le_rho ⟨_, hx⟩ =
      ρ' (X c) / ρ' (X (fun _ => ⟨0, hM⟩, fun _ => ⟨0, hM⟩)) := by
  change lift_to_prime_subfield hM ρ ρ' _ = _
  by_cases h0 : ρ (X (fun _ => ⟨0, hM⟩, fun _ => ⟨0, hM⟩) : MvPolynomial (derivation_rank_kernel_structure g M) L) = 0
  · have k_nonneg_2 := (eval_zero_iff_map_eval_zero hi hρ h_one_le_rho _).mpr h0
    rw [MvPolynomial.map_X] at k_nonneg_2
    rw [lift_to_prime_subfield_eq_ratio hi hρ h_one_le_rho _ (P := 0) (Q := 1) (by simp) (by simp [h0]), k_nonneg_2]
    simp
  · rw [lift_to_prime_subfield_eq_ratio hi hρ h_one_le_rho _ h0 rfl]
    simp only [MvPolynomial.map_X]

private lemma prime_subfield_hom_mem {hM : 0 < M} (hi : i'.comp (algebraMap L L') = i)
    (hρ : kernel_equals_evaluation_ideal L i τ M F ρ) (h_one_le_rho : kernel_equals_evaluation_ideal L' i' τ M F' ρ')
    (k : intermediate_field_from_ratio hM ρ) : prime_subfield_ring_hom hi hρ h_one_le_rho k ∈ intermediate_field_from_ratio hM ρ' := by
  obtain ⟨x, hx⟩ := k
  induction hx using IntermediateField.adjoin_induction with
  | mem x hx =>
    obtain ⟨c, rfl⟩ := hx
    have h := prime_subfield_hom_on_generator (hM := hM) hi hρ h_one_le_rho c (IntermediateField.subset_adjoin L _ ⟨c, rfl⟩)
    have hmem : ρ' (X c) / ρ' (X (fun _ => ⟨0, hM⟩, fun _ => ⟨0, hM⟩)) ∈
        intermediate_field_from_ratio hM ρ' := IntermediateField.subset_adjoin L' _ ⟨c, rfl⟩
    rw [← h] at hmem
    exact hmem
  | algebraMap a =>
    rw [show (⟨algebraMap L F a, _⟩ : intermediate_field_from_ratio hM ρ) =
      algebraMap L (intermediate_field_from_ratio hM ρ) a from rfl, prime_subfield_hom_compat_algebra_map hi hρ h_one_le_rho]
    exact IntermediateField.algebraMap_mem _ _
  | add x y hx hy ihx ihy =>
    rw [show (⟨x + y, _⟩ : intermediate_field_from_ratio hM ρ) = ⟨x, hx⟩ + ⟨y, hy⟩ from rfl, map_add]
    exact add_mem ihx ihy
  | inv x hx ih =>
    rw [show (⟨x⁻¹, _⟩ : intermediate_field_from_ratio hM ρ) = (⟨x, hx⟩)⁻¹ from rfl, map_inv₀]
    exact inv_mem ih
  | mul x y hx hy ihx ihy =>
    rw [show (⟨x * y, _⟩ : intermediate_field_from_ratio hM ρ) = ⟨x, hx⟩ * ⟨y, hy⟩ from rfl, map_mul]
    exact mul_mem ihx ihy

private def prime_subfield_equiv {hM : 0 < M} (hi : i'.comp (algebraMap L L') = i)
    (hρ : kernel_equals_evaluation_ideal L i τ M F ρ) (h_one_le_rho : kernel_equals_evaluation_ideal L' i' τ M F' ρ') :
    intermediate_field_from_ratio hM ρ →+* intermediate_field_from_ratio hM ρ' :=
  (prime_subfield_ring_hom hi hρ h_one_le_rho).codRestrict _ (prime_subfield_hom_mem hi hρ h_one_le_rho)

private lemma prime_subfield_hom_ae_eval_eq {hM : 0 < M} (hτ : symmetric_positive_definite_complex_matrix τ)
    (hi : i'.comp (algebraMap L L') = i)
    (hρ : kernel_equals_evaluation_ideal L i τ M F ρ) (h_one_le_rho : kernel_equals_evaluation_ideal L' i' τ M F' ρ')
    (k : intermediate_field_from_ratio hM ρ) :
    ∀ᵐ z, complex_poly_evaluation.alg_hom_eval_complex i' τ ρ' ((prime_subfield_equiv hi hρ h_one_le_rho k : _) : F') z =
      complex_poly_evaluation.alg_hom_eval_complex i τ ρ (k : F) z := by
  obtain ⟨P, Q, hQ, hk⟩ := complex_poly_evaluation.field_element_as_fraction k
  have hQ' := (eval_zero_iff_map_eval_zero hi hρ h_one_le_rho Q).not.mpr hQ
  have h1 := complex_poly_evaluation.rational_function_eval_eq (specialization_preserves_property_gaussian_theta_transformations hτ hρ) hQ hk
  have h2 := complex_poly_evaluation.rational_function_eval_eq (specialization_preserves_property_gaussian_theta_transformations hτ h_one_le_rho) hQ'
    (k := ((prime_subfield_equiv hi hρ h_one_le_rho k : _) : F')) (lift_to_prime_subfield_eq_ratio hi hρ h_one_le_rho k hQ hk)
  refine complex_poly_evaluation.cozero_filter_ae ?_
  filter_upwards [h1, h2] with z coordinate_satisfies_H hz2
  rw [hz2.2, coordinate_satisfies_H.2, evaluation_invariant_under_algebra_map hi, evaluation_invariant_under_algebra_map hi]

end Lift

private lemma descend_linear_relation_gaussian_theta_transformations {L L' K K' : Type} [Field L] [Field L'] [Field K]
    [Field K'] [CharZero K] [Algebra L L'] [Algebra L K] [Algebra L' K'] [Algebra K K']
    [FiniteDimensional K K'] [Algebra.IsAlgebraic L L']
    (hΦ : ∀ a, algebraMap K K' (algebraMap L K a) = algebraMap L' K' (algebraMap L L' a))
    {n : ℕ} (r : Fin n → K) (e' : Fin n → K') (halg : ∀ j, IsAlgebraic L' (e' j)) (kernel_nonzero : e' ≠ 0)
    (hsum : ∑ j, e' j * algebraMap K K' (r j) = 0) :
    ∃ e : Fin n → K, (∀ j, IsAlgebraic L (e j)) ∧ e ≠ 0 ∧ ∑ j, e j * r j = 0 := by
  let _ : Algebra L K' := ((algebraMap L' K').comp (algebraMap L L')).toAlgebra
  have : IsScalarTower L L' K' := IsScalarTower.of_algebraMap_eq fun _ => rfl
  have : IsScalarTower L K K' := IsScalarTower.of_algebraMap_eq fun a => (hΦ a).symm
  obtain ⟨j₀, sieve_bound⟩ := Function.ne_iff.mp kernel_nonzero
  have is_algebraic_e_prime : ∀ j, IsAlgebraic L (e' j) := fun j => (halg j).restrictScalars L
  have hint : ∀ j, IsIntegral L ((e' j₀)⁻¹ * e' j) := fun j =>
    isAlgebraic_iff_isIntegral.mp ((IsAlgebraic.inv_iff.mpr (is_algebraic_e_prime j₀)).mul (is_algebraic_e_prime j))
  refine ⟨fun j => Algebra.trace K K' ((e' j₀)⁻¹ * e' j),
    fun j => (Algebra.isIntegral_trace (hint j)).isAlgebraic, ?_, ?_⟩
  · intro h
    have h1 := congr_fun h j₀
    simp only [inv_mul_cancel₀ sieve_bound, Pi.zero_apply] at h1
    rw [← map_one (algebraMap K K'), Algebra.trace_algebraMap, nsmul_eq_mul, mul_one,
      Nat.cast_eq_zero] at h1
    exact Module.finrank_pos.ne' h1
  · have h1 : ∑ j, Algebra.trace K K' ((e' j₀)⁻¹ * e' j) * r j =
        Algebra.trace K K' ((e' j₀)⁻¹ * ∑ j, e' j * algebraMap K K' (r j)) := by
      rw [Finset.mul_sum, map_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [mul_comm, ← smul_eq_mul (r j), ← LinearMap.map_smul, Algebra.smul_def]
      ring_nf
    rw [h1, hsum, mul_zero, map_zero]

private lemma finite_dim_of_adjoin_range {L L' K K' : Type} [Field L] [Field L'] [Field K]
    [Field K'] [Algebra L L'] [Algebra L K] [Algebra L' K'] [Algebra K K']
    [FiniteDimensional L L']
    (hΦ : ∀ a, algebraMap K K' (algebraMap L K a) = algebraMap L' K' (algebraMap L L' a))
    (htop : ∀ y : K', y ∈ IntermediateField.adjoin K (Set.range (algebraMap L' K'))) :
    FiniteDimensional K K' := by
  let _ : Algebra L K' := ((algebraMap L' K').comp (algebraMap L L')).toAlgebra
  have : IsScalarTower L L' K' := IsScalarTower.of_algebraMap_eq fun _ => rfl
  have : IsScalarTower L K K' := IsScalarTower.of_algebraMap_eq fun a => (hΦ a).symm
  let b := Module.finBasis L L'
  let T := IntermediateField.adjoin K (Set.range fun k => algebraMap L' K' (b k))
  have : FiniteDimensional K T := IntermediateField.finiteDimensional_adjoin fun x hx => by
    obtain ⟨k, rfl⟩ := hx
    exact ((Algebra.IsIntegral.isIntegral (R := L) (b k)).algebraMap).tower_top
  have hle : IntermediateField.adjoin K (Set.range (algebraMap L' K')) ≤ T := by
    rw [IntermediateField.adjoin_le_iff]
    rintro _ ⟨a, rfl⟩
    rw [← b.sum_repr a, map_sum]
    refine sum_mem fun k _ => ?_
    rw [Algebra.smul_def, map_mul, ← hΦ]
    exact mul_mem (IntermediateField.algebraMap_mem _ _)
      (IntermediateField.subset_adjoin _ _ ⟨k, rfl⟩)
  have hT : T = ⊤ := eq_top_iff.mpr fun y _ => hle (htop y)
  have : FiniteDimensional K (⊤ : IntermediateField K K') := hT ▸ inferInstance
  exact IntermediateField.topEquiv.toLinearEquiv.finiteDimensional

private lemma exists_number_field_ext_with_primitive_root (L : Type) [Field L] [NumberField L] (i : L →+* ℂ)
    (N : ℕ) [NeZero N] :
    ∃ (L' : Type) (_ : Field L') (_ : NumberField L') (_ : Algebra L L')
      (_ : FiniteDimensional L L') (i' : L' →+* ℂ),
      i'.comp (algebraMap L L') = i ∧ ∃ ζ : L', IsPrimitiveRoot ζ N := by
  let _ : Algebra L ℂ := i.toAlgebra
  have : FiniteDimensional L (CyclotomicField N L) :=
    IsCyclotomicExtension.finiteDimensional {N} L (CyclotomicField N L)
  let φ : CyclotomicField N L →ₐ[L] ℂ := IsAlgClosed.lift
  exact ⟨CyclotomicField N L, inferInstance, inferInstance, inferInstance, inferInstance,
    φ.toRingHom, RingHom.ext fun a => φ.commutes a,
    IsCyclotomicExtension.zeta N L _, IsCyclotomicExtension.zeta_spec N L _⟩

private lemma exists_specialization_at_prime_ideal {g : ℕ} (L : Type) [Field L] (i : L →+* ℂ)
    (τ : Matrix (Fin g) (Fin g) ℂ) (M : ℕ) (hP : (extended_vanishing_ideal L i τ M).IsPrime) :
    ∃ (F : Type) (_ : Field F) (_ : Algebra L F)
      (ρ : MvPolynomial (derivation_rank_kernel_structure g M) L →ₐ[L] F), kernel_equals_evaluation_ideal L i τ M F ρ := by
  have := hP
  refine ⟨FractionRing (MvPolynomial (derivation_rank_kernel_structure g M) L ⧸ extended_vanishing_ideal L i τ M),
    inferInstance, inferInstance,
    (IsScalarTower.toAlgHom L (MvPolynomial (derivation_rank_kernel_structure g M) L ⧸ extended_vanishing_ideal L i τ M)
      (FractionRing (MvPolynomial (derivation_rank_kernel_structure g M) L ⧸ extended_vanishing_ideal L i τ M))).comp
      (Ideal.Quotient.mkₐ L (extended_vanishing_ideal L i τ M)), ?_⟩
  show RingHom.ker _ = _
  ext P
  rw [RingHom.mem_ker, AlgHom.comp_apply, IsScalarTower.coe_toAlgHom', Ideal.Quotient.mkₐ_eq_mk,
    IsFractionRing.to_map_eq_zero_iff, Ideal.Quotient.eq_zero_iff_mem]

private lemma descend_relation_with_algebraic_coefficients {g M : ℕ} (hM : 0 < M) (h_alg_independence : algebraic_independence_property_gaussian_theta_transformations g M hM)
    (ideal_containment_prop : ideal_containment_property_gaussian_theta_transformations g M) {τ : Matrix (Fin g) (Fin g) ℂ} (hτ : symmetric_positive_definite_complex_matrix τ)
    {L : Type} [Field L] [NumberField L] {i : L →+* ℂ} {y : derivation_rank_kernel_structure g M → L}
    (hy : proportional_to_embedding i (theta_series_zero_linear_term M τ) y) {F : Type} [Field F] [Algebra L F]
    {ρ : MvPolynomial (derivation_rank_kernel_structure g M) L →ₐ[L] F} (hρ : kernel_equals_evaluation_ideal L i τ M F ρ)
    {L' : Type} [Field L'] [NumberField L'] [Algebra L L'] [FiniteDimensional L L']
    {i' : L' →+* ℂ} (hi : i'.comp (algebraMap L L') = i)
    (hζ : ∃ ζ : L', IsPrimitiveRoot ζ (M ^ 2)) {F' : Type} [Field F'] [Algebra L' F']
    {ρ' : MvPolynomial (derivation_rank_kernel_structure g M) L' →ₐ[L'] F'} (h_one_le_rho : kernel_equals_evaluation_ideal L' i' τ M F' ρ')
    {n : ℕ} (r : Fin n → intermediate_field_from_ratio hM ρ) (c : Fin n → ℂ) (hc : c ≠ 0)
    (hz : ∀ᵐ z, ∑ j, c j * twisted_rational_eval i τ (Equiv.refl _) (fun _ => 1) ρ
      ((r j : intermediate_field_from_ratio hM ρ) : F) z = 0) :
    ∃ e : Fin n → intermediate_field_from_ratio hM ρ, (∀ j, IsAlgebraic L (e j)) ∧ e ≠ 0 ∧
      ∑ j, e j * r j = 0 := by
  have hy' : proportional_to_embedding i' (theta_series_zero_linear_term M τ) (algebraMap L L' ∘ y) := by
    obtain ⟨κ, hκ⟩ := hy
    exact ⟨κ, by rw [hκ, ← hi]; rfl⟩
  have h_ih_result_6 : ideal_base_change_property L' i' τ M := by
    refine le_antisymm ?_ (ideal_containment_prop τ hτ L' i' _ hy' hζ)
    rw [Ideal.map_le_iff_le_comap]
    intro P hP
    rw [Ideal.mem_comap]
    simp only [extended_vanishing_ideal, RingHom.mem_ker, MvPolynomial.coe_eval₂Hom,
      MvPolynomial.eval₂_map, RingHom.comp_id] at hP ⊢
    exact hP
  have hz' : ∀ᵐ z, ∑ j, c j * twisted_rational_eval i' τ (Equiv.refl _) (fun _ => 1) ρ'
      ((prime_subfield_equiv hi hρ h_one_le_rho (r j) : intermediate_field_from_ratio hM ρ') : F') z = 0 := by
    have cubic_diophantine_bound_for_helper_fn := ae_all_iff.mpr fun j => prime_subfield_hom_ae_eval_eq hτ hi hρ h_one_le_rho (r j)
    filter_upwards [hz, cubic_diophantine_bound_for_helper_fn] with z coordinate_satisfies_H hz2
    simp only [complex_poly_evaluation.alg_hom_eval_complex] at hz2
    simp only [hz2]
    exact coordinate_satisfies_H
  have existence_of_differentiable_determinant_function : RingHom.ker ρ' = evaluation_ideal_gaussian_theta_transformations_4 L' i' τ M (Equiv.refl _) (fun _ => 1) := by
    rw [specialized_equals_general]
    exact h_one_le_rho
  obtain ⟨e', halg, kernel_nonzero, hsum⟩ := h_alg_independence τ hτ L' i' _ hy' h_ih_result_6 F' ρ' h_one_le_rho i' τ (Equiv.refl _)
    (fun _ => 1) hτ (fun _ => norm_one) existence_of_differentiable_determinant_function n (fun j => prime_subfield_equiv hi hρ h_one_le_rho (r j)) c hc hz'
  let _ : Algebra (intermediate_field_from_ratio hM ρ) (intermediate_field_from_ratio hM ρ') :=
    (prime_subfield_equiv hi hρ h_one_le_rho).toAlgebra
  have hΦ : ∀ a, algebraMap (intermediate_field_from_ratio hM ρ) (intermediate_field_from_ratio hM ρ')
      (algebraMap L (intermediate_field_from_ratio hM ρ) a) =
      algebraMap L' (intermediate_field_from_ratio hM ρ') (algebraMap L L' a) := fun a =>
    Subtype.ext (prime_subfield_hom_compat_algebra_map hi hρ h_one_le_rho a)
  have htop : ∀ y : intermediate_field_from_ratio hM ρ', y ∈ IntermediateField.adjoin
      (intermediate_field_from_ratio hM ρ) (Set.range (algebraMap L' (intermediate_field_from_ratio hM ρ'))) := by
    rintro ⟨x, hx⟩
    induction hx using IntermediateField.adjoin_induction with
    | mem x hx =>
      obtain ⟨c, rfl⟩ := hx
      convert IntermediateField.algebraMap_mem _
        (⟨_, IntermediateField.subset_adjoin _ _ ⟨c, rfl⟩⟩ : intermediate_field_from_ratio hM ρ) using 1
      exact Subtype.ext (prime_subfield_hom_on_generator hi hρ h_one_le_rho c _).symm
    | algebraMap a => exact IntermediateField.subset_adjoin _ _ ⟨a, rfl⟩
    | add x y hx hy ihx ihy => exact add_mem ihx ihy
    | inv x hx ih => exact inv_mem ih
    | mul x y hx hy ihx ihy => exact mul_mem ihx ihy
  have := finite_dim_of_adjoin_range hΦ htop
  have : CharZero (intermediate_field_from_ratio hM ρ) :=
    charZero_of_injective_algebraMap (algebraMap L (intermediate_field_from_ratio hM ρ)).injective
  exact descend_linear_relation_gaussian_theta_transformations hΦ r e' halg kernel_nonzero hsum

theorem main_theorem_gaussian_theta_transformations_6 : uniform_bound_implies_gaussian_theta_transformations := by
  intro h_extra_37 h_second_intro g
  obtain ⟨M₁, hM₁, h_alg_independence⟩ := h_extra_37 g
  obtain ⟨M₂, hM₂, ideal_containment_prop⟩ := h_second_intro g
  refine ⟨Nat.lcm M₁ M₂, Nat.lcm_pos hM₁ hM₂,
    fun M hM hdvd τ hτ L _ _ i y hy F _ _ ρ hρ n r c hc hz => ?_⟩
  have : NeZero (M ^ 2) := ⟨pow_ne_zero 2 hM.ne'⟩
  obtain ⟨L', _, _, _, _, i', hi, hζ⟩ := exists_number_field_ext_with_primitive_root L i (M ^ 2)
  obtain ⟨F', _, _, ρ', h_one_le_rho⟩ := exists_specialization_at_prime_ideal L' i' τ M
    (prop_imp_differentiability_to_ideal_prime_gaussian_theta_transformations_3 differentiability_of_periodic_function_holds g M L' i' τ hτ)
  exact descend_relation_with_algebraic_coefficients hM (h_alg_independence M hM ((Nat.dvd_lcm_left M₁ M₂).trans hdvd))
    (ideal_containment_prop M hM ((Nat.dvd_lcm_right M₁ M₂).trans hdvd)) hτ hy hρ hi hζ h_one_le_rho r c hc hz

end bounded_height_framework_2.gaussian_theta_transformations
