module
public import Proofs.field_extension_transfer
public import Proofs.derivation_quotient_rule
public import Proofs.derivation_independence

@[expose] public section

noncomputable section
namespace bounded_height_framework.V.algebraic_independence_bounding.Field
open MvPolynomial Matrix bounded_height_framework.V.integral_closure_condition_integral_closure_valuation_correspondence.minimal_prime_specialization.Derivation

variable {ι : Type} [Fintype ι] [DecidableEq ι] (T : Finset ι) (ρ : ι → MvPolynomial ι ℤ)

private def map_polynomial_to_rational (i : ι) : MvPolynomial ι ℚ := map (algebraMap ℤ ℚ) (ρ i)

private def ideal_from_nonT_polynomials : Ideal (MvPolynomial ι ℚ) :=
  Ideal.span (Set.range fun i : {i // i ∉ T} => map_polynomial_to_rational ρ i.1)

private def jacobian_matrix_nonT : Matrix {i // i ∉ T} {i // i ∉ T} (MvPolynomial ι ℚ) :=
  Matrix.of fun i j => pderiv j.1 (map_polynomial_to_rational ρ i)

private def adjugate_column_vector (t : ι) : {i // i ∉ T} → MvPolynomial ι ℚ :=
  -((jacobian_matrix_nonT T ρ).adjugate *ᵥ fun i => pderiv t (map_polynomial_to_rational ρ i.1))

private def modified_derivation (t : ι) : Derivation ℚ (MvPolynomial ι ℚ) (MvPolynomial ι ℚ) :=
  (jacobian_matrix_nonT T ρ).det • pderiv t + ∑ j, adjugate_column_vector T ρ t j • pderiv j.1

private theorem modified_derivation_evaluation (t : ι) (r : MvPolynomial ι ℚ) :
    modified_derivation T ρ t r = (jacobian_matrix_nonT T ρ).det * pderiv t r +
      ∑ j, adjugate_column_vector T ρ t j * pderiv j.1 r := by
  rw [modified_derivation, Derivation.add_apply, Derivation.smul_apply, smul_eq_mul]
  congr 1
  rw [← Derivation.coeFnAddMonoidHom_apply, map_sum, Finset.sum_apply]
  simp [Derivation.coeFnAddMonoidHom_apply, Derivation.smul_apply]

private theorem derivation_annihilates_nonT_polynomials (t : ι) (i : {i // i ∉ T}) :
    modified_derivation T ρ t (map_polynomial_to_rational ρ i.1) = 0 := by
  set J := jacobian_matrix_nonT T ρ
  set a : {i // i ∉ T} → MvPolynomial ι ℚ := fun i => pderiv t (map_polynomial_to_rational ρ i.1)
  have left_kernel_of_one_minus_eps : (J *ᵥ (J.adjugate *ᵥ a)) i = J.det * a i := by
    rw [mulVec_mulVec, mul_adjugate, smul_mulVec, one_mulVec, Pi.smul_apply, smul_eq_mul]
  have hsum : ∑ j, adjugate_column_vector T ρ t j * pderiv j.1 (map_polynomial_to_rational ρ i.1) =
      -(J *ᵥ (J.adjugate *ᵥ a)) i := by
    simp only [adjugate_column_vector, Pi.neg_apply, neg_mul, Finset.sum_neg_distrib, neg_inj, mulVec,
      dotProduct]
    exact Finset.sum_congr rfl fun j _ => mul_comm _ _
  rw [modified_derivation_evaluation, hsum, left_kernel_of_one_minus_eps]
  ring

private theorem derivation_on_variable_X (t : ι) {s : ι} (hs : s ∈ T) :
    modified_derivation T ρ t (X s) = if s = t then (jacobian_matrix_nonT T ρ).det else 0 := by
  rw [modified_derivation_evaluation]
  have : ∀ j : {i // i ∉ T}, pderiv j.1 (X s : MvPolynomial ι ℚ) = 0 := fun j => by
    rw [pderiv_X, Pi.single_apply]
    exact ite_eq_right_iff.2 fun h => absurd (h ▸ hs) j.2
  simp only [this, mul_zero, Finset.sum_const_zero, add_zero, pderiv_X, Pi.single_apply]
  split_ifs <;> simp_all

private theorem derivation_preserves_ideal_field_extension_transfer (t : ι) :
    ∀ a ∈ ideal_from_nonT_polynomials T ρ, modified_derivation T ρ t a ∈ ideal_from_nonT_polynomials T ρ := by
  intro a ha
  rw [ideal_from_nonT_polynomials] at ha ⊢
  induction ha using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨i, rfl⟩ := hx
    rw [derivation_annihilates_nonT_polynomials]
    exact zero_mem _
  | zero => simp
  | add x y _ _ hx hy => rw [map_add]; exact add_mem hx hy
  | smul r x hx' hx =>
    rw [smul_eq_mul, Derivation.leibniz, smul_eq_mul, smul_eq_mul]
    exact add_mem (Ideal.mul_mem_left _ _ hx) (Ideal.mul_mem_right _ _ hx')

private theorem jacobian_determinant_nonzero_at_point {F : Type} [Field F] [CharZero F] {x : ι → F}
    (hx : jacobian_nondegeneracy_algebraic_independence_bounding T ρ x) :
    aeval x (jacobian_matrix_nonT T ρ).det ≠ 0 := by
  rw [AlgHom.map_det]
  intro h0
  obtain ⟨v, cons_le_sum_pairs, frame_derivative_formula⟩ := Matrix.exists_mulVec_eq_zero_iff.2 h0
  let v' : ι → F := fun l => if h : l ∈ T then 0 else v ⟨l, h⟩
  have hv' : v' = 0 := by
    refine hx.2 v' (fun l hl => by simp [v', hl]) fun i hi => ?_
    have h := congrFun frame_derivative_formula ⟨i, hi⟩
    simp only [mulVec, dotProduct, AlgHom.mapMatrix_apply, map_apply, jacobian_matrix_nonT, of_apply,
      map_polynomial_to_rational, pderiv_map, aeval_map_algebraMap, Pi.zero_apply] at h
    have h1 : ∀ l : {l // l ∈ T}, v' l = 0 := fun l => by simp [v', l.2]
    have h2 : ∀ l : {l // l ∉ T}, v' l = v l := fun l => by simp [v', l.2]
    rw [← Fintype.sum_subtype_add_sum_subtype (fun l => l ∈ T)
      fun l => v' l * aeval x (pderiv l (ρ i)), ← h]
    simp only [h1, h2, zero_mul, Finset.sum_const_zero, zero_add]
    exact Finset.sum_congr rfl fun j _ => mul_comm _ _
  exact cons_le_sum_pairs (funext fun j => by simpa [v', j.2] using congrFun hv' j.1)

omit [DecidableEq ι] in
private theorem algebraic_independence_via_minimal_prime {F K : Type} [Field F] [CharZero F] [Field K]
    [CharZero K] {x : ι → F} (hx : jacobian_nondegeneracy_algebraic_independence_bounding T ρ x) {q : Ideal (MvPolynomial ι ℚ)}
    (hq : q ∈ (ideal_from_nonT_polynomials T ρ).minimalPrimes)
    (neg_j_tau_product : q ≤ RingHom.ker (aeval x : MvPolynomial ι ℚ →ₐ[ℚ] F)) (f : MvPolynomial ι ℚ →+* K)
    (rational_in_zmultiples_implies_zero : ∀ r, f r = 0 ↔ r ∈ q) (fraction_surj : fraction_surjective f) :
    gen (fun l => f (X l)) = ⊤ ∧ zero_preserving_map (fun l => f (X l)) x ∧
      (∀ i ∉ T, aeval (fun l => f (X l)) (ρ i) = 0) ∧
      AlgebraicIndependent ℚ fun t : T => f (X t.1) := by
  classical
  set w : ι → K := fun l => f (X l)
  have hw : ∀ r, aeval w r = f r := fun r => (ring_hom_eq_aeval_derivation_quotient_rule f r).symm
  have aeval_eq_3 : ∀ g : MvPolynomial ι ℤ, aeval w g = f (map (algebraMap ℤ ℚ) g) := fun g => by
    rw [← hw, aeval_map_algebraMap]
  have det_bound_divisibility : f (jacobian_matrix_nonT T ρ).det ≠ 0 := fun h =>
    jacobian_determinant_nonzero_at_point T ρ hx (RingHom.mem_ker.1 (neg_j_tau_product ((rational_in_zmultiples_implies_zero _).1 h)))
  have existence_of_differentiable_determinant_function : ∀ t r, f r = 0 → f (modified_derivation T ρ t r) = 0 := fun t r hr =>
    (rational_in_zmultiples_implies_zero _).2 (derivation_preserves_minimal_prime _ (derivation_preserves_ideal_field_extension_transfer T ρ t) hq
      ((rational_in_zmultiples_implies_zero r).1 hr))
  let E : T → Derivation ℚ K K := fun t =>
    (f (jacobian_matrix_nonT T ρ).det)⁻¹ • induced_derivation_on_field (modified_derivation T ρ t) fraction_surj (existence_of_differentiable_determinant_function t)
  have hE : ∀ s t : T, E t (w s) = if s = t then 1 else 0 := fun s t => by
    simp only [E, w, Derivation.smul_apply, induced_derivation_agrees_on_image, derivation_on_variable_X T ρ t s.2,
      smul_eq_mul, Subtype.ext_iff]
    split_ifs
    · exact inv_mul_cancel₀ det_bound_divisibility
    · simp
  refine ⟨eq_top_iff.2 fun y _ => ?_, fun g hg => ?_, fun i hi => ?_, ?_⟩
  · have hmem : ∀ r, f r ∈ gen w := fun r => by
      refine IntermediateField.algebra_adjoin_le_adjoin ℚ _ ?_
      rw [Algebra.adjoin_range_eq_range_aeval]
      exact ⟨r, hw r⟩
    obtain ⟨a, b, -, rfl⟩ := fraction_surj y
    exact div_mem (hmem a) (hmem b)
  · rw [aeval_eq_3, rational_in_zmultiples_implies_zero] at hg
    have := RingHom.mem_ker.1 (neg_j_tau_product hg)
    rwa [aeval_map_algebraMap] at this
  · rw [aeval_eq_3]
    exact (rational_in_zmultiples_implies_zero _).2 (hq.1.2 (Ideal.subset_span ⟨⟨i, hi⟩, rfl⟩))
  · have h := bounded_height_framework.V.chart_data_matrix_quadratic_forms.algebraic_independent_via_derivations_height_bound_specialization (fun j => w (T.equivFin.symm j))
      (fun j => E (T.equivFin.symm j)) fun i j => by
        simp [hE]
    convert h.comp _ T.equivFin.injective using 1
    ext t
    simp [w]

theorem existence_of_field_extension_field_extension_transfer : existence_field_extension_field_extension_transfer := by
  intro ι F _ _ _ T ρ x hx
  classical
  have : (RingHom.ker (aeval x : MvPolynomial ι ℚ →ₐ[ℚ] F)).IsPrime := RingHom.ker_isPrime _
  have hIP : ideal_from_nonT_polynomials T ρ ≤ RingHom.ker (aeval x : MvPolynomial ι ℚ →ₐ[ℚ] F) :=
    Ideal.span_le.2 fun _ ⟨i, hi⟩ => by
    rw [← hi]
    change aeval x (map_polynomial_to_rational ρ i.1) = 0
    rw [map_polynomial_to_rational, aeval_map_algebraMap]
    exact hx.1 i.1 i.2
  obtain ⟨q, hq, neg_j_tau_product⟩ := Ideal.exists_minimalPrimes_le hIP
  have : q.IsPrime := hq.1.1
  let K := FractionRing (MvPolynomial ι ℚ ⧸ q)
  let f : MvPolynomial ι ℚ →+* K := (algebraMap _ K).comp (Ideal.Quotient.mk q)
  have : CharZero K := charZero_of_injective_ringHom (f.comp (algebraMap ℚ _)).injective
  have rational_in_zmultiples_implies_zero : ∀ r, f r = 0 ↔ r ∈ q := fun r => by
    rw [RingHom.comp_apply, IsFractionRing.to_map_eq_zero_iff, Ideal.Quotient.eq_zero_iff_mem]
  have fraction_surj : fraction_surjective f := fun y => by
    obtain ⟨a, b, hb, rfl⟩ := IsFractionRing.div_surjective (MvPolynomial ι ℚ ⧸ q) y
    have hb' := IsFractionRing.to_map_ne_zero_of_mem_nonZeroDivisors (K := K) hb
    obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective a
    obtain ⟨b, rfl⟩ := Ideal.Quotient.mk_surjective b
    exact ⟨a, b, hb', rfl⟩
  exact ⟨K, inferInstance, inferInstance, _, algebraic_independence_via_minimal_prime T ρ hx hq neg_j_tau_product f rational_in_zmultiples_implies_zero fraction_surj⟩

end bounded_height_framework.V.algebraic_independence_bounding.Field
