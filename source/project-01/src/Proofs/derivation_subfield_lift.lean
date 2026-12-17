module
public import Proofs.algebra_map_adjoin
import Proofs.derivation_alg_independence

@[expose] public section

noncomputable section
namespace bounded_height_framework_2.gaussian_theta_transformations.simultaneous_vanishing_lift
open MvPolynomial bounded_height_framework_2.V.primcodable_structure bounded_height_framework_2.bounded_integral_presentation bounded_height_framework_2.graded_localization_algebra Fintype
open scoped Nat

variable {g M : ℕ}

private theorem aeval_preserves_subalgebra {F : Type*} [Field F] {K L : Subfield F} (hKL : K ≤ L) (q : Polynomial K)
    {x : F} (hx : x ∈ L) : Polynomial.aeval x q ∈ L := by
  rw [Polynomial.aeval_eq_sum_range]
  refine L.sum_mem fun i _ => ?_
  rw [Algebra.smul_def]
  exact L.mul_mem (hKL (q.coeff i).2) (L.pow_mem hx i)

private theorem derivation_preserves_subfield {F : Type*} [Field F] [CharZero F] [Algebra ℚ F]
    (D : Derivation ℚ F F) {K L : Subfield F} (hKL : K ≤ L) (hD : ∀ y ∈ K, D y ∈ L) {x : F} (hxL : x ∈ L)
    (hx : IsAlgebraic K x) : D x ∈ L := by
  classical
  have key : ∀ q : Polynomial K,
      D (Polynomial.aeval x q) - Polynomial.aeval x (Polynomial.derivative q) * D x ∈ L := by
    intro q
    induction q using Polynomial.induction_on' with
    | add p q hp hq =>
      have h : D (Polynomial.aeval x (p + q)) - Polynomial.aeval x (Polynomial.derivative (p + q)) * D x =
          (D (Polynomial.aeval x p) - Polynomial.aeval x (Polynomial.derivative p) * D x) +
            (D (Polynomial.aeval x q) - Polynomial.aeval x (Polynomial.derivative q) * D x) := by
        simp only [map_add]
        ring
      rw [h]
      exact L.add_mem hp hq
    | monomial n c =>
      have h : D (Polynomial.aeval x (Polynomial.monomial n c)) -
          Polynomial.aeval x (Polynomial.derivative (Polynomial.monomial n c)) * D x =
            x ^ n * D (algebraMap K F c) := by
        simp only [Polynomial.aeval_monomial, Derivation.leibniz, Derivation.leibniz_pow,
          Polynomial.derivative_monomial, map_mul, map_natCast, smul_eq_mul, nsmul_eq_mul]
        ring
      rw [h]
      exact L.mul_mem (L.pow_mem hxL n) (hD _ c.2)
  have hint : IsIntegral K x := hx.isIntegral
  have hsep : (minpoly K x).Separable := (minpoly.irreducible hint).separable
  have hp : Polynomial.aeval x (minpoly K x) = 0 := minpoly.aeval K x
  have hd := hsep.aeval_derivative_ne_zero hp
  have h1 := key (minpoly K x)
  rw [hp, map_zero, zero_sub] at h1
  have h2 := L.neg_mem h1
  rw [neg_neg] at h2
  have h3 := L.mul_mem (L.inv_mem (aeval_preserves_subalgebra hKL (Polynomial.derivative (minpoly K x)) hxL)) h2
  rwa [inv_mul_cancel_left₀ hd] at h3

private def derivation_stabilizer_subfield_simultaneous_vanishing_lift {F : Type*} [Field F] [Algebra ℚ F] (D : Derivation ℚ F F) (L : Subfield F) :
    Subfield F where
  carrier := {y | y ∈ L ∧ D y ∈ L}
  zero_mem' := ⟨L.zero_mem, by rw [map_zero]; exact L.zero_mem⟩
  one_mem' := ⟨L.one_mem, by rw [Derivation.map_one_eq_zero]; exact L.zero_mem⟩
  add_mem' ha hb := ⟨L.add_mem ha.1 hb.1, by rw [map_add]; exact L.add_mem ha.2 hb.2⟩
  mul_mem' ha hb := ⟨L.mul_mem ha.1 hb.1, by
    rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul]
    exact L.add_mem (L.mul_mem ha.1 hb.2) (L.mul_mem hb.1 ha.2)⟩
  neg_mem' ha := ⟨L.neg_mem ha.1, by rw [map_neg]; exact L.neg_mem ha.2⟩
  inv_mem' a ha := ⟨L.inv_mem ha.1, by
    rw [Derivation.leibniz_inv, smul_eq_mul]
    exact L.mul_mem (L.neg_mem (L.pow_mem (L.inv_mem ha.1) 2)) ha.2⟩

private theorem frame_elements_algebraic (pred_trace : transcendence_degree_bound_gaussian_theta_transformations_4 g M) {f : Frame g M}
    (hf : frame_polynomial_gaussian_theta_transformations M f ≠ 0) {y : fraction_ring_of_integral_domain g} (hy : y ∈ cyclotomic_subalgebra_image g M) :
    IsAlgebraic (Subfield.closure (Set.range fun i => embed_into_ring_of_integers (g := g) M (f i))) y := by
  classical
  set θ : extended_domain_as_option g → fraction_ring_of_integral_domain g := fun i => embed_into_ring_of_integers M (f i) with hθ
  have det_ratio_eq : base_hypotheses_spectral_sl2_analytic_3.smooth_function_subalgebra_ring_localization_derivation.det_ratio_def (fun s => theta_series_with_characteristic (g := g) M (f s)) ≠ 0 := by
    intro h0
    apply hf
    rw [frame_polynomial_gaussian_theta_transformations, residue_integral_transform, h0, mul_zero, smul_zero]
  have hconv : Convex ℝ (invertible_matrix_opens g : Set (extended_domain_as_option g → ℂ)) :=
    fun x hx y hy a b ha hb hab => positive_definite_set_is_convex hx hy ha hb hab
  have hR : AlgebraicIndependent ℚ fun s => theta_series_with_characteristic (g := g) M (f s) :=
    (base_hypotheses_spectral_sl2_analytic_3.smooth_function_subalgebra_ring_localization_derivation.algebraic_independence_on_preconnected hconv.isPreconnected det_ratio_eq).restrictScalars
      (K := ℂ) (algebraMap ℚ ℂ).injective
  have hF : AlgebraicIndependent ℚ θ :=
    hR.map' (f := IsScalarTower.toAlgHom ℚ (localized_ring_gaussian_theta_transformations g) (fraction_ring_of_integral_domain g))
      (IsFractionRing.injective (localized_ring_gaussian_theta_transformations g) (fraction_ring_of_integral_domain g))
  obtain ⟨r, hr, rfl⟩ := Subalgebra.mem_map.1 hy
  have h_valuation_filtration : ¬ Transcendental (Algebra.adjoin ℚ (Set.range θ))
      (IsScalarTower.toAlgHom ℚ (localized_ring_gaussian_theta_transformations g) (fraction_ring_of_integral_domain g) r) := by
    rw [← hF.option_iff_transcendental]
    intro hind
    let w : Option (extended_domain_as_option g) → generated_subalgebra_closure g M := fun o =>
      o.elim ⟨r, hr⟩ fun s => ⟨theta_series_with_characteristic M (f s), eisenstein_series_in_lattice M _⟩
    have hw : AlgebraicIndependent ℚ w := by
      refine AlgebraicIndependent.of_comp
        ((IsScalarTower.toAlgHom ℚ (localized_ring_gaussian_theta_transformations g) (fraction_ring_of_integral_domain g)).comp (generated_subalgebra_closure g M).val) ?_
      convert hind using 1
      funext o
      cases o <;> rfl
    have h1 := hw.cardinalMk_le_trdeg.trans pred_trace
    rw [Cardinal.mk_fintype, Fintype.card_option] at h1
    norm_cast at h1
    omega
  obtain ⟨p, hp0, hpx⟩ : IsAlgebraic (Algebra.adjoin ℚ (Set.range θ))
      (IsScalarTower.toAlgHom ℚ (localized_ring_gaussian_theta_transformations g) (fraction_ring_of_integral_domain g) r) := not_not.1 h_valuation_filtration
  set K0 := Subfield.closure (Set.range θ)
  have hle : ∀ z ∈ Algebra.adjoin ℚ (Set.range θ), z ∈ K0 := fun z hz => by
    induction hz using Algebra.adjoin_induction with
    | mem z hz => exact Subfield.subset_closure hz
    | algebraMap q =>
      rw [eq_ratCast]
      exact SubfieldClass.ratCast_mem K0 q
    | add _ _ _ _ h1 h2 => exact K0.add_mem h1 h2
    | mul _ _ _ _ h1 h2 => exact K0.mul_mem h1 h2
  let i : Algebra.adjoin ℚ (Set.range θ) →+* K0 :=
    (algebraMap (Algebra.adjoin ℚ (Set.range θ)) (fraction_ring_of_integral_domain g)).codRestrict K0 fun s => hle _ s.2
  have hi : Function.Injective i := fun a b h => Subtype.ext (congrArg Subtype.val h :)
  refine ⟨p.map i, (Polynomial.map_ne_zero_iff hi).2 hp0, ?_⟩
  rw [Polynomial.aeval_def, Polynomial.eval₂_map]
  have hcomp : (algebraMap K0 (fraction_ring_of_integral_domain g)).comp i = algebraMap (Algebra.adjoin ℚ (Set.range θ)) (fraction_ring_of_integral_domain g) :=
    RingHom.ext fun _ => rfl
  rw [hcomp, ← Polynomial.aeval_def, hpx]

private theorem option_element_in_module (o : Option (derivation_rank_kernel_structure g M ⊕ Frame g M ⊕
    (Fin g → derivation_rank_kernel_structure g M))) : algebra_map_option_sum g M o ∈ cyclotomic_subalgebra_image g M := by
  refine Subalgebra.mem_map.2 ⟨_, ?_, rfl⟩
  rcases o with _ | a | f | E
  · exact constant_in_lattice M
  · exact eisenstein_series_in_lattice M a
  · exact frame_product_in_lattice M f
  · exact multi_eisenstein_in_lattice M E

theorem existence_of_dual_derivations_simultaneous_vanishing_lift (pred_trace : transcendence_degree_bound_gaussian_theta_transformations_4 g M) {f : Frame g M} (hf : frame_polynomial_gaussian_theta_transformations M f ≠ 0) :
    ∃ D : extended_domain_as_option g → Derivation ℚ (fraction_ring_of_integral_domain g) (fraction_ring_of_integral_domain g),
      (∀ i j, D i (embed_into_ring_of_integers M (f j)) = if i = j then 1 else 0) ∧
      (∀ i, ∀ x ∈ subfield_closure_from_range g M, D i x ∈ subfield_closure_from_range g M) ∧
      ∀ t, ∀ x ∈ subfield_closure_from_range g M, scaled_partial_derivative_gaussian_theta_transformations t x = ∑ i, scaled_partial_derivative_gaussian_theta_transformations t (embed_into_ring_of_integers M (f i)) * D i x := by
  classical
  set θ : extended_domain_as_option g → fraction_ring_of_integral_domain g := fun i => embed_into_ring_of_integers M (f i) with hθ
  have : CharZero (fraction_ring_of_integral_domain g) := charZero_of_injective_algebraMap (algebraMap ℚ (fraction_ring_of_integral_domain g)).injective
  obtain ⟨A, hA⟩ : ∃ A : Matrix (extended_domain_as_option g) (extended_domain_as_option g) (fraction_ring_of_integral_domain g),
      A = Matrix.of fun t i => scaled_partial_derivative_gaussian_theta_transformations t (θ i) := ⟨_, rfl⟩
  have a_eq_scaled_deriv : ∀ t i, A t i = scaled_partial_derivative_gaussian_theta_transformations t (θ i) := fun t i => by rw [hA, Matrix.of_apply]
  have det_bound_divisibility : A.det = algebraMap (localized_ring_gaussian_theta_transformations g) (fraction_ring_of_integral_domain g) (frame_polynomial_gaussian_theta_transformations M f) := by
    rw [hA]
    exact derivation_matrix_determinant_identity_gaussian_theta_transformations fun s => theta_series_with_characteristic M (f s)
  have hunit : IsUnit A.det := by
    rw [det_bound_divisibility]
    exact ((map_ne_zero_iff _ (IsFractionRing.injective (localized_ring_gaussian_theta_transformations g) (fraction_ring_of_integral_domain g))).2 hf).isUnit
  have inv_mul_cancel_2 : A⁻¹ * A = 1 := Matrix.nonsing_inv_mul A hunit
  have h_inv_f_in_a : A * A⁻¹ = 1 := Matrix.mul_nonsing_inv A hunit
  let D : extended_domain_as_option g → Derivation ℚ (fraction_ring_of_integral_domain g) (fraction_ring_of_integral_domain g) := fun i =>
    ∑ t, A⁻¹ i t • scaled_partial_derivative_gaussian_theta_transformations t
  have hD : ∀ i x, D i x = ∑ t, A⁻¹ i t * scaled_partial_derivative_gaussian_theta_transformations t x := fun i x => by
    simp only [D, ← Derivation.coeFnAddMonoidHom_apply, map_sum, Finset.sum_apply]
    rfl
  have h_matrix_identity_2 : ∀ i j, D i (θ j) = if i = j then 1 else 0 := fun i j => by
    have h := congrFun (congrFun inv_mul_cancel_2 i) j
    rw [Matrix.mul_apply, Matrix.one_apply] at h
    rw [hD, ← h]
    simp only [a_eq_scaled_deriv]
  refine ⟨D, h_matrix_identity_2, fun i => ?_, fun t x _ => ?_⟩
  · set L := subfield_closure_from_range g M
    have coeff_mul_hull : ∀ j, θ j ∈ L := fun j => Subfield.subset_closure ⟨some (Sum.inl (f j)), rfl⟩
    have hK0 : Subfield.closure (Set.range θ) ≤ derivation_stabilizer_subfield_simultaneous_vanishing_lift (D i) L := by
      refine Subfield.closure_le.2 ?_
      rintro _ ⟨j, rfl⟩
      refine ⟨coeff_mul_hull j, ?_⟩
      rw [h_matrix_identity_2]
      split_ifs
      exacts [L.one_mem, L.zero_mem]
    have hT : L ≤ derivation_stabilizer_subfield_simultaneous_vanishing_lift (D i) L := by
      refine Subfield.closure_le.2 ?_
      rintro _ ⟨o, rfl⟩
      have hxL : algebra_map_option_sum g M o ∈ L := Subfield.subset_closure ⟨o, rfl⟩
      exact ⟨hxL, derivation_preserves_subfield (D i) (fun y hy => (hK0 hy).1) (fun y hy => (hK0 hy).2) hxL
        (frame_elements_algebraic pred_trace hf (option_element_in_module o))⟩
    exact fun x hx => (hT hx).2
  · calc scaled_partial_derivative_gaussian_theta_transformations t x = ∑ s, (A * A⁻¹) t s * scaled_partial_derivative_gaussian_theta_transformations s x := by
          rw [h_inv_f_in_a]
          simp [Matrix.one_apply]
      _ = ∑ i, scaled_partial_derivative_gaussian_theta_transformations t (θ i) * D i x := by
          simp only [Matrix.mul_apply, hD, Finset.mul_sum, Finset.sum_mul, mul_assoc, a_eq_scaled_deriv]
          exact Finset.sum_comm

end bounded_height_framework_2.gaussian_theta_transformations.simultaneous_vanishing_lift
