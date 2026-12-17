module
public import Proofs.algebra_closure_isomorphism
public import Proofs.flat_localization_spreading
public import Proofs.fraction_ring_theta_transformations
public import Proofs.tensor_domain_countability
public import Proofs.regular_base_change
public import Mathlib.Analysis.Real.Cardinality

@[expose] public section

noncomputable section

namespace bounded_height_framework.gaussian_theta_transformations

open MvPolynomial
open scoped TensorProduct Pointwise

variable {g M : ℕ}

namespace structure_weighted_generators

variable (P : structure_weighted_generators g M)

private theorem ideal_is_prime_cyclotomic_quotient_ring_construction_3 : P.homogeneous_vanishing_ideal_matrix_quadratic_forms.IsPrime := RingHom.ker_isPrime _

attribute [local instance] ideal_is_prime_cyclotomic_quotient_ring_construction_3

private def quotient_alg_hom_cyclotomic_quotient_ring_construction : P.scaled_difference →ₐ[ℤ] fraction_ring_of_integral_domain g :=
  Ideal.Quotient.liftₐ P.homogeneous_vanishing_ideal_matrix_quadratic_forms (aeval P.eval_map_cyclotomic_quotient_ring_construction) fun G hG => (P.mem_ideal_iff_aeval_zero_cyclotomic_quotient_ring_construction G).1 hG

private theorem quotient_alg_hom_eval (G : MvPolynomial P.witt_polynomial_data_index_type ℤ) :
    P.quotient_alg_hom_cyclotomic_quotient_ring_construction (Ideal.Quotient.mk P.homogeneous_vanishing_ideal_matrix_quadratic_forms G) = aeval P.eval_map_cyclotomic_quotient_ring_construction G := rfl

private theorem quotient_alg_hom_injective : Function.Injective P.quotient_alg_hom_cyclotomic_quotient_ring_construction :=
  (injective_iff_map_eq_zero _).2 fun x hx => by
    obtain ⟨G, rfl⟩ := Ideal.Quotient.mk_surjective x
    exact Ideal.Quotient.eq_zero_iff_mem.2 ((P.mem_ideal_iff_aeval_zero_cyclotomic_quotient_ring_construction G).2 hx)

private instance target_char_zero : CharZero (fraction_ring_of_integral_domain g) := algebraRat.charZero _

private instance quotient_char_zero : CharZero P.scaled_difference :=
  charZero_of_injective_algebraMap (R := ℤ) fun a b h => by
    have := congrArg P.quotient_alg_hom_cyclotomic_quotient_ring_construction h
    rwa [AlgHom.commutes, AlgHom.commutes, algebraMap_int_eq, eq_intCast, eq_intCast, Int.cast_inj] at this

private abbrev zeta : P.scaled_difference := Ideal.Quotient.mk P.homogeneous_vanishing_ideal_matrix_quadratic_forms (X (Sum.inr P.root))

private theorem zeta_maps_to_root_of_unity : P.quotient_alg_hom_cyclotomic_quotient_ring_construction P.zeta = algebraMap ℂ (fraction_ring_of_integral_domain g) (root_of_unity_exponential M) := by
  rw [quotient_alg_hom_eval, aeval_X, eval_map_cyclotomic_quotient_ring_construction, Sum.elim_inr, P.root_of_unity_bounded_cover]

private theorem image_is_primitive_root (hM : M ≠ 0) :
    IsPrimitiveRoot (P.quotient_alg_hom_cyclotomic_quotient_ring_construction P.zeta) (8 * M ^ 2) := by
  have h := Complex.isPrimitiveRoot_exp (8 * M ^ 2) (by positivity)
  push_cast at h
  rw [zeta_maps_to_root_of_unity, root_of_unity_exponential]
  exact h.map_of_injective (algebraMap ℂ (fraction_ring_of_integral_domain g)).injective

private theorem zeta_is_integral (hM : M ≠ 0) : IsIntegral ℤ P.zeta :=
  (isIntegral_algHom_iff P.quotient_alg_hom_cyclotomic_quotient_ring_construction P.quotient_alg_hom_injective).1
    ((P.image_is_primitive_root hM).isIntegral (by positivity))

private theorem zeta_minpoly_is_cyclotomic (hM : M ≠ 0) : minpoly ℤ P.zeta = Polynomial.cyclotomic (8 * M ^ 2) ℤ := by
  rw [← minpoly.algHom_eq P.quotient_alg_hom_cyclotomic_quotient_ring_construction P.quotient_alg_hom_injective]
  exact (Polynomial.cyclotomic_eq_minpoly (P.image_is_primitive_root hM) (by positivity)).symm

private abbrev zeta_in_adjoin : P.root_adjoined_subalgebra := ⟨P.zeta, Algebra.self_mem_adjoin_singleton ℤ _⟩

private def power_basis_from_adjoin (hM : M ≠ 0) : PowerBasis ℤ P.root_adjoined_subalgebra := Algebra.adjoin.powerBasis' (P.zeta_is_integral hM)

private theorem power_basis_gen_is_zeta (hM : M ≠ 0) : (P.power_basis_from_adjoin hM).gen = P.zeta_in_adjoin := by
  rw [power_basis_from_adjoin, Algebra.adjoin.powerBasis'_gen]

private theorem power_basis_gen_minpoly (hM : M ≠ 0) :
    minpoly ℤ (P.power_basis_from_adjoin hM).gen = Polynomial.cyclotomic (8 * M ^ 2) ℤ := by
  rw [power_basis_from_adjoin, ← Algebra.adjoin.powerBasis'_minpoly_gen, P.zeta_minpoly_is_cyclotomic hM]

private def cyclotomic_root_adjoins_ring_homomorphism (hM : M ≠ 0) {k : Type} [CommRing k] (ω : k)
    (hω : Polynomial.aeval ω (Polynomial.cyclotomic (8 * M ^ 2) ℤ) = 0) : P.root_adjoined_subalgebra →ₐ[ℤ] k :=
  (P.power_basis_from_adjoin hM).lift ω (by rw [P.power_basis_gen_minpoly hM]; exact hω)

private theorem cyclotomic_ring_hom_sends_gen_to_omega (hM : M ≠ 0) {k : Type} [CommRing k] (ω : k)
    (hω : Polynomial.aeval ω (Polynomial.cyclotomic (8 * M ^ 2) ℤ) = 0) : P.cyclotomic_root_adjoins_ring_homomorphism hM ω hω P.zeta_in_adjoin = ω := by
  rw [← P.power_basis_gen_is_zeta hM, cyclotomic_root_adjoins_ring_homomorphism, PowerBasis.lift_gen]

private theorem nonzero_element_divides_integer (hM : M ≠ 0) {f : P.root_adjoined_subalgebra} (hf : f ≠ 0) :
    ∃ n : ℤ, n ≠ 0 ∧ f ∣ (n : P.root_adjoined_subalgebra) := by
  have := (P.power_basis_from_adjoin hM).finite
  have hI : IsIntegral ℤ f := Algebra.IsIntegral.isIntegral f
  obtain ⟨n, hn, quadratic_form_real_part_nonnegativity⟩ := Submodule.exists_mem_ne_zero_of_ne_bot
    (Ideal.under_ne_bot_of_integral_mem hf (Ideal.mem_span_singleton_self f) hI)
  exact ⟨n, quadratic_form_real_part_nonnegativity, by simpa using Ideal.mem_span_singleton.1 (Ideal.mem_comap.1 hn)⟩

private theorem int_cast_nonzero_in_field {k : Type} [Field k] {p : ℕ} [CharP k p] {n : ℤ} (h : ¬p ∣ n.natAbs) :
    (n : k) ≠ 0 := by
  rw [Ne, CharP.intCast_eq_zero_iff k p, Int.natCast_dvd]
  exact h

private theorem algebra_map_of_divisor_is_unit {k : Type} [Field k] [Algebra P.root_adjoined_subalgebra k] {f : P.root_adjoined_subalgebra} {n : ℤ}
    (bilinear_form_neg_left : f ∣ (n : P.root_adjoined_subalgebra)) (hn : (n : k) ≠ 0) : IsUnit (algebraMap P.root_adjoined_subalgebra k f) := by
  have h := map_dvd (algebraMap P.root_adjoined_subalgebra k) bilinear_form_neg_left
  rw [map_intCast] at h
  exact isUnit_of_dvd_unit h (Ne.isUnit hn)

private theorem ring_hom_unique_on_generator {S : Type*} [Ring S] {f₁ f₂ : P.root_adjoined_subalgebra →+* S}
    (h : f₁ P.zeta_in_adjoin = f₂ P.zeta_in_adjoin) : f₁ = f₂ := by
  ext ⟨x, hx⟩
  induction hx using Algebra.adjoin_induction with
  | mem x hx =>
    rw [Set.mem_singleton_iff] at hx
    subst hx
    exact h
  | algebraMap r =>
    change f₁ (algebraMap ℤ P.root_adjoined_subalgebra r) = f₂ (algebraMap ℤ P.root_adjoined_subalgebra r)
    rw [eq_intCast, map_intCast, map_intCast]
  | add x y hx hy ihx ihy =>
    change f₁ (⟨x, hx⟩ + ⟨y, hy⟩) = f₂ (⟨x, hx⟩ + ⟨y, hy⟩)
    rw [map_add, map_add, ihx, ihy]
  | mul x y hx hy ihx ihy =>
    change f₁ (⟨x, hx⟩ * ⟨y, hy⟩) = f₂ (⟨x, hx⟩ * ⟨y, hy⟩)
    rw [map_mul, map_mul, ihx, ihy]

private def eval_ideal (k : Type) [Field k] (ω : k) : Ideal (MvPolynomial P.witt_polynomial_data_index_type k) :=
  P.homogeneous_vanishing_ideal_matrix_quadratic_forms.map (MvPolynomial.map (Int.castRingHom k)) ⊔
    Ideal.span {MvPolynomial.map (Int.castRingHom k) (X (Sum.inr P.root)) - MvPolynomial.C ω}

section matrix_filtration_data

variable {k : Type} [Field k] [Algebra P.root_adjoined_subalgebra k]

private def ring_hom_to_quotient (ω : k) : P.scaled_difference →+* MvPolynomial P.witt_polynomial_data_index_type k ⧸ P.eval_ideal k ω :=
  Ideal.Quotient.lift P.homogeneous_vanishing_ideal_matrix_quadratic_forms ((Ideal.Quotient.mk _).comp (MvPolynomial.map (Int.castRingHom k)))
    fun _ hG => Ideal.Quotient.eq_zero_iff_mem.2 (Ideal.mem_sup_left (Ideal.mem_map_of_mem _ hG))

private theorem quotient_lift_commutes_algebra_map (ω : k) (hω : algebraMap P.root_adjoined_subalgebra k P.zeta_in_adjoin = ω) (d : P.root_adjoined_subalgebra) :
    P.ring_hom_to_quotient ω (algebraMap P.root_adjoined_subalgebra P.scaled_difference d) = algebraMap P.root_adjoined_subalgebra _ d := by
  have h := P.ring_hom_unique_on_generator (f₁ := (P.ring_hom_to_quotient ω).comp (algebraMap P.root_adjoined_subalgebra P.scaled_difference))
    (f₂ := algebraMap P.root_adjoined_subalgebra (MvPolynomial P.witt_polynomial_data_index_type k ⧸ P.eval_ideal k ω)) ?_
  · exact RingHom.congr_fun h d
  · change Ideal.Quotient.mk _ (MvPolynomial.map (Int.castRingHom k) (X (Sum.inr P.root))) = _
    rw [IsScalarTower.algebraMap_apply P.root_adjoined_subalgebra k, hω, ← Ideal.Quotient.mk_algebraMap,
      MvPolynomial.algebraMap_eq]
    exact Ideal.Quotient.eq.2 (Ideal.mem_sup_right (Ideal.subset_span rfl))

private def tensor_product_to_quotient (ω : k) (hω : algebraMap P.root_adjoined_subalgebra k P.zeta_in_adjoin = ω) :
    k ⊗[P.root_adjoined_subalgebra] P.scaled_difference →ₐ[k] MvPolynomial P.witt_polynomial_data_index_type k ⧸ P.eval_ideal k ω :=
  Algebra.TensorProduct.lift (Algebra.ofId k _)
    { P.ring_hom_to_quotient ω with commutes' := P.quotient_lift_commutes_algebra_map ω hω } fun _ _ => Commute.all _ _

private abbrev tensor_gen (i : P.witt_polynomial_data_index_type) : k ⊗[P.root_adjoined_subalgebra] P.scaled_difference := (1 : k) ⊗ₜ Ideal.Quotient.mk P.homogeneous_vanishing_ideal_matrix_quadratic_forms (X i)

private theorem aeval_tensor_gen (G : MvPolynomial P.witt_polynomial_data_index_type ℤ) :
    aeval (P.tensor_gen (k := k)) (MvPolynomial.map (Int.castRingHom k) G) =
      (1 : k) ⊗ₜ Ideal.Quotient.mk P.homogeneous_vanishing_ideal_matrix_quadratic_forms G := by
  set f := (aeval (P.tensor_gen (k := k))).toRingHom.comp (MvPolynomial.map (Int.castRingHom k))
  set f' := (Algebra.TensorProduct.includeRight (R := P.root_adjoined_subalgebra) (A := k)).toRingHom.comp
    (Ideal.Quotient.mk P.homogeneous_vanishing_ideal_matrix_quadratic_forms)
  have h : f = f' :=
    MvPolynomial.ringHom_ext (fun n => RingHom.congr_fun (RingHom.ext_int (f.comp C) (f'.comp C)) n)
      fun i => by simp [f, f']
  exact RingHom.congr_fun h G

private theorem cyclotomic_ideal_in_ker_aeval (ω : k) (hω : algebraMap P.root_adjoined_subalgebra k P.zeta_in_adjoin = ω) :
    P.eval_ideal k ω ≤ RingHom.ker (aeval (P.tensor_gen (k := k))) := by
  refine sup_le ?_ ?_
  · rw [Ideal.map_le_iff_le_comap]
    intro G hG
    rw [Ideal.mem_comap, RingHom.mem_ker, P.aeval_tensor_gen,
      Ideal.Quotient.eq_zero_iff_mem.2 hG, TensorProduct.tmul_zero]
  · rw [Ideal.span_le, Set.singleton_subset_iff, SetLike.mem_coe, RingHom.mem_ker, map_sub,
      P.aeval_tensor_gen, aeval_C, Algebra.TensorProduct.algebraMap_apply, Algebra.algebraMap_self,
      RingHom.id_apply, sub_eq_zero]
    have h1 : Ideal.Quotient.mk P.homogeneous_vanishing_ideal_matrix_quadratic_forms (X (Sum.inr P.root)) = algebraMap P.root_adjoined_subalgebra P.scaled_difference P.zeta_in_adjoin := rfl
    refine (congrArg (fun x => (1 : k) ⊗ₜ[P.root_adjoined_subalgebra] x) h1).trans ?_
    rw [← Algebra.TensorProduct.tmul_one_eq_one_tmul, hω]

private def quotient_to_tensor_inverse (ω : k) (hω : algebraMap P.root_adjoined_subalgebra k P.zeta_in_adjoin = ω) :
    MvPolynomial P.witt_polynomial_data_index_type k ⧸ P.eval_ideal k ω →ₐ[k] k ⊗[P.root_adjoined_subalgebra] P.scaled_difference :=
  Ideal.Quotient.liftₐ _ (aeval (P.tensor_gen (k := k))) fun _ hG => P.cyclotomic_ideal_in_ker_aeval ω hω hG

private theorem quotient_to_tensor_eval (ω : k) (hω : algebraMap P.root_adjoined_subalgebra k P.zeta_in_adjoin = ω) (F : MvPolynomial P.witt_polynomial_data_index_type k) :
    P.quotient_to_tensor_inverse ω hω (Ideal.Quotient.mk _ F) = aeval (P.tensor_gen (k := k)) F := rfl

private theorem tensor_to_quotient_on_pure (ω : k) (hω : algebraMap P.root_adjoined_subalgebra k P.zeta_in_adjoin = ω) (a : k)
    (G : MvPolynomial P.witt_polynomial_data_index_type ℤ) : P.tensor_product_to_quotient ω hω (a ⊗ₜ Ideal.Quotient.mk P.homogeneous_vanishing_ideal_matrix_quadratic_forms G) =
      algebraMap k _ a * Ideal.Quotient.mk _ (MvPolynomial.map (Int.castRingHom k) G) :=
  Algebra.TensorProduct.lift_tmul _ _ _ _ _

private def fiber_equiv_preimage_singleton (ω : k) (hω : algebraMap P.root_adjoined_subalgebra k P.zeta_in_adjoin = ω) :
    k ⊗[P.root_adjoined_subalgebra] P.scaled_difference ≃ₐ[k] MvPolynomial P.witt_polynomial_data_index_type k ⧸ P.eval_ideal k ω :=
  AlgEquiv.ofAlgHom (P.tensor_product_to_quotient ω hω) (P.quotient_to_tensor_inverse ω hω)
    (Ideal.Quotient.algHom_ext k (MvPolynomial.algHom_ext fun i => by
      have h := P.tensor_to_quotient_on_pure ω hω 1 (X i)
      simp only [map_one, one_mul, map_X] at h
      simp [quotient_to_tensor_eval, h]))
    (Algebra.TensorProduct.ext' fun a b => by
      obtain ⟨G, rfl⟩ := Ideal.Quotient.mk_surjective b
      simp [tensor_to_quotient_on_pure, quotient_to_tensor_eval, P.aeval_tensor_gen, Algebra.TensorProduct.tmul_mul_tmul])

private theorem tensor_quotient_maps_int_poly (ω : k) (hω : algebraMap P.root_adjoined_subalgebra k P.zeta_in_adjoin = ω) (G : MvPolynomial P.witt_polynomial_data_index_type ℤ) :
    P.fiber_equiv_preimage_singleton ω hω ((1 : k) ⊗ₜ Ideal.Quotient.mk P.homogeneous_vanishing_ideal_matrix_quadratic_forms G) =
      Ideal.Quotient.mk _ (MvPolynomial.map (Int.castRingHom k) G) := by
  simp [fiber_equiv_preimage_singleton, tensor_to_quotient_on_pure]

end matrix_filtration_data

private theorem aeval_weighted_homogeneous_zero_component {σ R : Type*} [CommRing R] (w : σ → ℕ) (F : MvPolynomial σ R) :
    aeval (fun i => if w i = 0 then X i else 0) F = weightedHomogeneousComponent w 0 F := by
  classical
  induction F using MvPolynomial.induction_on' with
  | monomial u c =>
    rw [aeval_monomial, weightedHomogeneousComponent_of_mem (isWeightedHomogeneous_monomial w u c rfl)]
    have hsum : Finsupp.weight w u = ∑ i ∈ u.support, u i * w i := by
      rw [Finsupp.weight_apply, Finsupp.sum]
      rfl
    split_ifs with h
    · rw [monomial_eq, algebraMap_eq]
      congr 1
      refine Finsupp.prod_congr fun i hi => ?_
      have kernel_preservation_bounded_height_polynomials_and_eigenform_exi : u i * w i = 0 := (Finset.sum_eq_zero_iff.1 (hsum ▸ h.symm)) i hi
      simp [(mul_eq_zero.1 kernel_preservation_bounded_height_polynomials_and_eigenform_exi).resolve_left (Finsupp.mem_support_iff.1 hi)]
    · obtain ⟨i, hi, hw⟩ : ∃ i ∈ u.support, u i * w i ≠ 0 := by
        by_contra hcon
        push Not at hcon
        exact h (hsum ▸ (Finset.sum_eq_zero hcon).symm)
      rw [Finsupp.prod, Finset.prod_eq_zero hi (by
        simp [right_ne_zero_of_mul hw, zero_pow (Finsupp.mem_support_iff.1 hi)]), mul_zero]
  | add p q hp hq => rw [map_add, map_add, hp, hq]

private theorem weight_pair_relation (s : P.witt_polynomial_data_index_type) : is_d_integral_element (P.action_2 s) (P.eval_map_cyclotomic_quotient_ring_construction s) := by
  cases s with
  | inl a => exact algebra_map_preserves_degree_gaussian_theta_transformations (degree_of_generator M a)
  | inr y => exact P.wt_d_integral y

private def zero_weight_projection_simultaneous_vanishing_lift (R : Type) [CommRing R] : MvPolynomial P.witt_polynomial_data_index_type R →ₐ[R] MvPolynomial P.witt_polynomial_data_index_type R :=
  aeval fun i => if P.action_2 i = 0 then X i else 0

private theorem zero_weight_preserves_ideal {G : MvPolynomial P.witt_polynomial_data_index_type ℤ} (hG : G ∈ P.homogeneous_vanishing_ideal_matrix_quadratic_forms) : P.zero_weight_projection_simultaneous_vanishing_lift ℤ G ∈ P.homogeneous_vanishing_ideal_matrix_quadratic_forms := by
  rw [zero_weight_projection_simultaneous_vanishing_lift, aeval_weighted_homogeneous_zero_component, P.mem_ideal_iff_aeval_zero_cyclotomic_quotient_ring_construction]
  exact weighted_homogeneous_component_eval_zero P.weight_pair_relation ((P.mem_ideal_iff_aeval_zero_cyclotomic_quotient_ring_construction G).1 hG) 0

private theorem positive_weight_projects_to_zero {G : MvPolynomial P.witt_polynomial_data_index_type ℤ} {d : ℕ} (hd : 0 < d)
    (hG : G.IsWeightedHomogeneous P.action_2 d) : P.zero_weight_projection_simultaneous_vanishing_lift ℤ G = 0 := by
  classical
  rw [zero_weight_projection_simultaneous_vanishing_lift, aeval_weighted_homogeneous_zero_component, weightedHomogeneousComponent_of_mem hG]
  simp [hd.ne]

private theorem projection_commutes_with_int_map (k : Type) [CommRing k] (G : MvPolynomial P.witt_polynomial_data_index_type ℤ) :
    P.zero_weight_projection_simultaneous_vanishing_lift k (MvPolynomial.map (Int.castRingHom k) G) =
      MvPolynomial.map (Int.castRingHom k) (P.zero_weight_projection_simultaneous_vanishing_lift ℤ G) := by
  set f := (P.zero_weight_projection_simultaneous_vanishing_lift k).toRingHom.comp (MvPolynomial.map (Int.castRingHom k))
  set f' := (MvPolynomial.map (Int.castRingHom k)).comp (P.zero_weight_projection_simultaneous_vanishing_lift ℤ).toRingHom
  have h : f = f' :=
    MvPolynomial.ringHom_ext (fun n => RingHom.congr_fun (RingHom.ext_int (f.comp C) (f'.comp C)) n)
      fun i => by
        simp only [f, f', zero_weight_projection_simultaneous_vanishing_lift, RingHom.comp_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe, map_X, aeval_X]
        split_ifs <;> simp
  exact RingHom.congr_fun h G

private theorem positive_weight_class_not_divides_int {G : MvPolynomial P.witt_polynomial_data_index_type ℤ} {d : ℕ} (hd : 0 < d)
    (hG : G.IsWeightedHomogeneous P.action_2 d) {n : ℤ} (hn : n ≠ 0) :
    ¬Ideal.Quotient.mk P.homogeneous_vanishing_ideal_matrix_quadratic_forms G ∣ (n : P.scaled_difference) := by
  rintro ⟨c, hc⟩
  let π := Ideal.quotientMap P.homogeneous_vanishing_ideal_matrix_quadratic_forms (P.zero_weight_projection_simultaneous_vanishing_lift ℤ).toRingHom fun _ h => P.zero_weight_preserves_ideal h
  have h := congrArg π hc
  simp only [π, map_intCast, map_mul, Ideal.quotientMap_mk, AlgHom.toRingHom_eq_coe, RingHom.coe_coe,
    P.positive_weight_projects_to_zero hd hG, map_zero, zero_mul] at h
  exact hn (Int.cast_eq_zero.1 h)

private theorem ideal_stable_under_zero_weight {k : Type} [Field k] (ω : k) :
    P.eval_ideal k ω ≤ (P.eval_ideal k ω).comap (P.zero_weight_projection_simultaneous_vanishing_lift k) := by
  refine sup_le ?_ ?_
  · rw [Ideal.map_le_iff_le_comap]
    intro G hG
    rw [Ideal.mem_comap, Ideal.mem_comap, P.projection_commutes_with_int_map]
    exact Ideal.mem_sup_left (Ideal.mem_map_of_mem _ (P.zero_weight_preserves_ideal hG))
  · rw [Ideal.span_le, Set.singleton_subset_iff, SetLike.mem_coe, Ideal.mem_comap]
    have h : P.zero_weight_projection_simultaneous_vanishing_lift k (MvPolynomial.map (Int.castRingHom k) (X (Sum.inr P.root)) - C ω) =
        MvPolynomial.map (Int.castRingHom k) (X (Sum.inr P.root)) - C ω := by
      simp [zero_weight_projection_simultaneous_vanishing_lift, action_2, P.wt_root_zero]
    rw [h]
    exact Ideal.mem_sup_right (Ideal.subset_span rfl)

private theorem two_homogeneous_classes_not_span_top {k : Type} [Field k] (ω : k) [Nontrivial (MvPolynomial P.witt_polynomial_data_index_type k ⧸ P.eval_ideal k ω)]
    {G₁ G₂ : MvPolynomial P.witt_polynomial_data_index_type ℤ} (hpos : ∃ d₁ d₂, 0 < d₁ ∧ 0 < d₂ ∧ G₁.IsWeightedHomogeneous P.action_2 d₁ ∧
      G₂.IsWeightedHomogeneous P.action_2 d₂) :
    Ideal.span {Ideal.Quotient.mk (P.eval_ideal k ω) (MvPolynomial.map (Int.castRingHom k) G₁),
      Ideal.Quotient.mk (P.eval_ideal k ω) (MvPolynomial.map (Int.castRingHom k) G₂)} ≠ ⊤ := by
  obtain ⟨d₁, d₂, h₁, h₂, hG₁, hG₂⟩ := hpos
  let π := Ideal.quotientMap (P.eval_ideal k ω) (P.zero_weight_projection_simultaneous_vanishing_lift k).toRingHom (P.ideal_stable_under_zero_weight ω)
  have existence_of_differentiable_determinant_function : ∀ (G : MvPolynomial P.witt_polynomial_data_index_type ℤ) (d : ℕ), 0 < d → G.IsWeightedHomogeneous P.action_2 d →
      π (Ideal.Quotient.mk _ (MvPolynomial.map (Int.castRingHom k) G)) = 0 := fun G d hd hG => by
    simp only [π, Ideal.quotientMap_mk, AlgHom.toRingHom_eq_coe, RingHom.coe_coe, P.projection_commutes_with_int_map,
      P.positive_weight_projects_to_zero hd hG, map_zero]
  have hle : Ideal.span {Ideal.Quotient.mk (P.eval_ideal k ω) (MvPolynomial.map (Int.castRingHom k) G₁),
      Ideal.Quotient.mk (P.eval_ideal k ω) (MvPolynomial.map (Int.castRingHom k) G₂)} ≤ RingHom.ker π :=
    Ideal.span_le.2 <| by rintro x (rfl | rfl) <;> [exact existence_of_differentiable_determinant_function G₁ d₁ h₁ hG₁; exact existence_of_differentiable_determinant_function G₂ d₂ h₂ hG₂]
  intro htop
  have h1 : (1 : MvPolynomial P.witt_polynomial_data_index_type k ⧸ P.eval_ideal k ω) ∈ RingHom.ker π := hle (htop ▸ Submodule.mem_top)
  rw [RingHom.mem_ker, map_one] at h1
  exact one_ne_zero h1

private def quotient_to_ring_hom : P.scaled_difference →+* P.ring :=
  (P.quotient_alg_hom_cyclotomic_quotient_ring_construction : P.scaled_difference →+* fraction_ring_of_integral_domain g).codRestrict P.ring fun x => by
    obtain ⟨G, rfl⟩ := Ideal.Quotient.mk_surjective x
    exact P.aeval_in_ring G

private theorem quotient_to_ring_injective : Function.Injective P.quotient_to_ring_hom := fun _ _ h =>
  P.quotient_alg_hom_injective (congrArg Subtype.val h)

theorem element_is_rational_multiple_of_aeval {z : fraction_ring_of_integral_domain g} (hz : z ∈ P.ring) :
    ∃ n : ℤ, n ≠ 0 ∧ ∃ G : MvPolynomial P.witt_polynomial_data_index_type ℤ, (n : fraction_ring_of_integral_domain g) * z = aeval P.eval_map_cyclotomic_quotient_ring_construction G := by
  rw [ring] at hz
  induction hz using Algebra.adjoin_induction with
  | mem x hx =>
    obtain ⟨i, rfl⟩ := hx
    exact ⟨1, one_ne_zero, X i, by simp⟩
  | algebraMap q =>
    refine ⟨q.den, by exact_mod_cast q.den_nz, C q.num, ?_⟩
    rw [aeval_C, algebraMap_int_eq, eq_intCast, eq_ratCast, Rat.cast_def]
    push_cast
    field_simp
  | add x y _ _ ihx ihy =>
    obtain ⟨n₁, hn₁, G₁, h₁⟩ := ihx
    obtain ⟨n₂, hn₂, G₂, h₂⟩ := ihy
    refine ⟨n₁ * n₂, mul_ne_zero hn₁ hn₂, C n₂ * G₁ + C n₁ * G₂, ?_⟩
    simp only [map_add, map_mul, map_intCast, eq_intCast]
    rw [← h₁, ← h₂]
    push_cast
    ring
  | mul x y _ _ ihx ihy =>
    obtain ⟨n₁, hn₁, G₁, h₁⟩ := ihx
    obtain ⟨n₂, hn₂, G₂, h₂⟩ := ihy
    refine ⟨n₁ * n₂, mul_ne_zero hn₁ hn₂, G₁ * G₂, ?_⟩
    rw [map_mul, ← h₁, ← h₂]
    push_cast
    ring

private theorem tensor_fraction_ring_equiv (hM : M ≠ 0) (K : Type) [Field K] [Algebra P.root_adjoined_subalgebra K]
    [IsFractionRing P.root_adjoined_subalgebra K] :
    ∃ e : K ⊗[P.root_adjoined_subalgebra] P.scaled_difference ≃+* P.ring, ∀ a : P.scaled_difference, e ((1 : K) ⊗ₜ a) = P.quotient_to_ring_hom a := by
  let : Algebra P.scaled_difference P.ring := P.quotient_to_ring_hom.toAlgebra
  let S := Algebra.algebraMapSubmonoid P.scaled_difference (nonZeroDivisors P.root_adjoined_subalgebra)
  have hloc : IsLocalization S P.ring := by
    refine (isLocalization_iff _ _).2 ⟨?_, ?_, ?_⟩
    · rintro ⟨_, d, hd, rfl⟩
      obtain ⟨n, hn, c, hc⟩ := P.nonzero_element_divides_integer hM (nonZeroDivisors.ne_zero hd)
      have hmul : algebraMap P.scaled_difference P.ring (algebraMap P.root_adjoined_subalgebra P.scaled_difference d) *
          algebraMap P.scaled_difference P.ring (algebraMap P.root_adjoined_subalgebra P.scaled_difference c) = (n : P.ring) := by
        rw [← map_mul, ← map_mul, ← hc, map_intCast, map_intCast]
      have hu : IsUnit (n : P.ring) := by
        rw [← map_intCast (algebraMap ℚ P.ring)]
        exact (Ne.isUnit (Int.cast_ne_zero.2 hn)).map _
      exact isUnit_of_mul_isUnit_left (hmul ▸ hu)
    · intro z
      obtain ⟨n, hn, G, hG⟩ := P.element_is_rational_multiple_of_aeval z.2
      have h_n_le_d : (n : P.root_adjoined_subalgebra) ≠ 0 := fun h => hn (by
        have h' := congrArg (algebraMap P.root_adjoined_subalgebra P.scaled_difference) h
        rw [map_intCast, map_zero] at h'
        exact_mod_cast h')
      refine ⟨⟨Ideal.Quotient.mk _ G, ⟨_, (n : P.root_adjoined_subalgebra), mem_nonZeroDivisors_of_ne_zero h_n_le_d, rfl⟩⟩, ?_⟩
      apply Subtype.ext
      change (z : fraction_ring_of_integral_domain g) * P.quotient_alg_hom_cyclotomic_quotient_ring_construction (algebraMap P.root_adjoined_subalgebra P.scaled_difference (n : P.root_adjoined_subalgebra)) =
        P.quotient_alg_hom_cyclotomic_quotient_ring_construction (Ideal.Quotient.mk _ G)
      rw [map_intCast, map_intCast, mul_comm, hG]
      rfl
    · intro x y h
      exact ⟨1, by rw [P.quotient_to_ring_injective h]⟩
  let : Algebra P.scaled_difference (K ⊗[P.root_adjoined_subalgebra] P.scaled_difference) := Algebra.TensorProduct.rightAlgebra
  have : IsLocalization S (K ⊗[P.root_adjoined_subalgebra] P.scaled_difference) := IsLocalization.tensorRight K (nonZeroDivisors P.root_adjoined_subalgebra)
  let e := IsLocalization.algEquiv S (K ⊗[P.root_adjoined_subalgebra] P.scaled_difference) P.ring
  refine ⟨e.toRingEquiv, fun a => ?_⟩
  have h := e.commutes a
  rw [Algebra.TensorProduct.right_algebraMap_apply] at h
  exact h

private theorem regular_sequence_from_conditions {R : Type*} [CommRing R] {x y : R} (hx : IsSMulRegular R x)
    (hy : IsSMulRegular (R ⧸ Ideal.span {x}) y) (hxy : Ideal.span {x, y} ≠ ⊤) :
    RingTheory.Sequence.IsRegular R [x, y] where
  toIsWeaklyRegular := by
    have h_deformation : x • (⊤ : Submodule R R) = Ideal.span {x} := by
      rw [← Submodule.ideal_span_singleton_smul, Ideal.smul_eq_mul, Ideal.mul_top]
    rw [RingTheory.Sequence.isWeaklyRegular_cons_iff, RingTheory.Sequence.isWeaklyRegular_singleton_iff]
    exact ⟨hx, ((Submodule.quotEquivOfEq _ _ h_deformation).isSMulRegular_congr y).2 hy⟩
  top_ne_smul h := by
    apply hxy
    rw [Ideal.ofList_cons, Ideal.ofList_singleton, Ideal.smul_eq_mul, Ideal.mul_top] at h
    rw [Ideal.span_insert]
    exact h.symm

private theorem is_smul_regular_of_ring_equiv {R S : Type*} [CommRing R] [CommRing S] (e : R ≃+* S) {r : R}
    (h : IsSMulRegular R r) : IsSMulRegular S (e r) := fun x y hxy => by
  have h' : r • e.symm x = r • e.symm y := by
    simp only [smul_eq_mul] at hxy ⊢
    rw [← e.symm_apply_apply r, ← map_mul, ← map_mul, hxy]
  exact e.symm.injective (h h')

private theorem is_smul_regular_quotient_of_ring_equiv {R S : Type*} [CommRing R] [CommRing S] (e : R ≃+* S) (I : Ideal R)
    {r : R} (h : IsSMulRegular (R ⧸ I) r) : IsSMulRegular (S ⧸ I.map e) (e r) := by
  let q := Ideal.quotientEquiv I (I.map e) e rfl
  have key : ∀ z, e r • q z = q (r • z) := fun z => by
    obtain ⟨z, rfl⟩ := Ideal.Quotient.mk_surjective z
    simp only [q, Algebra.smul_def, Ideal.Quotient.algebraMap_eq, map_mul]
    rfl
  intro x y hxy
  obtain ⟨x, rfl⟩ := q.surjective x
  obtain ⟨y, rfl⟩ := q.surjective y
  change e r • q x = e r • q y at hxy
  rw [key, key] at hxy
  rw [h (q.injective hxy)]

private theorem ideal_span_singleton_map_ring_equiv {R S : Type*} [CommRing R] [CommRing S] (e : R ≃+* S) (r : R) :
    (Ideal.span {r}).map e = Ideal.span {e r} := by
  rw [Ideal.map_span, Set.image_singleton]

private theorem is_smul_regular_of_ne_zero_in_domain {R : Type*} [CommRing R] [IsDomain R] {x : R} (hx : x ≠ 0) :
    IsSMulRegular R x := fun _ _ h => mul_left_cancel₀ hx h

private theorem tensor_product_is_integral_domain_cyclotomic_quotient_ring_construction (log_height_rational_bound : linear_independence_preservation_gaussian_theta_transformations_3 g M) [inst : Algebra P.root_adjoined_subalgebra ℂ] :
    IsDomain (ℂ ⊗[P.root_adjoined_subalgebra] P.scaled_difference) := by
  have h := P.ring_hom_to_complex_implies_letI_public log_height_rational_bound (algebraMap P.root_adjoined_subalgebra ℂ)
  rwa [show (algebraMap P.root_adjoined_subalgebra ℂ).toAlgebra = inst from Algebra.algebra_ext _ _ fun _ => rfl] at h

private theorem divided_power_module_end_realization (hM : M ≠ 0) (algebra_map_injective : admissible_family_coefficient_space.smul_regular_spreading) (K : Type) [Field K]
    [Algebra P.root_adjoined_subalgebra K] [IsFractionRing P.root_adjoined_subalgebra K] {G₁ G₂ : MvPolynomial P.witt_polynomial_data_index_type ℤ}
    (hG₁ : G₁ ∉ P.homogeneous_vanishing_ideal_matrix_quadratic_forms)
    (hreg : ∀ x₁ x₂ : P.ring, (x₁ : fraction_ring_of_integral_domain g) = aeval P.eval_map_cyclotomic_quotient_ring_construction G₁ → (x₂ : fraction_ring_of_integral_domain g) = aeval P.eval_map_cyclotomic_quotient_ring_construction G₂ →
      IsSMulRegular (P.ring ⧸ Ideal.span {x₁}) (Ideal.Quotient.mk (Ideal.span {x₁}) x₂))
    {d₁ : ℕ} (hd₁ : 0 < d₁) (h_weighted_hom_2 : G₁.IsWeightedHomogeneous P.action_2 d₁) :
    ∃ f : P.root_adjoined_subalgebra, f ≠ 0 ∧ ∀ (F : Type) [CommRing F] [Algebra P.root_adjoined_subalgebra F],
      IsUnit (algebraMap P.root_adjoined_subalgebra F f) →
        IsSMulRegular (F ⊗[P.root_adjoined_subalgebra] P.scaled_difference) ((1 : F) ⊗ₜ[P.root_adjoined_subalgebra] Ideal.Quotient.mk P.homogeneous_vanishing_ideal_matrix_quadratic_forms G₁) ∧
        IsSMulRegular (F ⊗[P.root_adjoined_subalgebra] P.scaled_difference) ((1 : F) ⊗ₜ[P.root_adjoined_subalgebra] Ideal.Quotient.mk P.homogeneous_vanishing_ideal_matrix_quadratic_forms G₂) ∧
        IsSMulRegular ((F ⊗[P.root_adjoined_subalgebra] P.scaled_difference) ⧸
            Ideal.span {(1 : F) ⊗ₜ[P.root_adjoined_subalgebra] Ideal.Quotient.mk P.homogeneous_vanishing_ideal_matrix_quadratic_forms G₁})
          ((1 : F) ⊗ₜ[P.root_adjoined_subalgebra] Ideal.Quotient.mk P.homogeneous_vanishing_ideal_matrix_quadratic_forms G₂) := by
  have := (P.power_basis_from_adjoin hM).finite
  have : Algebra.FiniteType P.root_adjoined_subalgebra P.scaled_difference := Algebra.FiniteType.of_restrictScalars_finiteType ℤ _ _
  have : IsNoetherianRing P.root_adjoined_subalgebra := Algebra.FiniteType.isNoetherianRing ℤ _
  obtain ⟨E, hE⟩ := P.tensor_fraction_ring_equiv hM K
  have h_k_exists_2 : ∀ a, E.symm (P.quotient_to_ring_hom a) = (1 : K) ⊗ₜ a := fun a =>
    E.symm_apply_eq.2 (hE a).symm
  have h_level_bounds := hreg (P.quotient_to_ring_hom (Ideal.Quotient.mk _ G₁)) (P.quotient_to_ring_hom (Ideal.Quotient.mk _ G₂)) rfl rfl
  have hx₁ : P.quotient_to_ring_hom (Ideal.Quotient.mk _ G₁) ≠ 0 := fun h =>
    hG₁ (Ideal.Quotient.eq_zero_iff_mem.1 (P.quotient_to_ring_injective (h.trans (map_zero _).symm)))
  have hx₂ : P.quotient_to_ring_hom (Ideal.Quotient.mk _ G₂) ≠ 0 := by
    intro h
    rw [h] at h_level_bounds
    have eval_sum_result : (1 : P.ring ⧸ Ideal.span {P.quotient_to_ring_hom (Ideal.Quotient.mk _ G₁)}) = 0 :=
      h_level_bounds (a₁ := 1) (a₂ := 0) (by simp)
    rw [← map_one (Ideal.Quotient.mk _), Ideal.Quotient.eq_zero_iff_mem, Ideal.mem_span_singleton] at eval_sum_result
    obtain ⟨v, boolean_component_weight⟩ := eval_sum_result
    obtain ⟨n, hn, H, hH⟩ := P.element_is_rational_multiple_of_aeval v.2
    refine P.positive_weight_class_not_divides_int hd₁ h_weighted_hom_2 hn ⟨Ideal.Quotient.mk _ H, P.quotient_alg_hom_injective ?_⟩
    have hv' := congrArg (fun w : P.ring => (n : fraction_ring_of_integral_domain g) * (w : fraction_ring_of_integral_domain g)) boolean_component_weight
    simp only [Subalgebra.coe_one, mul_one, Subalgebra.coe_mul] at hv'
    rw [map_intCast, map_mul, hv', P.quotient_alg_hom_eval H, ← hH]
    change (n : fraction_ring_of_integral_domain g) * (P.quotient_alg_hom_cyclotomic_quotient_ring_construction (Ideal.Quotient.mk _ G₁) * v) =
      P.quotient_alg_hom_cyclotomic_quotient_ring_construction (Ideal.Quotient.mk _ G₁) * ((n : fraction_ring_of_integral_domain g) * v)
    ring
  have r₁ := is_smul_regular_of_ring_equiv E.symm (is_smul_regular_of_ne_zero_in_domain hx₁)
  have r₂ := is_smul_regular_of_ring_equiv E.symm (is_smul_regular_of_ne_zero_in_domain hx₂)
  have r₃ := is_smul_regular_quotient_of_ring_equiv E.symm _ h_level_bounds
  rw [ideal_span_singleton_map_ring_equiv, h_k_exists_2] at r₃
  rw [h_k_exists_2] at r₁ r₂ r₃
  exact algebra_map_injective P.root_adjoined_subalgebra K P.scaled_difference _ _ r₁ r₂ r₃

end structure_weighted_generators

theorem structure_weighted_generators.main_approximation_refined (algebra_map_injective : admissible_family_coefficient_space.smul_regular_spreading) (log_height_rational_bound : linear_independence_preservation_gaussian_theta_transformations_3 g M)
    (P : structure_weighted_generators g M) (s : Finset (MvPolynomial P.witt_polynomial_data_index_type ℤ)) (hs : ∀ G ∈ s, G ∉ P.homogeneous_vanishing_ideal_matrix_quadratic_forms)
    (G₁ G₂ : MvPolynomial P.witt_polynomial_data_index_type ℤ) (hG₁ : G₁ ∉ P.homogeneous_vanishing_ideal_matrix_quadratic_forms)
    (hreg : ∀ x₁ x₂ : P.ring, (x₁ : fraction_ring_of_integral_domain g) = aeval P.eval_map_cyclotomic_quotient_ring_construction G₁ → (x₂ : fraction_ring_of_integral_domain g) = aeval P.eval_map_cyclotomic_quotient_ring_construction G₂ →
      IsSMulRegular (P.ring ⧸ Ideal.span {x₁}) (Ideal.Quotient.mk (Ideal.span {x₁}) x₂))
    (hpos : ∃ d₁ d₂, 0 < d₁ ∧ 0 < d₂ ∧ G₁.IsWeightedHomogeneous P.action_2 d₁ ∧
      G₂.IsWeightedHomogeneous P.action_2 d₂) :
    ∃ N : ℕ, 0 < N ∧ ∀ p : ℕ, p.Prime → ¬p ∣ N →
      ((Polynomial.cyclotomic (8 * M ^ 2) ℤ).map (Int.castRingHom (ZMod p))).Separable ∧
      ∀ (k : Type) [Field k] [CharP k p] (ω : k), Polynomial.aeval ω (Polynomial.cyclotomic (8 * M ^ 2) ℤ) = 0 →
        let J : Ideal (MvPolynomial P.witt_polynomial_data_index_type k) := P.homogeneous_vanishing_ideal_matrix_quadratic_forms.map (MvPolynomial.map (Int.castRingHom k)) ⊔
          Ideal.span {MvPolynomial.map (Int.castRingHom k) (X (Sum.inr P.root)) - MvPolynomial.C ω}
        J.IsPrime ∧ (∀ G ∈ s, MvPolynomial.map (Int.castRingHom k) G ∉ J) ∧
          RingTheory.Sequence.IsRegular (MvPolynomial P.witt_polynomial_data_index_type k ⧸ J)
            [Ideal.Quotient.mk J (MvPolynomial.map (Int.castRingHom k) G₁),
              Ideal.Quotient.mk J (MvPolynomial.map (Int.castRingHom k) G₂)] := by
  classical
  rcases eq_or_ne M 0 with rfl | hM
  · refine ⟨1, one_pos, fun p _ _ => ⟨?_, fun k _ _ ω hω => ?_⟩⟩
    · simp
    · simp at hω
  have := P.ideal_is_prime_cyclotomic_quotient_ring_construction_3
  have := (P.power_basis_from_adjoin hM).finite
  have : Algebra.FiniteType P.root_adjoined_subalgebra P.scaled_difference := Algebra.FiniteType.of_restrictScalars_finiteType ℤ _ _
  have : Uncountable ℂ := Complex.ofReal_injective.uncountable
  obtain ⟨a₀, ha₀, hdom⟩ := derivation_lift_etale_smooth.existence_nonzero_element_domain_tensor.{0, 0, 0, 0, 0} ℤ P.root_adjoined_subalgebra P.scaled_difference ℂ
    fun {_} _ => P.tensor_product_is_integral_domain_cyclotomic_quotient_ring_construction log_height_rational_bound
  have hs' : ∀ G ∈ s, ∃ n : ℤ, n ≠ 0 ∧ ∀ (k : Type) [Field k] [Algebra P.root_adjoined_subalgebra k], (n : k) ≠ 0 →
      (1 : k) ⊗ₜ[P.root_adjoined_subalgebra] Ideal.Quotient.mk P.homogeneous_vanishing_ideal_matrix_quadratic_forms G ∈ nonZeroDivisors (k ⊗[P.root_adjoined_subalgebra] P.scaled_difference) := by
    intro G hG
    have hnz : Ideal.Quotient.mk P.homogeneous_vanishing_ideal_matrix_quadratic_forms G ∈ nonZeroDivisors P.scaled_difference :=
      mem_nonZeroDivisors_of_ne_zero fun h => hs G hG (Ideal.Quotient.eq_zero_iff_mem.1 h)
    obtain ⟨f, hf, H⟩ := derivation_lift_etale_smooth.nonZeroDivisors_base_change (A := P.root_adjoined_subalgebra) hnz
    obtain ⟨n, hn, bilinear_form_neg_left⟩ := P.nonzero_element_divides_integer hM hf
    exact ⟨n, hn, fun k _ _ hk => H k (P.algebra_map_of_divisor_is_unit bilinear_form_neg_left hk)⟩
  choose! norm_squared_bound cont_diff_composed group_action_analytic_chart_data using hs'
  obtain ⟨d₁, d₂, hd₁, hd₂, h_weighted_hom_2, h_pos_bound⟩ := hpos
  obtain ⟨f, hf, group_local_satisfiability⟩ := P.divided_power_module_end_realization hM algebra_map_injective (FractionRing P.root_adjoined_subalgebra) hG₁ hreg hd₁ h_weighted_hom_2
  obtain ⟨approx_construction, bounded_integer_matrix_span, h_nonzero_divides⟩ := P.nonzero_element_divides_integer hM hf
  refine ⟨8 * M ^ 2 * a₀.natAbs * (∏ G ∈ s, (norm_squared_bound G).natAbs) * approx_construction.natAbs, ?_, fun p hp h_prime_contains => ?_⟩
  · refine Nat.pos_of_ne_zero ?_
    simp only [ne_eq, mul_eq_zero, OfNat.ofNat_ne_zero, pow_eq_zero_iff', hM, false_and, Int.natAbs_eq_zero,
      ha₀, bounded_integer_matrix_span, Finset.prod_eq_zero_iff, false_or, or_false, not_exists, not_and]
    exact fun G hG => cont_diff_composed G hG
  have hp0 : ¬p ∣ 8 * M ^ 2 := fun h => h_prime_contains (((h.mul_right _).mul_right _).mul_right _)
  have hpa : ¬p ∣ a₀.natAbs := fun h => h_prime_contains (((h.mul_left _).mul_right _).mul_right _)
  have h_left_inverse : ∀ G ∈ s, ¬p ∣ (norm_squared_bound G).natAbs := fun G hG h =>
    h_prime_contains (((h.trans (Finset.dvd_prod_of_mem (fun G => (norm_squared_bound G).natAbs) hG)).mul_left _).mul_right _)
  have hpf : ¬p ∣ approx_construction.natAbs := fun h => h_prime_contains (h.mul_left _)
  refine ⟨?_, fun k _ _ ω hω => ?_⟩
  · have := Fact.mk hp
    have : NeZero ((8 * M ^ 2 : ℕ) : ZMod p) := ⟨by rwa [Ne, ZMod.natCast_eq_zero_iff]⟩
    rw [Polynomial.map_cyclotomic_int]
    exact Polynomial.separable_cyclotomic _ _
  intro J
  let : Algebra P.root_adjoined_subalgebra k := (P.cyclotomic_root_adjoins_ring_homomorphism hM ω hω).toRingHom.toAlgebra
  have zeta_maps_to_omega : algebraMap P.root_adjoined_subalgebra k P.zeta_in_adjoin = ω := P.cyclotomic_ring_hom_sends_gen_to_omega hM ω hω
  let e := (P.fiber_equiv_preimage_singleton ω zeta_maps_to_omega).toRingEquiv
  have he : ∀ G, e ((1 : k) ⊗ₜ Ideal.Quotient.mk P.homogeneous_vanishing_ideal_matrix_quadratic_forms G) =
      Ideal.Quotient.mk J (MvPolynomial.map (Int.castRingHom k) G) := P.tensor_quotient_maps_int_poly ω zeta_maps_to_omega
  have hT : IsDomain (k ⊗[P.root_adjoined_subalgebra] P.scaled_difference) := hdom k (by
    rw [eq_intCast, map_intCast]
    exact structure_weighted_generators.int_cast_nonzero_in_field hpa)
  have : Nontrivial (k ⊗[P.root_adjoined_subalgebra] P.scaled_difference) := hT.toNontrivial
  have : IsDomain (MvPolynomial P.witt_polynomial_data_index_type k ⧸ P.eval_ideal k ω) := MulEquiv.isDomain _ e.symm.toMulEquiv
  refine ⟨(Ideal.Quotient.isDomain_iff_prime (P.eval_ideal k ω)).1 this, fun G hG hmem => ?_, ?_⟩
  · have h0 : e ((1 : k) ⊗ₜ Ideal.Quotient.mk P.homogeneous_vanishing_ideal_matrix_quadratic_forms G) = 0 := by
      rw [he]
      exact Ideal.Quotient.eq_zero_iff_mem.2 hmem
    exact nonZeroDivisors.ne_zero (group_action_analytic_chart_data G hG k (structure_weighted_generators.int_cast_nonzero_in_field (h_left_inverse G hG)))
      (e.injective (h0.trans (map_zero e).symm))
  · obtain ⟨s₁, -, s₃⟩ := group_local_satisfiability k (P.algebra_map_of_divisor_is_unit h_nonzero_divides (structure_weighted_generators.int_cast_nonzero_in_field hpf))
    refine regular_sequence_from_conditions ?_ ?_ (P.two_homogeneous_classes_not_span_top ω ⟨d₁, d₂, hd₁, hd₂, h_weighted_hom_2, h_pos_bound⟩)
    · rw [← he]
      exact is_smul_regular_of_ring_equiv e s₁
    · have h := is_smul_regular_quotient_of_ring_equiv e _ s₃
      rwa [ideal_span_singleton_map_ring_equiv, he, he] at h

end bounded_height_framework.gaussian_theta_transformations
