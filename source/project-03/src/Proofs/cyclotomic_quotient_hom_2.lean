module
public import Proofs.vanishing_lift_ideals
public import Proofs.algebra_closure_isomorphism

@[expose] public section

noncomputable section

namespace bounded_height_framework.gaussian_theta_transformations.structure_weighted_generators

open MvPolynomial
open scoped TensorProduct

variable {g M : ℕ} (P : structure_weighted_generators g M)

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

section matrix_filtration_data

variable {k : Type} [Field k] [Algebra P.root_adjoined_subalgebra k]

private def ring_hom_to_quotient (ω : k) : P.scaled_difference →+* MvPolynomial P.witt_polynomial_data_index_type k ⧸ simultaneous_vanishing_lift.root_specialization_ideal P k ω :=
  Ideal.Quotient.lift P.homogeneous_vanishing_ideal_matrix_quadratic_forms ((Ideal.Quotient.mk _).comp (MvPolynomial.map (Int.castRingHom k)))
    fun _ hG => Ideal.Quotient.eq_zero_iff_mem.2 (Ideal.mem_sup_left (Ideal.mem_map_of_mem _ hG))

private theorem quotient_lift_commutes_algebra_map (ω : k) (hω : algebraMap P.root_adjoined_subalgebra k P.zeta_in_adjoin = ω) (d : P.root_adjoined_subalgebra) :
    P.ring_hom_to_quotient ω (algebraMap P.root_adjoined_subalgebra P.scaled_difference d) = algebraMap P.root_adjoined_subalgebra _ d := by
  have h := P.ring_hom_unique_on_generator (f₁ := (P.ring_hom_to_quotient ω).comp (algebraMap P.root_adjoined_subalgebra P.scaled_difference))
    (f₂ := algebraMap P.root_adjoined_subalgebra (MvPolynomial P.witt_polynomial_data_index_type k ⧸ simultaneous_vanishing_lift.root_specialization_ideal P k ω)) ?_
  · exact RingHom.congr_fun h d
  · change Ideal.Quotient.mk _ (MvPolynomial.map (Int.castRingHom k) (X (Sum.inr P.root))) = _
    rw [IsScalarTower.algebraMap_apply P.root_adjoined_subalgebra k, hω, ← Ideal.Quotient.mk_algebraMap,
      MvPolynomial.algebraMap_eq]
    exact Ideal.Quotient.eq.2 (Ideal.mem_sup_right (Ideal.subset_span rfl))

private def tensor_product_to_quotient (ω : k) (hω : algebraMap P.root_adjoined_subalgebra k P.zeta_in_adjoin = ω) :
    k ⊗[P.root_adjoined_subalgebra] P.scaled_difference →ₐ[k] MvPolynomial P.witt_polynomial_data_index_type k ⧸ simultaneous_vanishing_lift.root_specialization_ideal P k ω :=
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

private theorem kernel_contains_ideal (ω : k) (hω : algebraMap P.root_adjoined_subalgebra k P.zeta_in_adjoin = ω) :
    simultaneous_vanishing_lift.root_specialization_ideal P k ω ≤ RingHom.ker (aeval (P.tensor_gen (k := k))) := by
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
    MvPolynomial P.witt_polynomial_data_index_type k ⧸ simultaneous_vanishing_lift.root_specialization_ideal P k ω →ₐ[k] k ⊗[P.root_adjoined_subalgebra] P.scaled_difference :=
  Ideal.Quotient.liftₐ _ (aeval (P.tensor_gen (k := k))) fun _ hG => P.kernel_contains_ideal ω hω hG

private theorem quotient_to_tensor_eval (ω : k) (hω : algebraMap P.root_adjoined_subalgebra k P.zeta_in_adjoin = ω)
    (F : MvPolynomial P.witt_polynomial_data_index_type k) :
    P.quotient_to_tensor_inverse ω hω (Ideal.Quotient.mk _ F) = aeval (P.tensor_gen (k := k)) F := rfl

private theorem tensor_to_quotient_on_pure (ω : k) (hω : algebraMap P.root_adjoined_subalgebra k P.zeta_in_adjoin = ω) (a : k)
    (G : MvPolynomial P.witt_polynomial_data_index_type ℤ) : P.tensor_product_to_quotient ω hω (a ⊗ₜ Ideal.Quotient.mk P.homogeneous_vanishing_ideal_matrix_quadratic_forms G) =
      algebraMap k _ a * Ideal.Quotient.mk _ (MvPolynomial.map (Int.castRingHom k) G) :=
  Algebra.TensorProduct.lift_tmul _ _ _ _ _

private def fiber_equiv_preimage_singleton (ω : k) (hω : algebraMap P.root_adjoined_subalgebra k P.zeta_in_adjoin = ω) :
    k ⊗[P.root_adjoined_subalgebra] P.scaled_difference ≃ₐ[k] MvPolynomial P.witt_polynomial_data_index_type k ⧸ simultaneous_vanishing_lift.root_specialization_ideal P k ω :=
  AlgEquiv.ofAlgHom (P.tensor_product_to_quotient ω hω) (P.quotient_to_tensor_inverse ω hω)
    (Ideal.Quotient.algHom_ext k (MvPolynomial.algHom_ext fun i => by
      have h := P.tensor_to_quotient_on_pure ω hω 1 (X i)
      simp only [map_one, one_mul, map_X] at h
      simp [quotient_to_tensor_eval, h]))
    (Algebra.TensorProduct.ext' fun a b => by
      obtain ⟨G, rfl⟩ := Ideal.Quotient.mk_surjective b
      simp [tensor_to_quotient_on_pure, quotient_to_tensor_eval, P.aeval_tensor_gen, Algebra.TensorProduct.tmul_mul_tmul])

end matrix_filtration_data

end bounded_height_framework.gaussian_theta_transformations.structure_weighted_generators

namespace bounded_height_framework.gaussian_theta_transformations.simultaneous_vanishing_lift
open MvPolynomial bounded_height_framework.V.algebraic_independence_bounding bounded_height_framework.bounded_integral_presentation Fintype
open scoped TensorProduct

variable {g M : ℕ}

theorem cyclotomic_eval_ideal_prime (cone_satisfaction_2 : valid_params_simultaneous_vanishing_lift g M) (P : structure_weighted_generators g M) (ω : ℂ)
    (hω : Polynomial.aeval ω (Polynomial.cyclotomic (8 * M ^ 2) ℤ) = 0) : (root_specialization_ideal P ℂ ω).IsPrime := by
  have hM : M ≠ 0 := cone_satisfaction_2.2.1.ne'
  have log_height_rational_bound : linear_independence_preservation_gaussian_theta_transformations_3 g M := cone_satisfaction_2.2.2.2.2.2.2.1
  let : Algebra P.root_adjoined_subalgebra ℂ := (P.cyclotomic_root_adjoins_ring_homomorphism hM ω hω).toRingHom.toAlgebra
  have zeta_maps_to_omega : algebraMap P.root_adjoined_subalgebra ℂ P.zeta_in_adjoin = ω := P.cyclotomic_ring_hom_sends_gen_to_omega hM ω hω
  have hT : IsDomain (ℂ ⊗[P.root_adjoined_subalgebra] P.scaled_difference) := P.ring_hom_to_complex_implies_letI_public log_height_rational_bound (algebraMap P.root_adjoined_subalgebra ℂ)
  have : IsDomain (MvPolynomial P.witt_polynomial_data_index_type ℂ ⧸ root_specialization_ideal P ℂ ω) :=
    MulEquiv.isDomain _ (P.fiber_equiv_preimage_singleton ω zeta_maps_to_omega).toRingEquiv.symm.toMulEquiv
  exact (Ideal.Quotient.isDomain_iff_prime _).1 this

theorem ratio_membership_in_ring_of_integers {P : structure_weighted_generators g M} {σ₀ : derivation_rank_kernel_structure g 2 → derivation_rank_kernel_structure g M}
    {n₂ : (derivation_rank_kernel_structure g 2 → derivation_rank_kernel_structure g M) → ℤ} (h_lift_preserves_pair : valuation_bounded_pair_condition P σ₀ n₂) (G₁ G₂ : MvPolynomial P.witt_polynomial_data_index_type ℤ)
    (h₁ : aeval P.eval_map_cyclotomic_quotient_ring_construction G₁ = algebraMap (mv_polynomial_over_mv g) (fraction_ring_of_integral_domain g) (product_over_parity_maps M σ₀).1)
    (h₂ : aeval P.eval_map_cyclotomic_quotient_ring_construction G₂ = algebraMap (mv_polynomial_over_mv g) (fraction_ring_of_integral_domain g) (weighted_sum_element_gaussian_theta_transformations M n₂)) :
    ∀ x ∈ adjoin_range_bounded_integral_presentation fun l => fraction_ring_lift_to_target g (P.eval_map_cyclotomic_quotient_ring_construction l),
      aeval (fun l => fraction_ring_lift_to_target g (P.eval_map_cyclotomic_quotient_ring_construction l)) G₂ * x / aeval (fun l => fraction_ring_lift_to_target g (P.eval_map_cyclotomic_quotient_ring_construction l)) G₁ ∈
        adjoin_range_bounded_integral_presentation (fun l => fraction_ring_lift_to_target g (P.eval_map_cyclotomic_quotient_ring_construction l)) →
      x / aeval (fun l => fraction_ring_lift_to_target g (P.eval_map_cyclotomic_quotient_ring_construction l)) G₁ ∈ adjoin_range_bounded_integral_presentation fun l => fraction_ring_lift_to_target g (P.eval_map_cyclotomic_quotient_ring_construction l) := by
  let φ : fraction_ring_of_integral_domain g →+* complex_extension_type g := fraction_ring_lift_to_target g
  let f : fraction_ring_of_integral_domain g →ₐ[ℚ] complex_extension_type g := { toRingHom := φ, commutes' := φ.map_rat_algebraMap }
  have hfi : Function.Injective f := φ.injective
  have complex_sign_to_zmod2 : ∀ G : MvPolynomial P.witt_polynomial_data_index_type ℤ,
      aeval (fun l => fraction_ring_lift_to_target g (P.eval_map_cyclotomic_quotient_ring_construction l)) G = f (aeval P.eval_map_cyclotomic_quotient_ring_construction G) := fun G => by
    change _ = (f.restrictScalars ℤ) _
    rw [← AlgHom.comp_apply, MvPolynomial.comp_aeval]
    rfl
  have mv_poly_bounded : adjoin_range_bounded_integral_presentation (fun l => fraction_ring_lift_to_target g (P.eval_map_cyclotomic_quotient_ring_construction l)) = P.ring.map f := by
    rw [structure_weighted_generators.ring, AlgHom.map_adjoin, ← Set.range_comp]
    rfl
  obtain ⟨-, -, -, -, hreg⟩ := h_lift_preserves_pair
  intro x hx log_height_division_bound
  rw [complex_sign_to_zmod2, complex_sign_to_zmod2] at log_height_division_bound
  rw [complex_sign_to_zmod2]
  rw [mv_poly_bounded] at hx log_height_division_bound ⊢
  by_cases h0 : f (aeval P.eval_map_cyclotomic_quotient_ring_construction G₁) = 0
  · rw [h0, div_zero]
    exact zero_mem _
  obtain ⟨a, ha, rfl⟩ := Subalgebra.mem_map.1 hx
  obtain ⟨b, hb, hbx⟩ := Subalgebra.mem_map.1 log_height_division_bound
  have hab : aeval P.eval_map_cyclotomic_quotient_ring_construction G₂ * a = aeval P.eval_map_cyclotomic_quotient_ring_construction G₁ * b := by
    apply hfi
    rw [map_mul, map_mul, hbx, mul_div_cancel₀ _ h0]
  let x₁ : P.ring := ⟨_, P.aeval_in_ring G₁⟩
  let x₂ : P.ring := ⟨_, P.aeval_in_ring G₂⟩
  have hq : Ideal.Quotient.mk (Ideal.span {x₁}) ⟨a, ha⟩ = 0 := by
    refine hreg x₁ x₂ h₁ h₂ ?_
    beta_reduce
    rw [smul_zero, smul_eq_mul, ← map_mul, Ideal.Quotient.eq_zero_iff_mem, Ideal.mem_span_singleton]
    exact ⟨⟨b, hb⟩, Subtype.ext hab⟩
  obtain ⟨z, hz⟩ := Ideal.mem_span_singleton.1 (Ideal.Quotient.eq_zero_iff_mem.1 hq)
  have ha' : a = aeval P.eval_map_cyclotomic_quotient_ring_construction G₁ * z := congrArg Subtype.val hz
  rw [ha', map_mul, mul_div_cancel_left₀ _ h0]
  exact Subalgebra.mem_map.2 ⟨z, z.2, rfl⟩

end bounded_height_framework.gaussian_theta_transformations.simultaneous_vanishing_lift
