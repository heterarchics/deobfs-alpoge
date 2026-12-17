module
public import Proofs.cyclotomic_integrality
public import Proofs.residue_integral_transform
public import Mathlib.RingTheory.AlgebraicIndependent.TranscendenceBasis
public import Mathlib.RingTheory.AlgebraicIndependent.AlgebraicClosure

@[expose] public section

noncomputable section

namespace bounded_height_framework.gaussian_theta_transformations

open MvPolynomial Cardinal

variable {g M : ℕ}

namespace structure_weighted_generators

variable (P : structure_weighted_generators g M)

private theorem element_in_ring (a : derivation_rank_kernel_structure g M) : embed_into_ring_of_integers M a ∈ cyclotomic_subalgebra_image g M :=
  Subalgebra.mem_map.mpr ⟨scaled_matrix_function M a, eisenstein_series_in_lattice M a, rfl⟩

private theorem eval_poly_mem_integral_closure (p : MvPolynomial (derivation_rank_kernel_structure g M) ℤ) :
    eval₂Hom (Int.castRingHom (fraction_ring_of_integral_domain g)) (embed_into_ring_of_integers M) p ∈ cyclotomic_subalgebra_image g M := by
  induction p using MvPolynomial.induction_on with
  | C n => simp
  | add p q hp hq => simpa using add_mem hp hq
  | mul_X p a hp => simpa using mul_mem hp (element_in_ring a)

private theorem component_is_integral (i : P.witt_polynomial_data_index_type) : IsIntegral (cyclotomic_subalgebra_image g M) (P.eval_map_cyclotomic_quotient_ring_construction i) := by
  cases i with
  | inl a => exact isIntegral_algebraMap (x := (⟨embed_into_ring_of_integers M a, element_in_ring a⟩ : cyclotomic_subalgebra_image g M))
  | inr y =>
    obtain ⟨q, hq, zero_character_bounded_denominator⟩ := P.integral y
    let φ := (eval₂Hom (Int.castRingHom (fraction_ring_of_integral_domain g)) (embed_into_ring_of_integers M)).codRestrict (cyclotomic_subalgebra_image g M)
      eval_poly_mem_integral_closure
    refine ⟨q.map φ, hq.map φ, ?_⟩
    rw [Polynomial.eval₂_map]
    exact zero_character_bounded_denominator

private theorem aeval_mem_ring (G : MvPolynomial P.witt_polynomial_data_index_type ℤ) : aeval P.eval_map_cyclotomic_quotient_ring_construction G ∈ P.ring := by
  induction G using MvPolynomial.induction_on with
  | C n => simp
  | add p q hp hq => simpa using add_mem hp hq
  | mul_X p i hp => simpa using mul_mem hp (Algebra.subset_adjoin (Set.mem_range_self i))

private theorem integral_closure_le_ring : cyclotomic_subalgebra_image g M ≤ P.ring := P.adjoin_bound

end structure_weighted_generators

theorem structure_weighted_generators.trdeg_ring_bound (pred_trace : transcendence_degree_bound_gaussian_theta_transformations_4 g M) (P : structure_weighted_generators g M) :
    Algebra.trdeg ℚ P.ring ≤ Fintype.card (extended_domain_as_option g) := by
  set S := cyclotomic_subalgebra_image g M
  have hSK : Function.Injective (IsScalarTower.toAlgHom ℚ (mv_polynomial_over_mv g) (fraction_ring_of_integral_domain g)) :=
    IsFractionRing.injective (mv_polynomial_over_mv g) (fraction_ring_of_integral_domain g)
  have hS : Algebra.trdeg ℚ S = Algebra.trdeg ℚ (generated_subalgebra_closure g M) :=
    (Subalgebra.equivMapOfInjective _ _ hSK).symm.trdeg_eq
  let _ : Algebra S P.ring := (Subalgebra.inclusion P.integral_closure_le_ring).toRingHom.toAlgebra
  have : IsScalarTower ℚ S P.ring := IsScalarTower.of_algebraMap_eq fun _ => rfl
  have : FaithfulSMul S P.ring :=
    (faithfulSMul_iff_algebraMap_injective _ _).mpr (Subalgebra.inclusion_injective _)
  let v : P.ring →ₐ[S] fraction_ring_of_integral_domain g := { P.ring.val.toRingHom with commutes' := fun _ => rfl }
  have : FaithfulSMul ℚ S :=
    (faithfulSMul_iff_algebraMap_injective _ _).mpr (algebraMap ℚ S).injective
  have : Algebra.IsAlgebraic S P.ring := by
    refine ⟨fun x => (IsIntegral.isAlgebraic ?_)⟩
    refine (isIntegral_algHom_iff v Subtype.val_injective).mp ?_
    have hle : P.ring ≤ (integralClosure S (fraction_ring_of_integral_domain g)).restrictScalars ℚ :=
      Algebra.adjoin_le (Set.range_subset_iff.mpr P.component_is_integral)
    exact hle x.2
  rw [← trdeg_add_eq ℚ S (A := P.ring), trdeg_eq_zero (R := S) (A := P.ring), add_zero, hS]
  exact pred_trace

theorem structure_weighted_generators.trdeg_quotient_bound (pred_trace : transcendence_degree_bound_gaussian_theta_transformations_4 g M) (P : structure_weighted_generators g M) :
    Algebra.trdeg ℤ (MvPolynomial P.witt_polynomial_data_index_type ℤ ⧸ P.homogeneous_vanishing_ideal_matrix_quadratic_forms) ≤ Fintype.card (extended_domain_as_option g) := by
  refine (ciSup_le' fun s => ?_).trans (P.trdeg_ring_bound pred_trace)
  let f : (MvPolynomial P.witt_polynomial_data_index_type ℤ ⧸ P.homogeneous_vanishing_ideal_matrix_quadratic_forms) →ₐ[ℤ] fraction_ring_of_integral_domain g :=
    Ideal.kerLiftAlg (aeval P.eval_map_cyclotomic_quotient_ring_construction : MvPolynomial P.witt_polynomial_data_index_type ℤ →ₐ[ℤ] fraction_ring_of_integral_domain g)
  have hfi : Function.Injective f := Ideal.kerLiftAlg_injective _
  let x : s.1 → MvPolynomial P.witt_polynomial_data_index_type ℤ ⧸ P.homogeneous_vanishing_ideal_matrix_quadratic_forms := Subtype.val
  have hf : AlgebraicIndependent ℤ (f ∘ x) := s.2.map' hfi
  have hmem : ∀ r, f r ∈ P.ring := by
    rintro ⟨G⟩
    exact P.aeval_mem_ring G
  have : Algebra.IsAlgebraic ℤ ℚ := IsLocalization.isAlgebraic ℚ (nonZeroDivisors ℤ)
  have hq : AlgebraicIndependent ℚ (f ∘ x) := hf.extendScalars ℚ
  exact (AlgebraicIndependent.of_comp P.ring.val
    (x := fun i : s.1 => (⟨f i, hmem i⟩ : P.ring)) hq).cardinalMk_le_trdeg

end bounded_height_framework.gaussian_theta_transformations
