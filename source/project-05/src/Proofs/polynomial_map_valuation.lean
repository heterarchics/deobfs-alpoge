module
public import Proofs.specialization_transcendence
public import Proofs.homogeneous_vanishing_translation
public import Proofs.effective_nullstellensatz
public import Mathlib.LinearAlgebra.TensorProduct.Basis
public import Mathlib.RingTheory.TensorProduct.Maps

@[expose] public section

noncomputable section
namespace valuation_height_bounds_4.derivation_height_main.polynomial_map_valuation
open MvPolynomial TensorProduct gluing_data_structure_derivation_height_main

private def map_mv_polynomial_coeffs {σ F A : Type} [Field F] [Field A] [Algebra F A] (f : A →ₗ[F] F) (G : MvPolynomial σ A) :
    MvPolynomial σ F :=
  ∑ α ∈ G.support, monomial α (f (G.coeff α))

private theorem map_mv_eval_expansion {σ F A T : Type} [Field F] [Field A] [Algebra F A] [CommRing T] [Algebra F T]
    (f : A →ₗ[F] F) (G : MvPolynomial σ A) (y : σ → T) :
    aeval y (map_mv_polynomial_coeffs f G) = ∑ α ∈ G.support, algebraMap F T (f (G.coeff α)) * α.prod fun l k => y l ^ k := by
  simp [map_mv_polynomial_coeffs, map_sum, aeval_monomial]

private theorem map_mv_commutes_with_eval {σ F A : Type} [Field F] [Field A] [Algebra F A] (f : A →ₗ[F] F)
    (G : MvPolynomial σ A) (c : σ → F) :
    aeval c (map_mv_polynomial_coeffs f G) = f (aeval (fun l => algebraMap F A (c l)) G) := by
  rw [map_mv_eval_expansion]
  conv_rhs => rw [G.as_sum]
  simp only [map_sum, aeval_monomial, Algebra.algebraMap_self, RingHom.id_apply]
  refine Finset.sum_congr rfl fun α _ => ?_
  have H_product_rule : (α.prod fun l k => algebraMap F A (c l) ^ k) = algebraMap F A (α.prod fun l k => c l ^ k) := by
    simp [Finsupp.prod, map_prod, map_pow]
  rw [H_product_rule, mul_comm (G.coeff α), ← Algebra.smul_def, LinearMap.map_smul, smul_eq_mul, mul_comm]

private theorem aeval_map_preserves_vanishing {σ F A B C : Type} [Field F] [Field A] [Field B] [Field C] [Algebra F A]
    [Algebra F B] [Algebra F C] (i : A →ₐ[F] C) (j : B →ₐ[F] C) (G : MvPolynomial σ A) (y : σ → B)
    (h : ∀ β, aeval y (map_mv_polynomial_coeffs ((Module.Basis.ofVectorSpace F A).coord β) G) = 0) :
    aeval (fun l => j (y l)) (map (i : A →+* C) G) = 0 := by
  classical
  set b := Module.Basis.ofVectorSpace F A
  set T : A ⊗[F] B := ∑ α ∈ G.support, G.coeff α ⊗ₜ (α.prod fun l k => y l ^ k) with hT
  have h0 : TensorProduct.equivFinsuppOfBasisLeft b T = 0 := by
    ext β
    have := h β
    rw [map_mv_eval_expansion] at this
    simpa [hT, map_sum, TensorProduct.equivFinsuppOfBasisLeft_apply_tmul_apply, Algebra.smul_def] using this
  have valuation_subring_integral_2 : T = 0 := (TensorProduct.equivFinsuppOfBasisLeft b).injective (by rw [h0, map_zero])
  have H_product_rule := congrArg (Algebra.TensorProduct.productMap i j) valuation_subring_integral_2
  rw [map_zero] at H_product_rule
  rw [← H_product_rule]
  conv_lhs => rw [G.as_sum]
  simp [hT, map_sum, aeval_monomial, Algebra.TensorProduct.productMap_apply_tmul, Finsupp.prod, map_prod, map_pow]
  exact eval₂_eq _ _ _

variable (S : number_field_setup) {K L M : Type} [Field K] [Algebra S.k K] [Algebra S.E K] [IsScalarTower S.k S.E K]
  [Field L] [Algebra S.k L] [Algebra S.E L] [IsScalarTower S.k S.E L]
  [Field M] [Algebra S.k M] [Algebra S.E M] [IsScalarTower S.k S.E M]

private def pull (q : MvPolynomial (Fin (S.r + 1)) S.E) (ξ : Fin (S.r + 1) → K) (j₀ : Fin S.G.n) :
    MvPolynomial (Fin (S.r + 1)) K :=
  aeval (fun l => aeval (Sum.elim (fun m => C (ξ m)) X) (S.G.law j₀ l)) q

private theorem pull_commutes_with_algebra_map_polynomial_map_valuation {A : Type} [CommRing A] [Algebra S.k A] [Algebra S.E A] [IsScalarTower S.k S.E A]
    (Ψ : MvPolynomial (Fin (S.r + 1)) K →ₐ[S.E] A) (q : MvPolynomial (Fin (S.r + 1)) S.E)
    (ξ : Fin (S.r + 1) → K) (j₀ : Fin S.G.n) :
    Ψ (pull S q ξ j₀) =
      aeval (fun l => aeval (Sum.elim (fun m => Ψ (C (ξ m))) fun m => Ψ (X m)) (S.G.law j₀ l)) q := by
  rw [pull, ← tensor_product_transcendence_degree.aeval_alg_hom_commute]
  refine congrArg (fun w => aeval w q) (funext fun l => ?_)
  have := tensor_product_transcendence_degree.aeval_alg_hom_commute (Ψ.restrictScalars S.k) (Sum.elim (fun m => C (ξ m)) X) (S.G.law j₀ l)
  rw [AlgHom.restrictScalars_apply] at this
  rw [← this]
  refine congrArg (fun w => aeval w (S.G.law j₀ l)) (funext fun s => ?_)
  cases s <;> rfl

private theorem add_constant_preserves_valuation {P : S.G.pointed_stalk_hom K} {b : S.G.pointed_stalk_hom S.E} (hb : b ∈ S.stabilizer_subgroup_transcendence_setup P) :
    P.structure_equivalence_under_substitution S.E (P + S.const K b) := by
  have h0 : S.vanishing_condition_transcendence_setup (S.frobenius_twisted_vector P) P := (S.equivalence_iff P P).2 fun q e hq h => h
  have h1 := homogeneous_vanishing_translation.translate_preserves_relation S h0 b
  refine (S.equivalence_iff P _).1 fun q e hq h_homogeneous_in_set => h1 q e hq ?_
  rintro _ ⟨p, hp, rfl⟩
  exact h_homogeneous_in_set _ ((S.mem_iff_shift P b).1 hb p hp)

theorem valuation_preserved_under_mapped_sum (P : S.G.pointed_stalk_hom K) (δ : S.G.pointed_stalk_hom L)
    (hδ : S.vanishing_condition_transcendence_setup (S.stabilizer_subgroup_transcendence_setup P) δ) (i : K →ₐ[S.E] M) (j : L →ₐ[S.E] M) :
    P.structure_equivalence_under_substitution S.E (S.G.map S.homogeneous (i.restrictScalars S.k) P +
      S.G.map S.homogeneous (j.restrictScalars S.k) δ) := by
  classical
  have h_delta_prime_bound : S.vanishing_condition_transcendence_setup (S.stabilizer_subgroup_transcendence_setup P) (-δ) := by
    intro q e hq h_homogeneous_in_set
    have h := prop_scaling_extension.smul_set_preserves_membership S hδ (-1) q e hq (by
      rintro _ ⟨p, hp, rfl⟩
      exact h_homogeneous_in_set _ (zsmul_mem hp _))
    simpa using h
  set ξ := P.1.rep
  set y := (-δ).1.rep
  have perm_avoiding_bound : (S.G.map S.homogeneous (i.restrictScalars S.k) P).compatibility_condition_extension_data_boundedness fun l => i (ξ l) :=
    S.G.base_change_map_ideal_hom_spec S.homogeneous _ (pointed_stalk_hom.representative_satisfies_representative_relation P)
  have h_boundedness_5 : (S.G.map S.homogeneous (j.restrictScalars S.k) (-δ)).compatibility_condition_extension_data_boundedness fun l => j (y l) :=
    S.G.base_change_map_ideal_hom_spec S.homogeneous _ (pointed_stalk_hom.representative_satisfies_representative_relation (-δ))
  obtain ⟨j₀, l₀, hjl⟩ := S.G.complete M _ _ _ _ perm_avoiding_bound h_boundedness_5
  have hypothesis_name : (S.G.map S.homogeneous (i.restrictScalars S.k) P -
      S.G.map S.homogeneous (j.restrictScalars S.k) (-δ)).compatibility_condition_extension_data_boundedness fun l =>
        aeval (Sum.elim (fun l => i (ξ l)) fun l => j (y l)) (S.G.law j₀ l) :=
    S.G.sound M _ _ _ _ perm_avoiding_bound h_boundedness_5 j₀ l₀ hjl
  rw [map_neg, sub_neg_eq_add] at hypothesis_name
  intro q e hq neg_j_tau_product
  refine (homogeneous_vanishing_translation.homogeneous_aeval_vanishing_equivalence S (pointed_stalk_hom.representative_satisfies_representative_relation _) hypothesis_name hq).2 ?_
  set G := pull S q ξ j₀
  have h_stabilizer_action : ∀ p ∈ S.stabilizer_subgroup_transcendence_setup P, ∀ t : S.E, t ≠ 0 →
      aeval (fun l => algebraMap S.E K ((t • p.1.rep) l)) G = 0 := by
    intro p hp t ht
    have hw : (S.const K p).compatibility_condition_extension_data_boundedness fun l => algebraMap S.E K ((t • p.1.rep) l) := by
      have := S.G.base_change_map_ideal_hom_spec S.homogeneous (IsScalarTower.toAlgHom S.k S.E K) ((pointed_stalk_hom.representative_satisfies_representative_relation p).smul ht)
      simp only [IsScalarTower.toAlgHom_apply] at this
      exact this
    have complex_sign_to_zmod2 := pull_commutes_with_algebra_map_polynomial_map_valuation S ((aeval fun l => algebraMap S.E K ((t • p.1.rep) l) :
      MvPolynomial (Fin (S.r + 1)) K →ₐ[K] K).restrictScalars S.E) q ξ j₀
    simp only [AlgHom.restrictScalars_apply, aeval_C, aeval_X, Algebra.algebraMap_self, RingHom.id_apply] at complex_sign_to_zmod2
    rw [complex_sign_to_zmod2]
    by_cases hz : ∃ l, aeval (Sum.elim ξ fun l => algebraMap S.E K ((t • p.1.rep) l)) (S.G.law j₀ l) ≠ 0
    · obtain ⟨l, hl⟩ := hz
      have hs := S.G.sound K P (S.const K p) _ _ (pointed_stalk_hom.representative_satisfies_representative_relation P) hw j₀ l hl
      have homogeneous_submodule_as_span : P.structure_equivalence_under_substitution S.E (P - S.const K p) := by
        have := add_constant_preserves_valuation S (neg_mem hp)
        rwa [map_neg, ← sub_eq_add_neg] at this
      exact (homogeneous_vanishing_translation.homogeneous_aeval_vanishing_equivalence S (pointed_stalk_hom.representative_satisfies_representative_relation _) hs hq).1 (homogeneous_submodule_as_span q e hq neg_j_tau_product)
    · push_neg at hz
      rw [show (fun l => aeval (Sum.elim ξ fun l => algebraMap S.E K ((t • p.1.rep) l)) (S.G.law j₀ l)) = 0 from
        funext hz]
      have h0 := tensor_product_transcendence_degree.aeval_homogeneous_scaling_valuation_subring_evaluation_bounds hq (0 : K) ξ
      rwa [zero_smul, neg_j_tau_product, mul_zero] at h0
  have hcomp : ∀ β, aeval y (map_mv_polynomial_coeffs ((Module.Basis.ofVectorSpace S.E K).coord β) G) = 0 := by
    intro β
    rw [← sum_homogeneousComponent (map_mv_polynomial_coeffs _ G), map_sum]
    refine Finset.sum_eq_zero fun d _ => h_delta_prime_bound _ d (homogeneousComponent_isHomogeneous d _) fun p hp => ?_
    refine homogeneous_vanishing_translation.homogeneous_component_vanishes_galois_descent_height_bounds _ _ (fun t ht => ?_) d
    rw [map_mv_commutes_with_eval, h_stabilizer_action p hp t ht, map_zero]
  have hfin := aeval_map_preserves_vanishing i j G y hcomp
  have complex_sign_to_zmod2 := pull_commutes_with_algebra_map_polynomial_map_valuation S (((aeval fun l => j (y l)) : MvPolynomial (Fin (S.r + 1)) M →ₐ[M] M).restrictScalars S.E
    |>.comp (mapAlgHom i)) q ξ j₀
  simp only [AlgHom.comp_apply, mapAlgHom_apply, AlgHom.restrictScalars_apply, map_C, map_X, aeval_C, aeval_X,
    Algebra.algebraMap_self, RingHom.id_apply, RingHom.coe_coe] at complex_sign_to_zmod2
  rw [← complex_sign_to_zmod2]
  exact hfin

end valuation_height_bounds_4.derivation_height_main.polynomial_map_valuation
