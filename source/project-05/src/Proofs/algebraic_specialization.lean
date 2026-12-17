module
public import Proofs.projective_aeval_jacobian
public import Proofs.trans_degree_vanishing_transfer

@[expose] public section

noncomputable section
namespace valuation_height_bounds_4.derivation_height_main
open MvPolynomial
variable {k : Type} [Field k] {r : ℕ} {ι : Type} {ρ : ι → MvPolynomial (Fin (r + 1)) k} {ω : gluing_data_structure_derivation_height_main ρ}

namespace tensor_product_transcendence_degree

theorem aeval_homogeneous_scaling_valuation_subring_evaluation_bounds {R S σ : Type} [CommSemiring R] [CommSemiring S] [Algebra R S]
    [Fintype σ] {p : MvPolynomial σ R} {e : ℕ} (hp : p.IsHomogeneous e) (u : S) (x : σ → S) :
    aeval (u • x) p = u ^ e * aeval x p := by
  classical
  simp only [aeval_eq_eval₂Hom, coe_eval₂Hom, eval₂_eq', Finset.mul_sum]
  refine Finset.sum_congr rfl fun d hd => ?_
  have total_coeff_degree : ∑ i, d i = e := by
    have := hp (mem_support_iff.mp hd)
    simpa [Finsupp.weight_apply, Finsupp.sum_fintype] using this
  simp only [Pi.smul_apply, smul_eq_mul, mul_pow, Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum, total_coeff_degree]
  ring

theorem aeval_alg_hom_commute {σ R A B : Type} [CommSemiring R] [CommSemiring A] [CommSemiring B]
    [Algebra R A] [Algebra R B] (f : A →ₐ[R] B) (x : σ → A) (p : MvPolynomial σ R) :
    aeval (fun l => f (x l)) p = f (aeval x p) := by
  rw [← AlgHom.comp_apply, comp_aeval]

end tensor_product_transcendence_degree

namespace gluing_data_structure_derivation_height_main
variable {E K L L' R : Type} [Field E] [Field K] [Field L] [Field L'] [Algebra k E] [Algebra k K] [Algebra k L] [Algebra k L']
  [Algebra E K] [Algebra E L] [Algebra E L']

theorem pointed_stalk_hom.structure_equivalence_under_substitution.trans {P : ω.pointed_stalk_hom K} {p : ω.pointed_stalk_hom L} {p' : ω.pointed_stalk_hom L'} (h : P.structure_equivalence_under_substitution E p)
    (h' : p.structure_equivalence_under_substitution E p') : P.structure_equivalence_under_substitution E p' :=
  fun q e hq h0 => h' q e hq (h q e hq h0)

theorem pointed_stalk_hom.eq_of_alg_hom_image [CommRing R] [Algebra E R] (i : R →ₐ[E] K) (hi : Function.Injective i)
    (φ : R →ₐ[E] L) {P : ω.pointed_stalk_hom K} {p : ω.pointed_stalk_hom L} (z : Fin (r + 1) → R) (hP : P.compatibility_condition_extension_data_boundedness fun l => i (z l))
    (hp : p.compatibility_condition_extension_data_boundedness fun l => φ (z l)) : P.structure_equivalence_under_substitution E p := by
  intro q e hq h0
  obtain ⟨u, hu, hrep⟩ := hP.kernel_eq_image_pi_smul (pointed_stalk_hom.representative_satisfies_representative_relation P)
  rw [hrep, tensor_product_transcendence_degree.aeval_homogeneous_scaling_valuation_subring_evaluation_bounds hq, tensor_product_transcendence_degree.aeval_alg_hom_commute] at h0
  have h1 : aeval z q = 0 := hi (by rw [map_zero]; exact (mul_eq_zero.1 h0).resolve_left (pow_ne_zero _ hu))
  obtain ⟨v, -, eventually_nhdd⟩ := hp.kernel_eq_image_pi_smul (pointed_stalk_hom.representative_satisfies_representative_relation p)
  rw [eventually_nhdd, tensor_product_transcendence_degree.aeval_homogeneous_scaling_valuation_subring_evaluation_bounds hq, tensor_product_transcendence_degree.aeval_alg_hom_commute, h1, map_zero,
    mul_zero]

theorem pointed_stalk_hom.structure_equivalence_under_substitution.elim_2 (hρ : aeval_scaling_coefficients ρ) {P : ω.pointed_stalk_hom K} {p : ω.pointed_stalk_hom L}
    (h : P.structure_equivalence_under_substitution E p) : ∃ (b : Fin (r + 1)) (ξ : Fin (r + 1) → K) (x : Fin (r + 1) → L), P.compatibility_condition_extension_data_boundedness ξ ∧ p.compatibility_condition_extension_data_boundedness x ∧
      ω.base_point_condition b ξ ∧ ω.base_point_condition b x ∧ ∀ q : MvPolynomial (Fin (r + 1)) E, aeval ξ q = 0 → aeval x q = 0 := by
  obtain ⟨b, x, hx, hpx⟩ := pointed_stalk_hom.projective_point_has_nonvanishing_representative hρ p
  have xi_ne_zero : P.1.rep b ≠ 0 := h.ne_zero_of_equiv (pointed_stalk_hom.representative_satisfies_representative_relation P) hpx (by rw [hx.2.1]; exact one_ne_zero)
  have h_boundedness_2 : P.compatibility_condition_extension_data_boundedness ((P.1.rep b)⁻¹ • P.1.rep) := (pointed_stalk_hom.representative_satisfies_representative_relation P).smul (inv_ne_zero xi_ne_zero)
  have tail_in_ball : ((P.1.rep b)⁻¹ • P.1.rep) b = 1 := by simp [xi_ne_zero]
  refine ⟨b, _, x, h_boundedness_2, hpx, ⟨hx.1, tail_in_ball, h_boundedness_2.system_aeval_vanishing hρ⟩, hx, ?_⟩
  exact (pointed_stalk_hom.base_change_iff_aeval_vanishing h_boundedness_2 hpx tail_in_ball hx.2.1).1 h

theorem pointed_stalk_hom.structure_equivalence_under_substitution.eq_of_specialization_with_trdeg_bound {P : ω.pointed_stalk_hom K} {p : ω.pointed_stalk_hom L} {ξ : Fin (r + 1) → K}
    {x : Fin (r + 1) → L} {b : Fin (r + 1)} (h : P.structure_equivalence_under_substitution E p) (hP : P.compatibility_condition_extension_data_boundedness ξ) (hp : p.compatibility_condition_extension_data_boundedness x) (hξ : ξ b = 1)
    (hx : x b = 1) (ht : Algebra.trdeg E (IntermediateField.adjoin E (Set.range ξ)) ≤
      Algebra.trdeg E (IntermediateField.adjoin E (Set.range x))) : p.structure_equivalence_under_substitution E P := by
  rw [pointed_stalk_hom.base_change_iff_aeval_vanishing hp hP hx hξ]
  exact fun q hq => tensor_product_transcendence_degree.transcendence_degree_polynomial_vanishing_transfer ξ x ((pointed_stalk_hom.base_change_iff_aeval_vanishing hP hp hξ hx).1 h) ht q hq

end gluing_data_structure_derivation_height_main
end valuation_height_bounds_4.derivation_height_main
