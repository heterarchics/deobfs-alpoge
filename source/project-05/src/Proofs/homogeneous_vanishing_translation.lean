module
public import Proofs.ramification_galois_descent
public import Proofs.specialization_transcendence

@[expose] public section

noncomputable section
namespace valuation_height_bounds_4.derivation_height_main
open NumberField MvPolynomial gluing_data_structure_derivation_height_main Pointwise

namespace homogeneous_vanishing_translation
variable (S : number_field_setup) {K : Type} [Field K] [Algebra S.k K] [Algebra S.E K] [IsScalarTower S.k S.E K]

theorem homogeneous_component_vanishes_galois_descent_height_bounds {E : Type} [Field E] [Infinite E] {n : ℕ}
    (h : MvPolynomial (Fin n) E) (z : Fin n → E) (hz : ∀ t : E, t ≠ 0 → aeval (t • z) h = 0) (d : ℕ) :
    aeval z (homogeneousComponent d h) = 0 := by
  classical
  let c : ℕ → E := fun i => aeval z (homogeneousComponent i h)
  let f : Polynomial E := ∑ i ∈ Finset.range (h.totalDegree + 1), Polynomial.C (c i) * Polynomial.X ^ i
  have hf : f = 0 := by
    apply Polynomial.eq_zero_of_infinite_isRoot
    refine Set.Infinite.mono (s := {t : E | t ≠ 0}) ?_ ?_
    · intro t ht
      simp only [Set.mem_setOf_eq, Polynomial.IsRoot, f, Polynomial.eval_finset_sum, Polynomial.eval_mul,
        Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_X]
      rw [← hz t ht]
      conv_rhs => rw [← sum_homogeneousComponent h]
      rw [map_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [tensor_product_transcendence_degree.aeval_homogeneous_scaling_valuation_subring_evaluation_bounds (homogeneousComponent_isHomogeneous i h), mul_comm]
    · exact Set.infinite_of_finite_compl ((Set.finite_singleton (0 : E)).subset fun t ht => by simpa using ht)
  by_cases hd : d ≤ h.totalDegree
  · have := congrArg (fun g => Polynomial.coeff g d) hf
    simpa [f, c, Polynomial.finset_sum_coeff, Polynomial.coeff_C_mul_X_pow, Nat.lt_succ_of_le hd] using this
  · rw [homogeneousComponent_eq_zero _ _ (by omega), map_zero]

theorem homogeneous_aeval_vanishing_equivalence {M : Type} [Field M] [Algebra S.k M] [Algebra S.E M] {P : S.G.pointed_stalk_hom M}
    {x y : Fin (S.r + 1) → M} (hx : P.compatibility_condition_extension_data_boundedness x) (hy : P.compatibility_condition_extension_data_boundedness y) {q : MvPolynomial (Fin (S.r + 1)) S.E} {e : ℕ}
    (hq : q.IsHomogeneous e) : aeval x q = 0 ↔ aeval y q = 0 := by
  obtain ⟨u, hu, rfl⟩ := hx.kernel_eq_image_pi_smul hy
  rw [tensor_product_transcendence_degree.aeval_homogeneous_scaling_valuation_subring_evaluation_bounds hq, mul_eq_zero, or_iff_right (pow_ne_zero _ hu)]

theorem const_is_identity (c : S.G.pointed_stalk_hom S.E) : S.const S.E c = c := by
  have := S.G.base_change_map_ideal_hom_spec S.homogeneous (IsScalarTower.toAlgHom S.k S.E S.E) (pointed_stalk_hom.representative_satisfies_representative_relation c)
  simp only [IsScalarTower.toAlgHom_apply, Algebra.algebraMap_self, RingHom.id_apply] at this
  exact pointed_stalk_hom.compatibility_condition_extension_data_boundedness.ext this (pointed_stalk_hom.representative_satisfies_representative_relation c)

theorem translate_preserves_relation {A : Set (S.G.pointed_stalk_hom S.E)} {δ : S.G.pointed_stalk_hom K} (h : S.vanishing_condition_transcendence_setup A δ) (b : S.G.pointed_stalk_hom S.E) :
    S.vanishing_condition_transcendence_setup ((· + b) '' A) (δ + S.const K b) := by
  intro q e hq h_homogeneous_in_set
  have witt_vector_prop : ∀ p ∈ A, aeval (p + b).1.rep q = 0 := fun p hp => h_homogeneous_in_set _ ⟨p, hp, rfl⟩
  set y := (-b).1.rep
  have y_hyp : (S.const K (-b)).compatibility_condition_extension_data_boundedness fun l => algebraMap S.E K (y l) := by
    have := S.G.base_change_map_ideal_hom_spec S.homogeneous (IsScalarTower.toAlgHom S.k S.E K) (pointed_stalk_hom.representative_satisfies_representative_relation (-b))
    simpa [number_field_setup.const] using this
  obtain ⟨j, l₀, hjl⟩ := S.G.complete K δ _ _ _ (pointed_stalk_hom.representative_satisfies_representative_relation δ) y_hyp
  let g : Fin (S.r + 1) → MvPolynomial (Fin (S.r + 1)) S.E := fun l =>
    aeval (Sum.elim X fun m => C (y m)) (S.G.law j l)
  have hg : ∀ {M : Type} [CommRing M] [Algebra S.k M] [Algebra S.E M] [IsScalarTower S.k S.E M]
      (z : Fin (S.r + 1) → M) (l), aeval z (g l) = aeval (Sum.elim z fun m => algebraMap S.E M (y m)) (S.G.law j l) := by
    intro M _ _ _ _ z l
    have := tensor_product_transcendence_degree.aeval_alg_hom_commute
      ((aeval z : MvPolynomial (Fin (S.r + 1)) S.E →ₐ[S.E] M).restrictScalars S.k)
      (Sum.elim X fun m => C (y m)) (S.G.law j l)
    refine this.symm.trans (congrArg (fun w => aeval w (S.G.law j l)) (funext fun s => ?_))
    cases s <;> simp
  have h_aeval_zero_2 : ∀ p ∈ A, ∀ t : S.E, t ≠ 0 → aeval (t • p.1.rep) (bind₁ g q) = 0 := by
    intro p hp t ht
    rw [aeval_bind₁]
    simp only [hg, Algebra.algebraMap_self, RingHom.id_apply]
    by_cases hw : ∃ l, aeval (Sum.elim (t • p.1.rep) y) (S.G.law j l) ≠ 0
    · obtain ⟨l, hl⟩ := hw
      have hs := S.G.sound S.E p (-b) _ _ ((pointed_stalk_hom.representative_satisfies_representative_relation p).smul ht) (pointed_stalk_hom.representative_satisfies_representative_relation (-b)) j l hl
      have hs' : (p + b).compatibility_condition_extension_data_boundedness fun l => aeval (Sum.elim (t • p.1.rep) y) (S.G.law j l) := by
        rw [← sub_neg_eq_add]
        exact hs
      exact (homogeneous_aeval_vanishing_equivalence S (pointed_stalk_hom.representative_satisfies_representative_relation _) hs' hq).1 (witt_vector_prop p hp)
    · push_neg at hw
      rw [show (fun l => aeval (Sum.elim (t • p.1.rep) y) (S.G.law j l)) = 0 from funext hw]
      have h0 := tensor_product_transcendence_degree.aeval_homogeneous_scaling_valuation_subring_evaluation_bounds hq (0 : S.E) (p + b).1.rep
      rwa [zero_smul, witt_vector_prop p hp, mul_zero] at h0
  have hδ : aeval δ.1.rep (bind₁ g q) = 0 := by
    rw [← sum_homogeneousComponent (bind₁ g q), map_sum]
    exact Finset.sum_eq_zero fun d _ => h _ d (homogeneousComponent_isHomogeneous d _) fun p hp =>
      homogeneous_component_vanishes_galois_descent_height_bounds _ _ (h_aeval_zero_2 p hp) d
  rw [aeval_bind₁] at hδ
  simp only [hg] at hδ
  have hs := S.G.sound K δ _ _ _ (pointed_stalk_hom.representative_satisfies_representative_relation δ) y_hyp j l₀ hjl
  have hs' : (δ + S.const K b).compatibility_condition_extension_data_boundedness fun l =>
      aeval (Sum.elim δ.1.rep fun m => algebraMap S.E K (y m)) (S.G.law j l) := by
    rw [← sub_neg_eq_add, ← map_neg]
    exact hs
  exact (homogeneous_aeval_vanishing_equivalence S hs' (pointed_stalk_hom.representative_satisfies_representative_relation _) hq).1 hδ

theorem membership_in_homogeneous_vanishing_translation {P : S.G.pointed_stalk_hom K} {u : S.G.pointed_stalk_hom S.E}
    (h : P.structure_equivalence_under_substitution S.E (P + S.const K u)) : u ∈ S.stabilizer_subgroup_transcendence_setup P := by
  rw [number_field_setup.mem_iff_shift]
  intro x hx
  have h2 := number_field_setup.specialization_equivalence.congruence_add_const S hx u
  rw [const_is_identity] at h2
  exact fun q e hq h0 => h2 q e hq (h q e hq h0)

end homogeneous_vanishing_translation

theorem ramification_condition_implies_opaque_result : homogeneous_vanishing_translation := by
  intro S K _ _ _ _ P _
  refine ⟨fun p hp => ?_, fun A U hA hU => ⟨fun p hp => hA.1 hp.1, ?_⟩⟩
  · rw [number_field_setup.mem_iff_shift]
    intro x hx
    have h1 := homogeneous_vanishing_translation.translate_preserves_relation S hp x
    rw [homogeneous_vanishing_translation.const_is_identity] at h1
    have h2 : S.vanishing_condition_transcendence_setup (S.frobenius_twisted_vector P) (p + x) := fun q e hq h_homogeneous_in_set => h1 q e hq (by
      rintro s ⟨b, hb, rfl⟩
      exact h_homogeneous_in_set _ (by show b + x ∈ S.frobenius_twisted_vector P; rw [add_comm]; exact (S.mem_iff_shift P b).1 hb x hx))
    rw [number_field_setup.equivalence_iff] at h2
    rw [add_comm]
    exact h2
  · classical
    have key : ∀ u ∈ U, ∃ (g : MvPolynomial (Fin (S.r + 1)) S.E) (e : ℕ), g.IsHomogeneous e ∧
        (∀ p ∈ S.frobenius_twisted_vector P, p + u ∈ S.frobenius_twisted_vector P → aeval p.1.rep g = 0) ∧ aeval P.1.rep g ≠ 0 := by
      intro u hu
      by_contra kernel_nonzero
      push_neg at kernel_nonzero
      apply hU u hu
      apply homogeneous_vanishing_translation.membership_in_homogeneous_vanishing_translation S
      have morphism_evaluation_at_points : S.vanishing_condition_transcendence_setup {p | p ∈ S.frobenius_twisted_vector P ∧ p + u ∈ S.frobenius_twisted_vector P} P := fun q e hq h_homogeneous_in_set =>
        kernel_nonzero q e hq fun p hp hpu => h_homogeneous_in_set p ⟨hp, hpu⟩
      have h1 := homogeneous_vanishing_translation.translate_preserves_relation S morphism_evaluation_at_points u
      rw [← number_field_setup.equivalence_iff]
      exact fun q e hq h_homogeneous_in_set => h1 q e hq (by rintro s ⟨p, hp, rfl⟩; exact h_homogeneous_in_set _ hp.2)
    choose! g e hg h_u_mem integer_primitive using key
    intro f d hf h_homogeneous_in_set
    have H_product_rule := hA.2 (f * ∏ u ∈ U, g u) (d + ∑ u ∈ U, e u)
      (hf.mul (IsHomogeneous.prod _ _ _ fun u hu => hg u hu)) (by
        intro p hp
        rw [map_mul, map_prod]
        by_cases h_24 : ∀ u ∈ U, p + u ∉ S.frobenius_twisted_vector P
        · rw [h_homogeneous_in_set p ⟨hp, h_24⟩, zero_mul]
        · push_neg at h_24
          obtain ⟨u, hu, hpu⟩ := h_24
          rw [Finset.prod_eq_zero hu (h_u_mem u hu p (hA.1 hp) hpu), mul_zero])
    rw [map_mul, map_prod, mul_eq_zero, Finset.prod_eq_zero_iff] at H_product_rule
    rcases H_product_rule with h | ⟨u, hu, h⟩
    · exact h
    · exact absurd h (integer_primitive u hu)

end valuation_height_bounds_4.derivation_height_main
