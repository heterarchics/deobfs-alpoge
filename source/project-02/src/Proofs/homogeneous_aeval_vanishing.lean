module
public import Proofs.ramification_galois_descent
public import Proofs.specialization_transcendence
public import Mathlib.FieldTheory.Galois.Infinite

@[expose] public section

noncomputable section
namespace valuation_height_bounds_3.derivation_height_main.derivation_extension_and_dependence
open MvPolynomial

private theorem aeval_commutes_with_alg_hom_homogeneous_vanishing_height_bounds_2 {σ R A B : Type} [CommSemiring R] [CommSemiring A] [CommSemiring B]
    [Algebra R A] [Algebra R B] (f : A →ₐ[R] B) (x : σ → A) (p : MvPolynomial σ R) :
    aeval (fun l => f (x l)) p = f (aeval x p) := by
  rw [← AlgHom.comp_apply, comp_aeval]

private theorem aeval_homogeneous_scaling_valuation_subring_evaluation_bounds {R T σ : Type} [CommSemiring R] [CommSemiring T] [Algebra R T]
    [Fintype σ] {p : MvPolynomial σ R} {e : ℕ} (hp : p.IsHomogeneous e) (u : T) (x : σ → T) :
    aeval (u • x) p = u ^ e * aeval x p := by
  classical
  simp only [aeval_eq_eval₂Hom, coe_eval₂Hom, eval₂_eq', Finset.mul_sum]
  refine Finset.sum_congr rfl fun d hd => ?_
  have total_coeff_degree : ∑ i, d i = e := by
    have := hp (mem_support_iff.mp hd)
    simpa [Finsupp.weight_apply, Finsupp.sum_fintype] using this
  simp only [Pi.smul_apply, smul_eq_mul, mul_pow, Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum, total_coeff_degree]
  ring

private theorem homogeneous_poly_vanishes_on_reparam {k E L : Type} [Field k] [Field E] [Field L] [Algebra k L] [Algebra E L]
    {r : ℕ} {ι : Type} {ρ : ι → MvPolynomial (Fin (r + 1)) k} {ω : gluing_data_structure_derivation_height_main ρ} {P : ω.pointed_stalk_hom L}
    {x : Fin (r + 1) → L} (h : P.compatibility_condition_extension_data_boundedness x) {q : MvPolynomial (Fin (r + 1)) E} {e : ℕ} (hq : q.IsHomogeneous e)
    (h0 : aeval x q = 0) : aeval P.1.rep q = 0 := by
  obtain ⟨u, -, hx⟩ := gluing_data_structure_derivation_height_main.pointed_stalk_hom.compatibility_condition_extension_data_boundedness.kernel_eq_image_pi_smul h (gluing_data_structure_derivation_height_main.pointed_stalk_hom.representative_satisfies_representative_relation P)
  rw [hx, aeval_homogeneous_scaling_valuation_subring_evaluation_bounds hq, h0, mul_zero]

variable (S : number_field_setup) {K : Type} [Field K] [Algebra S.k K] [Algebra S.E K] [IsScalarTower S.k S.E K]

theorem adjoin_membership_in_base_field {P : S.G.pointed_stalk_hom K}
    (hstab : ∀ τ : S.E ≃ₐ[S.k] S.E, ∀ p ∈ S.lifted_data_construction P, S.base_tag_true τ p ∈ S.lifted_data_construction P)
    {K₀ : Type} [Field K₀] [Algebra S.k K₀] (ι : K₀ →ₐ[S.k] K) {o : Fin (S.r + 1)} {ξ : Fin (S.r + 1) → K₀}
    (hξ : S.ω.base_point_condition o ξ) (hadj : IntermediateField.adjoin S.k (Set.range ξ) = ⊤)
    (hP : P.compatibility_condition_extension_data_boundedness fun l => ι (ξ l)) {c : K₀} (hc : IsAlgebraic S.k c) : c ∈ Set.range (algebraMap S.k K₀) := by
  classical
  have hc' : c ∈ IntermediateField.adjoin S.k (Set.range ξ) := hadj ▸ IntermediateField.mem_top
  obtain ⟨r₁, hr₁, s₁, hs₁, hcs⟩ := IntermediateField.mem_adjoin_iff_div.1 hc'
  rw [Algebra.adjoin_range_eq_range_aeval] at hr₁ hs₁
  obtain ⟨a, ha⟩ := hr₁
  obtain ⟨b, hb⟩ := hs₁
  replace ha : aeval ξ a = r₁ := ha
  replace hb : aeval ξ b = s₁ := hb
  by_cases hs0 : s₁ = 0
  · exact ⟨0, by rw [map_zero, hcs, hs0, div_zero]⟩
  obtain ⟨a', h_homogeneous, h_roots_bound⟩ := exists_homogeneous_component_matching_at_coordinate a o (max a.totalDegree b.totalDegree) (le_max_left _ _)
  obtain ⟨b', reduce_poly_identity, h_coord_match⟩ := exists_homogeneous_component_matching_at_coordinate b o (max a.totalDegree b.totalDegree) (le_max_right _ _)
  set N := max a.totalDegree b.totalDegree
  have adic_abv_le_one : aeval ξ a' = r₁ := by rw [h_roots_bound K₀ ξ hξ.2.1, ha]
  have tail_in_ball : aeval ξ b' = s₁ := by rw [h_coord_match K₀ ξ hξ.2.1, hb]
  have hint : IsIntegral S.E (ι c) := (hc.isIntegral.map ι).tower_top
  obtain ⟨β, hβ⟩ : ∃ β : S.E, algebraMap S.E K β = ι c := by
    have h := IsAlgClosed.degree_eq_one_of_irreducible S.E (minpoly.irreducible hint)
    have hq : (minpoly S.E (ι c)).leadingCoeff = 1 := minpoly.monic hint
    have hx : Polynomial.aeval (ι c) (minpoly S.E (ι c)) = 0 := minpoly.aeval _ _
    rw [Polynomial.eq_X_add_C_of_degree_eq_one h, hq, Polynomial.C_1, one_mul, Polynomial.aeval_add,
      Polynomial.aeval_X, Polynomial.aeval_C, add_eq_zero_iff_eq_neg] at hx
    exact ⟨-(minpoly S.E (ι c)).coeff 0, by rw [map_neg]; exact hx.symm⟩
  let q : MvPolynomial (Fin (S.r + 1)) S.E :=
    MvPolynomial.map (algebraMap S.k S.E) a' - C β * MvPolynomial.map (algebraMap S.k S.E) b'
  have h_choose_q : q.IsHomogeneous N := by
    have := (isHomogeneous_C (Fin (S.r + 1)) β).mul (reduce_poly_identity.map (algebraMap S.k S.E))
    rw [zero_add] at this
    exact (h_homogeneous.map _).sub this
  have q_pair : ∀ {L : Type} [Field L] [Algebra S.k L] [Algebra S.E L] [IsScalarTower S.k S.E L]
      (x : Fin (S.r + 1) → L), aeval x q = aeval x a' - algebraMap S.E L β * aeval x b' := by
    intro L _ _ _ _ x
    simp only [q, map_sub, map_mul, aeval_C, MvPolynomial.aeval_map_algebraMap]
  have neg_j_tau_product : aeval P.1.rep q = 0 := by
    refine homogeneous_poly_vanishes_on_reparam hP h_choose_q ?_
    rw [q_pair, aeval_commutes_with_alg_hom_homogeneous_vanishing_height_bounds_2, aeval_commutes_with_alg_hom_homogeneous_vanishing_height_bounds_2, adic_abv_le_one, tail_in_ball, hβ, hcs, ← map_mul,
      div_mul_cancel₀ _ hs0, sub_self]
  have hloc : ∀ p ∈ S.lifted_data_construction P, ∀ x, p.compatibility_condition_extension_data_boundedness x → aeval x (MvPolynomial.map (algebraMap S.k S.E) a') =
      β * aeval x (MvPolynomial.map (algebraMap S.k S.E) b') := by
    intro p hp x hx
    have h1 : aeval p.1.rep q = 0 := hp q N h_choose_q neg_j_tau_product
    obtain ⟨u, hu, hxu⟩ := gluing_data_structure_derivation_height_main.pointed_stalk_hom.compatibility_condition_extension_data_boundedness.kernel_eq_image_pi_smul hx (gluing_data_structure_derivation_height_main.pointed_stalk_hom.representative_satisfies_representative_relation p)
    rw [hxu, aeval_homogeneous_scaling_valuation_subring_evaluation_bounds h_choose_q, mul_eq_zero, or_iff_right (pow_ne_zero _ hu), q_pair] at h1
    rw [MvPolynomial.aeval_map_algebraMap, MvPolynomial.aeval_map_algebraMap]
    simpa [sub_eq_zero] using h1
  obtain ⟨p, intertwining_structured_decomposition_partition_3, hpb⟩ : ∃ p ∈ S.lifted_data_construction P, aeval p.1.rep b' ≠ 0 := by
    by_contra hcon
    push_neg at hcon
    have h1 := (S.equivalence_iff P P).2 (fun _ _ _ h => h) (MvPolynomial.map (algebraMap S.k S.E) b') N
      (reduce_poly_identity.map _) fun p hp => by rw [MvPolynomial.aeval_map_algebraMap]; exact hcon p hp
    rw [MvPolynomial.aeval_map_algebraMap] at h1
    obtain ⟨u, hu, hxu⟩ := gluing_data_structure_derivation_height_main.pointed_stalk_hom.compatibility_condition_extension_data_boundedness.kernel_eq_image_pi_smul hP (gluing_data_structure_derivation_height_main.pointed_stalk_hom.representative_satisfies_representative_relation P)
    rw [hxu, aeval_homogeneous_scaling_valuation_subring_evaluation_bounds reduce_poly_identity, mul_eq_zero, or_iff_right (pow_ne_zero _ hu), aeval_commutes_with_alg_hom_homogeneous_vanishing_height_bounds_2,
      tail_in_ball, map_eq_zero_iff ι ι.toRingHom.injective] at h1
    exact hs0 h1
  have hfix : ∀ τ : S.E ≃ₐ[S.k] S.E, τ β = β := by
    intro τ
    have h1 := hloc p intertwining_structured_decomposition_partition_3 _ (gluing_data_structure_derivation_height_main.pointed_stalk_hom.representative_satisfies_representative_relation p)
    have h2 := hloc _ (hstab τ.symm p intertwining_structured_decomposition_partition_3) _
      (gluing_data_structure_derivation_height_main.group_structure_data.base_change_map_ideal_hom_spec S.G S.homogeneous (τ.symm : S.E →ₐ[S.k] S.E) (gluing_data_structure_derivation_height_main.pointed_stalk_hom.representative_satisfies_representative_relation p))
    rw [MvPolynomial.aeval_map_algebraMap, MvPolynomial.aeval_map_algebraMap] at h1 h2
    rw [aeval_commutes_with_alg_hom_homogeneous_vanishing_height_bounds_2, aeval_commutes_with_alg_hom_homogeneous_vanishing_height_bounds_2] at h2
    have h3 : aeval p.1.rep a' = τ β * aeval p.1.rep b' := by
      have h5 := congrArg τ h2
      rwa [map_mul, show ∀ z, τ ((τ.symm : S.E →ₐ[S.k] S.E) z) = z from fun z => τ.apply_symm_apply z,
        show ∀ z, τ ((τ.symm : S.E →ₐ[S.k] S.E) z) = z from fun z => τ.apply_symm_apply z] at h5
    have h4 : (τ β - β) * aeval p.1.rep b' = 0 := by rw [sub_mul, ← h3, ← h1, sub_self]
    exact sub_eq_zero.1 ((mul_eq_zero.1 h4).resolve_right hpb)
  haveI : IsGalois S.k S.E := { }
  have h_height_ineq_2 : β ∈ (⊥ : IntermediateField S.k S.E) := by
    rw [← InfiniteGalois.fixedField_fixingSubgroup ⊥, IntermediateField.mem_fixedField_iff]
    exact fun τ _ => hfix τ
  obtain ⟨β₀, hβ₀⟩ := IntermediateField.mem_bot.1 h_height_ineq_2
  refine ⟨β₀, ι.toRingHom.injective ?_⟩
  change ι (algebraMap S.k K₀ β₀) = ι c
  rw [AlgHom.commutes, ← hβ, ← hβ₀, ← IsScalarTower.algebraMap_apply]

end valuation_height_bounds_3.derivation_height_main.derivation_extension_and_dependence
