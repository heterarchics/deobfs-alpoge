module
public import Proofs.equivalence_specialization

@[expose] public section

noncomputable section
namespace valuation_height_bounds_4.derivation_height_main.divisibility_closure_condition
open MvPolynomial gluing_data_structure_derivation_height_main
variable (S : number_field_setup)

private theorem homogeneous_aeval_vanishing_equivalence {M : Type} [Field M] [Algebra S.k M] [Algebra S.E M] {P : S.G.pointed_stalk_hom M}
    {x y : Fin (S.r + 1) → M} (hx : P.compatibility_condition_extension_data_boundedness x) (hy : P.compatibility_condition_extension_data_boundedness y) {q : MvPolynomial (Fin (S.r + 1)) S.E} {e : ℕ}
    (hq : q.IsHomogeneous e) : aeval x q = 0 ↔ aeval y q = 0 := by
  obtain ⟨u, hu, rfl⟩ := hx.kernel_eq_image_pi_smul hy
  rw [tensor_product_transcendence_degree.aeval_homogeneous_scaling_valuation_subring_evaluation_bounds hq, mul_eq_zero, or_iff_right (pow_ne_zero _ hu)]

private theorem homogeneous_vanishing_from_group {M : Type} [Field M] [Algebra S.k M] [Algebra S.E M]
    {H : Set (S.G.pointed_stalk_hom S.E)} {δ : S.G.pointed_stalk_hom M} (hδ : S.vanishing_condition_transcendence_setup H δ) {x : Fin (S.r + 1) → M} (hx : δ.compatibility_condition_extension_data_boundedness x)
    {Ψ : MvPolynomial (Fin (S.r + 1)) M} {d : ℕ} (hΨ : Ψ.IsHomogeneous d)
    (hH : ∀ h ∈ H, aeval (fun l => algebraMap S.E M (h.1.rep l)) Ψ = 0) : aeval x Ψ = 0 := by
  classical
  let b := Module.Free.chooseBasis S.E M
  let part : Module.Free.ChooseBasisIndex S.E M → MvPolynomial (Fin (S.r + 1)) S.E := fun β =>
    ∑ m ∈ Ψ.support, monomial m (b.repr (Ψ.coeff m) β)
  have hcoeff : ∀ β m, (part β).coeff m = b.repr (Ψ.coeff m) β := by
    intro β m
    simp only [part, coeff_sum, coeff_monomial, Finset.sum_ite_eq', Finset.sum_ite_eq]
    split_ifs with h
    · rfl
    · rw [notMem_support_iff.1 h]
      simp
  let T := Ψ.support.biUnion fun m => (b.repr (Ψ.coeff m)).support
  have hsplit : Ψ = ∑ β ∈ T, C (b β) * map (algebraMap S.E M) (part β) := by
    ext m
    simp only [coeff_sum, coeff_C_mul, coeff_map, hcoeff]
    by_cases hm : m ∈ Ψ.support
    · conv_lhs => rw [← b.linearCombination_repr (Ψ.coeff m), Finsupp.linearCombination_apply]
      rw [Finsupp.sum_of_support_subset (b.repr (Ψ.coeff m))
        (Finset.subset_biUnion_of_mem (fun m => (b.repr (Ψ.coeff m)).support) hm) (fun β a => a • b β)
        fun β _ => zero_smul S.E (b β)]
      exact Finset.sum_congr rfl fun β _ => by rw [Algebra.smul_def, mul_comm]
    · simp [notMem_support_iff.1 hm]
  have homogeneous_form_eval_diophantine_approximation_main_2 : ∀ z : Fin (S.r + 1) → M, aeval z Ψ = ∑ β ∈ T, b β * aeval z (part β) := by
    intro z
    conv_lhs => rw [hsplit]
    rw [map_sum]
    refine Finset.sum_congr rfl fun β _ => ?_
    rw [map_mul, aeval_C, aeval_map_algebraMap, Algebra.algebraMap_self, RingHom.id_apply]
  have valuation_bound_estimate_discriminant_solution_decomposition : ∀ β, (part β).IsHomogeneous d := by
    intro β m hm
    apply hΨ
    intro h0
    apply hm
    rw [hcoeff, h0]
    simp
  have h_homogeneous_in_set : ∀ β ∈ T, ∀ h ∈ H, aeval h.1.rep (part β) = 0 := by
    intro β hβ h hh
    have h0 := hH h hh
    rw [homogeneous_form_eval_diophantine_approximation_main_2] at h0
    have li := (linearIndependent_iff'.1 b.linearIndependent) T (fun β => aeval h.1.rep (part β)) ?_ β hβ
    · exact li
    rw [← h0]
    refine Finset.sum_congr rfl fun β _ => ?_
    have e := tensor_product_transcendence_degree.aeval_alg_hom_commute (Algebra.ofId S.E M) h.1.rep (part β)
    simp only [Algebra.ofId_apply] at e
    rw [e, Algebra.smul_def, mul_comm]
  rw [homogeneous_form_eval_diophantine_approximation_main_2]
  refine Finset.sum_eq_zero fun β hβ => ?_
  rw [(homogeneous_aeval_vanishing_equivalence S (pointed_stalk_hom.representative_satisfies_representative_relation δ) hx (valuation_bound_estimate_discriminant_solution_decomposition β)).1 (hδ _ d (valuation_bound_estimate_discriminant_solution_decomposition β) (h_homogeneous_in_set β hβ)), mul_zero]

private theorem vanishing_scaled_group_elements {M : Type} [Field M] [Algebra S.k M] [Algebra S.E M]
    {H : Set (S.G.pointed_stalk_hom S.E)} {δ : S.G.pointed_stalk_hom M} (hδ : S.vanishing_condition_transcendence_setup H δ) {x : Fin (S.r + 1) → M} (hx : δ.compatibility_condition_extension_data_boundedness x)
    (Ψ : MvPolynomial (Fin (S.r + 1)) M)
    (hH : ∀ h ∈ H, ∀ t : S.E, t ≠ 0 → aeval (fun l => algebraMap S.E M (t * h.1.rep l)) Ψ = 0) :
    aeval x Ψ = 0 := by
  haveI : IsAlgClosed S.E := IsAlgClosure.isAlgClosed S.k
  rw [← sum_homogeneousComponent Ψ, map_sum]
  refine Finset.sum_eq_zero fun d hd =>
    homogeneous_vanishing_from_group S hδ hx (homogeneousComponent_isHomogeneous d Ψ) fun h hh => ?_
  set y : Fin (S.r + 1) → M := fun l => algebraMap S.E M (h.1.rep l) with hy
  set F : Polynomial M := ∑ d ∈ Finset.range (Ψ.totalDegree + 1),
    Polynomial.C (aeval y (homogeneousComponent d Ψ)) * Polynomial.X ^ d with h_theta_zero_linear
  have hF : ∀ t : S.E, F.eval (algebraMap S.E M t) = aeval (fun l => algebraMap S.E M (t * h.1.rep l)) Ψ := by
    intro t
    have e : (fun l => algebraMap S.E M (t * h.1.rep l)) = algebraMap S.E M t • y := by
      funext l
      simp [hy, smul_eq_mul]
    rw [e]
    simp only [h_theta_zero_linear, Polynomial.eval_finset_sum, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow,
      Polynomial.eval_X]
    conv_rhs => rw [← sum_homogeneousComponent Ψ, map_sum]
    refine Finset.sum_congr rfl fun d _ => ?_
    rw [tensor_product_transcendence_degree.aeval_homogeneous_scaling_valuation_subring_evaluation_bounds (homogeneousComponent_isHomogeneous d Ψ)]
    ring
  have hF0 : F = 0 := by
    apply Polynomial.eq_zero_of_infinite_isRoot
    have hinf : ((algebraMap S.E M) '' ({0}ᶜ : Set S.E)).Infinite :=
      Set.Infinite.image (algebraMap S.E M).injective.injOn (Set.finite_singleton 0).infinite_compl
    refine hinf.mono ?_
    rintro _ ⟨t, ht, rfl⟩
    simp only [Set.mem_setOf_eq, Polynomial.IsRoot.def, hF]
    exact hH h hh t ht
  have := congrArg (fun q : Polynomial M => q.coeff d) hF0
  simp only [h_theta_zero_linear, Polynomial.finset_sum_coeff, Polynomial.coeff_C_mul_X_pow, Polynomial.coeff_zero,
    Finset.sum_ite_eq, Finset.mem_range] at this
  simpa [Finset.mem_range.1 hd] using this

private theorem aeval_composition_law_homogeneous_vanishing_and_relations {N : Type} [Field N] [Algebra S.k N] [Algebra S.E N] [IsScalarTower S.k S.E N]
    (z : Fin (S.r + 1) → N) (g : Fin (S.r + 1) ⊕ Fin (S.r + 1) → MvPolynomial (Fin (S.r + 1)) N) (j : Fin S.G.n)
    (q : MvPolynomial (Fin (S.r + 1)) S.E) :
    aeval z (aeval (fun l => aeval g (S.G.law j l)) q) =
      aeval (fun l => aeval (fun s => aeval z (g s)) (S.G.law j l)) q := by
  have e1 := tensor_product_transcendence_degree.aeval_alg_hom_commute ((aeval z).restrictScalars S.E) (fun l => aeval g (S.G.law j l)) q
  simp only [AlgHom.restrictScalars_apply] at e1
  rw [← e1]
  refine congrArg (fun v => aeval v q) (funext fun l => ?_)
  have e2 := tensor_product_transcendence_degree.aeval_alg_hom_commute ((aeval z).restrictScalars S.k) g (S.G.law j l)
  simp only [AlgHom.restrictScalars_apply] at e2
  exact e2.symm

private theorem const_satisfies_relation {N : Type} [Field N] [Algebra S.k N] [Algebra S.E N] [IsScalarTower S.k S.E N]
    (c : S.G.pointed_stalk_hom S.E) {t : S.E} (ht : t ≠ 0) : (S.const N c).compatibility_condition_extension_data_boundedness fun l => algebraMap S.E N (t * c.1.rep l) := by
  have h1 : (S.const N c).compatibility_condition_extension_data_boundedness fun l => algebraMap S.E N (c.1.rep l) := by
    have := S.G.base_change_map_ideal_hom_spec S.homogeneous (IsScalarTower.toAlgHom S.k S.E N) (pointed_stalk_hom.representative_satisfies_representative_relation c)
    simpa [number_field_setup.const] using this
  convert h1.smul ((map_ne_zero (algebraMap S.E N)).2 ht) using 1
  funext l
  simp [smul_eq_mul]

private theorem const_in_relation_set {N : Type} [Field N] [Algebra S.k N] [Algebra S.E N] [IsScalarTower S.k S.E N]
    {H : Set (S.G.pointed_stalk_hom S.E)} {c : S.G.pointed_stalk_hom S.E} (hc : c ∈ H) : S.vanishing_condition_transcendence_setup H (S.const N c) := by
  intro q e hq h_homogeneous_in_set
  rw [homogeneous_aeval_vanishing_equivalence S (pointed_stalk_hom.representative_satisfies_representative_relation _) (const_satisfies_relation S c one_ne_zero) hq]
  have := tensor_product_transcendence_degree.aeval_alg_hom_commute (Algebra.ofId S.E N) c.1.rep q
  simp only [Algebra.ofId_apply] at this
  simp only [one_mul]
  rw [this, h_homogeneous_in_set c hc, map_zero]

private theorem homogeneous_membership_preserved_under_alg_equiv {K N : Type} [Field K] [Algebra S.k K] [Algebra S.E K] [IsScalarTower S.k S.E K]
    [Field N] [Algebra S.k N] [Algebra S.E N] [IsScalarTower S.k S.E N] (f : K →ₐ[S.E] N) {H : Set (S.G.pointed_stalk_hom S.E)} {δ : S.G.pointed_stalk_hom K} (hδ : S.vanishing_condition_transcendence_setup H δ) :
    S.vanishing_condition_transcendence_setup H (S.G.map S.homogeneous (f.restrictScalars S.k) δ) := by
  intro q e hq h_homogeneous_in_set
  have hy := S.G.base_change_map_ideal_hom_spec S.homogeneous (f.restrictScalars S.k) (pointed_stalk_hom.representative_satisfies_representative_relation δ)
  rw [homogeneous_aeval_vanishing_equivalence S (pointed_stalk_hom.representative_satisfies_representative_relation _) hy hq]
  show aeval (fun l => f (δ.1.rep l)) q = 0
  rw [tensor_product_transcendence_degree.aeval_alg_hom_commute f, hδ q e hq h_homogeneous_in_set, map_zero]

private theorem homogeneous_vanishing_difference {N : Type} [Field N] [Algebra S.k N] [Algebra S.E N] [IsScalarTower S.k S.E N]
    {H : AddSubgroup (S.G.pointed_stalk_hom S.E)} {q : MvPolynomial (Fin (S.r + 1)) S.E} {e : ℕ} (hq : q.IsHomogeneous e)
    (h_homogeneous_in_set : ∀ p ∈ (H : Set (S.G.pointed_stalk_hom S.E)), aeval p.1.rep q = 0) {A B : S.G.pointed_stalk_hom N}
    {a b : Fin (S.r + 1) → N} (ha : A.compatibility_condition_extension_data_boundedness a) (hb : B.compatibility_condition_extension_data_boundedness b) (hAB : S.vanishing_condition_transcendence_setup (H : Set (S.G.pointed_stalk_hom S.E)) (A - B))
    (j : Fin S.G.n) : aeval (fun l => aeval (Sum.elim a b) (S.G.law j l)) q = 0 := by
  by_cases h0 : (fun l => aeval (Sum.elim a b) (S.G.law j l)) = 0
  · rw [h0]
    have e0 := tensor_product_transcendence_degree.aeval_alg_hom_commute (Algebra.ofId S.E N) (0 : S.G.pointed_stalk_hom S.E).1.rep q
    rw [h_homogeneous_in_set 0 H.zero_mem, map_zero] at e0
    have h1 := tensor_product_transcendence_degree.aeval_homogeneous_scaling_valuation_subring_evaluation_bounds hq (0 : N)
      (fun l => Algebra.ofId S.E N ((0 : S.G.pointed_stalk_hom S.E).1.rep l))
    rw [zero_smul, e0, mul_zero] at h1
    exact h1
  · obtain ⟨l, hl⟩ := Function.ne_iff.1 h0
    have hs := S.G.sound N A B a b ha hb j l hl
    exact (homogeneous_aeval_vanishing_equivalence S (pointed_stalk_hom.representative_satisfies_representative_relation _) hs hq).1 (hAB q e hq h_homogeneous_in_set)

private theorem relation_sub_closed {M : Type} [Field M] [Algebra S.k M] [Algebra S.E M] [IsScalarTower S.k S.E M]
    (H : AddSubgroup (S.G.pointed_stalk_hom S.E)) {δ δ' : S.G.pointed_stalk_hom M} (hδ : S.vanishing_condition_transcendence_setup (H : Set (S.G.pointed_stalk_hom S.E)) δ)
    (h_delta_prime_bound : S.vanishing_condition_transcendence_setup (H : Set (S.G.pointed_stalk_hom S.E)) δ') : S.vanishing_condition_transcendence_setup (H : Set (S.G.pointed_stalk_hom S.E)) (δ - δ') := by
  intro q e hq h_homogeneous_in_set
  have hX : ∀ (w : Fin (S.r + 1) → M) (z : Fin (S.r + 1) → M),
      (fun s => aeval z (Sum.elim X (fun m => C (w m)) s)) = Sum.elim z w := by
    intro w z
    funext s
    cases s <;> simp
  have hY : ∀ (w : Fin (S.r + 1) → M) (z : Fin (S.r + 1) → M),
      (fun s => aeval z (Sum.elim (fun m => C (w m)) X s)) = Sum.elim w z := by
    intro w z
    funext s
    cases s <;> simp
  have h_submodule_closed : ∀ {x : Fin (S.r + 1) → M}, δ.compatibility_condition_extension_data_boundedness x → ∀ h' ∈ H, ∀ t : S.E, t ≠ 0 → ∀ j,
      aeval (fun l => aeval (Sum.elim x fun m => algebraMap S.E M (t * h'.1.rep m)) (S.G.law j l)) q = 0 := by
    intro x hx h' hh' t ht j
    have hΨ := fun z => aeval_composition_law_homogeneous_vanishing_and_relations S z
      (Sum.elim X fun m => C (algebraMap S.E M (t * h'.1.rep m))) j q
    simp only [hX] at hΨ
    rw [← hΨ]
    refine vanishing_scaled_group_elements S hδ hx _ fun h hh s hs => ?_
    rw [hΨ]
    refine homogeneous_vanishing_difference S hq h_homogeneous_in_set (const_satisfies_relation S h hs) (const_satisfies_relation S h' ht) ?_ j
    rw [← map_sub]
    exact const_in_relation_set S (H.sub_mem hh hh')
  have h_card_le_3 : ∀ {x x' : Fin (S.r + 1) → M}, δ.compatibility_condition_extension_data_boundedness x → δ'.compatibility_condition_extension_data_boundedness x' → ∀ j,
      aeval (fun l => aeval (Sum.elim x x') (S.G.law j l)) q = 0 := by
    intro x x' hx hx' j
    have hΨ := fun z => aeval_composition_law_homogeneous_vanishing_and_relations S z (Sum.elim (fun m => C (x m)) X) j q
    simp only [hY] at hΨ
    rw [← hΨ]
    refine vanishing_scaled_group_elements S h_delta_prime_bound hx' _ fun h hh s hs => ?_
    rw [hΨ]
    exact h_submodule_closed hx h hh s hs j
  obtain ⟨j, l, hjl⟩ := S.G.complete M δ δ' _ _ (pointed_stalk_hom.representative_satisfies_representative_relation δ) (pointed_stalk_hom.representative_satisfies_representative_relation δ')
  have hs := S.G.sound M δ δ' _ _ (pointed_stalk_hom.representative_satisfies_representative_relation δ) (pointed_stalk_hom.representative_satisfies_representative_relation δ') j l hjl
  exact (homogeneous_aeval_vanishing_equivalence S hs (pointed_stalk_hom.representative_satisfies_representative_relation _) hq).1 (h_card_le_3 (pointed_stalk_hom.representative_satisfies_representative_relation δ) (pointed_stalk_hom.representative_satisfies_representative_relation δ') j)

theorem tensor_product_difference_relation (H : AddSubgroup (S.G.pointed_stalk_hom S.E)) {K K' K₂ : Type} [Field K] [Algebra S.k K] [Algebra S.E K]
    [IsScalarTower S.k S.E K] [Field K'] [Algebra S.k K'] [Algebra S.E K'] [IsScalarTower S.k S.E K'] [Field K₂]
    [Algebra S.k K₂] [Algebra S.E K₂] [IsScalarTower S.k S.E K₂] (i : K →ₐ[S.E] K₂) (i' : K' →ₐ[S.E] K₂)
    (hi : Function.Injective (Algebra.TensorProduct.productMap i i')) {P : S.G.pointed_stalk_hom K} {P' : S.G.pointed_stalk_hom K'}
    (hP : S.vanishing_condition_transcendence_setup (H : Set (S.G.pointed_stalk_hom S.E)) P) (hP' : S.vanishing_condition_transcendence_setup (H : Set (S.G.pointed_stalk_hom S.E)) P') :
    S.vanishing_condition_transcendence_setup (H : Set (S.G.pointed_stalk_hom S.E))
      (S.G.map S.homogeneous (i.restrictScalars S.k) P - S.G.map S.homogeneous (i'.restrictScalars S.k) P') :=
  relation_sub_closed S H (homogeneous_membership_preserved_under_alg_equiv S i hP) (homogeneous_membership_preserved_under_alg_equiv S i' hP')

theorem add_const_preserves_relation (H : AddSubgroup (S.G.pointed_stalk_hom S.E)) {K : Type} [Field K] [Algebra S.k K] [Algebra S.E K]
    [IsScalarTower S.k S.E K] {P : S.G.pointed_stalk_hom K} (hP : S.vanishing_condition_transcendence_setup (H : Set (S.G.pointed_stalk_hom S.E)) P) {c : S.G.pointed_stalk_hom S.E}
    (hc : c ∈ H) : S.vanishing_condition_transcendence_setup (H : Set (S.G.pointed_stalk_hom S.E)) (P + S.const K c) := by
  have := relation_sub_closed S H hP (const_in_relation_set S (N := K) (H.neg_mem hc))
  rwa [map_neg, sub_neg_eq_add] at this

end valuation_height_bounds_4.derivation_height_main.divisibility_closure_condition
