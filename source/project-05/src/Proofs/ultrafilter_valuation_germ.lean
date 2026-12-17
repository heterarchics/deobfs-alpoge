module
public import Proofs.ramification_galois_descent

@[expose] public section

noncomputable section
namespace valuation_height_bounds_4.derivation_height_main
open MvPolynomial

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

private theorem aeval_rep_vanishes_iff (S : number_field_setup) {L : Type} [Field L] [Algebra S.k L] [Algebra S.E L]
    {P : S.G.pointed_stalk_hom L} {x} (h : P.compatibility_condition_extension_data_boundedness x) {q : MvPolynomial (Fin (S.r + 1)) S.E} {e : ℕ} (hq : q.IsHomogeneous e) :
    aeval P.1.rep q = 0 ↔ aeval x q = 0 := by
  obtain ⟨u, hu, hx⟩ := gluing_data_structure_derivation_height_main.pointed_stalk_hom.compatibility_condition_extension_data_boundedness.kernel_eq_image_pi_smul h (gluing_data_structure_derivation_height_main.pointed_stalk_hom.representative_satisfies_representative_relation P)
  rw [hx, aeval_homogeneous_scaling_valuation_subring_evaluation_bounds hq, mul_eq_zero, or_iff_right (pow_ne_zero _ hu)]

private theorem aeval_germ_equals_germ_eval {R E L I σ : Type} [CommRing R] [CommRing E] [CommRing L] [Algebra R E] [Algebra R L]
    (g : (I → E) →ₐ[R] L) (y : I → σ → E) (p : MvPolynomial σ R) :
    aeval (fun v => g fun i => y i v) p = g fun i => aeval (y i) p := by
  have h1 : (fun i => aeval (y i) p) = aeval (fun v i => y i v) p := by
    funext i
    rw [show aeval (fun v i => y i v) p i = Pi.evalAlgHom R (fun _ : I => E) i (aeval (fun v i => y i v) p) from rfl,
      ← AlgHom.comp_apply, comp_aeval]
    rfl
  rw [h1, ← AlgHom.comp_apply, comp_aeval]

private theorem ultrafilter_germ_valuation_map (S : number_field_setup) {I : Type} (𝒰 : Ultrafilter I) {L : Type} [Field L]
    [Algebra S.k L] [Algebra S.E L] [IsScalarTower S.k S.E L] (g : (I → S.E) →ₐ[S.E] L)
    (hg : ∀ a, g a = 0 ↔ ∀ᶠ i in (𝒰 : Filter I), a i = 0) :
    ∃ γ : (I → S.G.pointed_stalk_hom S.E) →+ S.G.pointed_stalk_hom L,
      (∀ (t : I → S.G.pointed_stalk_hom S.E) (x : I → Fin (S.r + 1) → S.E),
        (∀ᶠ i in (𝒰 : Filter I), (t i).compatibility_condition_extension_data_boundedness (x i)) → (γ t).compatibility_condition_extension_data_boundedness fun l => g fun i => x i l) ∧
      (∀ t, ∀ᶠ i in (𝒰 : Filter I), t i ∈ S.frobenius_twisted_vector (γ t)) ∧
      ∀ (σ : S.E ≃ₐ[S.k] S.E) (s : L ≃ₐ[S.k] L), (∀ a, s (g a) = g fun i => σ (a i)) →
        ∀ t, S.G.map S.homogeneous (s : L →ₐ[S.k] L) (γ t) = γ fun i => S.base_tag_true σ (t i) := by
  classical
  have h_estimate_2 : ∀ a b, g a = g b ↔ ∀ᶠ i in (𝒰 : Filter I), a i = b i := by
    intro a b
    rw [← sub_eq_zero, ← map_sub, hg]
    simp only [Pi.sub_apply, sub_eq_zero]
  have kernel_nonzero : ∀ a, (∀ᶠ i in (𝒰 : Filter I), a i ≠ 0) → g a ≠ 0 := by
    intro a ha h
    obtain ⟨i, hi, hi'⟩ := (((hg a).1 h).and ha).exists
    exact hi' hi
  let ξ : (I → S.G.pointed_stalk_hom S.E) → Fin (S.r + 1) → L := fun t l => g fun i => (t i).1.rep l
  have hξ : ∀ t, ∃ P : S.G.pointed_stalk_hom L, P.compatibility_condition_extension_data_boundedness (ξ t) := by
    intro t
    refine gluing_data_structure_derivation_height_main.pointed_stalk_hom.common_zero_gives_projective_point S.homogeneous (fun j => ?_) ?_
    · refine (aeval_germ_equals_germ_eval (g.restrictScalars S.k) (fun i => (t i).1.rep) (S.ρ j)).trans ?_
      convert map_zero (g.restrictScalars S.k) using 2
      funext i
      exact (t i).2.1 j
    · obtain ⟨o, ho⟩ := (Ultrafilter.eventually_exists_iff
        (P := fun o i => S.ω.Λ o = ∅ ∧ (t i).1.rep o ≠ 0)).1 (Filter.Eventually.of_forall fun i => (t i).2.2)
      obtain ⟨i, hi, -⟩ := ho.exists
      exact ⟨o, hi, kernel_nonzero _ (ho.mono fun i hi => hi.2)⟩
  let γ₀ : (I → S.G.pointed_stalk_hom S.E) → S.G.pointed_stalk_hom L := fun t => Classical.choose (hξ t)
  have bdd_above_cond : ∀ t, (γ₀ t).compatibility_condition_extension_data_boundedness (ξ t) := fun t => Classical.choose_spec (hξ t)
  have height_bound_6 : ∀ (t : I → S.G.pointed_stalk_hom S.E) (x : I → Fin (S.r + 1) → S.E),
      (∀ᶠ i in (𝒰 : Filter I), (t i).compatibility_condition_extension_data_boundedness (x i)) → (γ₀ t).compatibility_condition_extension_data_boundedness fun l => g fun i => x i l := by
    intro t x hx
    let u : I → S.E := fun i =>
      if h : ∃ u : S.E, u ≠ 0 ∧ x i = u • (t i).1.rep then Classical.choose h else 1
    have hu : ∀ᶠ i in (𝒰 : Filter I), u i ≠ 0 ∧ x i = u i • (t i).1.rep := by
      filter_upwards [hx] with i hi
      have h := gluing_data_structure_derivation_height_main.pointed_stalk_hom.compatibility_condition_extension_data_boundedness.kernel_eq_image_pi_smul (gluing_data_structure_derivation_height_main.pointed_stalk_hom.representative_satisfies_representative_relation (t i)) hi
      simp only [u, dif_pos h]
      exact Classical.choose_spec h
    have hgu : g u ≠ 0 := kernel_nonzero u (hu.mono fun i hi => hi.1)
    have e : (fun l => g fun i => x i l) = g u • ξ t := by
      funext l
      rw [Pi.smul_apply, smul_eq_mul, ← map_mul, h_estimate_2]
      filter_upwards [hu] with i hi
      rw [hi.2]
      rfl
    rw [e]
    exact (bdd_above_cond t).smul hgu
  have hsub : ∀ t t', γ₀ (t - t') = γ₀ t - γ₀ t' := by
    intro t t'
    have hc : ∀ᶠ i in (𝒰 : Filter I), ∃ j_invariant_like : Fin S.G.n × Fin (S.r + 1),
        aeval (Sum.elim (t i).1.rep (t' i).1.rep) (S.G.law j_invariant_like.1 j_invariant_like.2) ≠ 0 :=
      Filter.Eventually.of_forall fun i => by
        obtain ⟨j, l, h⟩ := S.G.complete S.E (t i) (t' i) _ _ (gluing_data_structure_derivation_height_main.pointed_stalk_hom.representative_satisfies_representative_relation _)
          (gluing_data_structure_derivation_height_main.pointed_stalk_hom.representative_satisfies_representative_relation _)
        exact ⟨(j, l), h⟩
    obtain ⟨⟨j, l⟩, hjl⟩ := Ultrafilter.eventually_exists_iff.1 hc
    let z : I → Fin (S.r + 1) → S.E := fun i l' => aeval (Sum.elim (t i).1.rep (t' i).1.rep) (S.G.law j l')
    have h1 : (γ₀ (t - t')).compatibility_condition_extension_data_boundedness fun l' => g fun i => z i l' := by
      refine height_bound_6 _ _ ?_
      filter_upwards [hjl] with i hi
      exact S.G.sound S.E (t i) (t' i) _ _ (gluing_data_structure_derivation_height_main.pointed_stalk_hom.representative_satisfies_representative_relation _) (gluing_data_structure_derivation_height_main.pointed_stalk_hom.representative_satisfies_representative_relation _) j l hi
    have hz : ∀ l', aeval (Sum.elim (ξ t) (ξ t')) (S.G.law j l') = g fun i => z i l' := by
      intro l'
      have := aeval_germ_equals_germ_eval (g.restrictScalars S.k) (fun i => Sum.elim (t i).1.rep (t' i).1.rep) (S.G.law j l')
      have hf : Sum.elim (ξ t) (ξ t') = fun v => (g.restrictScalars S.k) fun i =>
          Sum.elim (t i).1.rep (t' i).1.rep v := by
        funext v
        cases v <;> rfl
      rw [hf]
      exact this
    have h2 : (γ₀ t - γ₀ t').compatibility_condition_extension_data_boundedness fun l' => g fun i => z i l' := by
      have := S.G.sound L (γ₀ t) (γ₀ t') (ξ t) (ξ t') (bdd_above_cond t) (bdd_above_cond t') j l
        (by rw [hz]; exact kernel_nonzero _ hjl)
      simp only [hz] at this
      exact this
    exact gluing_data_structure_derivation_height_main.pointed_stalk_hom.compatibility_condition_extension_data_boundedness.ext h1 h2
  refine ⟨AddMonoidHom.ofMapSub γ₀ hsub, height_bound_6, fun t => ?_, fun σ s hs t => ?_⟩
  · obtain ⟨F, hF⟩ := IsNoetherian.noetherian
      (RingHom.ker (aeval (ξ t) : MvPolynomial (Fin (S.r + 1)) S.E →ₐ[S.E] L))
    have homogeneous_form_eval_diophantine_approximation_main_2 : ∀ q ∈ F, ∀ᶠ i in (𝒰 : Filter I), aeval (t i).1.rep q = 0 := by
      intro q hq
      have hq' : q ∈ RingHom.ker (aeval (ξ t) : MvPolynomial (Fin (S.r + 1)) S.E →ₐ[S.E] L) :=
        hF ▸ Submodule.subset_span hq
      rw [RingHom.mem_ker, show aeval (ξ t) q = g fun i => aeval (t i).1.rep q from
        aeval_germ_equals_germ_eval g (fun i => (t i).1.rep) q, hg] at hq'
      exact hq'
    filter_upwards [(Filter.eventually_all_finset F).2 homogeneous_form_eval_diophantine_approximation_main_2] with i hi
    intro q e hq h0
    have h1 : aeval (ξ t) q = 0 := (aeval_rep_vanishes_iff S (bdd_above_cond t) hq).1 h0
    have hmem : q ∈ Submodule.span (MvPolynomial (Fin (S.r + 1)) S.E) (F : Set (MvPolynomial (Fin (S.r + 1)) S.E)) :=
      hF ▸ RingHom.mem_ker.2 h1
    have hle : Submodule.span (MvPolynomial (Fin (S.r + 1)) S.E) (F : Set (MvPolynomial (Fin (S.r + 1)) S.E)) ≤
        RingHom.ker (aeval (t i).1.rep : MvPolynomial (Fin (S.r + 1)) S.E →ₐ[S.E] S.E) :=
      Submodule.span_le.2 fun q hq => RingHom.mem_ker.2 (hi q hq)
    exact RingHom.mem_ker.1 (hle hmem)
  · have h1 := gluing_data_structure_derivation_height_main.group_structure_data.base_change_map_ideal_hom_spec S.G S.homogeneous (s : L →ₐ[S.k] L) (bdd_above_cond t)
    have e : (fun l => (s : L →ₐ[S.k] L) (ξ t l)) = fun l => g fun i => σ ((t i).1.rep l) :=
      funext fun l => hs _
    rw [e] at h1
    have h2 := height_bound_6 (fun i => S.base_tag_true σ (t i)) (fun i l => σ ((t i).1.rep l)) (Filter.Eventually.of_forall fun i =>
      gluing_data_structure_derivation_height_main.group_structure_data.base_change_map_ideal_hom_spec S.G S.homogeneous (σ : S.E →ₐ[S.k] S.E) (gluing_data_structure_derivation_height_main.pointed_stalk_hom.representative_satisfies_representative_relation (t i)))
    exact gluing_data_structure_derivation_height_main.pointed_stalk_hom.compatibility_condition_extension_data_boundedness.ext h1 h2

private def germ_ring_equiv_of_ring_equiv {E I : Type} [Field E] (l : Filter I) (σ : E ≃+* E) : l.Germ E ≃+* l.Germ E where
  toFun := Filter.Germ.map σ
  invFun := Filter.Germ.map σ.symm
  left_inv x := by
    refine Filter.Germ.inductionOn x fun f => ?_
    rw [Filter.Germ.map_coe, Filter.Germ.map_coe]
    congr 1
    funext i
    simp
  right_inv x := by
    refine Filter.Germ.inductionOn x fun f => ?_
    rw [Filter.Germ.map_coe, Filter.Germ.map_coe]
    congr 1
    funext i
    simp
  map_mul' x y := by
    refine Filter.Germ.inductionOn₂ x y fun f f' => ?_
    rw [← Filter.Germ.coe_mul, Filter.Germ.map_coe, Filter.Germ.map_coe, Filter.Germ.map_coe,
      ← Filter.Germ.coe_mul]
    congr 1
    funext i
    simp
  map_add' x y := by
    refine Filter.Germ.inductionOn₂ x y fun f f' => ?_
    rw [← Filter.Germ.coe_add, Filter.Germ.map_coe, Filter.Germ.map_coe, Filter.Germ.map_coe,
      ← Filter.Germ.coe_add]
    congr 1
    funext i
    simp

theorem ultrafilter_limit_object_exists : prop_ultrafilter_limit_object := by
  intro S I 𝒰
  letI residue_field_alg_instance : Algebra S.E ((𝒰 : Filter I).Germ S.E) :=
    ((Filter.Germ.coeRingHom (𝒰 : Filter I)).comp (Pi.constRingHom I S.E)).toAlgebra
  letI integrable_fderiv_smul : Algebra S.k ((𝒰 : Filter I).Germ S.E) :=
    ((algebraMap S.E ((𝒰 : Filter I).Germ S.E)).comp (algebraMap S.k S.E)).toAlgebra
  haveI := IsScalarTower.of_algebraMap_eq (R := S.k) (S := S.E) (A := (𝒰 : Filter I).Germ S.E) fun _ => rfl
  let g : (I → S.E) →ₐ[S.E] (𝒰 : Filter I).Germ S.E :=
    { Filter.Germ.coeRingHom (𝒰 : Filter I) with commutes' := fun _ => rfl }
  have hg : ∀ a, g a = 0 ↔ ∀ᶠ i in (𝒰 : Filter I), a i = 0 := fun a => by
    rw [show (0 : (𝒰 : Filter I).Germ S.E) = g 0 from (map_zero g).symm]
    exact Filter.Germ.coe_eq
  obtain ⟨γ, height_bound_6, h_loc_bound, hact⟩ := ultrafilter_germ_valuation_map S 𝒰 g hg
  refine ⟨(𝒰 : Filter I).Germ S.E, inferInstance, integrable_fderiv_smul, residue_field_alg_instance, inferInstance, g, γ,
    fun x => Filter.Germ.inductionOn x fun f => ⟨f, rfl⟩, hg, height_bound_6, h_loc_bound, fun σ => ?_⟩
  let s : (𝒰 : Filter I).Germ S.E ≃ₐ[S.k] (𝒰 : Filter I).Germ S.E :=
    AlgEquiv.ofRingEquiv (f := germ_ring_equiv_of_ring_equiv (𝒰 : Filter I) (σ : S.E ≃+* S.E)) fun c => by
      show Filter.Germ.map σ (((fun _ : I => algebraMap S.k S.E c) : I → S.E) : (𝒰 : Filter I).Germ S.E) =
        (((fun _ : I => algebraMap S.k S.E c) : I → S.E) : (𝒰 : Filter I).Germ S.E)
      rw [Filter.Germ.map_coe]
      congr 1
      funext i
      exact σ.commutes c
  have hs : ∀ a, s (g a) = g fun i => σ (a i) := fun a => Filter.Germ.map_coe (σ : S.E → S.E) a
  exact ⟨s, hs, hact σ s hs⟩

end valuation_height_bounds_4.derivation_height_main
