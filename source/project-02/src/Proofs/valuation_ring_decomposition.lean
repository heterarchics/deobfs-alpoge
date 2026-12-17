module
public import Proofs.valuation_localization_tower

@[expose] public section

noncomputable section
namespace valuation_height_bounds_3.derivation_height_main
open MvPolynomial

namespace valuation_localization_tower
variable {k : Type} [Field k] {r : ℕ} {ι : Type} {ρ : ι → MvPolynomial (Fin (r + 1)) k}

theorem valuation_ring_decomposition {T : functor_structure ρ} (hT : ∀ j, T.good_parametrization_structure j) {t : ℕ} (E : functor_with_localization_lift T t) {r' : ℕ}
    {ι' : Type} {ρ' : ι' → MvPolynomial (Fin (r' + 1)) k} (T' : functor_structure ρ')
    (φ : ∀ (R : Type) [CommRing R] [Algebra k R], E.tree_truncation_data R ≃+ T'.tree_truncation_data R)
    (hφ : ∀ (R S : Type) [CommRing R] [Algebra k R] [CommRing S] [Algebra k S] (f : R →ₐ[k] S) (P : E.tree_truncation_data R),
      φ S (E.map f P) = T'.map f (φ R P)) :
    ∃ T₀ : Finset k, ∀ (L : Type) [Field L] [Algebra k L] (O : ValuationSubring L),
      (∀ c ∈ T₀, algebraMap k L c ∈ O) → ∀ P : E.tree_truncation_data L, ∃ (Q : E.tree_truncation_data L) (u : Fin t → Lˣ),
        P = Q + E.normalized_weyl_element (.ofMul u) ∧ ∃ j z, T'.good_parametrization_structure j ∧ T'.solution_point_data (φ L Q) j z ∧ ∀ l, z l ∈ O := by
  classical
  let I : Fin (r + 1) → Ideal (MvPolynomial (Fin (r + 1)) k) := fun b => Ideal.span (insert (X b - 1) (Set.range ρ))
  have hU : ∀ b, ∃ U : T.tree_truncation_data (MvPolynomial (Fin (r + 1)) k ⧸ I b),
      T.solution_point_data U b fun l => Ideal.Quotient.mkₐ k (I b) (X l) := fun b => by
    refine T.existence_of_specialization_graded_lifts_homogeneous (hT b) ?_ fun i => ?_
    · rw [← map_one (Ideal.Quotient.mkₐ k (I b)), Ideal.Quotient.mkₐ_eq_mk, Ideal.Quotient.eq]
      exact Ideal.subset_span (Set.mem_insert _ _)
    · have h := DFunLike.congr_fun (aeval_unique (Ideal.Quotient.mkₐ k (I b))) (ρ i)
      refine h.symm.trans ?_
      rw [Ideal.Quotient.mkₐ_eq_mk, Ideal.Quotient.eq_zero_iff_mem]
      exact Ideal.subset_span (Set.mem_insert_of_mem _ ⟨i, rfl⟩)
  choose U hU using hU
  have hfin : ∀ b, ∃ (n : ℕ) (c g : Fin n → MvPolynomial (Fin (r + 1)) k ⧸ I b), ∑ i, c i * g i = 1 ∧
      ∀ i, ∃ Q : E.tree_truncation_data (Localization.Away (g i)),
        E.proj Q = T.map (IsScalarTower.toAlgHom k _ (Localization.Away (g i))) (U b) := fun b => by
    obtain ⟨s, hs, hQ⟩ := E.lift (U b)
    have h1 : (1 : MvPolynomial (Fin (r + 1)) k ⧸ I b) ∈ Ideal.span s := by
      rw [hs]
      exact Submodule.mem_top
    obtain ⟨n, c, g, hcg⟩ := Submodule.mem_span_set'.mp h1
    exact ⟨n, c, fun i => g i, by simpa [smul_eq_mul] using hcg, fun i => hQ _ (g i).2⟩
  choose n c g hcg Q hQ using hfin
  choose F hF using fun b i => finite_witness_valuation_tower T' (φ _ (Q b i))
  choose a ha using fun b i (w : Localization.Away (g b i)) => bounded_section_degree_bound (g b i) w
  choose T₀ hT₀ using fun b => finite_set_valuation_bound_via_mvp (Ideal.Quotient.mkₐ k (I b))
    (Ideal.Quotient.mkₐ_surjective k (I b))
    (Finset.univ.image (c b) ∪ Finset.univ.image (g b) ∪ Finset.univ.biUnion fun i => (F b i).image (a b i))
  refine ⟨Finset.univ.biUnion T₀, fun L _ _ O hO P => ?_⟩
  obtain ⟨j, x, hx⟩ := T.cover (E.proj P)
  obtain ⟨b, -, hb⟩ := Finset.exists_max_image Finset.univ (fun l => O.valuation (x l)) Finset.univ_nonempty
  have hxj : x j = 1 := (T.valuation_condition_equiv_invariance hx).1
  have hxb : x b ≠ 0 := by
    intro h0
    have h1 := hb j (Finset.mem_univ _)
    rw [h0, hxj, map_zero, map_one] at h1
    exact not_le.2 zero_lt_one h1
  set x' : Fin (r + 1) → L := (x b)⁻¹ • x with x_prime_def_2
  have hx' : T.solution_point_data (E.proj P) b x' := T.smul (hT b) hx (inv_mul_cancel₀ hxb)
  have h_x_in_o : ∀ l, x' l ∈ O := fun l => by
    rw [← O.valuation_le_one_iff, x_prime_def_2, Pi.smul_apply, smul_eq_mul, map_mul, map_inv₀, mul_comm]
    calc O.valuation (x l) * (O.valuation (x b))⁻¹ ≤ O.valuation (x b) * (O.valuation (x b))⁻¹ :=
          mul_le_mul_left (hb l (Finset.mem_univ _)) _
      _ = 1 := mul_inv_cancel₀ ((map_ne_zero _).2 hxb)
  have existence_of_differentiable_determinant_function : I b ≤ RingHom.ker (aeval x') := Ideal.span_le.2 fun q hq => by
    rcases hq with rfl | ⟨i, rfl⟩
    · rw [SetLike.mem_coe, RingHom.mem_ker, map_sub, aeval_X, map_one, (T.valuation_condition_equiv_invariance hx').1, sub_self]
    · exact RingHom.mem_ker.2 ((T.valuation_condition_equiv_invariance hx').2 i)
  let ψ : (MvPolynomial (Fin (r + 1)) k ⧸ I b) →ₐ[k] L := Ideal.Quotient.liftₐ (I b) (aeval x') fun q hq => existence_of_differentiable_determinant_function hq
  have hψ : ∀ l, ψ (Ideal.Quotient.mkₐ k (I b) (X l)) = x' l := fun l => by
    change aeval x' (X l) = x' l
    exact aeval_X x' l
  have hmem := hT₀ b L O (fun c' hc' => hO c' (Finset.mem_biUnion.2 ⟨b, Finset.mem_univ _, hc'⟩)) ψ
    fun l => by rw [hψ]; exact h_x_in_o l
  have c_choice_2 : ∀ i, ψ (c b i) ∈ O := fun i =>
    hmem _ (Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_image_of_mem _ (Finset.mem_univ _))))
  have integral_g_j : ∀ i, ψ (g b i) ∈ O := fun i =>
    hmem _ (Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_image_of_mem _ (Finset.mem_univ _))))
  have h_aeval_integral : ∀ i w, w ∈ F b i → ψ (a b i w) ∈ O := fun i w hw =>
    hmem _ (Finset.mem_union_right _ (Finset.mem_biUnion.2 ⟨i, Finset.mem_univ _, Finset.mem_image_of_mem _ hw⟩))
  obtain ⟨i, kernel_preservation_bounded_height_polynomials_and_eigenform_exi, mem_iunion_witness⟩ := unit_sum_implies_unit_coefficient O c_choice_2 integral_g_j (by simpa using congrArg ψ (hcg b))
  let ψ' : Localization.Away (g b i) →ₐ[k] L :=
    IsLocalization.Away.liftAlgHom (S := Localization.Away (g b i)) (g b i) (f := ψ) (isUnit_iff_ne_zero.2 kernel_preservation_bounded_height_polynomials_and_eigenform_exi)
  have hcomp : ∀ e, ψ' (algebraMap _ (Localization.Away (g b i)) e) = ψ e := fun e => by
    simp [ψ', IsLocalization.Away.lift_eq]
  obtain ⟨j', z, hj', hz, h_xj_in_o⟩ := hF b i L O ψ' fun w hw =>
    ha b i w L O ψ'.toRingHom (by simpa [hcomp] using h_aeval_integral i w hw) (by simpa [hcomp] using mem_iunion_witness)
  have h2 : T.solution_point_data (T.map ψ (U b)) b x' := by
    have h := T.divisibility_condition_sigma_equiv ψ (hU b)
    simp only [hψ] at h
    exact h
  have h_vf_bound : E.proj (E.map ψ' (Q b i)) = E.proj P := by
    rw [E.proj_map, hQ b i, T.map_map, show ψ'.comp (IsScalarTower.toAlgHom k _ (Localization.Away (g b i))) = ψ from
      AlgHom.ext fun e => hcomp e]
    exact T.ext h2 hx'
  obtain ⟨u, hu⟩ := (E.exact (P - E.map ψ' (Q b i))).1 (by rw [map_sub, h_vf_bound, sub_self])
  refine ⟨E.map ψ' (Q b i), Additive.toMul u, ?_, j', z, hj', by rw [hφ]; exact hz, h_xj_in_o⟩
  rw [ofMul_toMul, hu]
  abel

theorem unit_combination_valuation_bound {T : functor_structure ρ} {t : ℕ} (E : functor_with_localization_lift T t) {r' : ℕ} {ι' : Type}
    {ρ' : ι' → MvPolynomial (Fin (r' + 1)) k} (T' : functor_structure ρ')
    (φ : ∀ (R : Type) [CommRing R] [Algebra k R], E.tree_truncation_data R ≃+ T'.tree_truncation_data R)
    (hφ : ∀ (R S : Type) [CommRing R] [Algebra k R] [CommRing S] [Algebra k S] (f : R →ₐ[k] S) (P : E.tree_truncation_data R),
      φ S (E.map f P) = T'.map f (φ R P)) :
    ∃ T₀ : Finset k, ∀ (L : Type) [Field L] [Algebra k L] (O : ValuationSubring L),
      (∀ c ∈ T₀, algebraMap k L c ∈ O) → ∀ u : Fin t → Lˣ, (∀ i, (u i : L) ∈ O ∧ (u i : L)⁻¹ ∈ O) →
        ∃ j z, T'.good_parametrization_structure j ∧ T'.solution_point_data (φ L (E.normalized_weyl_element (.ofMul u))) j z ∧ ∀ l, z l ∈ O := by
  classical
  have hunit : ∀ i, IsUnit (algebraMap (MvPolynomial (Fin t) k) (Localization.Away (∏ i, X i : MvPolynomial (Fin t) k))
      (X i)) := fun i =>
    isUnit_of_dvd_unit (map_dvd _ (Finset.dvd_prod_of_mem _ (Finset.mem_univ i)))
      (IsLocalization.Away.algebraMap_isUnit _)
  obtain ⟨F, hF⟩ := finite_witness_valuation_tower T' (φ _ (E.normalized_weyl_element (.ofMul fun i => (hunit i).unit)))
  choose a ha using fun w : Localization.Away (∏ i, X i : MvPolynomial (Fin t) k) => bounded_section_degree_bound (∏ i, X i : MvPolynomial (Fin t) k) w
  obtain ⟨T₀, hT₀⟩ := finite_set_valuation_bound_via_mvp (AlgHom.id k (MvPolynomial (Fin t) k)) Function.surjective_id
    (F.image a)
  refine ⟨T₀, fun L _ _ O hO u hu => ?_⟩
  let h_iso_2 : MvPolynomial (Fin t) k →ₐ[k] L := aeval fun i => (u i : L)
  have hp : h_iso_2 (∏ i, X i : MvPolynomial (Fin t) k) = ∏ i, (u i : L) := by simp [h_iso_2]
  have hp0 : IsUnit (h_iso_2 (∏ i, X i : MvPolynomial (Fin t) k)) := by
    rw [hp]
    exact isUnit_iff_ne_zero.2 (Finset.prod_ne_zero_iff.2 fun i _ => (u i).ne_zero)
  let ψ : Localization.Away (∏ i, X i : MvPolynomial (Fin t) k) →ₐ[k] L :=
    IsLocalization.Away.liftAlgHom (S := Localization.Away (∏ i, X i : MvPolynomial (Fin t) k))
      (∏ i, X i : MvPolynomial (Fin t) k) (f := h_iso_2) hp0
  have hcomp : ∀ e, ψ (algebraMap _ (Localization.Away (∏ i, X i : MvPolynomial (Fin t) k)) e) = h_iso_2 e := fun e => by
    simp [ψ, IsLocalization.Away.lift_eq]
  have hmem := hT₀ L O hO h_iso_2 fun i => by simpa [h_iso_2] using (hu i).1
  have h_inv_in_ring_2 : (ψ (algebraMap _ (Localization.Away (∏ i, X i : MvPolynomial (Fin t) k)) (∏ i, X i : MvPolynomial (Fin t) k)))⁻¹ ∈ O := by
    rw [hcomp, hp, ← Finset.prod_inv_distrib]
    exact prod_mem fun i _ => (hu i).2
  obtain ⟨j, z, hj, hz, h_xj_in_o⟩ := hF L O ψ fun w hw =>
    ha w L O ψ.toRingHom (by simpa [hcomp] using hmem _ (Finset.mem_image_of_mem _ hw)) (by simpa using h_inv_in_ring_2)
  have h_g_d_c : E.map ψ (E.normalized_weyl_element (.ofMul fun i => (hunit i).unit)) = E.normalized_weyl_element (.ofMul u) := by
    rw [E.functor_lift]
    congr 2
    funext i
    apply Units.ext
    simp [hcomp, h_iso_2]
  refine ⟨j, z, hj, ?_, h_xj_in_o⟩
  rw [← h_g_d_c, hφ]
  exact hz

end valuation_localization_tower
end valuation_height_bounds_3.derivation_height_main
