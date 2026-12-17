module
public import Proofs.projective_aeval_jacobian
public import Proofs.derivation_height_bounds
public import Proofs.valuation_extension_preservation
public import Proofs.kaehler_differential_rank
public import Proofs.kahler_zero_locus_infinite

@[expose] public section

noncomputable section
namespace valuation_height_bounds_4.derivation_height_main
open NumberField Module MvPolynomial

namespace nondegeneracy_and_valuation_extension
variable {k : Type} [Field k] {r : ℕ} {ι ι' : Type} {ρ : ι → MvPolynomial (Fin (r + 1)) k}
  {σ : ι' → MvPolynomial (Fin (r + 1)) k} {ω : gluing_data_structure_derivation_height_main ρ}

theorem existence_of_infinite_additive_subgroup [CharZero k] (main_bound_applied : tensor_product_transcendence_degree) (hρ : aeval_scaling_coefficients ρ)
    (hσ : aeval_scaling_coefficients σ) (G : ω.group_structure_data) (hω : ω.derivation_vanishing_property_good_points_derivations) {E : Type} [Field E] [IsAlgClosed E] [Algebra k E]
    {z : Fin (r + 1) → E} {P : G.pointed_stalk_hom E} (hP : P.compatibility_condition_extension_data_boundedness z) (hs : (flatness_restrict ω σ).schneider_transcendence_height z) :
    ∃ H : AddSubgroup (G.pointed_stalk_hom E), Infinite H ∧ ∀ b ∈ H, (P + b).is_pull_family σ := by
  classical
  obtain ⟨o, K, _, _, ξ, hΛ, h_cross_block, h_inr_eq_one, hadj, sigma_left_inverse, hspec, hpos, hrank⟩ := hs
  letI : Algebra k K := ((algebraMap E K).comp (algebraMap k E)).toAlgebra
  haveI : IsScalarTower k E K := IsScalarTower.of_algebraMap_eq fun _ => rfl
  have hξ : ω.base_point_condition o ξ :=
    ⟨hΛ, h_inr_eq_one, fun i => by simpa [aeval_map_algebraMap] using sigma_left_inverse (Sum.inl i)⟩
  obtain ⟨Ξ, h_stabilizer_3⟩ : ∃ Ξ : G.pointed_stalk_hom K, Ξ.compatibility_condition_extension_data_boundedness ξ :=
    gluing_data_structure_derivation_height_main.pointed_stalk_hom.common_zero_gives_projective_point (ω := ω) hρ hξ.2.2 ⟨o, hΛ, by rw [h_inr_eq_one]; exact one_ne_zero⟩
  have hsub := main_bound_applied k r ι ρ hρ ω G hω E K o ξ Ξ hξ h_stabilizer_3 hadj (kaehler_differential_rank_condition_nondegeneracy_and_valuation_extension hω hξ hadj hpos hrank)
  have hP1 : P.compatibility_condition_extension_data_boundedness fun l => z l / z o := by
    convert hP.smul (inv_ne_zero h_cross_block) using 1
    funext l
    simp [div_eq_inv_mul]
  have structure_equiv : Ξ.structure_equivalence_under_substitution E P :=
    (gluing_data_structure_derivation_height_main.pointed_stalk_hom.base_change_iff_aeval_vanishing h_stabilizer_3 hP1 h_inr_eq_one (div_self h_cross_block)).2 fun q hq => hspec q hq
  let H : AddSubgroup (G.pointed_stalk_hom E) :=
    { carrier := {b | Ξ.structure_equivalence_under_substitution E (P + b)}
      zero_mem' := by
        simp only [Set.mem_setOf_eq, add_zero]
        exact structure_equiv
      add_mem' := by
        intro a b ha hb
        simp only [Set.mem_setOf_eq] at ha hb ⊢
        have := hsub (P + a) P (P + b) ha structure_equiv hb
        rwa [show P + a - P + (P + b) = P + (a + b) by abel] at this
      neg_mem' := by
        intro a ha
        simp only [Set.mem_setOf_eq] at ha ⊢
        have := hsub P (P + a) P structure_equiv ha structure_equiv
        rwa [show P - (P + a) + P = P + -a by abel] at this }
  refine ⟨H, ?_, fun b hb => ?_⟩
  ·
    have hS := zero_locus_infinite (E := E) hadj hpos
    set S := zeroLocus E (RingHom.ker (aeval ξ : MvPolynomial (Fin (r + 1)) E →ₐ[E] K)) with h_s_def_3
    have hmem : ∀ x ∈ S, ∀ q : MvPolynomial (Fin (r + 1)) E, aeval ξ q = 0 → aeval x q = 0 :=
      fun x hx q hq => hx q (RingHom.mem_ker.2 hq)
    have hex : ∀ x ∈ S, ∃ p : G.pointed_stalk_hom E, p.compatibility_condition_extension_data_boundedness x ∧ Ξ.structure_equivalence_under_substitution E p ∧ x o = 1 := by
      intro x hx
      have hxo : x o = 1 := by
        have := hmem x hx (X o - 1) (by simp [h_inr_eq_one])
        simpa [sub_eq_zero] using this
      obtain ⟨p, hp⟩ : ∃ p : G.pointed_stalk_hom E, p.compatibility_condition_extension_data_boundedness x :=
        gluing_data_structure_derivation_height_main.pointed_stalk_hom.common_zero_gives_projective_point (ω := ω) hρ (fun i => by
          have := hmem x hx _ (sigma_left_inverse (Sum.inl i))
          simpa [aeval_map_algebraMap] using this) ⟨o, hΛ, by rw [hxo]; exact one_ne_zero⟩
      exact ⟨p, hp, (gluing_data_structure_derivation_height_main.pointed_stalk_hom.base_change_iff_aeval_vanishing h_stabilizer_3 hp h_inr_eq_one hxo).2 (hmem x hx), hxo⟩
    choose! pt existence_special_eigenvector using hex
    have hinj : Set.InjOn pt S := by
      intro x hx y hy hxy
      obtain ⟨hpx, -, hxo⟩ := existence_special_eigenvector x hx
      obtain ⟨hpy, -, hyo⟩ := existence_special_eigenvector y hy
      rw [hxy] at hpx
      obtain ⟨u, -, hu⟩ := hpx.kernel_eq_image_pi_smul hpy
      have hu1 : u = 1 := by simpa [hxo, hyo] using (congrFun hu o).symm
      simpa [hu1] using hu.symm
    have h_sum_elim_mem : ∀ x ∈ S, pt x - P ∈ H := fun x hx => by
      have h := (existence_special_eigenvector x hx).2.1
      rw [show pt x = P + (pt x - P) by abel] at h
      exact h
    haveI : Infinite S := hS.to_subtype
    exact Infinite.of_injective (fun x : S => (⟨pt x - P, h_sum_elim_mem x x.2⟩ : H)) fun x y hxy =>
      Subtype.ext (hinj x.2 y.2 (by simpa using congrArg Subtype.val hxy))
  ·
    have h_aeval_zero_12 : ∀ i, aeval Ξ.1.rep (σ i) = 0 :=
      (h_stabilizer_3.membership_iff_range_subset hσ).2 fun i => by simpa [aeval_map_algebraMap] using sigma_left_inverse (Sum.inr i)
    have hb' : Ξ.structure_equivalence_under_substitution E (P + b) := hb
    intro i
    obtain ⟨e, he⟩ := hσ i
    have := hb' (map (algebraMap k E) (σ i)) e (he.map _) (by rw [aeval_map_algebraMap]; exact h_aeval_zero_12 i)
    rwa [aeval_map_algebraMap] at this

theorem non_degenerate_preserved_under_algebra_map (hρ : aeval_scaling_coefficients ρ) (hσ : aeval_scaling_coefficients σ) (G : ω.group_structure_data) {L L' : Type} [Field L] [Field L']
    [Algebra k L] [Algebra k L'] (f : L →ₐ[k] L') {Q : G.pointed_stalk_hom L} (h : Q.is_pull_family σ) : (G.map hρ f Q).is_pull_family σ := by
  have hQ := gluing_data_structure_derivation_height_main.pointed_stalk_hom.representative_satisfies_representative_relation Q
  refine ((G.base_change_map_ideal_hom_spec hρ f hQ).membership_iff_range_subset hσ).2 fun i => ?_
  rw [← MvPolynomial.comp_aeval_apply, (hQ.membership_iff_range_subset hσ).1 h i, map_zero]

end nondegeneracy_and_valuation_extension

open nondegeneracy_and_valuation_extension in
theorem conditional_implication_from_triple_closure_derivation_height_main_3 : nondegeneracy_and_valuation_extension := by
  intro main_bound_applied A B hoff g k _ _ θ r ι ι' _ _ ρ hρ ω G hω nonvanishing_persists_on_closed_ball_valuation_transfer_conjugat hsize σ hσ hcard bounded_dependence_10 F E _ _ _ _ _ _ _ _ z P hP h_stabilizer_comap
  have h_z_bounded : ∀ i, aeval (fun l => algebraMap F E (z l)) (Sum.elim ρ σ i) = 0 := by
    rintro (i | i)
    · exact hP.system_aeval_vanishing hρ i
    · exact (hP.membership_iff_range_subset hσ).1 h_stabilizer_comap i
  have hz : ∀ i, aeval z (Sum.elim ρ σ i) = 0 := fun i => by
    have := h_z_bounded i
    rw [show (fun l => algebraMap F E (z l)) = algebraMap F E ∘ z from rfl, aeval_algebraMap_apply] at this
    exact (map_eq_zero_iff _ (algebraMap F E).injective).1 this
  obtain ⟨o, hΛ, ho⟩ := hP.representative_satisfies_nonvanishing_condition
  have h_cross_block : z o ≠ 0 := fun h => ho (by simp [h])
  have hint : has_empty_index ω.Λ z := ⟨o, hΛ, h_cross_block⟩
  by_cases hs : (flatness_restrict ω σ).schneider_transcendence_height fun l => algebraMap F (AlgebraicClosure F) (z l)
  · left
    set z' : Fin (r + 1) → AlgebraicClosure F := fun l => algebraMap F (AlgebraicClosure F) (z l)
    have hz' : ∀ i, aeval z' (ρ i) = 0 := fun i => by
      rw [show z' = algebraMap F (AlgebraicClosure F) ∘ z from rfl, aeval_algebraMap_apply]
      exact (map_eq_zero_iff _ (algebraMap F (AlgebraicClosure F)).injective).2 (hz (Sum.inl i))
    obtain ⟨P', hP'⟩ : ∃ P' : G.pointed_stalk_hom (AlgebraicClosure F), P'.compatibility_condition_extension_data_boundedness z' :=
      gluing_data_structure_derivation_height_main.pointed_stalk_hom.common_zero_gives_projective_point (ω := ω) hρ hz' ⟨o, hΛ, (map_ne_zero _).2 h_cross_block⟩
    obtain ⟨H', h_subgroup_exists_2, h_subgroup_2⟩ := existence_of_infinite_additive_subgroup main_bound_applied hρ hσ G hω hP' hs
    let f : AlgebraicClosure F →ₐ[k] E := (IsAlgClosure.equiv F (AlgebraicClosure F) E : _ →ₐ[F] E).restrictScalars k
    have hPf : G.map hρ f P' = P := by
      refine gluing_data_structure_derivation_height_main.pointed_stalk_hom.compatibility_condition_extension_data_boundedness.ext (G.base_change_map_ideal_hom_spec hρ f hP') ?_
      convert hP using 2 with l
      simp [f, z']
    refine ⟨H'.map (G.map hρ f), ?_, fun b hb => ?_⟩
    · haveI := h_subgroup_exists_2
      exact Infinite.of_injective (AddSubgroup.equivMapOfInjective H' _ (G.exp_map_injective hρ f))
        (AddSubgroup.equivMapOfInjective H' _ (G.exp_map_injective hρ f)).injective
    · obtain ⟨b', hb', rfl⟩ := AddSubgroup.mem_map.1 hb
      rw [← hPf, ← map_add]
      exact non_degenerate_preserved_under_algebra_map hρ hσ G f (h_subgroup_2 b' hb')
  · right
    exact hoff g k θ r (ι ⊕ ι') (Sum.elim ρ σ) (property_closed_under_sum_elim hρ hσ) (flatness_restrict ω σ)
      (extend_preserves_nondegeneracy_and_valuation_extension_3 σ hω) (extend_preserves_nondegeneracy_and_valuation_extension_4 σ nonvanishing_persists_on_closed_ball_valuation_transfer_conjugat) (extend_with_card_bound hsize hcard bounded_dependence_10) F z hz hint hs

end valuation_height_bounds_4.derivation_height_main
