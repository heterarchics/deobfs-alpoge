module
public import Proofs.derivation_height_basis
public import Proofs.specialization_transcendence
public import Proofs.homogeneous_poly_vanishing
public import Proofs.homogeneous_aeval_vanishing
public import Proofs.minpoly_adjoin_transfer
public import Proofs.derivation_extension_3
public import Proofs.algebraic_dependence_pairs

@[expose] public section

noncomputable section
namespace valuation_height_bounds_3.derivation_height_main
open MvPolynomial

namespace derivation_extension_and_dependence

theorem aeval_ring_hom_commute_hahn_series_coefficients_and_embeddings {σ R A B : Type} [CommSemiring R] [CommSemiring A] [CommSemiring B]
    [Algebra R A] [Algebra R B] (f : A →ₐ[R] B) (x : σ → A) (p : MvPolynomial σ R) :
    aeval (fun l => f (x l)) p = f (aeval x p) := by
  rw [← AlgHom.comp_apply, comp_aeval]

theorem aeval_homogeneous_scaling_valuation_subring_evaluation_bounds {R T σ : Type} [CommSemiring R] [CommSemiring T] [Algebra R T]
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

variable (S : number_field_setup)

theorem good_basis_structure_nonempty (hC : divisibility_closure_condition) (last_witness : polynomial_map_valuation) {K : Type} [Field K] [Algebra S.k K]
    {o : Fin (S.r + 1)} {ξ : Fin (S.r + 1) → K} (hgen : S.ω.good_point_condition_good_points_derivations o ξ) :
    Nonempty (S.ω.good_basis_structure_derivation_height_main o ξ) := by
  classical
  obtain ⟨opaque_X_property_from_group_data, hadj, cubic_diophantine_bound_for_helper_fn⟩ := hgen
  let Ω := AlgebraicClosure K
  let j : S.E →ₐ[S.k] Ω := IsAlgClosed.lift
  letI : Algebra S.E Ω := j.toRingHom.toAlgebra
  haveI : IsScalarTower S.k S.E Ω := IsScalarTower.of_algebraMap_eq fun c => (j.commutes c).symm
  let K₁ : IntermediateField S.E Ω := IntermediateField.adjoin S.E (Set.range fun l => algebraMap K Ω (ξ l))
  have hmem : ∀ t : K, algebraMap K Ω t ∈ K₁ := by
    intro t
    have ht : t ∈ IntermediateField.adjoin S.k (Set.range ξ) := hadj ▸ IntermediateField.mem_top
    have h1 : algebraMap K Ω t ∈ (IntermediateField.adjoin S.k (Set.range ξ)).map
        (IsScalarTower.toAlgHom S.k K Ω) := ⟨t, ht, rfl⟩
    rw [IntermediateField.adjoin_map] at h1
    have hle : IntermediateField.adjoin S.k (⇑(IsScalarTower.toAlgHom S.k K Ω) '' Set.range ξ) ≤
        K₁.restrictScalars S.k := by
      rw [IntermediateField.adjoin_le_iff]
      rintro _ ⟨_, ⟨l, rfl⟩, rfl⟩
      exact IntermediateField.subset_adjoin S.E _ ⟨l, rfl⟩
    exact hle h1
  let ι : K →ₐ[S.k] K₁ :=
    { toFun := fun t => ⟨algebraMap K Ω t, hmem t⟩
      map_one' := Subtype.ext (map_one _)
      map_mul' := fun a b => Subtype.ext (map_mul _ a b)
      map_zero' := Subtype.ext (map_zero _)
      map_add' := fun a b => Subtype.ext (map_add _ a b)
      commutes' := fun c => Subtype.ext (by
        change algebraMap K Ω (algebraMap S.k K c) = algebraMap S.k Ω c
        rw [← IsScalarTower.algebraMap_apply]) }
  have h_val_bound_8 : S.ω.base_point_condition o fun l => ι (ξ l) :=
    ⟨opaque_X_property_from_group_data.1, show ι (ξ o) = 1 by rw [opaque_X_property_from_group_data.2.1, map_one], fun i => by rw [aeval_ring_hom_commute_hahn_series_coefficients_and_embeddings, opaque_X_property_from_group_data.2.2 i, map_zero]⟩
  obtain ⟨P, hP⟩ : ∃ P : S.G.pointed_stalk_hom K₁, P.compatibility_condition_extension_data_boundedness fun l => ι (ξ l) :=
    gluing_data_structure_derivation_height_main.pointed_stalk_hom.common_zero_gives_projective_point S.homogeneous h_val_bound_8.2.2 ⟨o, opaque_X_property_from_group_data.1, by rw [h_val_bound_8.2.1]; exact one_ne_zero⟩
  have h_integral_mod_ideal : S.is_denominator P := by
    refine ⟨o, _, h_val_bound_8, hP, ?_⟩
    apply IntermediateField.lift_injective
    rw [IntermediateField.lift_adjoin, IntermediateField.lift_top, ← Set.range_comp]
    rfl
  have hk : ∀ (q : MvPolynomial (Fin (S.r + 1)) S.k) (m : ℕ), q.IsHomogeneous m → aeval P.1.rep q = 0 →
      ∀ p : S.G.pointed_stalk_hom S.E, aeval p.1.rep q = 0 := by
    intro q m hq h0 p
    obtain ⟨u, hu, hx⟩ := gluing_data_structure_derivation_height_main.pointed_stalk_hom.compatibility_condition_extension_data_boundedness.kernel_eq_image_pi_smul hP (gluing_data_structure_derivation_height_main.pointed_stalk_hom.representative_satisfies_representative_relation P)
    rw [hx, aeval_homogeneous_scaling_valuation_subring_evaluation_bounds hq, mul_eq_zero, or_iff_right (pow_ne_zero _ hu), aeval_ring_hom_commute_hahn_series_coefficients_and_embeddings,
      map_eq_zero_iff ι ι.toRingHom.injective] at h0
    exact cubic_diophantine_bound_for_helper_fn S.E p q m hq h0
  obtain ⟨H, hH, l_prime_exists⟩ := galois_stable_subgroup S hC hk
  have hstab : ∀ τ : S.E ≃ₐ[S.k] S.E, ∀ p ∈ S.lifted_data_construction P, S.base_tag_true τ p ∈ S.lifted_data_construction P := by
    rw [hH]
    exact l_prime_exists
  have halg : ∀ c : K, IsAlgebraic S.k c → c ∈ Set.range (algebraMap S.k K) :=
    fun c hc => adjoin_membership_in_base_field S hstab ι opaque_X_property_from_group_data hadj hP hc
  have h_section_bundle_quotient_2 : S.structure_equivalence_section_bundle_quotient P P := by
    refine last_witness S K₁ K₁ P P h_integral_mod_ideal fun q e hq h0 => ?_
    refine (S.equivalence_iff P P).2 (fun _ _ _ h => h) q e hq fun p hp => h0 p ?_
    rw [SetLike.mem_coe, S.mem_iff_shift]
    intro p' hp'
    rw [hH] at hp hp' ⊢
    exact H.add_mem hp' hp
  obtain ⟨n, D, e, he, complex_sign_to_zmod2, group_morphism_eq_of_hom_eq⟩ := derivation_basis_existence S h_section_bundle_quotient_2 ι opaque_X_property_from_group_data hadj hP halg
  refine ⟨⟨opaque_X_property_from_group_data, hadj, n, D, e, he, complex_sign_to_zmod2, ?_⟩⟩
  intro b hb i l
  by_cases tail_in_ball : ξ b = 0
  · rw [tail_in_ball, div_zero, map_zero]
    exact Subalgebra.zero_mem _
  obtain ⟨D', hD'⟩ := group_morphism_eq_of_hom_eq i
  have h_tuple_eq_2 : S.derivation_component D' P = fun a => algebraMap S.E K₁ (algebraMap S.k S.E (e i a)) := by
    funext a
    have h1 := congrArg ι (complex_sign_to_zmod2 i a)
    rw [AlgHom.commutes, IsScalarTower.algebraMap_apply S.k S.E K₁] at h1
    rw [← h1]
    change S.G.submodule_2 S.homogeneous a (D'.restrictScalars S.k) P = _
    rw [gluing_data_structure_derivation_height_main.group_structure_data.p_map_decomposition S.G S.homogeneous a _ hP h_val_bound_8]
    simp only [gluing_data_structure_derivation_height_main.gen_element_of_index_schanuel_main_existence, map_sum, map_mul, aeval_ring_hom_commute_hahn_series_coefficients_and_embeddings, Derivation.coe_restrictScalars, hD']
  have residue_map_compat : ι (ξ b) ≠ 0 := (map_ne_zero ι).2 tail_in_ball
  have hreg := derivation_of_quotient_in_adjoin S h_integral_mod_ideal H hH D' _ h_tuple_eq_2 hP hb residue_map_compat l
  simp only [← map_div₀, hD'] at hreg
  exact adjoin_transfer_algebraic_closure ι halg (fun j => ξ j / ξ b) hreg

end derivation_extension_and_dependence

theorem main_implication_chain_1_alias : derivation_extension_and_dependence := by
  intro hC last_witness k _ _ r ι ρ hρ ω G homogeneous_submodule_as_span nonvanishing_persists_on_closed_ball_valuation_transfer_conjugat K _ _ o ξ hgen
  exact derivation_extension_and_dependence.good_basis_structure_nonempty
    { k := k, r := r, ι := ι, ρ := ρ, homogeneous := hρ, ω := ω, G := G, spanning := homogeneous_submodule_as_span, closed := nonvanishing_persists_on_closed_ball_valuation_transfer_conjugat,
      E := AlgebraicClosure k } hC last_witness hgen

end valuation_height_bounds_3.derivation_height_main
