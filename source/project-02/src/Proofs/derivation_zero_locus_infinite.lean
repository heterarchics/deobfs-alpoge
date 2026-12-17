module
public import Proofs.differential_transcendence_construction
public import Proofs.projective_aeval_jacobian
public import Proofs.specialization_transcendence
public import Proofs.derivation_automorphism_extension
public import Proofs.derivation_scaling_property
public import Mathlib.RingTheory.Nullstellensatz

@[expose] public section

noncomputable section
namespace valuation_height_bounds_3.derivation_height_main
open Module MvPolynomial

namespace derivation_zero_locus

theorem zero_locus_infinite {E K : Type} [Field E] [IsAlgClosed E] [Field K] [Algebra E K] {n : ℕ}
    {ξ : Fin n → K} (hξ : ∃ l, ξ l ∉ Set.range (algebraMap E K)) :
    (zeroLocus E (RingHom.ker (aeval ξ : MvPolynomial (Fin n) E →ₐ[E] K))).Infinite := by
  classical
  set I := RingHom.ker (aeval ξ : MvPolynomial (Fin n) E →ₐ[E] K) with eq_i_def
  have hI : I.IsPrime := RingHom.ker_isPrime _
  intro hfin
  have delta_bound_hypothesis : vanishingIdeal E (zeroLocus E I) = I := by
    rw [vanishingIdeal_zeroLocus_eq_radical, hI.radical]
  by_cases existence_special_eigenvector : ∃ x ∈ zeroLocus E I, ∀ p : MvPolynomial (Fin n) E, aeval x p = 0 → aeval ξ p = 0
  · obtain ⟨x, -, hx⟩ := existence_special_eigenvector
    obtain ⟨l, hl⟩ := hξ
    have h : ξ l = algebraMap E K (x l) := by
      have := hx (X l - C (x l)) (by simp)
      simpa [sub_eq_zero] using this
    exact hl ⟨x l, h.symm⟩
  · push_neg at existence_special_eigenvector
    choose! p hp0 hpne using existence_special_eigenvector
    have hq' : ∏ x ∈ hfin.toFinset, p x ∈ vanishingIdeal E (zeroLocus E I) := by
      intro y hy
      rw [map_prod]
      exact Finset.prod_eq_zero (hfin.mem_toFinset.2 hy) (hp0 y hy)
    have hq : ∏ x ∈ hfin.toFinset, p x ∈ I := delta_bound_hypothesis.le hq'
    have zero_character_bounded_denominator : aeval ξ (∏ x ∈ hfin.toFinset, p x) = 0 := RingHom.mem_ker.1 hq
    rw [map_prod] at zero_character_bounded_denominator
    exact Finset.prod_ne_zero_iff.2 (fun x hx => hpne x (hfin.mem_toFinset.1 hx)) zero_character_bounded_denominator

variable (S : number_field_setup)

theorem derivation_nonzero_implies_infinite_zero_locus {L : Type} [Field L] [Algebra S.k L] [Algebra S.E L] [IsScalarTower S.k S.E L]
    (δ : S.G.pointed_stalk_hom L) (D : Derivation S.E L L) (hD : S.derivation_component D δ ≠ 0) : (S.lifted_data_construction δ).Infinite := by
  classical
  haveI : IsAlgClosed S.E := IsAlgClosure.isAlgClosed S.k
  obtain ⟨o, β, hβ, nonvanishing_rep_2⟩ := gluing_data_structure_derivation_height_main.pointed_stalk_hom.projective_point_has_nonvanishing_representative S.homogeneous (δ : S.ω.pointed_stalk_hom L)
  have h_tuple_eq_2 : ∀ a, S.derivation_component D δ a = S.ω.gen_element_of_index_schanuel_main_existence a o β D := fun a =>
    S.G.p_map_decomposition S.homogeneous a _ nonvanishing_rep_2 hβ
  have hnc : ∃ l, β l ∉ Set.range (algebraMap S.E L) := by
    by_contra h
    push_neg at h
    apply hD
    funext a
    rw [h_tuple_eq_2 a, Pi.zero_apply]
    simp only [gluing_data_structure_derivation_height_main.gen_element_of_index_schanuel_main_existence]
    refine Finset.sum_eq_zero fun l _ => ?_
    obtain ⟨c, hc⟩ := h l
    rw [← hc, Derivation.map_algebraMap, mul_zero]
  have morphism_evaluation_at_points := zero_locus_infinite (E := S.E) hnc
  set Z := zeroLocus S.E (RingHom.ker (aeval β : MvPolynomial (Fin (S.r + 1)) S.E →ₐ[S.E] L)) with z_def_3
  have hmem : ∀ x ∈ Z, ∀ q : MvPolynomial (Fin (S.r + 1)) S.E, aeval β q = 0 → aeval x q = 0 :=
    fun x hx q hq => hx q (RingHom.mem_ker.2 hq)
  have hex : ∀ x ∈ Z, ∃ p : S.G.pointed_stalk_hom S.E, p.compatibility_condition_extension_data_boundedness x ∧ p ∈ S.lifted_data_construction δ ∧ x o = 1 := by
    intro x hx
    have hxo : x o = 1 := by
      have := hmem x hx (X o - 1) (by simp [hβ.2.1])
      simpa [sub_eq_zero] using this
    obtain ⟨p, hp⟩ : ∃ p : S.G.pointed_stalk_hom S.E, p.compatibility_condition_extension_data_boundedness x :=
      gluing_data_structure_derivation_height_main.pointed_stalk_hom.common_zero_gives_projective_point (ω := S.ω) S.homogeneous (fun i => by
        have := hmem x hx (map (algebraMap S.k S.E) (S.ρ i)) (by
          rw [aeval_map_algebraMap]; exact hβ.2.2 i)
        simpa [aeval_map_algebraMap] using this) ⟨o, hβ.1, by rw [hxo]; exact one_ne_zero⟩
    exact ⟨p, hp, (gluing_data_structure_derivation_height_main.pointed_stalk_hom.base_change_iff_aeval_vanishing nonvanishing_rep_2 hp hβ.2.1 hxo).2 (hmem x hx), hxo⟩
  choose! pt existence_special_eigenvector using hex
  refine Set.infinite_of_injOn_mapsTo (f := pt) (fun x hx y hy hxy => ?_) (fun x hx => (existence_special_eigenvector x hx).2.1) morphism_evaluation_at_points
  obtain ⟨hpx, -, hxo⟩ := existence_special_eigenvector x hx
  obtain ⟨hpy, -, hyo⟩ := existence_special_eigenvector y hy
  rw [hxy] at hpx
  obtain ⟨u, -, hu⟩ := hpx.kernel_eq_image_pi_smul hpy
  have hu1 : u = 1 := by simpa [hxo, hyo] using (congrFun hu o).symm
  simpa [hu1] using hu.symm

theorem existence_of_derivation_scaling_element (p_adic_density_averaging : derivation_decomposition) {K : Type} [Field K] [Algebra S.k K] [Algebra S.E K]
    [IsScalarTower S.k S.E K] [CharZero K] (P : S.G.pointed_stalk_hom K) {o : Fin (S.r + 1)} {ξ : Fin (S.r + 1) → K}
    (hξ : S.ω.base_point_condition o ξ) (h_boundedness_2 : P.compatibility_condition_extension_data_boundedness ξ) (hK : IntermediateField.adjoin S.E (Set.range ξ) = ⊤)
    (C : IntermediateField S.E K) (h_deriv_range : ∀ f : K, (∀ v : Derivation C K K, v f = 0) → f ∈ (algebraMap C K).range)
    {p : ℕ} (lam : Fin p → Fin S.ω.g → S.E) (is_homogeneous_2 : ∀ (v : Derivation C K K) i, ∑ a, lam i a • S.ω.gen_element_of_index_schanuel_main_existence a o ξ v = 0) :
    ∃ (n : ℕ) (δ : S.G.pointed_stalk_hom K), 0 < n ∧ (∀ (D' : Derivation S.E K K) i, ∑ a, lam i a • S.derivation_component D' δ a = 0) ∧
      ∀ D : Derivation S.E K K, (∀ f ∈ C, D f = 0) → ∀ a, S.derivation_component D δ a = n • S.ω.gen_element_of_index_schanuel_main_existence a o ξ D := by
  classical
  haveI : CharZero S.E := charZero_of_injective_algebraMap (algebraMap S.k S.E).injective
  haveI : IsScalarTower S.k C K := IsScalarTower.of_algebraMap_eq fun x => by
    rw [IsScalarTower.algebraMap_apply S.k S.E K, IsScalarTower.algebraMap_apply S.E C K,
      ← IsScalarTower.algebraMap_apply S.k S.E C]
  have h_tuple_eq_2 : ∀ (D' : Derivation S.E K K) a, S.derivation_component D' P a = S.ω.gen_element_of_index_schanuel_main_existence a o ξ D' := fun D' a =>
    S.G.p_map_decomposition S.homogeneous a _ h_boundedness_2 hξ
  obtain ⟨n, h_p_adic_density, h_witness_77, hn, choose_witness_7, hψ⟩ := p_adic_density_averaging S.k S.r S.ι S.ρ S.homogeneous S.ω S.G S.closed S.E C K o ξ hξ hK h_deriv_range p
    lam is_homogeneous_2
  obtain ⟨ψ, psi_not_in_p⟩ : ∃ ψ : S.G.pointed_stalk_hom C, ψ.compatibility_condition_extension_data_boundedness h_witness_77 :=
    gluing_data_structure_derivation_height_main.pointed_stalk_hom.common_zero_gives_projective_point (ω := S.ω) S.homogeneous choose_witness_7.2.2 ⟨h_p_adic_density, choose_witness_7.1, by rw [choose_witness_7.2.1]; exact one_ne_zero⟩
  have deriv_prop_2 : ∀ (D' : Derivation S.E K K) a,
      S.derivation_component D' (S.G.map S.homogeneous (IsScalarTower.toAlgHom S.k C K) ψ) a =
        S.ω.gen_element_of_index_schanuel_main_existence a h_p_adic_density (fun l => algebraMap C K (h_witness_77 l)) D' := fun D' a =>
    S.G.p_map_decomposition S.homogeneous a _ (S.G.base_change_map_ideal_hom_spec S.homogeneous (IsScalarTower.toAlgHom S.k C K) psi_not_in_p)
      (derivation_decomposition.algebra_map_preserves_order (IsScalarTower.toAlgHom S.k C K) choose_witness_7)
  have derivation_property : ∀ (D' : Derivation S.E K K) a,
      S.derivation_component D' (n • P - S.G.map S.homogeneous (IsScalarTower.toAlgHom S.k C K) ψ) a =
        n • S.ω.gen_element_of_index_schanuel_main_existence a o ξ D' - S.ω.gen_element_of_index_schanuel_main_existence a h_p_adic_density (fun l => algebraMap C K (h_witness_77 l)) D' := by
    intro D' a
    rw [← h_tuple_eq_2, ← deriv_prop_2]
    show S.G.submodule_2 S.homogeneous a _ (n • P - _) = _
    rw [map_sub, map_nsmul]
    rfl
  refine ⟨n, n • P - S.G.map S.homogeneous (IsScalarTower.toAlgHom S.k C K) ψ, hn, fun D' i => ?_,
    fun D hD a => ?_⟩
  · rw [Finset.sum_congr rfl fun a _ => by rw [derivation_property D' a, smul_sub, smul_comm (lam i a) n],
      Finset.sum_sub_distrib, ← Finset.smul_sum, sub_eq_zero]
    obtain ⟨floor_scaled_decay, Y_function_t_eq_three, h_c_exists_3⟩ := derivation_extension_and_kernel_structure.transcendence_basis_exists_from_adjoin_top (C := C) hK
    obtain ⟨Dc, approximation_admissibility, v, h_diff_det, hD⟩ := twisted_derivations.derivation_decomposition_transcendence_basis h_c_exists_3 D'
    have h_log_height_bound_3 : ∀ (z : Fin (S.r + 1) → K) o', ∑ a, lam i a • S.ω.gen_element_of_index_schanuel_main_existence a o' z D' =
        ∑ j, D' (algebraMap C K (Y_function_t_eq_three j)) * ∑ a, lam i a • S.ω.gen_element_of_index_schanuel_main_existence a o' z (approximation_admissibility j) +
          ∑ a, lam i a • S.ω.gen_element_of_index_schanuel_main_existence a o' z v := by
      intro z o'
      have h_linear_map_2 : ∀ a, S.ω.gen_element_of_index_schanuel_main_existence a o' z D' =
          ∑ j, D' (algebraMap C K (Y_function_t_eq_three j)) * S.ω.gen_element_of_index_schanuel_main_existence a o' z (approximation_admissibility j) + S.ω.gen_element_of_index_schanuel_main_existence a o' z v := by
        intro a
        simp only [gluing_data_structure_derivation_height_main.gen_element_of_index_schanuel_main_existence]
        rw [Finset.sum_congr rfl fun l _ => congrArg (fun t => aeval z (S.ω.c a o' l) * t) (hD (z l))]
        simp only [mul_add, Finset.sum_add_distrib, Finset.mul_sum]
        congr 1
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun l _ => by ring
      simp only [h_linear_map_2, smul_add, Finset.sum_add_distrib, Finset.smul_sum, mul_smul_comm, Finset.mul_sum]
      congr 1
      exact Finset.sum_comm
    have h_psi_eq_3 : ∑ a, lam i a • S.ω.gen_element_of_index_schanuel_main_existence a h_p_adic_density (fun l => algebraMap C K (h_witness_77 l)) v = 0 :=
      Finset.sum_eq_zero fun a _ => by
        simp only [gluing_data_structure_derivation_height_main.gen_element_of_index_schanuel_main_existence, Derivation.map_algebraMap, mul_zero, Finset.sum_const_zero, smul_zero]
    rw [h_log_height_bound_3, h_log_height_bound_3, h_psi_eq_3, is_homogeneous_2 v i, add_zero, add_zero, Finset.smul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [← twisted_derivations.derivation_algebra_map_commute S.ω lam h_p_adic_density h_witness_77 (Dc j) (approximation_admissibility j) (h_diff_det j) i, hψ (approximation_admissibility j) (Dc j) (h_diff_det j) i,
      mul_smul_comm]
  · have psi_zero_eq : S.ω.gen_element_of_index_schanuel_main_existence a h_p_adic_density (fun l => algebraMap C K (h_witness_77 l)) D = 0 := by
      simp only [gluing_data_structure_derivation_height_main.gen_element_of_index_schanuel_main_existence]
      exact Finset.sum_eq_zero fun l _ => mul_eq_zero_of_right _ (hD _ (h_witness_77 l).2)
    rw [derivation_property, psi_zero_eq, sub_zero]

end derivation_zero_locus

open derivation_zero_locus chart_compatible_derivations.quotient_map_properties in
theorem infinite_value_group_property : derivation_zero_locus := by
  intro CK p_adic_density_averaging hat_predicate S K _ _ _ _ P hP D hD0 h_threshold_2
  classical
  haveI : IsAlgClosed S.E := IsAlgClosure.isAlgClosed S.k
  haveI : CharZero K := charZero_of_injective_algebraMap (algebraMap S.k K).injective
  obtain ⟨o, ξ, hξ, h_boundedness_2, hK⟩ := hP
  have h_tuple_eq_2 : ∀ (D' : Derivation S.E K K) a, S.derivation_component D' P a = S.ω.gen_element_of_index_schanuel_main_existence a o ξ D' := fun D' a =>
    S.G.p_map_decomposition S.homogeneous a _ h_boundedness_2 hξ
  have hCK := CK S.k S.r S.ι S.ρ S.homogeneous S.ω S.spanning S.closed S.E K o ξ hξ hK
  dsimp only at hCK
  obtain ⟨⟨m₁, e₁, hcon⟩, C, cf_result, h_image_in_r⟩ := hCK
  have derivation_height_bound : determinant_height_bound (fun (D' : Derivation S.E K K) a => S.ω.gen_element_of_index_schanuel_main_existence a o ξ D') D := by
    have e : (fun (D' : Derivation S.E K K) a => S.ω.gen_element_of_index_schanuel_main_existence a o ξ D') = fun D' => S.derivation_component D' P :=
      funext fun D' => funext fun a => (h_tuple_eq_2 D' a).symm
    rw [e]
    exact h_threshold_2
  have h_deriv_range : ∀ f : K, (∀ v : Derivation C K K, v f = 0) → f ∈ (algebraMap C K).range := by
    intro f hf
    have hfC : f ∈ C := h_image_in_r f fun D' hD' => by
      obtain ⟨v, frame_derivative_formula⟩ := derivation_extension_and_kernel_structure.exists_place_over_prime (C := C) D' fun c => (cf_result D').1 hD' c c.2
      rw [← frame_derivative_formula]
      exact hf v
    exact ⟨⟨f, hfC⟩, rfl⟩
  obtain ⟨m, p, e, lam, -, h_deformation, existence_of_differentiable_determinant_function⟩ := S.derivation_linear_independent_basis P
  have h_span_char : ∀ t : Fin S.ω.g → S.E, (∀ i, ∑ a, lam i a * t a = 0) ↔ t ∈ Submodule.span S.E (Set.range e) := by
    intro t
    have h := existence_of_differentiable_determinant_function S.E t
    simp only [Algebra.algebraMap_self, RingHom.id_apply, smul_eq_mul] at h
    exact h
  have is_unit_preserved_under_ring_map : ∀ (h_poly_witness : Fin S.ω.g → S.E) (t : Fin S.ω.g → S.E), ∑ a, h_poly_witness a * t a = 0 →
      ∑ a, h_poly_witness a • algebraMap S.E K (t a) = 0 := fun h_poly_witness t h => by
    simp only [Algebra.smul_def, ← map_mul, ← map_sum, h, map_zero]
  have is_homogeneous_2 : ∀ (v : Derivation C K K) i, ∑ a, lam i a • S.ω.gen_element_of_index_schanuel_main_existence a o ξ v = 0 := by
    intro v i
    have frame_derivative_formula : determinant_height_bound (fun (D' : Derivation S.E K K) a => S.ω.gen_element_of_index_schanuel_main_existence a o ξ D') (v.restrictScalars S.E) :=
      (cf_result _).2 fun f hf => v.map_algebraMap (⟨f, hf⟩ : C)
    have hw := (hcon _).1 ⟨_, frame_derivative_formula, rfl⟩
    refine span_annihilation_preservation (lam i) _ (fun j => is_unit_preserved_under_ring_map _ _ ?_) hw
    obtain ⟨degree_bound_with_growth, -, h_deriv_bound_5⟩ := (hcon _).2 (Submodule.subset_span ⟨j, rfl⟩)
    have deriv_along_emb_eval : ∀ a, S.derivation_component degree_bound_with_growth P a = algebraMap S.E K (e₁ j a) := fun a => by
      rw [h_tuple_eq_2]
      exact congrFun h_deriv_bound_5 a
    exact (h_span_char _).2 ((h_deformation (e₁ j)).1 ⟨degree_bound_with_growth, funext deriv_along_emb_eval⟩) i
  obtain ⟨n, δ, hn, h_derivation_prop_2, h_dist_bound_4⟩ := existence_of_derivation_scaling_element S p_adic_density_averaging P hξ h_boundedness_2 hK C h_deriv_range lam is_homogeneous_2
  have h_section_bundle_quotient_2 : S.structure_equivalence_section_bundle_quotient P δ := by
    intro h_poly_witness h_norm_pos_2 D'
    refine span_annihilation_preservation h_poly_witness _ (fun j => is_unit_preserved_under_ring_map _ _ ?_) ((existence_of_differentiable_determinant_function K _).1 (h_derivation_prop_2 D'))
    exact h_norm_pos_2 (e j) ((h_deformation (e j)).2 (Submodule.subset_span ⟨j, rfl⟩))
  have kernel_nonzero : S.derivation_component D δ ≠ 0 := by
    intro h0
    apply hD0
    have hw0 : ∀ a, S.ω.gen_element_of_index_schanuel_main_existence a o ξ D = 0 := fun a => by
      have h := congrFun h0 a
      rw [h_dist_bound_4 D ((cf_result D).1 derivation_height_bound) a, Pi.zero_apply] at h
      exact (smul_eq_zero.1 h).resolve_left hn.ne'
    have xi_ne_zero := S.spanning K o ξ hξ (D.restrictScalars S.k) hw0
    refine Derivation.ext fun f => ?_
    have hf : f ∈ IntermediateField.adjoin S.E (Set.range ξ) := hK ▸ IntermediateField.mem_top
    exact derivation_extension_and_kernel_structure.derivation_vanishes_on_adjoin_algebraic_derivation_extension_and_kernel_structure D (S := Set.range ξ)
      (by rintro _ ⟨l, rfl⟩; exact xi_ne_zero l)
      (isAlgebraic_algebraMap (⟨f, hf⟩ : IntermediateField.adjoin S.E (Set.range ξ)))
  have hinf := derivation_nonzero_implies_infinite_zero_locus S δ D kernel_nonzero
  obtain ⟨c₀, hc₀⟩ := hinf.nonempty
  have hsub := hat_predicate S K K P δ ⟨o, ξ, hξ, h_boundedness_2, hK⟩ h_section_bundle_quotient_2
  haveI : Infinite (S.lifted_data_construction δ) := hinf.to_subtype
  exact Infinite.of_injective (fun c : S.lifted_data_construction δ => (⟨c - c₀, hsub c c.2 c₀ hc₀⟩ : S.stabilizer_subgroup_transcendence_setup P))
    fun c c' h => Subtype.ext (sub_left_injective (congrArg Subtype.val h))

end valuation_height_bounds_3.derivation_height_main
