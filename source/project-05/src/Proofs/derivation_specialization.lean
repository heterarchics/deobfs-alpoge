module
public import Proofs.derivation_dependence_chart

@[expose] public section

noncomputable section
namespace valuation_height_bounds_4.derivation_height_main.chart_compatible_derivations
open MvPolynomial

private theorem derivation_specialization_existence {k : Type} [Field k] [CharZero k] {r : ℕ} {ι : Type}
    {ρ : ι → MvPolynomial (Fin (r + 1)) k} (hρ : aeval_scaling_coefficients ρ) {ω : gluing_data_structure_derivation_height_main ρ} (G : ω.group_structure_data)
    (homogeneous_submodule_as_span : ω.derivation_vanishing_property_good_points_derivations) {E K : Type} [Field E] [Field K] [Algebra k E] [Algebra k K] [Algebra E K]
    [IsScalarTower k E K] {p : ℕ} (lam : Fin p → Fin ω.g → E) {orthogonal_pair_l : Fin (r + 1)} {x : Fin (r + 1) → K}
    {h_compat_residue : Fin (r + 1)} {η : Fin (r + 1) → AlgebraicClosure K} (hη : ω.base_point_condition h_compat_residue η)
    (generic_point_support : ∀ D : Derivation E (AlgebraicClosure K) (AlgebraicClosure K),
      (∀ i, ∑ a, lam i a • ω.gen_element_of_index_schanuel_main_existence a h_compat_residue η D =
        ∑ a, lam i a • ω.gen_element_of_index_schanuel_main_existence a orthogonal_pair_l (fun l => algebraMap K (AlgebraicClosure K) (x l)) D) ∧
      ((∀ i, ∑ a, lam i a • ω.gen_element_of_index_schanuel_main_existence a orthogonal_pair_l (fun l => algebraMap K (AlgebraicClosure K) (x l)) D = 0) →
        ∀ l, D (η l) = 0)) :
    ∃ (n : ℕ) (o' : Fin (r + 1)) (y : Fin (r + 1) → K) (Q : G.pointed_stalk_hom K), 0 < n ∧ ω.base_point_condition o' y ∧ Q.compatibility_condition_extension_data_boundedness y ∧
      (∀ (D : Derivation E K K) i, ∑ a, lam i a • ω.gen_element_of_index_schanuel_main_existence a o' y D = n • ∑ a, lam i a • ω.gen_element_of_index_schanuel_main_existence a orthogonal_pair_l x D) ∧
      ∀ D : Derivation E K K, (∀ i, ∑ a, lam i a • ω.gen_element_of_index_schanuel_main_existence a orthogonal_pair_l x D = 0) → ∀ l, D (y l) = 0 := by
  classical
  haveI : CharZero E := charZero_of_injective_algebraMap (algebraMap k E).injective
  let L := AlgebraicClosure K
  let K₁ := IntermediateField.adjoin K (Set.range η)
  haveI : FiniteDimensional K K₁ :=
    IntermediateField.finiteDimensional_adjoin fun z _ => Algebra.IsIntegral.isIntegral z
  haveI : IsScalarTower k K₁ L := IsScalarTower.of_algebraMap_eq fun _ => rfl
  let η₁ : Fin (r + 1) → K₁ := fun l => ⟨η l, IntermediateField.subset_adjoin K _ ⟨l, rfl⟩⟩
  have hη₁ : ω.base_point_condition h_compat_residue η₁ := by
    refine ⟨hη.1, Subtype.ext (by rw [IntermediateField.coe_one]; exact hη.2.1), fun i => ?_⟩
    have e := twisted_derivations.aeval_alg_hom_commute (IsScalarTower.toAlgHom k K₁ L) η₁ (ρ i)
    exact (map_eq_zero_iff (algebraMap K₁ L) (algebraMap K₁ L).injective).1 (e.symm.trans (hη.2.2 i))
  obtain ⟨P₁, hP₁⟩ := gluing_data_structure_derivation_height_main.pointed_stalk_hom.common_zero_gives_projective_point (ω := ω) hρ hη₁.2.2
    ⟨h_compat_residue, hη₁.1, by rw [hη₁.2.1]; exact one_ne_zero⟩
  obtain ⟨Q, hQ⟩ := derivation_decomposition.norm_decomposition_over_embeddings hρ G (C := K) (P₁ : G.pointed_stalk_hom K₁)
  obtain ⟨o', adjoined_root, y_hyp, q_in_witt_ideal⟩ := gluing_data_structure_derivation_height_main.pointed_stalk_hom.projective_point_has_nonvanishing_representative hρ (Q : ω.pointed_stalk_hom K)
  haveI : Nonempty (K₁ →ₐ[K] L) := ⟨IsAlgClosed.lift⟩
  have hτ : ∀ σ : K₁ →ₐ[K] L, ∃ τ : L ≃ₐ[E] L, (∀ z : K, τ (algebraMap K L z) = algebraMap K L z) ∧
      ∀ l, σ (η₁ l) = τ (η l) := by
    intro σ
    let τ : L ≃ₐ[K] L := AlgEquiv.ofBijective (σ.liftNormal L) (Algebra.IsAlgebraic.algHom_bijective _)
    refine ⟨τ.restrictScalars E, fun z => τ.commutes z, fun l => ?_⟩
    have := σ.liftNormal_commutes L (η₁ l)
    rw [Algebra.algebraMap_self, RingHom.id_apply] at this
    exact this.symm
  choose τ h_quaternion_member tau_property using hτ
  have hconj := fun σ D => twisted_derivations.twisted_derivation_transfer ω lam generic_point_support (τ σ) (h_quaternion_member σ) D
  have height_bound_6 : ∀ σ : K₁ →ₐ[K] L, (G.map hρ (σ.restrictScalars k) P₁).compatibility_condition_extension_data_boundedness fun l => τ σ (η l) := fun σ => by
    have h := G.base_change_map_ideal_hom_spec hρ (σ.restrictScalars k) hP₁
    have e : (fun l => (σ.restrictScalars k) (η₁ l)) = fun l => τ σ (η l) := funext fun l => tau_property σ l
    rwa [e] at h
  have eventually_near_zero : ∀ σ : K₁ →ₐ[K] L, ω.base_point_condition h_compat_residue fun l => τ σ (η l) := fun σ =>
    derivation_decomposition.algebra_map_preserves_order (((τ σ : L ≃ₐ[E] L) : L →ₐ[E] L).restrictScalars k) hη
  have group_convolution_form : ∀ (def_weighted_class : Derivation E L L) a, ω.gen_element_of_index_schanuel_main_existence a o' (fun l => algebraMap K L (adjoined_root l)) def_weighted_class =
      ∑ σ : K₁ →ₐ[K] L, ω.gen_element_of_index_schanuel_main_existence a h_compat_residue (fun l => τ σ (η l)) def_weighted_class := by
    intro def_weighted_class a
    have h1 := G.p_map_decomposition hρ a (def_weighted_class.restrictScalars k) (G.base_change_map_ideal_hom_spec hρ (IsScalarTower.toAlgHom k K L) q_in_witt_ideal)
      (derivation_decomposition.algebra_map_preserves_order _ y_hyp)
    rw [hQ, map_sum] at h1
    refine h1.symm.trans (Finset.sum_congr rfl fun σ _ => ?_)
    exact G.p_map_decomposition hρ a (def_weighted_class.restrictScalars k) (height_bound_6 σ) (eventually_near_zero σ)
  have hsum : ∀ (def_weighted_class : Derivation E L L) i, ∑ a, lam i a • ω.gen_element_of_index_schanuel_main_existence a o' (fun l => algebraMap K L (adjoined_root l)) def_weighted_class =
      Fintype.card (K₁ →ₐ[K] L) • ∑ a, lam i a • ω.gen_element_of_index_schanuel_main_existence a orthogonal_pair_l (fun l => algebraMap K L (x l)) def_weighted_class := by
    intro def_weighted_class i
    calc _ = ∑ σ : K₁ →ₐ[K] L, ∑ a, lam i a • ω.gen_element_of_index_schanuel_main_existence a h_compat_residue (fun l => τ σ (η l)) def_weighted_class := by
          simp only [group_convolution_form, Finset.smul_sum]; exact Finset.sum_comm
      _ = ∑ σ : K₁ →ₐ[K] L, ∑ a, lam i a • ω.gen_element_of_index_schanuel_main_existence a orthogonal_pair_l (fun l => algebraMap K L (x l)) def_weighted_class :=
          Finset.sum_congr rfl fun σ _ => (hconj σ def_weighted_class).1 i
      _ = _ := by rw [Finset.sum_const, Finset.card_univ]
  refine ⟨Fintype.card (K₁ →ₐ[K] L), o', adjoined_root, Q, Fintype.card_pos, y_hyp, q_in_witt_ideal, fun D i => ?_, fun D hD l => ?_⟩
  · obtain ⟨def_weighted_class, hDL⟩ := derivation_extension_and_kernel_structure.extend_derivation_C_to_K (E := E) (C := K) (K := L) D
    apply (algebraMap K L).injective
    rw [twisted_derivations.derivation_algebra_map_commute ω lam o' adjoined_root D def_weighted_class hDL i, hsum def_weighted_class i, map_nsmul,
      twisted_derivations.derivation_algebra_map_commute ω lam orthogonal_pair_l x D def_weighted_class hDL i]
  · obtain ⟨def_weighted_class, hDL⟩ := derivation_extension_and_kernel_structure.extend_derivation_C_to_K (E := E) (C := K) (K := L) D
    have hvx : ∀ i, ∑ a, lam i a • ω.gen_element_of_index_schanuel_main_existence a orthogonal_pair_l (fun l => algebraMap K L (x l)) def_weighted_class = 0 := fun i => by
      rw [← twisted_derivations.derivation_algebra_map_commute ω lam orthogonal_pair_l x D def_weighted_class hDL i, hD i, map_zero]
    have complex_sign_to_zmod2 : ∀ a, ω.gen_element_of_index_schanuel_main_existence a o' adjoined_root D = 0 := fun a => by
      apply (algebraMap K L).injective
      rw [map_zero, ← derivation_decomposition.evaluation_agrees_with_map_on_stalk ω a o' adjoined_root D def_weighted_class hDL, group_convolution_form def_weighted_class a]
      refine Finset.sum_eq_zero fun σ _ => Finset.sum_eq_zero fun l _ => ?_
      rw [(hconj σ def_weighted_class).2 hvx l, mul_zero]
    exact homogeneous_submodule_as_span K o' adjoined_root y_hyp (D.restrictScalars k) complex_sign_to_zmod2 l

variable (S : number_field_setup)

private theorem extended_derivation_expand {L : Type} [Field L] [Algebra S.k L] [Algebra S.E L] [IsScalarTower S.k S.E L]
    (D : Derivation S.E L L) {P : S.G.pointed_stalk_hom L} {o : Fin (S.r + 1)} {x : Fin (S.r + 1) → L} (h : P.compatibility_condition_extension_data_boundedness x)
    (ho : S.ω.base_point_condition o x) (a : Fin S.ω.g) : S.derivation_component D P a = S.ω.gen_element_of_index_schanuel_main_existence a o x D :=
  S.G.p_map_decomposition S.homogeneous a _ h ho

variable {K K₀ : Type} [Field K] [Algebra S.k K] [Algebra S.E K] [IsScalarTower S.k S.E K]
  [Field K₀] [Algebra S.k K₀] [Algebra S.E K₀] [IsScalarTower S.k S.E K₀]

theorem main_existence_theorem (SL : def_main_prop) (Y : S.G.pointed_stalk_hom K) (hY : S.is_denominator Y) (h_le_y_prime : S.structure_equivalence_section_bundle_quotient Y Y) (Z : S.G.pointed_stalk_hom K₀)
    (morphism_evaluation_at_points : S.is_denominator Z) :
    ∃ (n : ℕ) (Ψ : S.G.pointed_stalk_hom K₀), n ≠ 0 ∧ S.structure_equivalence_section_bundle_quotient Y (Ψ - n • Z) ∧
      ∃ (b : Fin (S.r + 1)) (y : Fin (S.r + 1) → K₀), Ψ.compatibility_condition_extension_data_boundedness y ∧ y b = 1 ∧
        ∀ D : Derivation S.E K₀ K₀, derivation_condition_closure S Y D Z → ∀ l, D (y l) = 0 := by
  classical
  obtain ⟨m, p, e, lam, -, h_deformation, existence_of_differentiable_determinant_function⟩ := S.derivation_linear_independent_basis Y
  have h_span_char : ∀ t : Fin S.ω.g → S.E, (∀ i, ∑ a, lam i a * t a = 0) ↔ t ∈ Submodule.span S.E (Set.range e) := by
    intro t
    have h := existence_of_differentiable_determinant_function S.E t
    simp only [Algebra.algebraMap_self, RingHom.id_apply, smul_eq_mul] at h
    exact h
  have h_s_c_ne_zero : ∀ v : Fin S.ω.g → S.E, (∃ D, S.derivation_component D Y = fun a => algebraMap S.E K (v a)) →
      ∀ i, ∑ a, lam i a * v a = 0 := fun v boolean_component_weight => (h_span_char v).2 ((h_deformation v).1 boolean_component_weight)
  obtain ⟨h_nhd_mem, β, hβ, h_monomial_factorization⟩ := gluing_data_structure_derivation_height_main.pointed_stalk_hom.projective_point_has_nonvanishing_representative S.homogeneous (Y : S.ω.pointed_stalk_hom K)
  obtain ⟨o, ξ, hξ, h_e_on_witt_generators, hadj⟩ := morphism_evaluation_at_points
  obtain ⟨q, hq, group_action_jet_smoothness⟩ := SL S.k S.r S.ι S.ρ S.homogeneous S.ω S.G S.spanning S.E K K₀ m p e lam
    (fun t ht => (h_span_char t).1 ht) h_nhd_mem β hβ
    (fun D i => by
      have h := h_le_y_prime (lam i) (fun v boolean_component_weight => h_s_c_ne_zero v boolean_component_weight i) D
      simpa only [extended_derivation_expand S D h_monomial_factorization hβ] using h)
    (fun j => by
      obtain ⟨D, hD⟩ := (h_deformation (e j)).2 (Submodule.subset_span ⟨j, rfl⟩)
      exact ⟨D, fun a => (extended_derivation_expand S D h_monomial_factorization hβ a).symm.trans (congrFun hD a)⟩)
    o ξ hξ hadj
  have homogeneous_form_eval_diophantine_approximation_main_2 : ∀ q' : MvPolynomial (Fin (S.r + 1)) S.E,
      aeval (fun l => algebraMap K₀ (AlgebraicClosure K₀) (ξ l)) q' =
        algebraMap K₀ (AlgebraicClosure K₀) (aeval ξ q') := fun q' =>
    twisted_derivations.aeval_alg_hom_commute (IsScalarTower.toAlgHom S.E K₀ (AlgebraicClosure K₀)) ξ q'
  obtain ⟨h_compat_residue, η, hη, -, generic_point_support⟩ := group_action_jet_smoothness (AlgebraicClosure K₀) (fun l => algebraMap K₀ _ (ξ l))
    (fun q' h => by rw [homogeneous_form_eval_diophantine_approximation_main_2, h, map_zero]) (by rw [homogeneous_form_eval_diophantine_approximation_main_2]; exact (map_ne_zero _).2 hq)
  obtain ⟨n, o', y, Q, hn, hy, q_in_witt_ideal, hsum, h_forall_b_y⟩ := derivation_specialization_existence S.homogeneous S.G S.spanning lam hη generic_point_support
  refine ⟨n, Q, hn.ne', fun h_poly_witness h_norm_pos_2 D => ?_, o', y, q_in_witt_ideal, hy.2.1, fun D hD l => h_forall_b_y D (fun i => ?_) l⟩
  · have hw : ∀ a, S.derivation_component D (Q - n • Z) a = S.ω.gen_element_of_index_schanuel_main_existence a o' y D - n • S.ω.gen_element_of_index_schanuel_main_existence a o ξ D := fun a => by
      show S.G.submodule_x S.homogeneous a _ (Q - n • Z) = _
      rw [map_sub, map_nsmul]
      exact congrArg₂ (· - ·) (extended_derivation_expand S D q_in_witt_ideal hy a) (congrArg _ (extended_derivation_expand S D h_e_on_witt_generators hξ a))
    have h_derivation_sum_zero : ∀ i, ∑ a, lam i a • S.derivation_component D (Q - n • Z) a = 0 := fun i => by
      rw [Finset.sum_congr rfl fun a _ => by rw [hw a, smul_sub, smul_comm (lam i a) n], Finset.sum_sub_distrib,
        ← Finset.smul_sum, hsum D i, sub_self]
    have valuation_bound_7 := (existence_of_differentiable_determinant_function K₀ _).1 h_derivation_sum_zero
    generalize S.derivation_component D (Q - n • Z) = w₀ at valuation_bound_7 ⊢
    induction valuation_bound_7 using Submodule.span_induction with
    | mem w hw =>
      obtain ⟨j, rfl⟩ := hw
      have h := h_norm_pos_2 (e j) ((h_deformation (e j)).2 (Submodule.subset_span ⟨j, rfl⟩))
      simp only [Algebra.smul_def, ← map_mul, ← map_sum, h, map_zero]
    | zero => simp
    | add w w' _ _ h h' => simp only [Pi.add_apply, smul_add, Finset.sum_add_distrib, h, h', add_zero]
    | smul c w _ h => simp only [Pi.smul_apply, smul_comm _ c, ← Finset.smul_sum, h, smul_zero]
  · have h := hD (lam i) (fun v boolean_component_weight => h_s_c_ne_zero v boolean_component_weight i)
    simpa only [extended_derivation_expand S D h_e_on_witt_generators hξ] using h

end valuation_height_bounds_4.derivation_height_main.chart_compatible_derivations
