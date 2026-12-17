module
public import Proofs.transcendence_setup
public import Proofs.specialization_transcendence
public import Proofs.alg_indep_sum_elimination
public import Proofs.algebraic_dependence_transfer_2
public import Proofs.algebraic_adjoin_transitivity

@[expose] public section

noncomputable section
namespace valuation_height_bounds_4.derivation_height_main.step_unconditional_bound_a
open MvPolynomial bounded_height_framework.V.algebraic_independence_bounding gluing_data_structure_derivation_height_main

variable (S : number_field_setup) {K₀ L : Type} [Field K₀] [Algebra S.k K₀] [Algebra S.E K₀] [IsScalarTower S.k S.E K₀]
  [Field L] [Algebra S.k L] [Algebra S.E L] [IsScalarTower S.k S.E L]

theorem valuation_extension_universal {P : S.G.pointed_stalk_hom K₀} (hP : S.frobenius_twisted_vector P = Set.univ) (M : Type) [Field M]
    [Algebra S.k M] [Algebra S.E M] [IsScalarTower S.k S.E M] (X : S.G.pointed_stalk_hom M) : P.structure_equivalence_under_substitution S.E X := by
  rw [← number_field_setup.equivalence_iff, hP]
  intro q e hq h_homogeneous_in_set
  exact (number_field_setup.equivalence_iff S X X).2 (fun q e hq h0 => h0) q e hq fun p _ => h_homogeneous_in_set p (Set.mem_univ p)

private theorem nonzero_element_survives_alg_closed_map_tensor_product_transcendence_degree {E A : Type} [Field E] [IsAlgClosed E] [CommRing A] [IsDomain A]
    [Algebra E A] [Algebra.FiniteType E A] {a : A} (ha : a ≠ 0) : ∃ φ : A →ₐ[E] E, φ a ≠ 0 := by
  have : IsJacobsonRing A := isJacobsonRing_of_finiteType (A := E)
  have hbot : (⊥ : Ideal A).jacobson = ⊥ := IsJacobsonRing.out' _ Ideal.isPrime_bot.isRadical
  have hmem : a ∉ (⊥ : Ideal A).jacobson := by rw [hbot]; exact ha
  obtain ⟨J, ⟨-, left_kernel_of_one_minus_eps⟩, haJ⟩ : ∃ J ∈ {J : Ideal A | ⊥ ≤ J ∧ J.IsMaximal}, a ∉ J := by
    by_contra! h
    exact hmem (Ideal.mem_sInf.2 fun J left_kernel_of_one_minus_eps => h J left_kernel_of_one_minus_eps)
  letI := Ideal.Quotient.field J
  haveI : Algebra.FiniteType E (A ⧸ J) :=
    Algebra.FiniteType.of_surjective (Ideal.Quotient.mkₐ E J) (Ideal.Quotient.mkₐ_surjective E J)
  haveI := finite_of_finite_type_of_isJacobsonRing E (A ⧸ J)
  let ψ : (A ⧸ J) →ₐ[E] E := IsAlgClosed.lift
  refine ⟨ψ.comp (Ideal.Quotient.mkₐ E J), ?_⟩
  have hq : Ideal.Quotient.mk J a ≠ 0 := by rwa [Ne, Ideal.Quotient.eq_zero_iff_mem]
  simpa using (map_ne_zero ψ).2 hq

theorem valuation_extension_exists_algebraic_independence_transfer_and_valuation_extension (δ : S.G.pointed_stalk_hom L) : ∃ e : S.G.pointed_stalk_hom S.E, δ.structure_equivalence_under_substitution S.E e := by
  classical
  obtain ⟨o, b, hbc, hb⟩ := pointed_stalk_hom.projective_point_has_nonvanishing_representative S.homogeneous δ
  let A : Subalgebra S.E L := Algebra.adjoin S.E (Set.range b)
  haveI : Algebra.FiniteType S.E A :=
    (Subalgebra.fg_iff_finiteType A).1 ⟨(Set.finite_range b).toFinset, by simp [A]⟩
  obtain ⟨ψ, -⟩ := nonzero_element_survives_alg_closed_map_tensor_product_transcendence_degree (E := S.E) (A := A) (one_ne_zero (α := A))
  let A_j_is_valid_bound : Fin (S.r + 1) → A := fun l => ⟨b l, Algebra.subset_adjoin ⟨l, rfl⟩⟩
  have hρ : ∀ i, aeval (fun l => ψ (A_j_is_valid_bound l)) (S.ρ i) = 0 := fun i => by
    have h0 : aeval A_j_is_valid_bound (S.ρ i) = 0 := by
      apply Subtype.val_injective
      rw [ZeroMemClass.coe_zero]
      exact (tensor_product_transcendence_degree.aeval_alg_hom_commute (A.val.restrictScalars S.k) A_j_is_valid_bound (S.ρ i)).symm.trans (hbc.2.2 i)
    exact (tensor_product_transcendence_degree.aeval_alg_hom_commute (ψ.restrictScalars S.k) A_j_is_valid_bound (S.ρ i)).trans (by rw [h0, map_zero])
  have hbo : A_j_is_valid_bound o = 1 := Subtype.ext hbc.2.1
  obtain ⟨e, he⟩ : ∃ e : S.G.pointed_stalk_hom S.E, e.compatibility_condition_extension_data_boundedness fun l => ψ (A_j_is_valid_bound l) :=
    pointed_stalk_hom.common_zero_gives_projective_point S.homogeneous hρ ⟨o, hbc.1, by simp [hbo]⟩
  exact ⟨e, pointed_stalk_hom.eq_of_alg_hom_image A.val Subtype.val_injective ψ A_j_is_valid_bound hb he⟩

theorem aeval_mem_laurange {K : Type} [Field K] [Algebra S.k K] [Algebra S.E K] [IsScalarTower S.k S.E K]
    (F : IntermediateField S.E K) {n : Type} (v : n → K) (boolean_component_weight : ∀ s, v s ∈ F) (p : MvPolynomial n S.k) :
    aeval v p ∈ F := by
  induction p using MvPolynomial.induction_on with
  | C a => rw [aeval_C, IsScalarTower.algebraMap_apply S.k S.E K]; exact F.algebraMap_mem _
  | add p q hp hq => rw [map_add]; exact add_mem hp hq
  | mul_X p i hp => rw [map_mul, aeval_X]; exact mul_mem hp (boolean_component_weight i)

theorem valuation_combination_independence {g : ℕ} (Z : S.G.pointed_stalk_hom K₀) (orthogonal_pair_l : Fin (S.r + 1)) (ζ : Fin (S.r + 1) → K₀)
    (T₀ : Finset (Fin (S.r + 1))) (hZc : S.ω.base_point_condition orthogonal_pair_l ζ) (morphism_evaluation_at_points : Z.compatibility_condition_extension_data_boundedness ζ)
    (h_char_eval : AlgebraicIndependent S.E fun t : T₀ => ζ t) (h_coeff_bounded_3 : ∀ l, bounded_dependence_with_constant g (fun t : T₀ => ζ t) (ζ l))
    (h_mem_z : S.frobenius_twisted_vector Z = Set.univ) (δ : S.G.pointed_stalk_hom L) (o : Fin (S.r + 1)) (b : Fin (S.r + 1) → L)
    (T : Finset (Fin (S.r + 1))) (hbc : S.ω.base_point_condition o b) (hb : δ.compatibility_condition_extension_data_boundedness b)
    (main_hypothesis_chain_two_unconditional : AlgebraicIndependent S.E fun t : T => b t) :
    ∃ (Ω : Type) (_ : Field Ω) (_ : IsAlgClosed Ω) (_ : Algebra S.k Ω) (_ : Algebra S.E Ω)
      (_ : IsScalarTower S.k S.E Ω) (i₀ : K₀ →ₐ[S.E] Ω) (i₁ : L →ₐ[S.E] Ω) (witt_index_inr_inr_inr_inl : Fin (S.r + 1) → Ω)
      (t : Finset (Fin (S.r + 1))),
      (S.G.map S.homogeneous (i₀.restrictScalars S.k) Z + S.G.map S.homogeneous (i₁.restrictScalars S.k) δ).compatibility_condition_extension_data_boundedness witt_index_inr_inr_inr_inl ∧
      witt_index_inr_inr_inr_inl orthogonal_pair_l = 1 ∧ def_specialization S.E ζ witt_index_inr_inr_inr_inl ∧ def_specialization S.E witt_index_inr_inr_inr_inl ζ ∧ t ⊆ T₀ ∧ T.card ≤ t.card ∧
      AlgebraicIndependent S.E (Sum.elim (fun s : T₀ => witt_index_inr_inr_inr_inl s) fun s : t => i₀ (ζ s)) ∧
      (∀ l, IsAlgebraic (IntermediateField.adjoin S.E
          (Set.range (Sum.elim (fun s : T₀ => witt_index_inr_inr_inr_inl s) fun s : t => i₀ (ζ s)))) (i₀ (ζ l)) ∧
        IsAlgebraic (IntermediateField.adjoin S.E
          (Set.range (Sum.elim (fun s : T₀ => witt_index_inr_inr_inr_inl s) fun s : t => i₀ (ζ s)))) (i₁ (b l))) ∧
      AlgebraicIndependent S.E (Sum.elim (fun s : T₀ => i₀ (ζ s)) fun s : T => i₁ (b s)) := by
  classical
  haveI : CharZero S.E := charZero_of_injective_algebraMap (algebraMap S.k S.E).injective
  obtain ⟨K₂, _, _, _, _, j₀, j₁, hinj⟩ := tensor_product_transcendence_degree.embed_two_extensions_into_common_field S.k S.E K₀ L
  haveI : IsScalarTower S.k S.E (AlgebraicClosure K₂) := IsScalarTower.of_algebraMap_eq fun x => by
    rw [IsScalarTower.algebraMap_apply S.k K₂ (AlgebraicClosure K₂), IsScalarTower.algebraMap_apply S.k S.E K₂,
      ← IsScalarTower.algebraMap_apply S.E K₂ (AlgebraicClosure K₂)]
  let ι₂ : K₂ →ₐ[S.E] AlgebraicClosure K₂ := IsScalarTower.toAlgHom S.E K₂ _
  let i₀ : K₀ →ₐ[S.E] AlgebraicClosure K₂ := ι₂.comp j₀
  let i₁ : L →ₐ[S.E] AlgebraicClosure K₂ := ι₂.comp j₁
  have h_product_map_injective : Function.Injective (Algebra.TensorProduct.productMap i₀ i₁) := by
    have e : Algebra.TensorProduct.productMap i₀ i₁ = ι₂.comp (Algebra.TensorProduct.productMap j₀ j₁) :=
      Algebra.TensorProduct.ext' fun a c => by simp [i₀, i₁]
    rw [e]
    exact ι₂.toRingHom.injective.comp hinj
  set Z' := S.G.map S.homogeneous (i₀.restrictScalars S.k) Z with hZ'
  set δ' := S.G.map S.homogeneous (i₁.restrictScalars S.k) δ with h_delta_prime_bound
  obtain ⟨e, he⟩ := valuation_extension_exists_algebraic_independence_transfer_and_valuation_extension S δ
  have h_structure_equiv_2 : ∀ p : S.G.pointed_stalk_hom S.E, (Z' + δ').structure_equivalence_under_substitution S.E p := fun p => by
    have h1 : Z.structure_equivalence_under_substitution S.E (p - e) := by
      have : p - e ∈ S.frobenius_twisted_vector Z := by rw [h_mem_z]; trivial
      exact this
    have h2 : (-δ).structure_equivalence_under_substitution S.E (-e) := by simpa using number_field_setup.specialization_scalar_compatible S he (-1)
    have h3 := gluing_data_structure_derivation_height_main.group_structure_data.difference_of_maps_in_ideal S.G S.homogeneous i₀ i₁ h_product_map_injective h1 h2
    simpa [map_neg, sub_neg_eq_add] using h3
  have hxu : S.frobenius_twisted_vector (Z' + δ') = Set.univ := Set.eq_univ_of_forall h_structure_equiv_2
  have h_is_integral_20 : (Z' + δ').structure_equivalence_under_substitution S.E Z := valuation_extension_universal S hxu K₀ Z
  have hypothesis_15 : Z.structure_equivalence_under_substitution S.E (Z' + δ') := valuation_extension_universal S h_mem_z _ _
  have hx0 : (Z' + δ').1.rep orthogonal_pair_l ≠ 0 :=
    h_is_integral_20.ne_zero_of_equiv (pointed_stalk_hom.representative_satisfies_representative_relation _) morphism_evaluation_at_points (by rw [hZc.2.1]; exact one_ne_zero)
  set witt_index_inr_inr_inr_inl := ((Z' + δ').1.rep orthogonal_pair_l)⁻¹ • (Z' + δ').1.rep with h_witt_def
  have hxh : (Z' + δ').compatibility_condition_extension_data_boundedness witt_index_inr_inr_inr_inl := (pointed_stalk_hom.representative_satisfies_representative_relation _).smul (inv_ne_zero hx0)
  have hxo : witt_index_inr_inr_inr_inl orthogonal_pair_l = 1 := by simp [witt_index_inr_inr_inr_inl, hx0]
  have h_nonvanishing_3 : def_specialization S.E ζ witt_index_inr_inr_inr_inl := (pointed_stalk_hom.base_change_iff_aeval_vanishing morphism_evaluation_at_points hxh hZc.2.1 hxo).1 hypothesis_15
  have h_def_specialization_3 : def_specialization S.E witt_index_inr_inr_inr_inl ζ := (pointed_stalk_hom.base_change_iff_aeval_vanishing hxh morphism_evaluation_at_points hxo hZc.2.1).1 h_is_integral_20
  have hyi := polynomial_map_valuation.alg_indep_prod_map_sum_elim i₀ i₁ h_product_map_injective h_char_eval main_hypothesis_chain_two_unconditional
  let ζ' : Fin (S.r + 1) → AlgebraicClosure K₂ := fun l => i₀ (ζ l)
  let b₁ : Fin (S.r + 1) → AlgebraicClosure K₂ := fun l => i₁ (b l)
  have hxi : AlgebraicIndependent S.E fun s : T₀ => witt_index_inr_inr_inr_inl s := by
    rw [algebraicIndependent_iff] at h_char_eval ⊢
    intro q hq
    apply h_char_eval q
    have h := h_def_specialization_3 (rename Subtype.val q) (by rw [aeval_rename]; exact hq)
    rwa [aeval_rename] at h
  have hxs : ∀ l, bounded_dependence_with_constant g (fun s : T₀ => witt_index_inr_inr_inr_inl s) (witt_index_inr_inr_inr_inl l) := fun l => by
    obtain ⟨H, h_alg_indep_apply, h_second_component_16, h_coeff_degree_3⟩ := h_coeff_bounded_3 l
    refine ⟨H, h_alg_indep_apply, h_second_component_16, ?_⟩
    have e : ∀ {K : Type} [CommRing K] (f : Fin (S.r + 1) → K),
        (fun o : Option T₀ => o.elim (f l) fun s : T₀ => f s) =
          f ∘ fun o : Option T₀ => o.elim l Subtype.val := fun f => by
      funext o
      cases o <;> rfl
    have h1 := h_nonvanishing_3 (MvPolynomial.map (algebraMap ℤ S.E) (rename (fun o : Option T₀ => o.elim l Subtype.val) H))
      (by rw [aeval_map_algebraMap, aeval_rename, ← e ζ]; exact h_coeff_degree_3)
    rw [aeval_map_algebraMap, aeval_rename, ← e witt_index_inr_inr_inr_inl] at h1
    exact h1
  have h_bounded_dependence_29 : ∀ l, bounded_dependence_with_constant g (fun s : T₀ => ζ' s) (ζ' l) := fun l => by
    obtain ⟨H, h_alg_indep_apply, h_second_component_16, h_coeff_degree_3⟩ := h_coeff_bounded_3 l
    refine ⟨H, h_alg_indep_apply, h_second_component_16, ?_⟩
    have h := tensor_product_transcendence_degree.aeval_alg_hom_commute (i₀.restrictScalars ℤ)
      (fun o : Option T₀ => o.elim (ζ l) fun s : T₀ => ζ s) H
    rw [h_coeff_degree_3, map_zero] at h
    have e : (fun o : Option T₀ => o.elim (ζ' l) fun s : T₀ => ζ' s) =
        fun o => (i₀.restrictScalars ℤ) (o.elim (ζ l) fun s : T₀ => ζ s) := by
      funext o
      cases o <;> rfl
    rw [e]
    exact h
  have h_alg_indep_9 : AlgebraicIndependent S.E fun s : T₀ => ζ' s := hyi.comp Sum.inl Sum.inl_injective
  let B : Set (AlgebraicClosure K₂) := Set.range (fun s : T₀ => witt_index_inr_inr_inr_inl s) ∪ ζ' '' ↑T₀
  have quotient_mv_poly_prop : ∀ a ∈ B, IsAlgebraic (IntermediateField.adjoin S.E B) a := fun a ha =>
    isAlgebraic_algebraMap (⟨a, IntermediateField.subset_adjoin _ _ ha⟩ : IntermediateField.adjoin S.E B)
  have hxa : ∀ l, IsAlgebraic (IntermediateField.adjoin S.E B) (witt_index_inr_inr_inr_inl l) := fun l =>
    is_algebraic_trans_adjoin B _ (by rintro a ⟨s, rfl⟩; exact quotient_mv_poly_prop _ (Or.inl ⟨s, rfl⟩))
      (approximant_is_algebraic hxi (hxs l))
  have diophantine_homogeneity : ∀ l, IsAlgebraic (IntermediateField.adjoin S.E B) (ζ' l) := fun l =>
    is_algebraic_trans_adjoin B _ (by rintro a ⟨s, rfl⟩; exact quotient_mv_poly_prop _ (Or.inr ⟨s, s.2, rfl⟩))
      (approximant_is_algebraic h_alg_indep_9 (h_bounded_dependence_29 l))
  let F : IntermediateField S.E (AlgebraicClosure K₂) :=
    IntermediateField.adjoin S.E (Set.range witt_index_inr_inr_inr_inl ∪ Set.range ζ')
  have hbF : ∀ l, b₁ l ∈ F := by
    have compatibility_bounded_2 : Z'.compatibility_condition_extension_data_boundedness ζ' := S.G.base_change_map_ideal_hom_spec S.homogeneous _ morphism_evaluation_at_points
    have compat_bounded_4 : δ'.compatibility_condition_extension_data_boundedness b₁ := S.G.base_change_map_ideal_hom_spec S.homogeneous _ hb
    obtain ⟨j, l₀, hjl⟩ := S.G.complete _ (Z' + δ') Z' _ _ hxh compatibility_bounded_2
    have hw : (Z' + δ' - Z').compatibility_condition_extension_data_boundedness fun m => aeval (Sum.elim witt_index_inr_inr_inr_inl ζ') (S.G.law j m) :=
      S.G.sound _ (Z' + δ') Z' _ _ hxh compatibility_bounded_2 j l₀ hjl
    rw [add_sub_cancel_left] at hw
    have h_aeval_eq_map : ∀ m, aeval (Sum.elim witt_index_inr_inr_inr_inl ζ') (S.G.law j m) ∈ F := fun m =>
      aeval_mem_laurange S F _ (by
        rintro (s | s)
        · exact IntermediateField.subset_adjoin _ _ (Or.inl ⟨s, rfl⟩)
        · exact IntermediateField.subset_adjoin _ _ (Or.inr ⟨s, rfl⟩)) _
    obtain ⟨u, -, hu⟩ := hw.kernel_eq_image_pi_smul compat_bounded_4
    have hu' : u = (aeval (Sum.elim witt_index_inr_inr_inr_inl ζ') (S.G.law j o))⁻¹ := by
      have := congrFun hu o
      simp only [Pi.smul_apply, smul_eq_mul] at this
      have h1 : b₁ o = 1 := by simp [b₁, hbc.2.1]
      rw [h1] at this
      exact eq_inv_of_mul_eq_one_left this.symm
    intro l
    rw [show b₁ l = u * aeval (Sum.elim witt_index_inr_inr_inr_inl ζ') (S.G.law j l) from by
      have := congrFun hu l; simpa using this, hu']
    exact mul_mem (inv_mem (h_aeval_eq_map o)) (h_aeval_eq_map l)
  have hba : ∀ l, IsAlgebraic (IntermediateField.adjoin S.E B) (b₁ l) := fun l =>
    is_algebraic_trans_adjoin B (Set.range witt_index_inr_inr_inr_inl ∪ Set.range ζ')
      (by rintro a (⟨m, rfl⟩ | ⟨m, rfl⟩); exacts [hxa m, diophantine_homogeneity m])
      (isAlgebraic_algebraMap (⟨b₁ l, hbF l⟩ : F))
  obtain ⟨t, h_map, tendsto_v, hva, hcard⟩ := exists_relation_preserving_map (fun s : T₀ => witt_index_inr_inr_inr_inl s) ζ' T₀
    (Sum.elim (fun s : T₀ => ζ' s) fun s : T => b₁ s) hxi hyi
    (by rintro (s | s); exacts [quotient_mv_poly_prop _ (Or.inr ⟨s, s.2, rfl⟩), hba s])
  refine ⟨AlgebraicClosure K₂, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance, i₀, i₁, witt_index_inr_inr_inr_inl,
    t, hxh, hxo, h_nonvanishing_3, h_def_specialization_3, h_map, ?_, tendsto_v, fun l => ⟨hva _ (diophantine_homogeneity l), hva _ (hba l)⟩, hyi⟩
  simp only [Fintype.card_sum, Fintype.card_coe] at hcard
  omega

end valuation_height_bounds_4.derivation_height_main.step_unconditional_bound_a
