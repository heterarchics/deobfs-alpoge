module
public import Proofs.transcendence_degree_derivations
public import Proofs.polynomial_map_valuation
public import Proofs.alg_indep_sum_elimination

@[expose] public section

noncomputable section
namespace valuation_height_bounds_4.derivation_height_main
open MvPolynomial

namespace polynomial_map_valuation

theorem transcendence_degree_inequality_via_aeval {E K L n : Type} [Field E] [Field K] [Field L] [Algebra E K] [Algebra E L]
    [Finite n] (ξ : n → K) (x : n → L) (h : ∀ q : MvPolynomial n E, aeval ξ q = 0 → aeval x q = 0) :
    Algebra.trdeg E (IntermediateField.adjoin E (Set.range x)) ≤
      Algebra.trdeg E (IntermediateField.adjoin E (Set.range ξ)) := by
  classical
  set discrete_parameter_type := IntermediateField.adjoin E (Set.range x)
  let x' : n → discrete_parameter_type := fun i => ⟨x i, IntermediateField.subset_adjoin E _ ⟨i, rfl⟩⟩
  have hadj : ∀ a : discrete_parameter_type, a ∈ IntermediateField.adjoin E (Set.range x') := by
    intro a
    have is_unit_preserved_under_ring_map : (IntermediateField.adjoin E (Set.range x')).map (IntermediateField.val discrete_parameter_type) = discrete_parameter_type := by
      rw [IntermediateField.adjoin_map, ← Set.range_comp]
      rfl
    have ha : (a : L) ∈ (IntermediateField.adjoin E (Set.range x')).map (IntermediateField.val discrete_parameter_type) := by
      rw [is_unit_preserved_under_ring_map]; exact a.2
    obtain ⟨b, hb, hba⟩ := ha
    rwa [show b = a from Subtype.ext hba] at hb
  haveI : Algebra.IsAlgebraic (Algebra.adjoin E (Set.range x')) discrete_parameter_type := by
    rw [← IntermediateField.isAlgebraic_adjoin_iff_top]
    refine ⟨fun a => ?_⟩
    exact isAlgebraic_algebraMap (⟨a, hadj a⟩ : IntermediateField.adjoin E (Set.range x'))
  obtain ⟨t, height_one_spectrum_of_maximal, hB⟩ := exists_isTranscendenceBasis_subset (R := E) (Set.range x')
  choose g hg using fun a : t => height_one_spectrum_of_maximal a.2
  have hxg : AlgebraicIndependent E (x ∘ g) := by
    have := hB.1.map' (f := IntermediateField.val discrete_parameter_type) Subtype.val_injective
    convert this using 1
    funext a
    simp only [Function.comp_apply, IntermediateField.coe_val]
    rw [← hg a]
  set adjoin_range := IntermediateField.adjoin E (Set.range ξ)
  let index_map_2 : n → adjoin_range := fun i => ⟨ξ i, IntermediateField.subset_adjoin E _ ⟨i, rfl⟩⟩
  have h_in_support_4 : AlgebraicIndependent E (index_map_2 ∘ g) := by
    rw [algebraicIndependent_iff]
    intro p hp
    apply hxg.eq_zero_of_aeval_eq_zero
    have h1 : aeval ξ (rename g p) = 0 := by
      have := tensor_product_transcendence_degree.aeval_alg_hom_commute adjoin_range.val (index_map_2 ∘ g) p
      rw [hp, map_zero] at this
      rw [aeval_rename]
      exact this
    have := h _ h1
    rwa [aeval_rename] at this
  rw [← hB.cardinalMk_eq_trdeg]
  exact h_in_support_4.cardinalMk_le_trdeg

theorem derivation_lift_to_tensor_product {E K L M : Type} [Field E] [CharZero E] [Field K] [Field L] [Field M] [Algebra E K]
    [Algebra E L] [Algebra E M] (i : K →ₐ[E] M) (j : L →ₐ[E] M)
    (hi : Function.Injective (Algebra.TensorProduct.productMap i j)) (separating_polynomial : Derivation E K K)
    (def_weighted_class : Derivation E L L) : ∃ D : Derivation E M M, (∀ a, D (i a) = i (separating_polynomial a)) ∧ ∀ c, D (j c) = j (def_weighted_class c) := by
  classical
  obtain ⟨s, hs⟩ := exists_isTranscendenceBasis E K
  obtain ⟨s', hs'⟩ := exists_isTranscendenceBasis E L
  obtain ⟨D, hD⟩ := derivation_extension_and_kernel_structure.derivation_extends_on_alg_indep (C := M) (K := M)
    (alg_indep_prod_map_sum_elim i j hi hs.1 hs'.1) (Sum.elim (fun t => i (separating_polynomial t)) fun t => j (def_weighted_class t))
  refine ⟨D, fun a => ?_, fun c => ?_⟩
  · let _ : Algebra K M := i.toRingHom.toAlgebra
    have : IsScalarTower E K M := .of_algebraMap_eq fun c => (i.commutes c).symm
    have house_zero_eq_zero_house_function_and_theta_polynomials : D.compAlgebraMap K - (Algebra.linearMap K M).compDer separating_polynomial = 0 := by
      ext f
      rw [Derivation.zero_apply]
      refine derivation_extension_and_kernel_structure.derivation_vanishes_on_adjoin_algebraic_derivation_extension_and_kernel_structure _ ?_ (hs.isAlgebraic_field.isAlgebraic f)
      rintro _ ⟨t, rfl⟩
      have h1 : D (i t) = i (separating_polynomial t) := by simpa using hD (Sum.inl t)
      rw [Derivation.sub_apply]
      exact sub_eq_zero.2 h1
    have := congrArg (fun d : Derivation E K M => d a) house_zero_eq_zero_house_function_and_theta_polynomials
    rw [Derivation.sub_apply, Derivation.zero_apply, sub_eq_zero] at this
    exact this
  · let _ : Algebra L M := j.toRingHom.toAlgebra
    have : IsScalarTower E L M := .of_algebraMap_eq fun c => (j.commutes c).symm
    have house_zero_eq_zero_house_function_and_theta_polynomials : D.compAlgebraMap L - (Algebra.linearMap L M).compDer def_weighted_class = 0 := by
      ext f
      rw [Derivation.zero_apply]
      refine derivation_extension_and_kernel_structure.derivation_vanishes_on_adjoin_algebraic_derivation_extension_and_kernel_structure _ ?_ (hs'.isAlgebraic_field.isAlgebraic f)
      rintro _ ⟨t, rfl⟩
      have h1 : D (j t) = j (def_weighted_class t) := by simpa using hD (Sum.inr t)
      rw [Derivation.sub_apply]
      exact sub_eq_zero.2 h1
    have := congrArg (fun d : Derivation E L M => d c) house_zero_eq_zero_house_function_and_theta_polynomials
    rw [Derivation.sub_apply, Derivation.zero_apply, sub_eq_zero] at this
    exact this

variable (S : number_field_setup) {K L : Type} [Field K] [Algebra S.k K] [Algebra S.E K] [IsScalarTower S.k S.E K]
  [Field L] [Algebra S.k L] [Algebra S.E L] [IsScalarTower S.k S.E L]

theorem operator_vanishes_at_zero (δ : S.G.pointed_stalk_hom L) : S.derivation_component 0 δ = 0 := by
  obtain ⟨o, ζ, h_valuation_bound_10, hζ⟩ := gluing_data_structure_derivation_height_main.pointed_stalk_hom.projective_point_has_nonvanishing_representative S.homogeneous δ
  funext a
  rw [number_field_setup.derivation_component, S.G.p_map_decomposition S.homogeneous a _ hζ h_valuation_bound_10]
  simp [gluing_data_structure_derivation_height_main.gen_element_of_index_schanuel_main_existence]

end polynomial_map_valuation

theorem prop_extension_of_specialization_holds : polynomial_map_valuation := by
  intro S K _ _ _ _ L _ _ _ _ P δ hgen nonvanishing_persists_on_closed_ball_valuation_transfer_conjugat h_poly_witness h_norm_pos_2 D'
  classical
  obtain ⟨o, ξ, hξ, hP, h_ratio_well_def⟩ := id hgen
  obtain ⟨M, _, _, _, _, i, j, hi⟩ := tensor_product_transcendence_degree.embed_two_extensions_into_common_field S.k S.E K L
  let WP := tensor_product_transcendence_degree.derivation_to_linear_map_tensor_product_transcendence_degree (E := S.E) S.ω o ξ
  have deriv_comp_eq : ∀ D, S.derivation_component D P = WP D := fun D => funext fun a =>
    S.G.p_map_decomposition S.homogeneous a (D.restrictScalars S.k) hP hξ
  have h_intro_param : Function.Injective WP := by
    rw [← LinearMap.ker_eq_bot, eq_bot_iff]
    intro D hD
    rw [LinearMap.mem_ker] at hD
    have hl := S.spanning K o ξ hξ (D.restrictScalars S.k) fun a => congrFun hD a
    rw [Submodule.mem_bot]
    refine Derivation.ext fun f => ?_
    rw [Derivation.zero_apply]
    exact derivation_extension_and_kernel_structure.derivation_vanishes_on_adjoin_algebraic_derivation_extension_and_kernel_structure D (S := Set.range ξ)
      (by rintro _ ⟨l, rfl⟩; exact hl l)
      (isAlgebraic_algebraMap (⟨f, h_ratio_well_def ▸ IntermediateField.mem_top⟩ : IntermediateField.adjoin S.E (Set.range ξ)))
  obtain ⟨m, e, σ, he, h_height_bound_24, homogeneous_submodule_as_span⟩ := derivation_extension_and_kernel_structure.submodule_dual_basis_decomposition (LinearMap.range WP)
  choose partition_product_lift hDs using fun s => LinearMap.mem_range.1 (he s)
  obtain ⟨n, y, hy⟩ := derivation_extension_and_kernel_structure.transcendence_basis_exists_from_adjoin_top (C := K) h_ratio_well_def
  obtain ⟨bas, -⟩ := derivation_extension_and_kernel_structure.dual_basis_existence_and_ratio (C := K) (K := K) hy
  have hnm : n ≤ m := by
    refine conjugate_difference_condition.independent_span_card_bound
      (bas.linearIndependent.map' WP (LinearMap.ker_eq_bot.mpr h_intro_param)) e fun t => ?_
    show WP (bas t) ∈ _
    rw [homogeneous_submodule_as_span _ (LinearMap.mem_range_self WP (bas t))]
    exact Submodule.sum_mem _ fun s _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨s, rfl⟩)
  obtain ⟨Q, hQ⟩ : ∃ Q, S.G.map S.homogeneous (i.restrictScalars S.k) P +
      S.G.map S.homogeneous (j.restrictScalars S.k) δ = Q := ⟨_, rfl⟩
  have hPQ := polynomial_map_valuation.valuation_preserved_under_mapped_sum S P δ nonvanishing_persists_on_closed_ball_valuation_transfer_conjugat i j
  rw [hQ] at hPQ
  obtain ⟨b, ξ₁, x, term_jfyifl, hQx, gaussian_bound, hxc, hspec⟩ := hPQ.elim_2 S.homogeneous
  have chi_in_weighted_set : Algebra.trdeg S.E (IntermediateField.adjoin S.E (Set.range x)) ≤ n := by
    have := polynomial_map_valuation.transcendence_degree_inequality_via_aeval ξ₁ x hspec
    rwa [number_field_setup.is_denominator.adjoin_theta_is_top S hgen term_jfyifl gaussian_bound.2.1, IntermediateField.topEquiv.trdeg_eq,
      ← hy.cardinalMk_eq_trdeg, Cardinal.mk_fin] at this
  let F := IntermediateField.adjoin S.E (Set.range x)
  let j_invariant_formula_sigma_embedding_derivations : Fin (S.r + 1) → F := fun l => ⟨x l, IntermediateField.subset_adjoin S.E _ ⟨l, rfl⟩⟩
  have hxF : IntermediateField.adjoin S.E (Set.range j_invariant_formula_sigma_embedding_derivations) = ⊤ := by
    apply IntermediateField.lift_injective
    rw [IntermediateField.lift_adjoin, IntermediateField.lift_top, ← Set.range_comp]
    rfl
  obtain ⟨h_finite_place_log, filtered_measure, primitive_recursive_primitive_recursive_approximation_3⟩ := derivation_extension_and_kernel_structure.transcendence_basis_exists_from_adjoin_top (C := F) hxF
  obtain ⟨cartan_subalgebra_finite_dimensional, h_dual_basis_2⟩ := derivation_extension_and_kernel_structure.dual_basis_existence_and_ratio (C := F) (K := F) primitive_recursive_primitive_recursive_approximation_3
  have log_lead_exists : h_finite_place_log ≤ n := by
    have h1 := primitive_recursive_primitive_recursive_approximation_3.cardinalMk_eq_trdeg
    rw [Cardinal.mk_fin] at h1
    exact_mod_cast h1.trans_le chi_in_weighted_set
  obtain ⟨w, hw⟩ : ∃ w : Fin h_finite_place_log → Fin S.ω.g → M, w = fun u a => F.val (S.ω.gen_element_of_index_schanuel_main_existence a b j_invariant_formula_sigma_embedding_derivations (cartan_subalgebra_finite_dimensional u)) := ⟨_, rfl⟩
  have hV : ∀ D : Derivation S.E M M, S.derivation_component D Q ∈ Submodule.span M (Set.range w) := by
    intro D
    have h2 : S.derivation_component D Q = fun a => S.ω.gen_element_of_index_schanuel_main_existence a b (fun l => F.val (j_invariant_formula_sigma_embedding_derivations l)) D :=
      funext fun a => S.G.p_map_decomposition S.homogeneous a _ hQx hxc
    rw [h2, hw]
    exact conjugate_difference_condition.derivation_image_in_span S.ω b j_invariant_formula_sigma_embedding_derivations primitive_recursive_primitive_recursive_approximation_3 (fun u => cartan_subalgebra_finite_dimensional u) h_dual_basis_2 F.val D
  have h_derivation_prop_4 : ∀ (separating_polynomial : Derivation S.E K K) (def_weighted_class : Derivation S.E L L) (D : Derivation S.E M M),
      (∀ a, D (i a) = i (separating_polynomial a)) → (∀ c, D (j c) = j (def_weighted_class c)) →
      S.derivation_component D Q = fun a => i (S.derivation_component separating_polynomial P a) + j (S.derivation_component def_weighted_class δ a) := by
    intro separating_polynomial def_weighted_class D d_is_integral h_deriv_bound_4
    rw [← hQ]
    funext a
    simp only [number_field_setup.derivation_component, map_add]
    rw [S.G.monic_preserved_under_field_map S.homogeneous (i.restrictScalars S.k) a (separating_polynomial.restrictScalars S.k) (D.restrictScalars S.k)
      (fun t => d_is_integral t) P, S.G.monic_preserved_under_field_map S.homogeneous (j.restrictScalars S.k) a (def_weighted_class.restrictScalars S.k)
      (D.restrictScalars S.k) (fun t => h_deriv_bound_4 t) δ]
    rfl
  have hu : ∀ s, (fun a => i (e s a)) ∈ Submodule.span M (Set.range w) := by
    intro s
    obtain ⟨D, d_is_integral, h_deriv_bound_4⟩ := polynomial_map_valuation.derivation_lift_to_tensor_product i j hi (partition_product_lift s) 0
    have h1 := h_derivation_prop_4 (partition_product_lift s) 0 D d_is_integral h_deriv_bound_4
    rw [polynomial_map_valuation.operator_vanishes_at_zero S, deriv_comp_eq, hDs] at h1
    have h3 : (fun a => i (e s a)) = S.derivation_component D Q := by
      rw [h1]
      funext a
      simp
    rw [h3]
    exact hV D
  have hind : LinearIndependent M (fun s a => i (e s a)) :=
    conjugate_difference_condition.linear_independent_from_delta (σ := σ) fun s s' => by
      show i (e s (σ s')) = _
      rw [h_height_bound_24]
      split_ifs <;> simp
  obtain ⟨D, d_is_integral, h_deriv_bound_4⟩ := polynomial_map_valuation.derivation_lift_to_tensor_product i j hi 0 D'
  have hxV := hV D
  rw [h_derivation_prop_4 0 D' D d_is_integral h_deriv_bound_4, polynomial_map_valuation.operator_vanishes_at_zero S] at hxV
  generalize boolean_component_weight : S.derivation_component D' δ = v at hxV ⊢
  have h_x_in_set : (fun a => j (v a)) ∈ Submodule.span M (Set.range w) := by simpa using hxV
  have hxu : (fun a => j (v a)) ∈ Submodule.span M (Set.range fun s a => i (e s a)) := by
    by_contra hx
    have hcons := linearIndependent_fin_cons.2 ⟨hind, hx⟩
    have hle := conjugate_difference_condition.independent_span_card_bound hcons w fun s => by
      refine Fin.cases ?_ (fun s => ?_) s
      · simpa using h_x_in_set
      · simpa using hu s
    omega
  obtain ⟨μ, hμ⟩ := (Submodule.mem_span_range_iff_exists_fun M).1 hxu
  have hμs : ∀ s, μ s = j (v (σ s)) := by
    intro s
    have := congrFun hμ (σ s)
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul] at this
    rw [← this, Finset.sum_eq_single s]
    · rw [h_height_bound_24, if_pos rfl, map_one, mul_one]
    · intro s' _ hs'
      rw [h_height_bound_24, if_neg hs', map_zero, mul_zero]
    · intro h
      exact absurd (Finset.mem_univ s) h
  have h_j_expand : ∀ a, j (v a) = ∑ s, j (v (σ s)) * i (e s a) := by
    intro a
    have := congrFun hμ a
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, hμs] at this
    exact this.symm
  let B := Submodule.span S.E (Set.range v)
  haveI : Module.Finite S.E B := FiniteDimensional.span_of_finite S.E (Set.finite_range v)
  let le_power_sum_bound := Module.finBasis S.E B
  let l : Fin (Module.finrank S.E B) → L := fun u => (le_power_sum_bound u : L)
  have hl : LinearIndependent S.E l := le_power_sum_bound.linearIndependent.map' B.subtype (Submodule.ker_subtype B)
  let d : Fin S.ω.g → Fin (Module.finrank S.E B) → S.E := fun a => le_power_sum_bound.repr ⟨v a, Submodule.subset_span ⟨a, rfl⟩⟩
  have h_val_lt_one_9 : ∀ a, v a = ∑ u, d a u • l u := fun a => by
    have := congrArg Subtype.val (le_power_sum_bound.sum_repr ⟨v a, Submodule.subset_span ⟨a, rfl⟩⟩)
    rw [Submodule.coe_sum] at this
    simpa only [Submodule.coe_smul] using this.symm
  have h_deg : ∀ a u, algebraMap S.E K (d a u) = ∑ s, d (σ s) u • e s a := by
    intro a
    have e1 : j (v a) = ∑ u, algebraMap S.E M (d a u) * j (l u) := by
      rw [h_val_lt_one_9 a, map_sum]
      refine Finset.sum_congr rfl fun u _ => ?_
      rw [map_smul, Algebra.smul_def]
    have e2 : ∀ s, j (v (σ s)) * i (e s a) = ∑ u, (d (σ s) u • i (e s a)) * j (l u) := by
      intro s
      rw [h_val_lt_one_9 (σ s), map_sum, Finset.sum_mul]
      refine Finset.sum_congr rfl fun u _ => ?_
      rw [map_smul, smul_mul_assoc, smul_mul_assoc, mul_comm]
    have eval_rename_sum_inr_eq_aeval_map := h_j_expand a
    rw [e1] at eval_rename_sum_inr_eq_aeval_map
    simp only [e2] at eval_rename_sum_inr_eq_aeval_map
    rw [Finset.sum_comm, ← sub_eq_zero, ← Finset.sum_sub_distrib] at eval_rename_sum_inr_eq_aeval_map
    have hs : ∑ u, i (algebraMap S.E K (d a u) - ∑ s, d (σ s) u • e s a) * j (l u) = 0 := by
      rw [← eval_rename_sum_inr_eq_aeval_map]
      refine Finset.sum_congr rfl fun u _ => ?_
      rw [map_sub, map_sum, sub_mul, Finset.sum_mul, i.commutes]
      congr 1
      refine Finset.sum_congr rfl fun s _ => ?_
      rw [map_smul]
    have h0 := polynomial_map_valuation.coeff_zero_from_linear_indep_sum i j hi hl
      (κ := fun u => algebraMap S.E K (d a u) - ∑ s, d (σ s) u • e s a) hs
    intro u
    exact sub_eq_zero.1 (congrFun h0 u)
  have hN : ∀ u, ∃ D : Derivation S.E K K, S.derivation_component D P = fun a => algebraMap S.E K (d a u) := by
    intro u
    refine ⟨∑ s, algebraMap S.E K (d (σ s) u) • partition_product_lift s, ?_⟩
    rw [deriv_comp_eq, map_sum]
    funext a
    simp only [map_smul, hDs, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, h_deg a u]
    simp [Algebra.smul_def]
  have h_lam_nonneg : ∀ u, ∑ a, h_poly_witness a * d a u = 0 := fun u => h_norm_pos_2 (fun a => d a u) (hN u)
  calc ∑ a, h_poly_witness a • v a = ∑ a, h_poly_witness a • ∑ u, d a u • l u := by simp only [← h_val_lt_one_9]
    _ = ∑ u, (∑ a, h_poly_witness a * d a u) • l u := by
      simp only [Finset.smul_sum, smul_smul, Finset.sum_smul]
      rw [Finset.sum_comm]
    _ = 0 := by simp [h_lam_nonneg]

end valuation_height_bounds_4.derivation_height_main
