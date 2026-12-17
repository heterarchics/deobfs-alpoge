module
public import Proofs.transcendence_degree_bound_2
public import Proofs.aeval_valuation_subring
public import Proofs.algebraic_dependence_embedding

@[expose] public section

noncomputable section
namespace valuation_height_bounds_4.derivation_height_main
namespace def_main_prop_8
open MvPolynomial gluing_data_structure_derivation_height_main
variable {k : Type} [Field k] {r : ℕ} {ι : Type} {ρ : ι → MvPolynomial (Fin (r + 1)) k} {ω : gluing_data_structure_derivation_height_main ρ}

theorem map_respects_membership (G : ω.group_structure_data) (hρ : aeval_scaling_coefficients ρ) {E K L : Type} [Field E] [Field K] [Field L]
    [Algebra k E] [Algebra k K] [Algebra k L] [Algebra E K] [Algebra E L] [IsScalarTower k E L] {P : G.pointed_stalk_hom K}
    {p : G.pointed_stalk_hom E} (h : P.structure_equivalence_under_substitution E p) : P.structure_equivalence_under_substitution E (G.map hρ (IsScalarTower.toAlgHom k E L) p) := by
  intro q e hq h0
  have hm := G.base_change_map_ideal_hom_spec hρ (IsScalarTower.toAlgHom k E L) (pointed_stalk_hom.representative_satisfies_representative_relation p)
  obtain ⟨u, -, hrep⟩ := hm.kernel_eq_image_pi_smul (pointed_stalk_hom.representative_satisfies_representative_relation (G.map hρ (IsScalarTower.toAlgHom k E L) p))
  rw [hrep, tensor_product_transcendence_degree.aeval_homogeneous_scaling_valuation_subring_evaluation_bounds hq]
  have : aeval (fun l => (IsScalarTower.toAlgHom k E L) (p.1.rep l)) q = algebraMap E L (aeval p.1.rep q) :=
    tensor_product_transcendence_degree.aeval_alg_hom_commute (Algebra.ofId E L) _ q
  rw [this, h q e hq h0, map_zero, mul_zero]

theorem aeval_composition_scalar_tower_valuation_subring_evaluation_bounds {E T : Type} [Field E] [Algebra k E] [CommRing T] [Algebra k T] [Algebra E T]
    [IsScalarTower k E T] (c : Fin (r + 1) → E) (t : Fin (r + 1) → T)
    (p : MvPolynomial (Fin (r + 1) ⊕ Fin (r + 1)) k) :
    aeval t (aeval (Sum.elim (fun m => C (c m)) X) p : MvPolynomial (Fin (r + 1)) E) =
      aeval (Sum.elim (fun m => algebraMap E T (c m)) t) p := by
  have := tensor_product_transcendence_degree.aeval_alg_hom_commute ((aeval t).restrictScalars k : MvPolynomial (Fin (r + 1)) E →ₐ[k] T)
    (Sum.elim (fun m => C (c m)) X) p
  have h_sum_elim_eq_2 : (fun l => ((aeval t).restrictScalars k : MvPolynomial (Fin (r + 1)) E →ₐ[k] T)
      (Sum.elim (fun m => C (c m)) X l)) = Sum.elim (fun m => algebraMap E T (c m)) t := by
    funext s
    cases s <;> simp
  rw [h_sum_elim_eq_2, AlgHom.restrictScalars_apply] at this
  exact this.symm

theorem nonzero_element_survives_alg_closed_map_tensor_product_transcendence_degree {E A : Type} [Field E] [IsAlgClosed E] [CommRing A] [IsDomain A]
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
  rw [AlgHom.comp_apply, Ne, map_eq_zero_iff ψ ψ.toRingHom.injective, Ideal.Quotient.mkₐ_eq_mk,
    Ideal.Quotient.eq_zero_iff_mem]
  exact haJ

theorem aeval_nonzero_preserved_under_vanishing {E L : Type} [Field E] [Field L] [Algebra k L] [Algebra E L] {V : ω.pointed_stalk_hom L}
    {y y' : Fin (r + 1) → L} (hy : V.compatibility_condition_extension_data_boundedness y) (hy' : V.compatibility_condition_extension_data_boundedness y') {Q : MvPolynomial (Fin (r + 1)) E} {e : ℕ}
    (hQ : Q.IsHomogeneous e) (h : aeval y Q ≠ 0) : aeval y' Q ≠ 0 := by
  obtain ⟨u, hu, rfl⟩ := hy.kernel_eq_image_pi_smul hy'
  rw [tensor_product_transcendence_degree.aeval_homogeneous_scaling_valuation_subring_evaluation_bounds hQ]
  exact mul_ne_zero (pow_ne_zero _ hu) h

theorem aeval_in_valuation_subring_mv_poly_coefficient_bounds {E K : Type} [Field E] [Field K] [Algebra E K] (O : ValuationSubring K)
    (hE : ∀ c, algebraMap E K c ∈ O) {y : Fin (r + 1) → K} (hy : ∀ l, y l ∈ O) (p : MvPolynomial (Fin (r + 1)) E) :
    aeval y p ∈ O := by
  induction p using MvPolynomial.induction_on with
  | C a => rw [aeval_C]; exact hE a
  | add p q hp hq => rw [map_add]; exact add_mem hp hq
  | mul_X p l hp => rw [map_mul, aeval_X]; exact mul_mem hp (hy l)

end def_main_prop_8

open MvPolynomial gluing_data_structure_derivation_height_main

theorem main_result_12 : def_main_prop_8 := by
  intro k _ _ r ι ρ hρ ω G E K _ _ _ _ _ _ _ o ξ P hξ hP hgen
  classical
  obtain ⟨d, L, _, _, _, _, W, exponent_bound_approximation_framework, morphism_to_option_family, w_continuous_on, cont_diff_at, total_degree_le_n, hmax⟩ := def_main_prop_8.surj_units_and_elements G hρ E
  obtain ⟨K₂, _, _, _, _, i, i', hi⟩ := tensor_product_transcendence_degree.embed_two_extensions_into_common_field k E K L
  let Z : G.pointed_stalk_hom K₂ := G.map hρ (i.restrictScalars k) P - G.map hρ (i'.restrictScalars k) W
  obtain ⟨orthogonal_pair_l, z, hz, nonvanishing_rep⟩ := gluing_data_structure_derivation_height_main.pointed_stalk_hom.projective_point_has_nonvanishing_representative hρ Z
  let K₀ := IntermediateField.adjoin E (Set.range z)
  let ζ : Fin (r + 1) → K₀ := fun l => ⟨z l, IntermediateField.subset_adjoin E _ ⟨l, rfl⟩⟩
  have h_valuation_bound_10 : ω.base_point_condition orthogonal_pair_l ζ := ⟨hz.1, Subtype.ext hz.2.1, fun i => Subtype.val_injective
    ((tensor_product_transcendence_degree.aeval_alg_hom_commute (K₀.val.restrictScalars k) ζ (ρ i)).symm.trans (hz.2.2 i))⟩
  have adjoin_range_eq_top : IntermediateField.adjoin E (Set.range ζ) = ⊤ := by
    apply IntermediateField.lift_injective
    rw [IntermediateField.lift_adjoin, IntermediateField.lift_top, ← Set.range_comp]
    rfl
  refine ⟨K₀, inferInstance, inferInstance, inferInstance, inferInstance, orthogonal_pair_l, ζ, h_valuation_bound_10, adjoin_range_eq_top, ?_⟩
  intro q hq
  obtain ⟨to_rat_alg_hom, h_choose_q, h_28⟩ := exists_homogeneous_component_matching_at_coordinate q orthogonal_pair_l q.totalDegree le_rfl
  set Q : MvPolynomial (Fin (r + 1)) E := X orthogonal_pair_l * to_rat_alg_hom with q_zero_eq
  have hQ : Q.IsHomogeneous (1 + q.totalDegree) := (isHomogeneous_X E orthogonal_pair_l).mul h_choose_q
  have h_q_plus_one_bound : ∀ {R : Type} [Field R] [Algebra E R] (y : Fin (r + 1) → R), y orthogonal_pair_l = 1 → aeval y Q = aeval y q := by
    intro R _ _ y hy
    rw [q_zero_eq, map_mul, aeval_X, hy, one_mul, h_28 R y hy]
  have h_log_height_nonneg_2 : ∀ {R : Type} [Field R] [Algebra E R] (y : Fin (r + 1) → R), y orthogonal_pair_l = 0 → aeval y Q = 0 := by
    intro R _ _ y hy
    rw [q_zero_eq, map_mul, aeval_X, hy, zero_mul]
  have hQs : ∀ {R : Type} [Field R] [Algebra E R] (y : Fin (r + 1) → R), y orthogonal_pair_l ≠ 0 →
      aeval y Q = y orthogonal_pair_l ^ (1 + q.totalDegree) * aeval ((y orthogonal_pair_l)⁻¹ • y) q := by
    intro R _ _ y hy
    rw [← h_q_plus_one_bound _ (by simp [hy]), tensor_product_transcendence_degree.aeval_homogeneous_scaling_valuation_subring_evaluation_bounds hQ, ← mul_assoc, ← mul_pow,
      mul_inv_cancel₀ hy, one_pow, one_mul]
  have hQz : aeval z Q ≠ 0 := by
    rw [h_q_plus_one_bound z hz.2.1]
    intro h0
    have h1 : K₀.val (aeval ζ q) = 0 := (tensor_product_transcendence_degree.aeval_alg_hom_commute K₀.val ζ q).symm.trans h0
    exact hq (by simpa using h1)
  have h_w_prime_times_w : W.structure_equivalence_under_substitution E W := fun _ _ _ h => h
  have weighted_summable_submodule : ∀ (p : G.pointed_stalk_hom E) (x : Fin (r + 1) → E), P.structure_equivalence_under_substitution E p → p.compatibility_condition_extension_data_boundedness x →
      ∃ (s : G.pointed_stalk_hom E) (c : Fin (r + 1) → E) (j : Fin G.n), W.structure_equivalence_under_substitution E s ∧ s.compatibility_condition_extension_data_boundedness c ∧
        aeval (fun l => aeval (Sum.elim x c) (G.law j l)) Q ≠ 0 := by
    intro p x hPp hpx
    let graph_subalgebra := G.map hρ (IsScalarTower.toAlgHom k E L) p
    have S := G.difference_of_maps_in_ideal hρ i i' hi (def_main_prop_8.map_respects_membership G hρ (L := L) hPp) h_w_prime_times_w
    obtain ⟨b, δ, x', h_embedding_3, hx', h_local_choice, hxc, -⟩ := S.elim_2 hρ
    have hsub : (G.map hρ (IsScalarTower.toAlgHom k E L) p - (graph_subalgebra - W)).compatibility_condition_extension_data_boundedness morphism_to_option_family := by
      rw [sub_sub_cancel]; exact cont_diff_at
    have ht : Algebra.trdeg E (IntermediateField.adjoin E (Set.range δ)) ≤
        Algebra.trdeg E (IntermediateField.adjoin E (Set.range x')) :=
      (hmax K₂ Z b δ h_embedding_3 h_local_choice).trans (total_degree_le_n.trans (def_main_prop_8.trdeg_bound_from_difference_kernel G hρ hx' p hsub w_continuous_on.2.1))
    have S' := S.eq_of_specialization_with_trdeg_bound h_embedding_3 hx' h_local_choice.2.1 hxc.2.1 ht
    have h_aeval_ne_zero_6 : aeval Z.1.rep Q ≠ 0 := def_main_prop_8.aeval_nonzero_preserved_under_vanishing nonvanishing_rep (gluing_data_structure_derivation_height_main.pointed_stalk_hom.representative_satisfies_representative_relation Z) hQ hQz
    have hpW : aeval (graph_subalgebra - W).1.rep Q ≠ 0 := fun h0 => h_aeval_ne_zero_6 (S' Q _ hQ h0)
    have hxL : graph_subalgebra.compatibility_condition_extension_data_boundedness fun l => IsScalarTower.toAlgHom k E L (x l) := G.base_change_map_ideal_hom_spec hρ _ hpx
    obtain ⟨j, relative_measure_of_cell_submodule, hjl⟩ := G.complete L graph_subalgebra W _ _ hxL cont_diff_at
    have theorem_aux := G.sound L graph_subalgebra W _ _ hxL cont_diff_at j relative_measure_of_cell_submodule hjl
    have hT : aeval (fun l => aeval (Sum.elim (fun l => IsScalarTower.toAlgHom k E L (x l)) morphism_to_option_family) (G.law j l)) Q ≠ 0 :=
      def_main_prop_8.aeval_nonzero_preserved_under_vanishing (gluing_data_structure_derivation_height_main.pointed_stalk_hom.representative_satisfies_representative_relation _) theorem_aux hQ hpW
    let T : MvPolynomial (Fin (r + 1)) E :=
      bind₁ (fun l => (aeval (Sum.elim (fun m => C (x m)) X) (G.law j l) : MvPolynomial (Fin (r + 1)) E)) Q
    have h_universal_claim : ∀ {R : Type} [CommRing R] [Algebra k R] [Algebra E R] [IsScalarTower k E R]
        (t : Fin (r + 1) → R),
        aeval t T = aeval (fun l => aeval (Sum.elim (fun m => algebraMap E R (x m)) t) (G.law j l)) Q := by
      intro R _ _ _ _ t
      simp only [T, aeval_bind₁, def_main_prop_8.aeval_composition_scalar_tower_valuation_subring_evaluation_bounds]
    have hT' : aeval morphism_to_option_family T ≠ 0 := by rw [h_universal_claim]; exact hT
    let A := (aeval morphism_to_option_family : MvPolynomial (Fin (r + 1)) E →ₐ[E] L).range
    let y_coord : Fin (r + 1) → A := fun l => ⟨morphism_to_option_family l, X l, aeval_X morphism_to_option_family l⟩
    have h_aeval_bound : ∀ p : MvPolynomial (Fin (r + 1)) E, ((aeval y_coord p : A) : L) = aeval morphism_to_option_family p := fun p =>
      (tensor_product_transcendence_degree.aeval_alg_hom_commute A.val y_coord p).symm
    haveI : Algebra.FiniteType E A := Algebra.FiniteType.of_surjective
      (aeval morphism_to_option_family : MvPolynomial (Fin (r + 1)) E →ₐ[E] L).rangeRestrict (AlgHom.rangeRestrict_surjective _)
    have h_mem_3 : aeval y_coord T ≠ 0 := fun h0 => hT' (by rw [← h_aeval_bound, h0]; rfl)
    obtain ⟨φ, hφ⟩ := def_main_prop_8.nonzero_element_survives_alg_closed_map_tensor_product_transcendence_degree (E := E) h_mem_3
    let c : Fin (r + 1) → E := fun l => φ (y_coord l)
    have h_phi_zero : φ (aeval y_coord T) = aeval c T := (tensor_product_transcendence_degree.aeval_alg_hom_commute φ y_coord T).symm
    have h_rho_lower_bound : ∀ i, aeval c (ρ i) = 0 := fun i => by
      have h1 : aeval y_coord (ρ i) = 0 := Subtype.val_injective
        ((tensor_product_transcendence_degree.aeval_alg_hom_commute (A.val.restrictScalars k) y_coord (ρ i)).symm.trans (w_continuous_on.2.2 i))
      have h2 := tensor_product_transcendence_degree.aeval_alg_hom_commute (φ.restrictScalars k) y_coord (ρ i)
      rw [h1, map_zero] at h2
      exact h2
    have hcb : c exponent_bound_approximation_framework = 1 := by
      have : y_coord exponent_bound_approximation_framework = 1 := Subtype.ext w_continuous_on.2.1
      simp [c, this]
    obtain ⟨s, hs⟩ := gluing_data_structure_derivation_height_main.pointed_stalk_hom.common_zero_gives_projective_point (ω := ω) hρ h_rho_lower_bound ⟨exponent_bound_approximation_framework, w_continuous_on.1, by rw [hcb]; exact one_ne_zero⟩
    have hWs : W.structure_equivalence_under_substitution E s :=
      gluing_data_structure_derivation_height_main.pointed_stalk_hom.eq_of_alg_hom_image (A.val) Subtype.val_injective φ y_coord cont_diff_at hs
    refine ⟨s, c, j, hWs, hs, ?_⟩
    have h2 := h_universal_claim (R := E) c
    simp only [Algebra.algebraMap_self, RingHom.id_apply] at h2
    rw [← h2, ← h_phi_zero]
    exact hφ
  obtain ⟨AuxiliaryDataStructure, h_decomposition, hcov⟩ := def_main_prop_8.surjective_onto_interval G hρ hP (fun s => W.structure_equivalence_under_substitution E s) Q hQ (by omega) weighted_summable_submodule
  refine ⟨AuxiliaryDataStructure.length, fun j => (AuxiliaryDataStructure.get j).1, fun j => ((AuxiliaryDataStructure.get j).2 orthogonal_pair_l)⁻¹ • (AuxiliaryDataStructure.get j).2, fun j => ?_, ?_⟩
  · obtain ⟨hWs, has_fderiv_series, q_in_witt_ideal⟩ := h_decomposition _ (List.get_mem AuxiliaryDataStructure j)
    have hy0 : (AuxiliaryDataStructure.get j).2 orthogonal_pair_l ≠ 0 := fun h0 => q_in_witt_ideal (h_log_height_nonneg_2 _ h0)
    have hx1 : (((AuxiliaryDataStructure.get j).2 orthogonal_pair_l)⁻¹ • (AuxiliaryDataStructure.get j).2) orthogonal_pair_l = 1 := by
      rw [Pi.smul_apply, smul_eq_mul, inv_mul_cancel₀ hy0]
    have h_remaining_13 := has_fderiv_series.smul (inv_ne_zero hy0)
    refine ⟨h_remaining_13, ?_, ?_⟩
    · have h_closed_ball_prop : P.structure_equivalence_under_substitution E P := fun _ _ _ h => h
      have kth_power_subalgebra_galois_action := G.difference_of_maps_in_ideal hρ i i' hi h_closed_ball_prop (def_main_prop_8.map_respects_membership G hρ (L := K) hWs)
      have normalized_ratio_eq_p := (gluing_data_structure_derivation_height_main.pointed_stalk_hom.base_change_iff_aeval_vanishing nonvanishing_rep h_remaining_13 hz.2.1 hx1).1 kth_power_subalgebra_galois_action
      intro q' hq'
      apply normalized_ratio_eq_p
      have := tensor_product_transcendence_degree.aeval_alg_hom_commute K₀.val ζ q'
      rw [hq', map_zero] at this
      exact this
    · rw [hQs _ hy0] at q_in_witt_ideal
      exact right_ne_zero_of_mul q_in_witt_ideal
  · intro O hE hint
    obtain ⟨t, ht, h_key_input, inv_mul_eq_one_2⟩ := hcov O hE hint
    obtain ⟨j, rfl⟩ := List.mem_iff_get.1 ht
    refine ⟨j, ?_⟩
    obtain ⟨-, -, q_in_witt_ideal⟩ := h_decomposition _ ht
    have hy0 : (AuxiliaryDataStructure.get j).2 orthogonal_pair_l ≠ 0 := fun h0 => q_in_witt_ideal (h_log_height_nonneg_2 _ h0)
    have h_aeval_eq_6 : aeval (AuxiliaryDataStructure.get j).2 Q = (AuxiliaryDataStructure.get j).2 orthogonal_pair_l * aeval (AuxiliaryDataStructure.get j).2 to_rat_alg_hom := by
      rw [q_zero_eq, map_mul, aeval_X]
    have ha0 : aeval (AuxiliaryDataStructure.get j).2 to_rat_alg_hom ≠ 0 := fun h0 => q_in_witt_ideal (by rw [h_aeval_eq_6, h0, mul_zero])
    have hinv : ((AuxiliaryDataStructure.get j).2 orthogonal_pair_l)⁻¹ ∈ O := by
      have : ((AuxiliaryDataStructure.get j).2 orthogonal_pair_l)⁻¹ = aeval (AuxiliaryDataStructure.get j).2 to_rat_alg_hom * (aeval (AuxiliaryDataStructure.get j).2 Q)⁻¹ := by
        rw [h_aeval_eq_6, mul_inv, mul_left_comm, mul_inv_cancel₀ ha0, mul_one]
      rw [this]
      exact mul_mem (def_main_prop_8.aeval_in_valuation_subring_mv_poly_coefficient_bounds O hE h_key_input to_rat_alg_hom) inv_mul_eq_one_2
    refine ⟨fun l => ?_, ?_⟩
    · simpa only [Pi.smul_apply, smul_eq_mul] using mul_mem hinv (h_key_input l)
    · have h := hQs _ hy0
      have : (aeval (((AuxiliaryDataStructure.get j).2 orthogonal_pair_l)⁻¹ • (AuxiliaryDataStructure.get j).2) q)⁻¹ =
          (AuxiliaryDataStructure.get j).2 orthogonal_pair_l ^ (1 + q.totalDegree) * (aeval (AuxiliaryDataStructure.get j).2 Q)⁻¹ := by
        rw [h, mul_inv, ← mul_assoc, mul_inv_cancel₀ (pow_ne_zero _ hy0), one_mul]
      rw [this]
      exact mul_mem (pow_mem (h_key_input orthogonal_pair_l) _) inv_mul_eq_one_2

end valuation_height_bounds_4.derivation_height_main
