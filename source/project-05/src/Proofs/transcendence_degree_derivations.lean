module
public import Proofs.ramification_galois_descent
public import Proofs.specialization_transcendence
public import Proofs.derivation_span_preservation

@[expose] public section

noncomputable section
namespace valuation_height_bounds_4.derivation_height_main
open MvPolynomial

namespace conjugate_difference_condition

theorem linear_independent_from_delta {K : Type} [Field K] {m g : ℕ} {e : Fin m → Fin g → K}
    {σ : Fin m → Fin g} (h : ∀ s s', e s (σ s') = if s = s' then 1 else 0) : LinearIndependent K e := by
  rw [Fintype.linearIndependent_iff]
  intro c hc s
  have := congrFun hc (σ s)
  simpa [Finset.sum_apply, h] using this

theorem independent_span_card_bound {K V : Type} [Field K] [AddCommGroup V] [Module K V]
    {a b : ℕ} {v : Fin a → V} (boolean_component_weight : LinearIndependent K v) (w : Fin b → V)
    (h : ∀ i, v i ∈ Submodule.span K (Set.range w)) : a ≤ b := by
  classical
  have h1 := linearIndependent_le_span' v boolean_component_weight (Set.range w) (by rintro _ ⟨i, rfl⟩; exact h i)
  rw [Cardinal.mk_fin] at h1
  have h2 := Fintype.card_range_le w
  rw [Fintype.card_fin] at h2
  exact (Nat.cast_le.mp h1).trans h2

theorem trdeg_upper_bound_from_spanning {E L M : Type} [Field E] [CharZero E] [Field L] [Field M] [Algebra E L] [Algebra E M]
    [Algebra L M] [IsScalarTower E L M] {n : Type} [Finite n] {ξ : n → L}
    (hξ : IntermediateField.adjoin E (Set.range ξ) = ⊤) {g r : ℕ} (W : Derivation E L L →ₗ[L] (Fin g → L))
    (hW : Function.Injective W) (w : Fin r → Fin g → M)
    (hw : ∀ D, (fun a => algebraMap L M (W D a)) ∈ Submodule.span M (Set.range w)) :
    Algebra.trdeg E L ≤ r := by
  classical
  obtain ⟨t, y, hy⟩ := derivation_extension_and_kernel_structure.transcendence_basis_exists_from_adjoin_top (C := L) hξ
  obtain ⟨b, -⟩ := derivation_extension_and_kernel_structure.dual_basis_existence_and_ratio (K := L) hy
  obtain ⟨m, e, σ, he, hδ, homogeneous_submodule_as_span⟩ := derivation_extension_and_kernel_structure.submodule_dual_basis_decomposition (LinearMap.range W)
  have htm : t ≤ m := by
    refine independent_span_card_bound (b.linearIndependent.map' W (LinearMap.ker_eq_bot.mpr hW)) e
      fun i => ?_
    show W (b i) ∈ _
    rw [homogeneous_submodule_as_span _ (LinearMap.mem_range_self W (b i))]
    exact Submodule.sum_mem _ fun s _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨s, rfl⟩)
  have h_m_le_n : m ≤ r := by
    refine independent_span_card_bound (K := M) (v := fun s a => algebraMap L M (e s a))
      (linear_independent_from_delta (σ := σ) fun s s' => ?_) w fun s => ?_
    · show algebraMap L M (e s (σ s')) = _
      rw [hδ]
      split_ifs <;> simp
    · obtain ⟨D, hD⟩ := he s
      show (fun a => algebraMap L M (e s a)) ∈ _
      rw [← hD]
      exact hw D
  rw [← hy.cardinalMk_eq_trdeg, Cardinal.mk_fin]
  exact_mod_cast htm.trans h_m_le_n

theorem algebra_map_preserves_span {E K M : Type} [CommRing E] [Field K] [Field M] [Algebra E K] [Algebra E M]
    (f : K →ₐ[E] M) {g n : ℕ} (u : Fin n → Fin g → K) {v : Fin g → K} (boolean_component_weight : v ∈ Submodule.span K (Set.range u)) :
    (fun a => f (v a)) ∈ Submodule.span M (Set.range fun t a => f (u t a)) := by
  obtain ⟨c, rfl⟩ := (Submodule.mem_span_range_iff_exists_fun K).1 boolean_component_weight
  refine (Submodule.mem_span_range_iff_exists_fun M).2 ⟨fun t => f (c t), ?_⟩
  funext a
  simp [Finset.sum_apply, map_sum, map_mul]

variable {k : Type} [Field k] {r : ℕ} {ι : Type} {ρ : ι → MvPolynomial (Fin (r + 1)) k}

theorem derivation_image_in_span (ω : gluing_data_structure_derivation_height_main ρ) {E K M : Type} [Field E] [CharZero E] [Field K] [Field M] [Algebra k E]
    [Algebra k K] [Algebra k M] [Algebra E K] [Algebra E M] [IsScalarTower k E K] [IsScalarTower k E M]
    (o : Fin (r + 1)) (ξ : Fin (r + 1) → K) {n : ℕ} {y : Fin n → K} (hy : IsTranscendenceBasis E y)
    (bas : Fin n → Derivation E K K) (scaled_transcendence_basis : ∀ i j, bas i (y j) = if i = j then 1 else 0)
    (j : K →ₐ[E] M) (D : Derivation E M M) :
    (fun a => ω.gen_element_of_index_schanuel_main_existence a o (fun l => j (ξ l)) D) ∈
      Submodule.span M (Set.range fun t a => j (ω.gen_element_of_index_schanuel_main_existence a o ξ (bas t))) := by
  classical
  let _ : Algebra K M := j.toRingHom.toAlgebra
  have : IsScalarTower E K M := .of_algebraMap_eq fun c => (j.commutes c).symm
  have exp_nilpotent_intertiner := tensor_product_transcendence_degree.derivation_algebra_map_expansion (M := M) hy bas scaled_transcendence_basis D
  have hsum : (fun a => ω.gen_element_of_index_schanuel_main_existence a o (fun l => j (ξ l)) D) =
      ∑ t, D (j (y t)) • fun a => algebraMap K M (ω.gen_element_of_index_schanuel_main_existence a o ξ (bas t)) := by
    funext a
    simp only [gluing_data_structure_derivation_height_main.gen_element_of_index_schanuel_main_existence, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, map_sum, map_mul]
    have hc : ∀ l, aeval (fun l => j (ξ l)) (ω.c a o l) = algebraMap K M (aeval ξ (ω.c a o l)) :=
      fun l => tensor_product_transcendence_degree.aeval_alg_hom_commute (j.restrictScalars k) ξ _
    have hD : ∀ l, D (j (ξ l)) = ∑ t, D (j (y t)) * algebraMap K M (bas t (ξ l)) := fun l => exp_nilpotent_intertiner (ξ l)
    simp only [hc, hD, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun t _ => Finset.sum_congr rfl fun l _ => ?_
    ring
  rw [hsum]
  exact Submodule.sum_mem _ fun t _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨t, rfl⟩)

theorem map_respects_membership {ω : gluing_data_structure_derivation_height_main ρ} {E K K' : Type} [Field E] [Field K] [Field K'] [Algebra k E] [Algebra k K]
    [Algebra k K'] [Algebra E K] [Algebra E K'] [IsScalarTower k E K'] (G : ω.group_structure_data) (hρ : aeval_scaling_coefficients ρ)
    {P : G.pointed_stalk_hom K} {p : G.pointed_stalk_hom E} (h : P.structure_equivalence_under_substitution E p) :
    P.structure_equivalence_under_substitution E (G.map hρ (IsScalarTower.toAlgHom k E K') p) := by
  intro q e hq h0
  have hm := G.base_change_map_ideal_hom_spec hρ (IsScalarTower.toAlgHom k E K') (gluing_data_structure_derivation_height_main.pointed_stalk_hom.representative_satisfies_representative_relation p)
  obtain ⟨u, -, hrep⟩ := hm.kernel_eq_image_pi_smul (gluing_data_structure_derivation_height_main.pointed_stalk_hom.representative_satisfies_representative_relation (G.map hρ (IsScalarTower.toAlgHom k E K') p))
  rw [hrep, tensor_product_transcendence_degree.aeval_homogeneous_scaling_valuation_subring_evaluation_bounds hq]
  have : aeval (fun l => (IsScalarTower.toAlgHom k E K') (p.1.rep l)) q = algebraMap E K' (aeval p.1.rep q) :=
    tensor_product_transcendence_degree.aeval_alg_hom_commute (Algebra.ofId E K') _ q
  rw [this, h q e hq h0, map_zero, mul_zero]

variable (S : number_field_setup) {K L : Type} [Field K] [Algebra S.k K] [Algebra S.E K] [IsScalarTower S.k S.E K]
  [Field L] [Algebra S.k L] [Algebra S.E L] [IsScalarTower S.k S.E L]

theorem derivation_of_mapped_poly_in_span {P : S.G.pointed_stalk_hom K} {δ : S.G.pointed_stalk_hom L} (implies_hecke_eigenvec_and_sl2_triple_3 : S.structure_equivalence_section_bundle_quotient P δ) {m p : ℕ}
    {e : Fin m → Fin S.ω.g → S.E} {lam : Fin p → Fin S.ω.g → S.E}
    (hN : ∀ v, (∃ D, S.derivation_component D P = fun a => algebraMap S.E K (v a)) ↔ v ∈ Submodule.span S.E (Set.range e))
    (is_homogeneous_2 : ∀ (M : Type) [Field M] [Algebra S.E M] (v : Fin S.ω.g → M), (∀ i, ∑ a, lam i a • v a = 0) ↔
      v ∈ Submodule.span M (Set.range fun j a => algebraMap S.E M (e j a)))
    {M : Type} [Field M] [Algebra S.k M] [Algebra S.E M] [IsScalarTower S.k S.E M] (j : L →ₐ[S.E] M)
    (D : Derivation S.E M M) :
    S.derivation_component D (S.G.map S.homogeneous (j.restrictScalars S.k) δ) ∈
      Submodule.span M (Set.range fun s a => algebraMap S.E M (e s a)) := by
  have hδ : ∀ (D' : Derivation S.E L L) i, ∑ a, lam i a • S.derivation_component D' δ a = 0 := by
    intro D' i
    refine implies_hecke_eigenvec_and_sl2_triple_3 (lam i) (fun v boolean_component_weight => ?_) D'
    have h1 := (is_homogeneous_2 S.E v).2 (by simpa using (hN v).1 boolean_component_weight)
    simpa only [smul_eq_mul] using h1 i
  have boolean_component_weight := (S.derivation_span_characterization j (fun _ : Unit => δ)
    (fun _ => S.derivation_component D (S.G.map S.homogeneous (j.restrictScalars S.k) δ))).1 ⟨D, fun _ => rfl⟩
  have hv' := Submodule.mem_map_of_mem (f := (LinearMap.proj () : (Unit → Fin S.ω.g → M) →ₗ[M] _)) boolean_component_weight
  rw [Submodule.map_span] at hv'
  refine Submodule.span_le.2 ?_ hv'
  rintro _ ⟨_, ⟨D', rfl⟩, rfl⟩
  refine (is_homogeneous_2 M _).1 fun i => ?_
  have := congrArg j (hδ D' i)
  simpa only [LinearMap.proj_apply, map_sum, map_smul, AlgHom.map_smul_of_tower, map_zero] using this

theorem equivalence_unique_up_to_constant {P : S.G.pointed_stalk_hom K} {δ : S.G.pointed_stalk_hom L} (hgen : S.is_denominator P) (implies_hecke_eigenvec_and_sl2_triple_3 : S.structure_equivalence_section_bundle_quotient P δ)
    {c c' : S.G.pointed_stalk_hom S.E} (hc : δ.structure_equivalence_under_substitution S.E c) (hc' : δ.structure_equivalence_under_substitution S.E c') :
    (P - S.const K c).structure_equivalence_under_substitution S.E (P - S.const K c') := by
  classical
  obtain ⟨o, ξ, hξ, hP, h_ratio_well_def⟩ := hgen
  obtain ⟨m, p, e, lam, -, hN, is_homogeneous_2⟩ := S.derivation_linear_independent_basis P
  obtain ⟨n, y, hy⟩ := derivation_extension_and_kernel_structure.transcendence_basis_exists_from_adjoin_top (C := K) h_ratio_well_def
  obtain ⟨bas, scaled_transcendence_basis⟩ := derivation_extension_and_kernel_structure.dual_basis_existence_and_ratio (C := K) (K := K) hy
  obtain ⟨M, _, _, _, _, i, j, hi⟩ := tensor_product_transcendence_degree.embed_two_extensions_into_common_field S.k S.E K L
  have hci : S.ω.base_point_condition o fun l => i (ξ l) :=
    ⟨hξ.1, by simp [hξ.2.1], fun i' =>
      (tensor_product_transcendence_degree.aeval_alg_hom_commute (i.restrictScalars S.k) ξ (S.ρ i')).trans (by rw [hξ.2.2 i', map_zero])⟩
  have e_x_times_x_minus_one : ∀ s, (fun a => algebraMap S.E M (e s a)) ∈
      Submodule.span M (Set.range fun t a => i (S.ω.gen_element_of_index_schanuel_main_existence a o ξ (bas t))) := by
    intro s
    obtain ⟨D, hD⟩ := (hN (e s)).2 (Submodule.subset_span ⟨s, rfl⟩)
    have boolean_component_weight : ∀ a, S.ω.gen_element_of_index_schanuel_main_existence a o ξ D = algebraMap S.E K (e s a) := fun a =>
      (S.G.p_map_decomposition S.homogeneous a (D.restrictScalars S.k) hP hξ).symm.trans (congrFun hD a)
    have h3 : (fun a => algebraMap S.E M (e s a)) = fun a => i (S.ω.gen_element_of_index_schanuel_main_existence a o ξ D) := by
      funext a
      rw [boolean_component_weight a, i.commutes]
    rw [h3]
    simpa only [AlgHom.id_apply] using
      algebra_map_preserves_span i _ (derivation_image_in_span S.ω o ξ hy (fun t => bas t) scaled_transcendence_basis (AlgHom.id S.E K) D)
  have h_closed_ball_prop : P.structure_equivalence_under_substitution S.E P := fun _ _ _ h => h
  have S1 := S.G.difference_of_maps_in_ideal S.homogeneous i j hi h_closed_ball_prop (map_respects_membership (K' := K) S.G S.homogeneous hc)
  have kth_power_subalgebra_galois_action := S.G.difference_of_maps_in_ideal S.homogeneous i j hi h_closed_ball_prop (map_respects_membership (K' := K) S.G S.homogeneous hc')
  obtain ⟨b, δ', x, nat_degree_le_delta, hx, h_local_choice, hxc, -⟩ := S1.elim_2 S.homogeneous
  have h_in_closure : IntermediateField.adjoin S.E (Set.range x) = ⊤ := by
    refine eq_top_iff.2 ?_
    rw [← h_ratio_well_def]
    refine IntermediateField.adjoin_le_iff.2 ?_
    rintro _ ⟨l, rfl⟩
    let F := IntermediateField.adjoin S.E (Set.range x)
    let j_invariant_formula_sigma_embedding_derivations : Fin (S.r + 1) → F := fun l => ⟨x l, IntermediateField.subset_adjoin S.E _ ⟨l, rfl⟩⟩
    let filtered_measure : Fin (S.r + 1) → F := fun l => algebraMap S.E F ((-c).1.rep l)
    have hPx : (P - S.G.map S.homogeneous (IsScalarTower.toAlgHom S.k S.E K) c).compatibility_condition_extension_data_boundedness
        fun l => (F.val.restrictScalars S.k) (j_invariant_formula_sigma_embedding_derivations l) := hx
    have hsy : (S.G.map S.homogeneous (IsScalarTower.toAlgHom S.k S.E K) (-c)).compatibility_condition_extension_data_boundedness
        fun l => (F.val.restrictScalars S.k) (filtered_measure l) :=
      S.G.base_change_map_ideal_hom_spec S.homogeneous (IsScalarTower.toAlgHom S.k S.E K) (gluing_data_structure_derivation_height_main.pointed_stalk_hom.representative_satisfies_representative_relation (-c))
    obtain ⟨z, hz, -⟩ := S.G.difference_evaluation_exists (F.val.restrictScalars S.k) Subtype.val_injective
      (F.val.restrictScalars S.k) j_invariant_formula_sigma_embedding_derivations filtered_measure hPx hsy hPx hsy
    rw [map_neg, sub_neg_eq_add, sub_add_cancel] at hz
    obtain ⟨u, -, h_specializes⟩ := hz.kernel_eq_image_pi_smul hP
    have ho : u * ((z o : F) : K) = 1 := by
      have := congrFun h_specializes o
      rw [hξ.2.1] at this
      simpa using this.symm
    have huF : u ∈ F := by
      rw [eq_inv_of_mul_eq_one_left ho]
      exact inv_mem (z o).2
    rw [congrFun h_specializes l]
    exact mul_mem huF (z l).2
  have h_delta_lower_bound : Algebra.trdeg S.E (IntermediateField.adjoin S.E (Set.range δ')) ≤ n := by
    let F := IntermediateField.adjoin S.E (Set.range δ')
    let adjoin_map_2 : Fin (S.r + 1) → F := fun l => ⟨δ' l, IntermediateField.subset_adjoin S.E _ ⟨l, rfl⟩⟩
    have h_lower_bound_3 : IntermediateField.adjoin S.E (Set.range adjoin_map_2) = ⊤ := by
      apply IntermediateField.lift_injective
      rw [IntermediateField.lift_adjoin, IntermediateField.lift_top, ← Set.range_comp]
      rfl
    have supported_by_k : S.ω.base_point_condition b adjoin_map_2 := ⟨h_local_choice.1, Subtype.ext h_local_choice.2.1, fun i' => Subtype.val_injective
      ((tensor_product_transcendence_degree.aeval_alg_hom_commute (F.val.restrictScalars S.k) adjoin_map_2 (S.ρ i')).symm.trans (h_local_choice.2.2 i'))⟩
    let W := tensor_product_transcendence_degree.derivation_to_linear_map_tensor_product_transcendence_degree (E := S.E) S.ω b adjoin_map_2
    have hW : Function.Injective W := by
      rw [← LinearMap.ker_eq_bot, eq_bot_iff]
      intro D hD
      rw [LinearMap.mem_ker] at hD
      have hl := S.spanning F b adjoin_map_2 supported_by_k (D.restrictScalars S.k) fun a => congrFun hD a
      rw [Submodule.mem_bot]
      refine Derivation.ext fun f => ?_
      rw [Derivation.zero_apply]
      exact derivation_extension_and_kernel_structure.derivation_vanishes_on_adjoin_algebraic_derivation_extension_and_kernel_structure D (S := Set.range adjoin_map_2)
        (by rintro _ ⟨l, rfl⟩; exact hl l)
        (isAlgebraic_algebraMap (⟨f, h_lower_bound_3 ▸ IntermediateField.mem_top⟩ : IntermediateField.adjoin S.E (Set.range adjoin_map_2)))
    obtain ⟨o', ζ, h_valuation_bound_10, hζ⟩ := gluing_data_structure_derivation_height_main.pointed_stalk_hom.projective_point_has_nonvanishing_representative S.homogeneous δ
    have h_base_point_4 : S.ω.base_point_condition o' fun l => j (ζ l) :=
      ⟨h_valuation_bound_10.1, by simp [h_valuation_bound_10.2.1], fun i' =>
        (tensor_product_transcendence_degree.aeval_alg_hom_commute (j.restrictScalars S.k) ζ (S.ρ i')).trans (by rw [h_valuation_bound_10.2.2 i', map_zero])⟩
    have h_residual_in_adjoin_2 : ∀ D, (fun a => algebraMap F M (W D a)) ∈
        Submodule.span M (Set.range fun t a => i (S.ω.gen_element_of_index_schanuel_main_existence a o ξ (bas t))) := by
      intro D
      obtain ⟨D₂, d_bound⟩ := derivation_extension_and_kernel_structure.extend_derivation_C_to_K (C := F) (K := M) D
      have h_q_plus_one_bound := S.G.base_change_map_ideal_hom_spec S.homogeneous (i.restrictScalars S.k) hP
      have card_lower_bound_3 := S.G.base_change_map_ideal_hom_spec S.homogeneous (j.restrictScalars S.k) hζ
      have discrete_gaussian_lattice : (fun a => algebraMap F M (W D a)) =
          (fun a => S.ω.gen_element_of_index_schanuel_main_existence a o (fun l => i (ξ l)) D₂) - fun a => S.ω.gen_element_of_index_schanuel_main_existence a o' (fun l => j (ζ l)) D₂ := by
        funext a
        refine Eq.trans ?_ (S.G.invariant M _ _ _ _ δ' o o' b h_q_plus_one_bound card_lower_bound_3 nat_degree_le_delta hci h_base_point_4 h_local_choice a (D₂.restrictScalars S.k))
        simp only [W, tensor_product_transcendence_degree.derivation_to_linear_map_tensor_product_transcendence_degree, LinearMap.coe_mk, AddHom.coe_mk, gluing_data_structure_derivation_height_main.gen_element_of_index_schanuel_main_existence, map_sum, map_mul]
        refine Finset.sum_congr rfl fun l _ => ?_
        congr 1
        · exact (tensor_product_transcendence_degree.aeval_alg_hom_commute (F.val.restrictScalars S.k) adjoin_map_2 _).symm
        · exact (d_bound (adjoin_map_2 l)).symm
      rw [discrete_gaussian_lattice]
      refine Submodule.sub_mem _ (derivation_image_in_span S.ω o ξ hy (fun t => bas t) scaled_transcendence_basis i D₂) ?_
      have h1 := derivation_of_mapped_poly_in_span S implies_hecke_eigenvec_and_sl2_triple_3 hN is_homogeneous_2 j D₂
      have h2 : S.derivation_component D₂ (S.G.map S.homogeneous (j.restrictScalars S.k) δ) =
          fun a => S.ω.gen_element_of_index_schanuel_main_existence a o' (fun l => j (ζ l)) D₂ :=
        funext fun a => S.G.p_map_decomposition S.homogeneous a _ card_lower_bound_3 h_base_point_4
      rw [h2] at h1
      exact Submodule.span_le.2 (Set.range_subset_iff.2 e_x_times_x_minus_one) h1
    exact trdeg_upper_bound_from_spanning h_lower_bound_3 W hW _ h_residual_in_adjoin_2
  have ht : Algebra.trdeg S.E (IntermediateField.adjoin S.E (Set.range δ')) ≤
      Algebra.trdeg S.E (IntermediateField.adjoin S.E (Set.range x)) := by
    rw [h_in_closure, IntermediateField.topEquiv.trdeg_eq, ← hy.cardinalMk_eq_trdeg, Cardinal.mk_fin]
    exact h_delta_lower_bound
  exact (S1.eq_of_specialization_with_trdeg_bound nat_degree_le_delta hx h_local_choice.2.1 hxc.2.1 ht).trans kth_power_subalgebra_galois_action

end conjugate_difference_condition

theorem main_result_42 : conjugate_difference_condition := by
  intro S K _ _ _ _ L _ _ _ _ P δ hgen implies_hecke_eigenvec_and_sl2_triple_3 c hc c' hc'
  rw [number_field_setup.mem_iff_shift]
  intro p hp
  have h2 := S.G.relation_preserved_under_map_subtraction S.homogeneous (conjugate_difference_condition.equivalence_unique_up_to_constant S hgen implies_hecke_eigenvec_and_sl2_triple_3 hc hc') (-c)
  have h3 := S.G.relation_preserved_under_map_subtraction S.homogeneous (show P.structure_equivalence_under_substitution S.E p from hp) (-(c - c'))
  simp only [number_field_setup.const, map_neg, sub_neg_eq_add, sub_add_cancel, S.G.map_scalar_tower_self_is_id S.homogeneous] at h2 h3
  show P.structure_equivalence_under_substitution S.E (p + (c - c'))
  refine h2.trans ?_
  convert h3 using 2
  rw [map_sub]
  abel_nf

end valuation_height_bounds_4.derivation_height_main
