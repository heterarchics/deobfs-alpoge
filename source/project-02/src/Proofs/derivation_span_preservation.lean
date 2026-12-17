module
public import Proofs.derivation_height_bounds
public import Proofs.algebraic_dependence_embedding
public import Proofs.transcendence_degree_bound_3

@[expose] public section

noncomputable section
namespace valuation_height_bounds_3.derivation_height_main
open MvPolynomial
variable {k : Type} [Field k] {r : ℕ} {ι : Type} {ρ : ι → MvPolynomial (Fin (r + 1)) k}

namespace tensor_product_transcendence_degree

def derivation_to_linear_map_tensor_product_transcendence_degree (ω : gluing_data_structure_derivation_height_main ρ) {E L : Type} [Field E] [Field L] [Algebra k L] [Algebra E L] (o : Fin (r + 1))
    (x : Fin (r + 1) → L) : Derivation E L L →ₗ[L] (Fin ω.g → L) where
  toFun D a := ω.gen_element_of_index_schanuel_main_existence a o x D
  map_add' D D' := by funext a; simp [gluing_data_structure_derivation_height_main.gen_element_of_index_schanuel_main_existence, mul_add, Finset.sum_add_distrib]
  map_smul' c D := by funext a; simp [gluing_data_structure_derivation_height_main.gen_element_of_index_schanuel_main_existence, Finset.mul_sum, mul_left_comm]

theorem span_preserved_under_algebra_map_tensor_product_transcendence_degree {K M κ : Type} [Field K] [Field M] [Algebra K M] {g : ℕ} (e : κ → Fin g → K)
    {v : Fin g → K} (frame_derivative_formula : v ∈ Submodule.span K (Set.range e)) :
    (fun a => algebraMap K M (v a)) ∈ Submodule.span M (Set.range fun j a => algebraMap K M (e j a)) := by
  let f : (Fin g → K) →ₗ[K] (Fin g → M) := LinearMap.pi fun a => (Algebra.linearMap K M).comp (LinearMap.proj a)
  have h1 : f v ∈ (Submodule.span K (Set.range e)).map f := Submodule.mem_map_of_mem frame_derivative_formula
  rw [Submodule.map_span, ← Set.range_comp] at h1
  exact Submodule.span_le_restrictScalars K M _ h1

theorem derivation_image_in_span (ω : gluing_data_structure_derivation_height_main ρ) {E K M : Type} [Field E] [CharZero E] [Field K] [Field M] [Algebra k E]
    [Algebra k K] [Algebra k M] [Algebra E K] [Algebra E M] [IsScalarTower k E K] [IsScalarTower k E M]
    (o : Fin (r + 1)) (ξ : Fin (r + 1) → K) (hgen : IntermediateField.adjoin E (Set.range ξ) = ⊤) {m : ℕ}
    (e : Fin m → Fin ω.g → E)
    (he : ∀ D : Derivation E K K,
      (fun a => ω.gen_element_of_index_schanuel_main_existence a o ξ D) ∈ Submodule.span K (Set.range fun j a => algebraMap E K (e j a)))
    (j : K →ₐ[E] M) (D : Derivation E M M) :
    (fun a => ω.gen_element_of_index_schanuel_main_existence a o (fun l => j (ξ l)) D) ∈
      Submodule.span M (Set.range fun j a => algebraMap E M (e j a)) := by
  classical
  obtain ⟨n, y, hy⟩ := derivation_extension_and_kernel_structure.transcendence_basis_exists_from_adjoin_top (C := K) hgen
  obtain ⟨bas, scaled_transcendence_basis⟩ := derivation_extension_and_kernel_structure.dual_basis_existence_and_ratio (C := K) (K := K) hy
  letI : Algebra K M := j.toRingHom.toAlgebra
  haveI : IsScalarTower E K M := .of_algebraMap_eq fun c => (j.commutes c).symm
  have exp_nilpotent_intertiner := derivation_algebra_map_expansion (M := M) hy (fun i => bas i) scaled_transcendence_basis D
  have hsum : (fun a => ω.gen_element_of_index_schanuel_main_existence a o (fun l => j (ξ l)) D) =
      ∑ i, D (j (y i)) • fun a => algebraMap K M (ω.gen_element_of_index_schanuel_main_existence a o ξ (bas i)) := by
    funext a
    simp only [gluing_data_structure_derivation_height_main.gen_element_of_index_schanuel_main_existence, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, map_sum, map_mul]
    have hc : ∀ l, aeval (fun l => j (ξ l)) (ω.c a o l) = algebraMap K M (aeval ξ (ω.c a o l)) :=
      fun l => aeval_alg_hom_commute (j.restrictScalars k) ξ _
    have hD : ∀ l, D (j (ξ l)) = ∑ i, D (j (y i)) * algebraMap K M (bas i (ξ l)) := fun l => exp_nilpotent_intertiner (ξ l)
    simp only [hc, hD, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun l _ => ?_
    ring
  rw [hsum]
  refine Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ ?_
  have := span_preserved_under_algebra_map_tensor_product_transcendence_degree (M := M) _ (he (bas i))
  simpa [← IsScalarTower.algebraMap_apply] using this

end tensor_product_transcendence_degree

namespace gluing_data_structure_derivation_height_main.group_structure_data
variable {ω : gluing_data_structure_derivation_height_main ρ} {E K : Type} [Field E] [Field K] [Algebra k E] [Algebra k K] [Algebra E K]
  [IsScalarTower k E K]

theorem map_respects_membership (G : ω.group_structure_data) (hρ : abelian_function_data ρ) {P : G.pointed_stalk_hom K} {p : G.pointed_stalk_hom E}
    (h : P.zero_preserving_map E p) : P.zero_preserving_map E (G.map hρ (IsScalarTower.toAlgHom k E K) p) := by
  intro q e hq h0
  have hm := G.base_change_map_ideal_hom_spec hρ (IsScalarTower.toAlgHom k E K) (pointed_stalk_hom.representative_satisfies_representative_relation p)
  obtain ⟨u, -, hrep⟩ := hm.kernel_eq_image_pi_smul (pointed_stalk_hom.representative_satisfies_representative_relation (G.map hρ (IsScalarTower.toAlgHom k E K) p))
  rw [hrep, tensor_product_transcendence_degree.aeval_homogeneous_scaling_valuation_subring_evaluation_bounds hq]
  have : aeval (fun l => (IsScalarTower.toAlgHom k E K) (p.1.rep l)) q = algebraMap E K (aeval p.1.rep q) :=
    tensor_product_transcendence_degree.aeval_alg_hom_commute (Algebra.ofId E K) _ q
  rw [this, h q e hq h0, map_zero, mul_zero]

theorem map_scalar_tower_self_is_id (G : ω.group_structure_data) (hρ : abelian_function_data ρ) (t : G.pointed_stalk_hom E) :
    G.map hρ (IsScalarTower.toAlgHom k E E) t = t := by
  have h1 := G.map_map_composition_hahn_series_coefficients_and_embeddings hρ (IsScalarTower.toAlgHom k E E) (IsScalarTower.toAlgHom k E E) t
  have h2 : (IsScalarTower.toAlgHom k E E).comp (IsScalarTower.toAlgHom k E E) = IsScalarTower.toAlgHom k E E := by
    ext; simp
  rw [h2] at h1
  exact G.map_injective_hahn_series_coefficients_and_embeddings hρ _ h1

end gluing_data_structure_derivation_height_main.group_structure_data

theorem derivation_triple_closure_property_derivation_height_main_2 : tensor_product_transcendence_degree := by
  intro k _ _ r ι ρ hρ ω G homogeneous_submodule_as_span E K _ _ _ _ _ _ _ o ξ P hξ hP hgen hconst p q s hp hq hs
  classical
  haveI : CharZero E := charZero_of_injective_algebraMap (algebraMap k E).injective
  obtain ⟨m, e, he⟩ := hconst
  have h_all_e_in_k2 : ∀ D : Derivation E K K, (fun a => ω.gen_element_of_index_schanuel_main_existence a o ξ D) ∈
      Submodule.span K (Set.range fun j a => algebraMap E K (e j a)) := fun D => (he _).1 ⟨D, trivial, rfl⟩
  let U := Submodule.span E (Set.range e)
  let h_shift_le_out := Module.finBasis E U
  let u : Fin (Module.finrank E U) → Fin ω.g → E := fun j => (h_shift_le_out j : Fin ω.g → E)
  have hu : LinearIndependent E u := h_shift_le_out.linearIndependent.map' U.subtype (Submodule.ker_subtype U)
  have h_u_distinct : ∀ j, e j ∈ Submodule.span E (Set.range u) := fun j => by
    have hj : e j ∈ U := Submodule.subset_span ⟨j, rfl⟩
    rw [Submodule.mem_span_range_iff_exists_fun]
    refine ⟨h_shift_le_out.repr ⟨e j, hj⟩, ?_⟩
    have := congrArg Subtype.val (h_shift_le_out.sum_repr ⟨e j, hj⟩)
    rw [Submodule.coe_sum] at this
    simpa only [Submodule.coe_smul] using this
  obtain ⟨K₂, _, _, _, _, i, i', hi⟩ := tensor_product_transcendence_degree.embed_two_extensions_into_common_field k E K K
  have h_closed_ball_prop : P.zero_preserving_map E P := fun _ _ _ h => h
  have hPs := G.map_respects_membership hρ hs
  have S1 := G.difference_of_maps_in_ideal hρ i i' hi h_closed_ball_prop hPs
  have kth_power_subalgebra_galois_action := G.difference_of_maps_in_ideal hρ i i' hi hp hq
  obtain ⟨b, δ, x, nat_degree_le_delta, hx, h_local_choice, hxc, -⟩ := S1.elim_2 hρ
  have h_in_closure : IntermediateField.adjoin E (Set.range x) = ⊤ := by
    refine eq_top_iff.2 ?_
    rw [← hgen]
    refine IntermediateField.adjoin_le_iff.2 ?_
    rintro _ ⟨l, rfl⟩
    let F := IntermediateField.adjoin E (Set.range x)
    let j_invariant_formula_sigma_embedding_derivations : Fin (r + 1) → F := fun l => ⟨x l, IntermediateField.subset_adjoin E _ ⟨l, rfl⟩⟩
    let filtered_measure : Fin (r + 1) → F := fun l => algebraMap E F ((-s).1.rep l)
    have hPx : (P - G.map hρ (IsScalarTower.toAlgHom k E K) s).compatibility_condition_extension_data_boundedness fun l => (F.val.restrictScalars k) (j_invariant_formula_sigma_embedding_derivations l) := hx
    have hsy : (G.map hρ (IsScalarTower.toAlgHom k E K) (-s)).compatibility_condition_extension_data_boundedness fun l => (F.val.restrictScalars k) (filtered_measure l) :=
      G.base_change_map_ideal_hom_spec hρ (IsScalarTower.toAlgHom k E K) (gluing_data_structure_derivation_height_main.pointed_stalk_hom.representative_satisfies_representative_relation (-s))
    obtain ⟨z, hz, -⟩ := G.difference_evaluation_exists (F.val.restrictScalars k) Subtype.val_injective
      (F.val.restrictScalars k) j_invariant_formula_sigma_embedding_derivations filtered_measure hPx hsy hPx hsy
    rw [map_neg, sub_neg_eq_add, sub_add_cancel] at hz
    obtain ⟨c, -, h_specializes⟩ := hz.kernel_eq_image_pi_smul hP
    have ho : c * ((z o : F) : K) = 1 := by
      have := congrFun h_specializes o
      rw [hξ.2.1] at this
      simpa using this.symm
    have hcF : c ∈ F := by
      rw [eq_inv_of_mul_eq_one_left ho]
      exact inv_mem (z o).2
    rw [congrFun h_specializes l]
    exact mul_mem hcF (z l).2
  have h_delta_lower_bound : Algebra.trdeg E (IntermediateField.adjoin E (Set.range δ)) ≤ Algebra.trdeg E K := by
    let L := IntermediateField.adjoin E (Set.range δ)
    let adjoin_map_2 : Fin (r + 1) → L := fun l => ⟨δ l, IntermediateField.subset_adjoin E _ ⟨l, rfl⟩⟩
    have h_lower_bound_2 : IntermediateField.adjoin E (Set.range adjoin_map_2) = ⊤ := by
      apply IntermediateField.lift_injective
      rw [IntermediateField.lift_adjoin, IntermediateField.lift_top, ← Set.range_comp]
      rfl
    have supported_by_k : ω.base_point_condition b adjoin_map_2 := ⟨h_local_choice.1, Subtype.ext h_local_choice.2.1, fun i => Subtype.val_injective
      ((tensor_product_transcendence_degree.aeval_alg_hom_commute (L.val.restrictScalars k) adjoin_map_2 (ρ i)).symm.trans (h_local_choice.2.2 i))⟩
    let W := tensor_product_transcendence_degree.derivation_to_linear_map_tensor_product_transcendence_degree (E := E) ω b adjoin_map_2
    have hW : Function.Injective W := by
      rw [← LinearMap.ker_eq_bot, eq_bot_iff]
      intro D hD
      rw [LinearMap.mem_ker] at hD
      have hl := homogeneous_submodule_as_span L b adjoin_map_2 supported_by_k (D.restrictScalars k) fun a => congrFun hD a
      rw [Submodule.mem_bot]
      refine Derivation.ext fun f => ?_
      rw [Derivation.zero_apply]
      exact derivation_extension_and_kernel_structure.derivation_vanishes_on_adjoin_algebraic_derivation_extension_and_kernel_structure D (S := Set.range adjoin_map_2)
        (by rintro _ ⟨l, rfl⟩; exact hl l)
        (isAlgebraic_algebraMap (⟨f, h_lower_bound_2 ▸ IntermediateField.mem_top⟩ : IntermediateField.adjoin E (Set.range adjoin_map_2)))
    have span_ne_bot : Submodule.span K₂ (Set.range fun j a => algebraMap E K₂ (e j a)) ≤
        Submodule.span K₂ (Set.range fun j a => algebraMap E K₂ (u j a)) :=
      Submodule.span_le.2 (Set.range_subset_iff.2 fun j => tensor_product_transcendence_degree.span_preserved_under_algebra_map_tensor_product_transcendence_degree u (h_u_distinct j))
    have hc : ∀ j : K →ₐ[E] K₂, ω.base_point_condition o fun l => j (ξ l) := fun j =>
      ⟨hξ.1, by simp [hξ.2.1], fun i =>
        (tensor_product_transcendence_degree.aeval_alg_hom_commute (j.restrictScalars k) ξ (ρ i)).trans (by rw [hξ.2.2 i, map_zero])⟩
    have h_residual_in_adjoin : ∀ D, (fun a => algebraMap L K₂ (W D a)) ∈
        Submodule.span K₂ (Set.range fun j a => algebraMap E K₂ (u j a)) := by
      intro D
      obtain ⟨D₂, d_bound⟩ := derivation_extension_and_kernel_structure.extend_derivation_C_to_K (C := L) (K := K₂) D
      have h_q_plus_one_bound := G.base_change_map_ideal_hom_spec hρ (i.restrictScalars k) hP
      have card_lower_bound_3 := G.base_change_map_ideal_hom_spec hρ (i'.restrictScalars k) hP
      have discrete_gaussian_lattice : (fun a => algebraMap L K₂ (W D a)) =
          (fun a => ω.gen_element_of_index_schanuel_main_existence a o (fun l => i (ξ l)) D₂) - fun a => ω.gen_element_of_index_schanuel_main_existence a o (fun l => i' (ξ l)) D₂ := by
        funext a
        refine Eq.trans ?_ (G.invariant K₂ _ _ _ _ δ o o b h_q_plus_one_bound card_lower_bound_3 nat_degree_le_delta (hc i) (hc i') h_local_choice a (D₂.restrictScalars k))
        simp only [W, tensor_product_transcendence_degree.derivation_to_linear_map_tensor_product_transcendence_degree, LinearMap.coe_mk, AddHom.coe_mk, gluing_data_structure_derivation_height_main.gen_element_of_index_schanuel_main_existence, map_sum, map_mul]
        refine Finset.sum_congr rfl fun l _ => ?_
        congr 1
        · exact (tensor_product_transcendence_degree.aeval_alg_hom_commute (L.val.restrictScalars k) adjoin_map_2 _).symm
        · exact (d_bound (adjoin_map_2 l)).symm
      rw [discrete_gaussian_lattice]
      exact span_ne_bot (Submodule.sub_mem _ (tensor_product_transcendence_degree.derivation_image_in_span ω o ξ hgen e h_all_e_in_k2 i D₂)
        (tensor_product_transcendence_degree.derivation_image_in_span ω o ξ hgen e h_all_e_in_k2 i' D₂))
    have h1 := tensor_product_transcendence_degree.trdeg_upper_bound_from_spanning (M := K₂) h_lower_bound_2 W hW u h_residual_in_adjoin
    have h2 := tensor_product_transcendence_degree.trdeg_lower_bound_from_independent hgen (tensor_product_transcendence_degree.derivation_to_linear_map_tensor_product_transcendence_degree (E := E) ω o ξ) u hu
      fun j => by
        obtain ⟨D, -, hD⟩ := (he _).2 (tensor_product_transcendence_degree.span_preserved_under_algebra_map_tensor_product_transcendence_degree (M := K) e (h_shift_le_out j).2)
        exact ⟨D, hD⟩
    exact h1.trans h2
  have ht : Algebra.trdeg E (IntermediateField.adjoin E (Set.range δ)) ≤
      Algebra.trdeg E (IntermediateField.adjoin E (Set.range x)) := by
    rw [h_in_closure, IntermediateField.topEquiv.trdeg_eq]; exact h_delta_lower_bound
  have sup_det_linear_independence := S1.eq_of_specialization_with_trdeg_bound nat_degree_le_delta hx h_local_choice.2.1 hxc.2.1 ht
  have ring_hom_row_transfer := G.relation_preserved_under_map_subtraction hρ (sup_det_linear_independence.trans kth_power_subalgebra_galois_action) (-s)
  simpa only [map_neg, G.map_scalar_tower_self_is_id hρ, sub_neg_eq_add, sub_add_cancel] using ring_hom_row_transfer

end valuation_height_bounds_3.derivation_height_main
