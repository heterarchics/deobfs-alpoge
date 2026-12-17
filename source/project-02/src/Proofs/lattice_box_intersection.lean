import Proofs.tensor_norm_box_property
import Proofs.tensor_box_submodule_filtration

namespace bounded_height_framework.reduced_basis_valuation.integral_closure_condition_integral_closure_valuation_correspondence

open Module TensorProduct
open scoped NNReal Classical

theorem lattice_scheme_chain_to_box_intersection : prop_chain_to_lattice_reduction_valuation_main_results_4 := by
  intro cl hK hD hL k F _ _ _ _ X E i P hi
  obtain ⟨hloc, extended_scheme_structure_instance⟩ := hK k F X
  have hz := P.valuation_uniformizer_val cl.h_val_surjective
  have norm_nonneg_z := P.valuation_uniformizer_is_nonzero cl.h_val_surjective
  set z := P.frame_K_of_other_place
  obtain ⟨h0, hKP⟩ := X.frame_derivative_and_K_identity cl.trivial_on_base cl.exists_derivation_unit cl.derivation_scaling_value cl.frame_k_formula P hz
  have shift_deriv := (hD k F X P z hz).2
  set δ := (X.D z)⁻¹ • X.D with hδ
  let V : Submodule k F := (bounded_element_submodule k E).comap (LinearMap.mulLeft k (z ^ (-E P))) ⊓ center_subring P 0
  have reg : ∀ j, ∀ s ∈ box (center_subring P 0) V, P.upper_tail_sup 0 (iterated_derivation_tensor_map δ j s) := fun j s hs =>
    box_submodule_induction (p := fun s => P.upper_tail_sup 0 (iterated_derivation_tensor_map δ j s))
      (fun u hu q hq => by
        simpa [iterated_derivation_tmul] using P.field_valuation_mul cl.valuation_log_index_multiplicative_height_valuation_decompositio ((hloc _ _ _).1 hu) ((shift_deriv q ((hloc _ _ _).1 hq.2)).1 j))
      (fun s s' h h' => by rw [map_add]; exact cl.multiplicative_to_additive_valuation k F P 0 _ _ h h') hs
  have smul_2 : ∀ f, P.upper_tail_sup 0 f → ∀ s ∈ box (center_subring P 0) V, f • s ∈ box (center_subring P 0) V := fun f hf s hs =>
    smul_tmul_mem_box_left (fun u hu => (hloc _ _ _).2 (by simpa using P.field_valuation_mul cl.valuation_log_index_multiplicative_height_valuation_decompositio hf ((hloc _ _ _).1 hu))) hs
  have main : ∀ m ≤ i, ∃ t ∈ box (center_subring P 0) V ⊓ kernel_intersection_below_degree δ m, iterated_derivation_tensor_map δ m t = 1 := by
    intro m
    induction m using Nat.strong_induction_on with
    | _ m ih =>
    intro hm
    obtain ⟨q, hq, zero_character_bounded_denominator, ho⟩ : ∃ q ∈ V, q ≠ 0 ∧ P.to_fin_conversion q = m := by
      obtain ⟨f, hf, rational_in_zmultiples_implies_zero, ho⟩ := (extended_scheme_structure_instance (E - .single P (m : ℤ))).2.2.2.2.1 (by rw [degree_sub, witt_vector_single_valuation]; omega) P
      have h1 : P.to_fin_conversion (z ^ E P * f) = m := by
        rw [cl.valuation_log_index_multiplicative_height_valuation_decompositio k F P _ _ (zpow_ne_zero _ norm_nonneg_z) rational_in_zmultiples_implies_zero, P.valuation_int_pow_scales cl.valuation_log_index_multiplicative_height_valuation_decompositio norm_nonneg_z, hz]
        simp only [Finsupp.sub_apply, Finsupp.single_eq_same] at ho
        omega
      refine ⟨_, ⟨?_, (hloc _ _ _).2 (Or.inr (by omega))⟩, mul_ne_zero (zpow_ne_zero _ norm_nonneg_z) rational_in_zmultiples_implies_zero, h1⟩
      have := frame_rank_monotone cl.valuation_ring_membership (sub_le_self E (Finsupp.single_nonneg.2 (by positivity))) hf
      simpa [zpow_ne_zero _ norm_nonneg_z] using this
    obtain ⟨q_bracket_bound, pm_identity⟩ := shift_deriv q (Or.inr (by omega))
    have ev_negation_identity := (pm_identity m).1 (Or.inr ho.ge)
    have four_arg_typed_product : ¬P.upper_tail_sup 1 (δ^[m] q) := fun h => by
      have := (pm_identity (m + 1)).2 fun j hj => (Nat.lt_succ_iff_lt_or_eq.1 hj).elim (ev_negation_identity j) fun e =>
        e ▸ (P.val_eq_zero_iff_nonunit cl (q_bracket_bound m)).2 h
      rw [P.iff_le_valuation zero_character_bounded_denominator] at this
      omega
    have elim : ∀ j ≤ m, ∃ r ∈ box (center_subring P 0) V ⊓ kernel_intersection_below_degree δ j, ∀ l, P.upper_tail_sup 1 (iterated_derivation_tensor_map δ l r - δ^[l] q) := by
      intro j
      induction j with
      | zero => exact fun _ => ⟨1 ⊗ₜ q, ⟨pure_tensor_in_box_submodule ((hloc _ _ _).2 (Or.inr (P.height_one_valuation_one cl.valuation_log_index_multiplicative_height_valuation_decompositio).ge)) hq,
          by simp [valuation_ge_zero_of_zero_poly]⟩, fun l => Or.inl (by simp [iterated_derivation_tmul])⟩
      | succ j h_sup_bound_3 =>
        intro hj
        obtain ⟨r, hr, h⟩ := h_sup_bound_3 (by omega)
        obtain ⟨t, ht, height_eq_one_when_in_ring⟩ := ih j (by omega) (by omega)
        have h1 : P.upper_tail_sup 1 (iterated_derivation_tensor_map δ j r) := by
          simpa using cl.multiplicative_to_additive_valuation k F P 1 _ _ (h j) ((P.val_eq_zero_iff_nonunit cl (q_bracket_bound j)).1 (ev_negation_identity j (by omega)))
        refine ⟨r - iterated_derivation_tensor_map δ j r • t, ⟨sub_mem hr.1 (smul_2 _ (reg j r hr.1) t ht.1), ?_⟩, fun l => ?_⟩
        · rw [iterated_derivation_succ_kernel]
          exact ⟨sub_mem hr.2 (iterated_derivation_kernel_smul_mem _ ht.2), by simp [iterated_derivation_smul_lattice_reduction_valuation_main_results, height_eq_one_when_in_ring]⟩
        · rw [map_sub, iterated_derivation_smul_lattice_reduction_valuation_main_results, sub_right_comm]
          exact P.val_sub_valuation_algebraic_properties_3 cl.valuation_log_index_multiplicative_height_valuation_decompositio cl.multiplicative_to_additive_valuation (h l) (by simpa using P.field_valuation_mul cl.valuation_log_index_multiplicative_height_valuation_decompositio h1 (reg l t ht.1))
    obtain ⟨r, hr, h⟩ := elim m le_rfl
    have h1 : ¬P.upper_tail_sup 1 (iterated_derivation_tensor_map δ m r) := fun h' => four_arg_typed_product (by simpa using P.val_sub_valuation_algebraic_properties_3 cl.valuation_log_index_multiplicative_height_valuation_decompositio cl.multiplicative_to_additive_valuation h' (h m))
    have h2 : iterated_derivation_tensor_map δ m r ≠ 0 := fun h' => h1 (Or.inl h')
    have h3 := reg m r hr.1
    rw [P.iff_le_valuation h2] at h1 h3
    exact ⟨(iterated_derivation_tensor_map δ m r)⁻¹ • r, ⟨smul_2 _ (P.integral_inv_of_unit_residue cl h2 (by omega)) r hr.1, iterated_derivation_kernel_smul_mem _ hr.2⟩,
      by rw [iterated_derivation_smul_lattice_reduction_valuation_main_results, inv_mul_cancel₀ h2]⟩
  obtain ⟨t, ht, height_eq_one_when_in_ring⟩ := main i le_rfl
  obtain ⟨h1, h2⟩ := hL k F δ (X.D z) (z ^ E P * (X.D z)⁻¹ ^ i) (z ^ (-E P)) i t ht.2
  rw [hδ, smul_inv_smul₀ h0] at h1 h2
  refine ⟨_, ⟨mul_tmul_mem_box (U' := V) (fun u hu => (hloc _ _ _).2 ?_) (fun q hq => hq.1) ht.1, h1⟩, ?_⟩
  · have : P.to_fin_conversion (z ^ E P * (X.D z)⁻¹ ^ i) = E P + i * X.K P := by
      rw [cl.valuation_log_index_multiplicative_height_valuation_decompositio k F P _ _ (zpow_ne_zero _ norm_nonneg_z) (pow_ne_zero _ (inv_ne_zero h0)), P.valuation_int_pow_scales cl.valuation_log_index_multiplicative_height_valuation_decompositio norm_nonneg_z, hz,
        P.valuation_nat_pow_scales cl.valuation_log_index_multiplicative_height_valuation_decompositio (inv_ne_zero h0), P.valuation_inv_negates cl.valuation_log_index_multiplicative_height_valuation_decompositio h0, hKP, mul_one]
    simpa using P.field_valuation_mul cl.valuation_log_index_multiplicative_height_valuation_decompositio (Or.inr this.ge) ((hloc _ _ _).1 hu)
  · rw [h2, ← hδ, height_eq_one_when_in_ring, zpow_neg, inv_pow]
    have := zpow_ne_zero (E P) norm_nonneg_z
    field_simp

end bounded_height_framework.reduced_basis_valuation.integral_closure_condition_integral_closure_valuation_correspondence
