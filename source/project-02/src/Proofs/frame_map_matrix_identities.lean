import Proofs.valuation_approximation_property
import Proofs.valuation_subring_comap_2

noncomputable section

namespace bounded_height_framework.scheme_height_bounds.extended_scheme_cofinal_bounds

open Module reduced_basis_valuation IntermediateField main_theorems_and_valuation_conditions
open scoped NNReal Classical Matrix

namespace matrix_is_condition

variable {Ω F : Type} [Field Ω] [Field F] [Algebra Ω F] [alg_closed_char_zero_with_transcendental_ext Ω F] {ρ r : ℕ}

theorem frame_map_zero (hL : frame_map_linearity) (X : Frame Ω F) (P : valuation_subring_data_reduced_basis_valuation Ω F) : X.residue_map_abbrev P 0 = 0 := by
  simpa using (hL Ω F X P 0 0 0).2

theorem frame_map_finite_sum (hL : frame_map_linearity) (X : Frame Ω F) (P : valuation_subring_data_reduced_basis_valuation Ω F) {ι : Type} (s : Finset ι)
    (f : ι → F) : X.residue_map_abbrev P (∑ i ∈ s, f i) = ∑ i ∈ s, X.residue_map_abbrev P (f i) := by
  induction s using Finset.induction_on with
  | empty => simpa using frame_map_zero hL X P
  | insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, (hL Ω F X P _ _ 0).1, ih]

theorem frame_map_smul (hL : frame_map_linearity) (X : Frame Ω F) (P : valuation_subring_data_reduced_basis_valuation Ω F) (c : Ω) (f : F) :
    X.residue_map_abbrev P (c • f) = c * X.residue_map_abbrev P f := by
  rw [Algebra.smul_def]
  exact (hL Ω F X P f 0 c).2

theorem frame_ext_vanishing_finite_set (hT : residue_sum_zero) (hL : frame_map_linearity) (E : Ext Ω F ρ r) (q : Fin ρ → F) :
    ∃ S : Finset (valuation_subring_data_reduced_basis_valuation Ω F), ∀ P ∉ S, ∀ i l, E.X.residue_map_abbrev P (E.place_product_bound P.R i * q l) = 0 := by
  choose S hS using fun p : Fin ρ × Fin ρ => hT Ω F E.X (E.h p.1 * q p.2)
  refine ⟨Finset.univ.biUnion S, fun P hP i l => ?_⟩
  unfold Ext.place_product_bound
  split_ifs
  · rw [zero_mul]
    exact frame_map_zero hL E.X P
  · exact (hS (i, l)).1 P fun h => hP (Finset.mem_biUnion.2 ⟨(i, l), Finset.mem_univ _, h⟩)

omit [alg_closed_char_zero_with_transcendental_ext Ω F] in
theorem finsum_eq_finset_sum_frame_map_matrix_invertibility {g : valuation_subring_data_reduced_basis_valuation Ω F → Ω} (S : Finset (valuation_subring_data_reduced_basis_valuation Ω F)) (h : ∀ P ∉ S, g P = 0) :
    ∑ᶠ P, g P = ∑ P ∈ S, g P :=
  finsum_eq_sum_of_support_subset g (Function.support_subset_iff'.2 h)

theorem inverse_matrix_entry_via_determinant (m : Matrix (Fin ρ) (Fin ρ) Ω) (hm : m.det ≠ 0) (k l : Fin ρ) :
    ∑ j, m⁻¹ k j * m j l = if k = l then 1 else 0 := by
  rw [← Matrix.mul_apply, Matrix.nonsing_inv_mul m (isUnit_iff_ne_zero.2 hm), Matrix.one_apply]

theorem cramer_rule_entry (m : Matrix (Fin ρ) (Fin ρ) Ω) (hm : m.det ≠ 0) (k l : Fin ρ) :
    ∑ j, m k j * m⁻¹ j l = if k = l then 1 else 0 := by
  rw [← Matrix.mul_apply, Matrix.mul_nonsing_inv m (isUnit_iff_ne_zero.2 hm), Matrix.one_apply]

theorem admissible_extension_algHom (m : Matrix (Fin ρ) (Fin ρ) Ω) (hm : m.det ≠ 0) {M : Type} [AddCommGroup M]
    [Module Ω M] (v : Fin ρ → M) (j : Fin ρ) : ∑ i, m⁻¹ j i • ∑ l, m i l • v l = v j := by
  simp_rw [Finset.smul_sum, smul_smul]
  rw [Finset.sum_comm]
  simp_rw [← Finset.sum_smul, inverse_matrix_entry_via_determinant m hm]
  simp

omit [alg_closed_char_zero_with_transcendental_ext Ω F] in
theorem ext_basis_transform_consistency (E : Ext Ω F ρ r) (m : Matrix (Fin ρ) (Fin ρ) Ω) (V : ValuationSubring F)
    (i : Fin ρ) : (E.matrix_action m).place_product_bound V i = ∑ k, m⁻¹ k i • E.place_product_bound V k := by
  dsimp only [Ext.place_product_bound, Ext.matrix_action]
  split_ifs
  · simp
  · simp [Matrix.vecMul, dotProduct, Algebra.smul_def, mul_comm]

theorem vanishing_of_scaled_eta_ratio_outside_finite_set (k : main_prop_structure) {L : Type} [Field L] [Algebra L Ω] {t : Ω} (E : Ext Ω F ρ r)
    (η : Fin ρ → F) (ξ : Fin r → F →ₗ[Ω] Ω) (hE : E.Is L t η ξ) (S : Finset (valuation_subring_data_reduced_basis_valuation Ω F))
    (hS : ∀ P ∉ S, ∀ i l, E.X.residue_map_abbrev P (E.place_product_bound P.R i * η l) = 0) :
    ∀ P ∉ S, ∀ l, E.X.residue_map_abbrev P (η l * E.a P.frame_K_of_other_place / E.X.D P.frame_K_of_other_place) = 0 := by
  intro P hP l
  have hL := k.def_X.h_frame_map_linearity
  have hM := k.def_X.valuation_log_index_multiplicative_height_valuation_decompositio
  have hη : P.upper_tail_sup (-(2 * E.X.K P)) (η l) := by
    have h1 : η l ∈ E.X.R 2 0 := hE.span ▸ Submodule.subset_span ⟨l, rfl⟩
    have h2 := (k.def_X.valuation_ring_membership Ω F ((2 : ℤ) • E.X.K + 0) (η l)).1 h1 P
    simpa using h2
  have independent_on_Z : P.upper_tail_sup (-(E.X.K P)) (η l * (E.a P.frame_K_of_other_place / E.X.D P.frame_K_of_other_place - ∑ j, E.κ j • E.place_product_bound P.R j)) :=
    P.val_mono_valuation_algebraic_properties_3 (by linarith) (P.field_valuation_mul hM hη (hE.reg P))
  have e1 : ∑ j, E.κ j • (E.place_product_bound P.R j * η l) = η l * ∑ j, E.κ j • E.place_product_bound P.R j := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun j _ => by rw [Algebra.smul_def, Algebra.smul_def]; ring
  have hsplit : η l * E.a P.frame_K_of_other_place / E.X.D P.frame_K_of_other_place =
      η l * (E.a P.frame_K_of_other_place / E.X.D P.frame_K_of_other_place - ∑ j, E.κ j • E.place_product_bound P.R j) +
        ∑ j, E.κ j • (E.place_product_bound P.R j * η l) := by
    rw [e1, ← mul_add, sub_add_cancel, mul_div_assoc]
  rw [hsplit, (hL Ω F E.X P _ _ 0).1, k.def_X.frame_vanishing_2 Ω F E.X P _ independent_on_Z, frame_map_finite_sum hL]
  simp [frame_map_smul hL, hS P hP]

theorem h_vanishes_on_U (k : main_prop_structure) {L : Type} [Field L] [Algebra L Ω] {t : Ω} (E : Ext Ω F ρ r)
    (η : Fin ρ → F) (ξ : Fin r → F →ₗ[Ω] Ω) (hE : E.Is L t η ξ) (m : Matrix (Fin ρ) (Fin ρ) Ω)
    (hm : m.det ≠ 0) : (E.matrix_action m).Is L t (fun i => ∑ j, m i j • η j) ξ := by
  have hL := k.def_X.h_frame_map_linearity
  obtain ⟨S, hS⟩ := frame_ext_vanishing_finite_set k.def_X.residue_sum_zero_2 hL E η
  have homomorphism_lift_via_surjection := vanishing_of_scaled_eta_ratio_outside_finite_set k E η ξ hE S hS
  refine ⟨?_, ?_, ?_, hE.lift, ?_, ?_, ?_, hE.can⟩
  · show _ = E.X.R 2 0
    rw [← hE.span]
    apply le_antisymm
    · rw [Submodule.span_le]
      rintro _ ⟨i, rfl⟩
      exact Submodule.sum_mem _ fun j _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨j, rfl⟩)
    · rw [Submodule.span_le]
      rintro _ ⟨j, rfl⟩
      rw [← admissible_extension_algHom m hm η j]
      exact Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)
  · rw [Fintype.linearIndependent_iff]
    intro g hg
    have h1 : ∀ l, ∑ i, g i * m i l = 0 := by
      have h0 : ∑ l, (∑ i, g i * m i l) • η l = 0 := by
        rw [← hg]
        simp_rw [Finset.sum_smul, Finset.smul_sum, smul_smul]
        exact Finset.sum_comm
      exact Fintype.linearIndependent_iff.1 hE.ind _ h0
    intro i
    calc g i = ∑ l, (∑ j, g j * m j l) * m⁻¹ l i := by
          simp_rw [Finset.sum_mul, mul_assoc]
          rw [Finset.sum_comm]
          simp_rw [← Finset.mul_sum, cramer_rule_entry m hm]
          simp
      _ = 0 := by simp [h1]
  · intro i j
    have hd : ∀ k l, ∑ P ∈ S, E.X.residue_map_abbrev P (E.place_product_bound P.R k * η l) = if k = l then 1 else 0 :=
      fun k l => by rw [← hE.dual k l, finsum_eq_finset_sum_frame_map_matrix_invertibility S fun P hP => hS P hP k l]
    have hsum : ∀ P : valuation_subring_data_reduced_basis_valuation Ω F, E.X.residue_map_abbrev P ((E.matrix_action m).place_product_bound P.R i * ∑ l, m j l • η l) =
        ∑ k, ∑ l, m⁻¹ k i * m j l * E.X.residue_map_abbrev P (E.place_product_bound P.R k * η l) := by
      intro P
      rw [ext_basis_transform_consistency, Finset.sum_mul_sum, frame_map_finite_sum hL]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [frame_map_finite_sum hL]
      refine Finset.sum_congr rfl fun l _ => ?_
      have e : m⁻¹ k i • E.place_product_bound P.R k * m j l • η l = (m⁻¹ k i * m j l) • (E.place_product_bound P.R k * η l) := by
        simp only [Algebra.smul_def, map_mul]
        ring
      rw [e, frame_map_smul hL]
    show ∑ᶠ P : valuation_subring_data_reduced_basis_valuation Ω F, E.X.residue_map_abbrev P ((E.matrix_action m).place_product_bound P.R i * ∑ l, m j l • η l) = _
    rw [finsum_eq_finset_sum_frame_map_matrix_invertibility S fun P hP => by rw [hsum]; simp [hS P hP]]
    simp_rw [hsum]
    calc ∑ P ∈ S, ∑ k, ∑ l, m⁻¹ k i * m j l * E.X.residue_map_abbrev P (E.place_product_bound P.R k * η l)
        = ∑ k, ∑ l, m⁻¹ k i * m j l * ∑ P ∈ S, E.X.residue_map_abbrev P (E.place_product_bound P.R k * η l) := by
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun k _ => ?_
          rw [Finset.sum_comm]
          simp_rw [Finset.mul_sum]
      _ = ∑ k, m j k * m⁻¹ k i := by
          simp only [hd, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq, Finset.mem_univ, ite_true]
          exact Finset.sum_congr rfl fun _ _ => mul_comm _ _
      _ = if i = j then 1 else 0 := by
          rw [cramer_rule_entry m hm]
          simp [eq_comm]
  · intro j
    have hk : ∀ l, frame_deriv_sum E.X E.a (η l) = ∑ P ∈ S, E.X.residue_map_abbrev P (η l * E.a P.frame_K_of_other_place / E.X.D P.frame_K_of_other_place) :=
      fun l => finsum_eq_finset_sum_frame_map_matrix_invertibility S fun P hP => homomorphism_lift_via_surjection P hP l
    have hsum : ∀ P : valuation_subring_data_reduced_basis_valuation Ω F, E.X.residue_map_abbrev P ((∑ l, m j l • η l) * E.a P.frame_K_of_other_place / E.X.D P.frame_K_of_other_place) =
        ∑ l, m j l * E.X.residue_map_abbrev P (η l * E.a P.frame_K_of_other_place / E.X.D P.frame_K_of_other_place) := by
      intro P
      rw [Finset.sum_mul, Finset.sum_div, frame_map_finite_sum hL]
      refine Finset.sum_congr rfl fun l _ => ?_
      rw [smul_mul_assoc, smul_div_assoc, frame_map_smul hL]
    show (m *ᵥ E.κ) j = frame_deriv_sum E.X E.a (∑ l, m j l • η l)
    unfold frame_deriv_sum
    rw [finsum_eq_finset_sum_frame_map_matrix_invertibility S fun P hP => by rw [hsum]; simp [homomorphism_lift_via_surjection P hP]]
    simp_rw [hsum, Matrix.mulVec, dotProduct, hE.pair, hk, Finset.mul_sum]
    exact Finset.sum_comm
  · intro y
    have hc : ∀ k, ∑ j, (∑ l, m j l * E.κ l) * m⁻¹ k j = E.κ k := by
      intro k
      have e : ∀ j l, m j l * E.κ l * m⁻¹ k j = m⁻¹ k j * m j l * E.κ l := fun _ _ => by ring
      simp_rw [Finset.sum_mul, e]
      rw [Finset.sum_comm]
      simp_rw [← Finset.sum_mul, inverse_matrix_entry_via_determinant m hm]
      simp
    have e : ∑ j, (E.matrix_action m).κ j • (E.matrix_action m).place_product_bound y.R j = ∑ k, E.κ k • E.place_product_bound y.R k := by
      simp_rw [ext_basis_transform_consistency]
      show ∑ j, (m *ᵥ E.κ) j • ∑ k, m⁻¹ k j • E.place_product_bound y.R k = _
      simp_rw [Matrix.mulVec, dotProduct, Finset.smul_sum, smul_smul]
      rw [Finset.sum_comm]
      simp_rw [← Finset.sum_smul, hc]
    have h := hE.reg y
    rw [← e] at h
    exact h
  · intro a j
    show (E.Ξ * mᵀ) a j = ξ a (∑ l, m j l • η l)
    rw [Matrix.mul_apply, map_sum]
    simp_rw [map_smul, ← hE.triple_from_pair, smul_eq_mul, Matrix.transpose_apply]
    exact Finset.sum_congr rfl fun _ _ => mul_comm _ _

end matrix_is_condition

theorem prop_implication_i_trivial_result : prop_implication_h_extended_scheme_cofinal_bounds_2 := fun k _ _ _ _ _ _ _ _ _ _ _ _ _ _ E η ξ hE m hm =>
  matrix_is_condition.h_vanishes_on_U k E η ξ hE m hm

end bounded_height_framework.scheme_height_bounds.extended_scheme_cofinal_bounds
