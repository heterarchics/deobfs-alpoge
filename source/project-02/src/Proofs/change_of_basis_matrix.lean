import Proofs.reduced_basis_valuation
import Proofs.valuation_ring_hom_props_3

namespace bounded_height_framework.reduced_basis_valuation.reduced_norm_and_basis_change

open IntermediateField Module
open scoped NNReal

section Local

variable {Ω V : Type} [Field Ω] [AddCommGroup V] [Module Ω V]

theorem linear_combination_change_of_basis {r s : ℕ} {e : Fin r → V} {u : Fin s → V} {c : Matrix (Fin r) (Fin s) Ω}
    (hc : ∀ i, e i = ∑ j, c i j • u j) (a : Fin r → Ω) :
    ∑ i, a i • e i = ∑ j, (∑ i, a i * c i j) • u j := by
  simp_rw [hc, Finset.smul_sum, smul_smul, Finset.sum_smul]
  exact Finset.sum_comm

theorem matrix_composition_change_of_basis {r s q : ℕ} {e : Fin r → V} {f : Fin s → V} {u : Fin q → V}
    {M : Matrix (Fin r) (Fin s) Ω} {Q : Matrix (Fin s) (Fin q) Ω}
    (hM : ∀ i, e i = ∑ j, M i j • f j) (hQ : ∀ j, f j = ∑ k, Q j k • u k) (i : Fin r) :
    e i = ∑ k, (M * Q) i k • u k := by
  rw [hM i, linear_combination_change_of_basis hQ]
  simp [Matrix.mul_apply]

theorem identity_matrix_smul_eq_self {r : ℕ} (e : Fin r → V) (i : Fin r) : ∑ j, (1 : Matrix (Fin r) (Fin r) Ω) i j • e j = e i := by
  simp [Matrix.one_apply]

theorem matrix_uniqueness_from_linear_independence {r s : ℕ} {e : Fin r → V} (he : LinearIndependent Ω e)
    {A B : Matrix (Fin s) (Fin r) Ω} (h : ∀ i, ∑ j, A i j • e j = ∑ j, B i j • e j) : A = B := by
  ext i j
  have h0 := Fintype.linearIndependent_iff.mp he (fun k => A i k - B i k)
    (by simp [sub_smul, Finset.sum_sub_distrib, h i])
  exact sub_eq_zero.mp (h0 j)

theorem span_coefficient_matrix_existence {r s : ℕ} {e : Fin r → V} {u : Fin s → V}
    (h : ∀ i, e i ∈ Submodule.span Ω (Set.range u)) :
    ∃ c : Matrix (Fin r) (Fin s) Ω, ∀ i, e i = ∑ j, c i j • u j := by
  choose c hc using fun i => (Submodule.mem_span_range_iff_exists_fun Ω).mp (h i)
  exact ⟨c, fun i => (hc i).symm⟩

theorem complement_det_nonzero {r : ℕ} {e f : Fin r → V} (he : LinearIndependent Ω e) {M : Matrix (Fin r) (Fin r) Ω}
    (hM : ∀ i, e i = ∑ j, M i j • f j) (hf : ∀ i, f i ∈ Submodule.span Ω (Set.range e)) : M.det ≠ 0 := by
  obtain ⟨M', hM'⟩ := span_coefficient_matrix_existence hf
  have h1 : M * M' = 1 := matrix_uniqueness_from_linear_independence he fun i => by rw [← matrix_composition_change_of_basis hM hM' i, identity_matrix_smul_eq_self]
  intro h0
  have h2 := congrArg Matrix.det h1
  rw [Matrix.det_mul, h0, zero_mul, Matrix.det_one] at h2
  exact zero_ne_one h2

theorem reduced_norm_preservation_via_unimodular_matrix {b : Valuation Ω ℝ≥0} {ν : V → ℝ≥0} {r s : ℕ} {e : Fin r → V} {u : Fin s → V}
    (hu : orthogonal_basis b ν u) {c : Matrix (Fin r) (Fin s) Ω} {d : Matrix (Fin s) (Fin r) Ω}
    (hc : ∀ i, e i = ∑ j, c i j • u j) (hcd : c * d = 1) (hcb : ∀ i j, b (c i j) ≤ 1)
    (hdb : ∀ i j, b (d i j) ≤ 1) : orthogonal_basis b ν e := by
  intro a
  rw [linear_combination_change_of_basis hc a, hu]
  apply le_antisymm
  · refine Finset.sup_le fun j _ => b.map_sum_le fun i _ => ?_
    rw [map_mul]
    calc b (a i) * b (c i j) ≤ b (a i) * 1 := by gcongr; exact hcb i j
      _ = b (a i) := mul_one _
      _ ≤ _ := Finset.le_sup (f := fun i => b (a i)) (Finset.mem_univ i)
  · refine Finset.sup_le fun k _ => ?_
    have hk : a k = ∑ j, (∑ i, a i * c i j) * d j k := by
      have h1 : ∑ j, (∑ i, a i * c i j) * d j k = ∑ i, a i * (c * d) i k := by
        simp_rw [Matrix.mul_apply, Finset.sum_mul, Finset.mul_sum, mul_assoc]
        exact Finset.sum_comm
      rw [h1, hcd]
      simp [Matrix.one_apply]
    rw [hk]
    refine b.map_sum_le fun j _ => ?_
    rw [map_mul]
    calc b (∑ i, a i * c i j) * b (d j k) ≤ b (∑ i, a i * c i j) * 1 := by gcongr; exact hdb j k
      _ = b (∑ i, a i * c i j) := mul_one _
      _ ≤ _ := Finset.le_sup (f := fun j => b (∑ i, a i * c i j)) (Finset.mem_univ j)

end Local

section uniform_derivation_witness

variable {L Ω V : Type} [Field L] [Field Ω] [Algebra L Ω] [AddCommGroup V] [Module Ω V] {t : Ω}

theorem element_valuation_bound (x : Ω) : generic_valuation_property (L := L) (t := t) fun b => b.1 x ≤ 1 := by
  by_cases hx : x = 0
  · exact ⟨1, one_ne_zero, fun b _ => by simp [hx]⟩
  · exact ⟨x, hx, fun _ hb => hb.le⟩

theorem finite_conjunction_preserves_condition (hB : ∀ p q : ring_hom_data L t → Prop, generic_valuation_property p → generic_valuation_property q → generic_valuation_property fun b => p b ∧ q b)
    {ι : Type} [Fintype ι] (p : ι → ring_hom_data L t → Prop) (h : ∀ i, generic_valuation_property (p i)) :
    generic_valuation_property fun b => ∀ i, p i b := by
  classical
  have key : ∀ s : Finset ι, generic_valuation_property fun b => ∀ i ∈ s, p i b := by
    intro s
    refine Finset.induction_on s ⟨1, one_ne_zero, fun _ _ i hi => by simp at hi⟩ fun a s _ ih => ?_
    obtain ⟨x, hx, hp⟩ := hB _ _ (h a) ih
    refine ⟨x, hx, fun b hb i hi => ?_⟩
    rcases Finset.mem_insert.mp hi with rfl | hi
    · exact (hp b hb).1
    · exact (hp b hb).2 i hi
  obtain ⟨x, hx, hp⟩ := key Finset.univ
  exact ⟨x, hx, fun b hb i => hp b hb i (Finset.mem_univ i)⟩

theorem reduced_norm_invariant_under_field_iso {N : finite_intermediate_fields L t} {ν : ring_hom_data L t → V → ℝ≥0} {r : ℕ} {e : Fin r → V}
    (hr : number_field_p_adic_transfer N ν e) (γ : Ω ≃ₐ[N.1] Ω) {b b' : ring_hom_data L t} (hm : b.row_op_closed_property γ b') :
    atom_2 Ω (ν b') e = atom_2 Ω (ν b) e := by
  let σ : Matrix.SpecialLinearGroup (Fin r) Ω ≃ Matrix.SpecialLinearGroup (Fin r) Ω :=
    { toFun := Matrix.SpecialLinearGroup.map (γ.toRingEquiv : Ω →+* Ω)
      invFun := Matrix.SpecialLinearGroup.map (γ.symm.toRingEquiv : Ω →+* Ω)
      left_inv := fun g => by ext; simp
      right_inv := fun g => by ext; simp }
  let F : Matrix.SpecialLinearGroup (Fin r) Ω → ℝ≥0 := fun g => ∏ i, ν b (∑ j, g.1 i j • e j)
  calc atom_2 Ω (ν b') e = ⨅ g, F (σ g) := by
        unfold atom_2
        congr 1
        funext g
        refine Finset.prod_congr rfl fun i _ => ?_
        rw [hr γ b b' hm (fun j => g.1 i j)]
        rfl
    _ = atom_2 Ω (ν b) e := σ.iInf_comp

theorem reduced_norm_monotone_in_norm {N N' : finite_intermediate_fields L t} (hle : N.1 ≤ N'.1) {ν : ring_hom_data L t → V → ℝ≥0} {r s : ℕ}
    {e : Fin r → V} {u : Fin s → V} (hu : number_field_p_adic_transfer N ν u) {c : Matrix (Fin r) (Fin s) Ω}
    (hc : ∀ i, e i = ∑ j, c i j • u j) (pow_le_house_pow : ∀ i j, c i j ∈ N'.1) : number_field_p_adic_transfer N' ν e := by
  intro γ b b' hm a
  let γ₀ : Ω ≃ₐ[N.1] Ω := { γ.toRingEquiv with commutes' := fun x => γ.commutes ⟨x.1, hle x.2⟩ }
  have hfix : ∀ i j, γ (c i j) = c i j := fun i j => γ.commutes ⟨c i j, pow_le_house_pow i j⟩
  rw [linear_combination_change_of_basis hc, linear_combination_change_of_basis hc, hu γ₀ b b' hm]
  congr 2
  funext j
  congr 1
  show γ (∑ i, a i * c i j) = _
  simp [map_sum, map_mul, hfix]

theorem reduced_norm_main_existence (hN : ∀ b : Valuation Ω ℝ≥0, valuation_lattice_structure Ω V V b) (hM : integral_valuation_structure L t)
    {ν : ring_hom_data L t → V → ℝ≥0} {r : ℕ} {e : Fin r → V} (hA : admissible_norm ν (.span Ω (Set.range e)))
    (he : LinearIndependent Ω e) :
    (∃ N, number_field_p_adic_transfer N ν e) ∧ (generic_valuation_property fun b => orthogonal_basis b.1 (ν b) e) ∧ finite_dg_structure fun b => neg_log (atom_2 Ω (ν b) e) := by
  classical
  obtain ⟨-, N, s, u, hs, hr, ha⟩ := hA
  obtain ⟨c, hc⟩ := span_coefficient_matrix_existence (u := u) fun i => by rw [hs]; exact Submodule.subset_span ⟨i, rfl⟩
  obtain ⟨d, hd⟩ := span_coefficient_matrix_existence (u := e) fun j => by rw [← hs]; exact Submodule.subset_span ⟨j, rfl⟩
  have hcd : c * d = 1 := matrix_uniqueness_from_linear_independence he fun i => by rw [← matrix_composition_change_of_basis hc hd i, identity_matrix_smul_eq_self]
  obtain ⟨N', hle, opaque_X_property_from_group_data, -⟩ := hM.level N (Finset.univ.image fun p : Fin r × Fin s => c p.1 p.2)
  have pow_le_house_pow : ∀ i j, c i j ∈ N'.1 := fun i j => opaque_X_property_from_group_data _ (Finset.mem_image.mpr ⟨(i, j), Finset.mem_univ _, rfl⟩)
  have hR : number_field_p_adic_transfer N' ν e := reduced_norm_monotone_in_norm hle hr hc pow_le_house_pow
  have h_witness_3 : generic_valuation_property fun b => orthogonal_basis b.1 (ν b) e := by
    have h1 := finite_conjunction_preserves_condition hM.both (fun p : Fin r × Fin s => fun b => b.1 (c p.1 p.2) ≤ 1)
      fun p => element_valuation_bound _
    have h2 := finite_conjunction_preserves_condition hM.both (fun p : Fin s × Fin r => fun b => b.1 (d p.1 p.2) ≤ 1)
      fun p => element_valuation_bound _
    obtain ⟨x, hx, hp⟩ := hM.both _ _ ha (hM.both _ _ h1 h2)
    refine ⟨x, hx, fun b hb => ?_⟩
    obtain ⟨hu, hc1, moller_column_decomposition⟩ := hp b hb
    exact reduced_norm_preservation_via_unimodular_matrix hu hc hcd (fun i j => hc1 (i, j)) fun i j => moller_column_decomposition (i, j)
  refine ⟨⟨N', hR⟩, h_witness_3, ⟨N', fun b b' h_c_prime_3 => ?_⟩, ?_⟩
  · obtain ⟨γ, hm⟩ := hM.conj N' b b' h_c_prime_3
    show neg_log (atom_2 Ω (ν b) e) = neg_log (atom_2 Ω (ν b') e)
    rw [reduced_norm_invariant_under_field_iso hR γ hm]
  · obtain ⟨x, hx, hp⟩ := h_witness_3
    refine ⟨x, hx, fun b hb => ?_⟩
    show neg_log (atom_2 Ω (ν b) e) = 0
    have h1 := (hN b.1).det_divided_formula (ν b) r e 1 (hp b hb)
    rw [show (fun i => ∑ j, (1 : Matrix (Fin r) (Fin r) Ω) i j • e j) = e from funext (identity_matrix_smul_eq_self e)] at h1
    rw [h1, Matrix.det_one, map_one, valuation_one_eq_zero_reduced_basis_valuation]

theorem reduced_norm_additive_two_bases (hN : ∀ b : Valuation Ω ℝ≥0, valuation_lattice_structure Ω V V b) {ν : ring_hom_data L t → V → ℝ≥0}
    {W : Submodule Ω V} (hl : ∀ b : ring_hom_data L t, has_orthogonal_basis b.1 (ν b) W) {r s : ℕ} {e : Fin r → V} {f : Fin s → V}
    (he : LinearIndependent Ω e) (hf : LinearIndependent Ω f) (orthogonal_bracket_yields_scalar : Submodule.span Ω (Set.range e) = W)
    (approximation_bound_transfer : Submodule.span Ω (Set.range f) = W) :
    ∃ x : Ω, x ≠ 0 ∧ ∀ b : ring_hom_data L t, neg_log (atom_2 Ω (ν b) e) = neg_log (b.1 x) + neg_log (atom_2 Ω (ν b) f) := by
  have hrs : s = r := by
    have h1 := finrank_span_eq_card he
    have h2 := finrank_span_eq_card hf
    rw [orthogonal_bracket_yields_scalar] at h1
    rw [approximation_bound_transfer] at h2
    simpa using h2.symm.trans h1
  subst hrs
  have hfe : ∀ i, f i ∈ Submodule.span Ω (Set.range e) := fun i => by
    rw [orthogonal_bracket_yields_scalar, ← approximation_bound_transfer]; exact Submodule.subset_span ⟨i, rfl⟩
  obtain ⟨M, hM⟩ := span_coefficient_matrix_existence (u := f) fun i => by rw [approximation_bound_transfer, ← orthogonal_bracket_yields_scalar]; exact Submodule.subset_span ⟨i, rfl⟩
  refine ⟨M.det, complement_det_nonzero he hM hfe, fun b => ?_⟩
  obtain ⟨q, u, transcendence_basis_implies_intermediate_field_generation, hu⟩ := hl b
  have hq : q = s := by
    have h1 := finrank_span_eq_card hf
    rw [approximation_bound_transfer, has_orthogonal_basis.finrank_eq_span_dim hu transcendence_basis_implies_intermediate_field_generation] at h1
    simpa using h1
  subst hq
  obtain ⟨Q, hQ⟩ := span_coefficient_matrix_existence (u := u) fun i => by rw [transcendence_basis_implies_intermediate_field_generation, ← approximation_bound_transfer]; exact Submodule.subset_span ⟨i, rfl⟩
  have h_log_height_nonneg_2 : Q.det ≠ 0 := complement_det_nonzero hf hQ fun i => by
    rw [approximation_bound_transfer, ← transcendence_basis_implies_intermediate_field_generation]; exact Submodule.subset_span ⟨i, rfl⟩
  have h1 := (hN b.1).det_divided_formula (ν b) _ u (M * Q) hu
  have h2 := (hN b.1).det_divided_formula (ν b) _ u Q hu
  rw [← funext (matrix_composition_change_of_basis hM hQ)] at h1
  rw [← funext hQ] at h2
  rw [h1, h2, Matrix.det_mul, map_mul, log_mul_nonneg ((b.1.ne_zero_iff).mpr (complement_det_nonzero he hM hfe))
    ((b.1.ne_zero_iff).mpr h_log_height_nonneg_2)]

end uniform_derivation_witness

end bounded_height_framework.reduced_basis_valuation.reduced_norm_and_basis_change

namespace bounded_height_framework.reduced_basis_valuation

open Module
open scoped NNReal

theorem main_implication_chain_three_hypotheses : prop_h_reduced_basis_valuation := by
  intro hN hM _ L Ω _ _ _ t hb V V' V'' _ _ _ _ _ _ ν r e hA he
  have strong_approximation : ∀ b : Valuation Ω ℝ≥0, valuation_lattice_structure Ω V V b := hN Ω V V
  have hML := hM L Ω t hb
  have hfin : FiniteDimensional Ω (Submodule.span Ω (Set.range e)) :=
    FiniteDimensional.span_of_finite Ω (Set.finite_range e)
  obtain ⟨hi, homogeneous_submodule_as_span⟩ := basis_linear_independent_and_spans (Submodule.span Ω (Set.range e))
  obtain ⟨r_expression, reduced_norm_bound, h_house_bound_10⟩ := reduced_norm_and_basis_change.reduced_norm_main_existence strong_approximation hML hA he
  obtain ⟨-, -, h_finite_6⟩ := reduced_norm_and_basis_change.reduced_norm_main_existence strong_approximation hML (homogeneous_submodule_as_span ▸ hA) hi
  obtain ⟨x, hx, hxe⟩ := reduced_norm_and_basis_change.reduced_norm_additive_two_bases strong_approximation hA.1 he hi rfl homogeneous_submodule_as_span
  have hp := hML.product x hx
  have h_sum_elim_eq_2 : (fun b => neg_log (atom_2 Ω (ν b) e)) =
      (fun b : ring_hom_data L t => neg_log (b.1 x)) + fun b => neg_log (atom_2 Ω (ν b) (lift_to_extended_index (Submodule.span Ω (Set.range e)))) :=
    funext hxe
  refine ⟨h_house_bound_10, ?_, r_expression, reduced_norm_bound⟩
  unfold volume_of_submodule
  rw [h_sum_elim_eq_2, hML.integral_axioms_2.add _ _ hp.1 h_finite_6, hp.2, zero_add]

end bounded_height_framework.reduced_basis_valuation
