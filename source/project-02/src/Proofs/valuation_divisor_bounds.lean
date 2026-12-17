import Proofs.bounded_submodule_norm
import Proofs.height_divisor_axioms

noncomputable section

namespace bounded_height_framework.scheme_height_bounds.integral_element_structure

open Module reduced_basis_valuation IntermediateField MvPolynomial
open scoped NNReal Classical Pointwise MonomialOrder

section

variable {Ω F : Type} [Field Ω] [Field F] [Algebra Ω F] [alg_closed_char_zero_with_transcendental_ext Ω F]

omit [alg_closed_char_zero_with_transcendental_ext Ω F] in
theorem exists_min_and_lower_bound_of_nonzero {ι : Type} [Fintype ι] (s : ι → F) (h : ∃ i, s i ≠ 0) (P : valuation_subring_data_reduced_basis_valuation Ω F) :
    (∃ i, s i ≠ 0 ∧ P.to_fin_conversion (s i) = low s P) ∧ ∀ i, s i ≠ 0 → low s P ≤ P.to_fin_conversion (s i) := by
  have hfin : {n : ℤ | ∃ i, s i ≠ 0 ∧ P.to_fin_conversion (s i) = n}.Finite :=
    (Set.finite_range fun i => P.to_fin_conversion (s i)).subset fun n ⟨i, _, e⟩ => ⟨i, e⟩
  obtain ⟨i, hi⟩ := h
  have kernel_nonzero : {n : ℤ | ∃ i, s i ≠ 0 ∧ P.to_fin_conversion (s i) = n}.Nonempty := ⟨_, i, hi, rfl⟩
  refine ⟨Int.csInf_mem kernel_nonzero hfin.bddBelow, fun j hj => ?_⟩
  exact csInf_le hfin.bddBelow ⟨j, hj, rfl⟩

theorem neg_infimum_equals_supremum (hC : conjecture_bundle_reduced_basis_valuation) {ι : Type} [Fintype ι] (s : ι → F) (h : ∃ i, s i ≠ 0)
    (P : valuation_subring_data_reduced_basis_valuation Ω F) : neg_low_s Ω s P = -low s P := by
  unfold neg_low_s
  apply divisor_data.finite_support_sum_eval
  have hsub : (Function.support fun P : valuation_subring_data_reduced_basis_valuation Ω F => -low s P) ⊆
      ⋃ i : {i // s i ≠ 0}, {P : valuation_subring_data_reduced_basis_valuation Ω F | P.to_fin_conversion (s i) ≠ 0} := by
    intro Q hQ
    rw [Function.mem_support] at hQ
    obtain ⟨⟨i, hi, e⟩, -⟩ := exists_min_and_lower_bound_of_nonzero s h Q
    simp only [Set.mem_iUnion, Set.mem_ofPred_eq]
    refine ⟨⟨i, hi⟩, ?_⟩
    rw [e]
    intro h0
    apply hQ
    simp [h0]
  exact (Set.finite_iUnion fun i => hC.valuation_finite_support_3 Ω F _ i.2).subset hsub

omit [alg_closed_char_zero_with_transcendental_ext Ω F] in
theorem nonneg_divisor_implies_nonneg_valuation {D : divisor_data Ω F} (h : ∀ P, 0 ≤ D P) : 0 ≤ D.degree_2 :=
  Finsupp.sum_nonneg fun P _ => h P

omit [alg_closed_char_zero_with_transcendental_ext Ω F] in
theorem positive_divisor_implies_positive_valuation {D : divisor_data Ω F} (h : ∀ P, 0 ≤ D P) {P : valuation_subring_data_reduced_basis_valuation Ω F} (hP : 0 < D P) :
    0 < D.degree_2 := by
  have hm : P ∈ D.support := Finsupp.mem_support_iff.mpr hP.ne'
  have := Finset.single_le_sum (f := fun Q => D Q) (fun Q _ => h Q) hm
  have e : D.degree_2 = ∑ Q ∈ D.support, D Q := rfl
  omega

theorem finset_valuation_properties (hC : conjecture_bundle_reduced_basis_valuation) (S : Finset F) (hS : finset_nontrivial S) :
    (∀ s ∈ S, s ∈ bounded_element_submodule Ω (monomial_weight Ω S)) ∧ 0 ≤ (monomial_weight Ω S).degree_2 ∧ ∀ P : valuation_subring_data_reduced_basis_valuation Ω F,
      monomial_weight Ω S P = -low (fun s : S => (s : F)) P ∧ ∃ s ∈ S, s ≠ 0 ∧ P.to_fin_conversion s = -monomial_weight Ω S P := by
  obtain ⟨s0, hs0, h_derivation_7⟩ := hS
  have hex : ∃ i : S, (fun s : S => (s : F)) i ≠ 0 := ⟨⟨s0, hs0⟩, h_derivation_7⟩
  have h_forall_k_j : ∀ P, monomial_weight Ω S P = -low (fun s : S => (s : F)) P := fun P => neg_infimum_equals_supremum hC _ hex P
  refine ⟨fun s hs => ?_, ?_, fun P => ⟨h_forall_k_j P, ?_⟩⟩
  · rw [hC.valuation_ring_membership Ω F]
    intro P
    by_cases h0 : s = 0
    · exact Or.inl h0
    · right
      rw [h_forall_k_j, neg_neg]
      exact (exists_min_and_lower_bound_of_nonzero _ hex P).2 ⟨s, hs⟩ h0
  · have hle : ∀ P, 0 ≤ (monomial_weight Ω S + property_closed_under_division Ω s0) P := by
      intro P
      rw [Finsupp.add_apply, h_forall_k_j, valuation_agrees_with hC.valuation_finite_support_3 h_derivation_7]
      have := (exists_min_and_lower_bound_of_nonzero _ hex P).2 ⟨s0, hs0⟩ h_derivation_7
      simp only at this
      omega
    have := nonneg_divisor_implies_nonneg_valuation hle
    rwa [divisor_data.add_is_additive, hC.valuation_sep Ω F s0 h_derivation_7, add_zero] at this
  · obtain ⟨i, hi, e⟩ := (exists_min_and_lower_bound_of_nonzero _ hex P).1
    exact ⟨i, i.2, hi, by rw [h_forall_k_j, neg_neg]; exact e⟩

theorem scalar_mul_module_membership_iff (hC : conjecture_bundle_reduced_basis_valuation) (a : F) (E : divisor_data Ω F) (ha : a ≠ 0) (φ : F) :
    a * φ ∈ bounded_element_submodule Ω (E - property_closed_under_division Ω a) ↔ φ ∈ bounded_element_submodule Ω E := by
  rw [hC.valuation_ring_membership Ω F, hC.valuation_ring_membership Ω F]
  refine forall_congr' fun P => ?_
  rw [Finsupp.sub_apply, valuation_agrees_with hC.valuation_finite_support_3 ha]
  by_cases hφ : φ = 0
  · simp [hφ, valuation_subring_data_reduced_basis_valuation.upper_tail_sup]
  rw [P.iff_le_valuation (mul_ne_zero ha hφ), P.iff_le_valuation hφ, hC.valuation_log_index_multiplicative_height_valuation_decompositio Ω F P a φ ha hφ]
  omega

theorem valuation_positive_for_pair_finset (hC : conjecture_bundle_reduced_basis_valuation) (u : F) (hu : list_not_in_image Ω [u]) :
    0 < (monomial_weight Ω ({1, u} : Finset F)).degree_2 := by
  have hnc : ∀ c : Ω, u ≠ algebraMap Ω F c := hu u (by simp)
  have hu0 : u ≠ 0 := by simpa using hnc 0
  obtain ⟨P, hP⟩ : ∃ P : valuation_subring_data_reduced_basis_valuation Ω F, ¬P.upper_tail_sup 0 u := by
    by_contra h
    simp only [not_exists, not_not] at h
    obtain ⟨c, hc⟩ := hC.valuation_ring_implies_base_2 Ω F u h
    exact hnc c hc
  rw [P.iff_le_valuation hu0] at hP
  have hm := (finset_valuation_properties (Ω := Ω) hC ({1, u} : Finset F) (finset_pair_satisfies_predicate u)).1
  have h1 : ∀ Q : valuation_subring_data_reduced_basis_valuation Ω F, 0 ≤ monomial_weight Ω ({1, u} : Finset F) Q := by
    intro Q
    have := (hC.valuation_ring_membership Ω F _ 1).mp (hm 1 (by simp)) Q
    rw [Q.iff_le_valuation one_ne_zero, Q.height_one_valuation_one hC.valuation_log_index_multiplicative_height_valuation_decompositio] at this
    omega
  have h2 := (hC.valuation_ring_membership Ω F _ u).mp (hm u (by simp)) P
  rw [P.iff_le_valuation hu0] at h2
  exact positive_divisor_implies_positive_valuation h1 (P := P) (by omega)

theorem finite_set_of_large_valuation_shift (hC : conjecture_bundle_reduced_basis_valuation) (u : F) (hu : list_not_in_image Ω [u]) :
    {c : Ω | ∃ P : valuation_subring_data_reduced_basis_valuation Ω F, 2 ≤ P.to_fin_conversion (u - algebraMap Ω F c)}.Finite := by
  have hnc : ∀ c : Ω, u ≠ algebraMap Ω F c := hu u (by simp)
  obtain ⟨D, hD⟩ := hC.exists_derivation_unit Ω F u hnc
  let Φ : Frame Ω F := ⟨u, D, hD⟩
  refine ((Φ.K.support.finite_toSet).image fun P => P.val u).subset ?_
  rintro c ⟨P, hP⟩
  have kernel_nonzero : u - algebraMap Ω F c ≠ 0 := sub_ne_zero.mpr (hnc c)
  have hg : P.upper_tail_sup 1 (u - algebraMap Ω F c) := (P.iff_le_valuation kernel_nonzero).mpr (by omega)
  refine ⟨P, ?_, P.val_one_eq hC.valuation_log_index_multiplicative_height_valuation_decompositio hC.multiplicative_to_additive_valuation hC.trivial_on_base hC.val_residue_approx hg⟩
  have hz := P.valuation_uniformizer_val hC.h_val_surjective
  have norm_nonneg_z := P.valuation_uniformizer_is_nonzero hC.h_val_surjective
  obtain ⟨hDz, hK⟩ := Φ.frame_derivative_and_K_identity hC.trivial_on_base hC.exists_derivation_unit hC.derivation_scaling_value hC.frame_k_formula P hz
  set z := P.frame_K_of_other_place with z_def
  have h_frame_deriv_3 : D z ≠ 0 := hDz
  have hK' : Φ.K P = -(P.to_fin_conversion (D z)) := hK
  let a : Derivation ℤ F F := (D z)⁻¹ • D.restrictScalars ℤ
  have ha : ∀ f, a f = (D z)⁻¹ * D f := fun f => by
    simp only [a, Derivation.smul_apply, Derivation.restrictScalars_apply, smul_eq_mul]
  set h := (u - algebraMap Ω F c) / z with hh
  have hgh : u - algebraMap Ω F c = z * h := by rw [hh, mul_div_cancel₀ _ norm_nonneg_z]
  have height_bound_with_discriminant_height_and_lattice_definitions : h ≠ 0 := div_ne_zero kernel_nonzero norm_nonneg_z
  have h_sum_nonneg : 1 ≤ P.to_fin_conversion h := by
    rw [hh, P.valuation_div_subtracts hC.valuation_log_index_multiplicative_height_valuation_decompositio kernel_nonzero norm_nonneg_z, hz]
    omega
  have h_valuation_subring_2 : h ∈ P.R := (hC.valuation_ring_char Ω F P h).mpr ((P.iff_le_valuation height_bound_with_discriminant_height_and_lattice_definitions).mpr (by omega))
  have key := (hC.h_derivation_coeff_formula Ω F P z a 0 hz (fun c' => by simp [ha])).1.mpr
    (by rw [ha, inv_mul_cancel₀ h_frame_deriv_3]; exact P.R.one_mem) h h_valuation_subring_2
  have homogeneous_degree_2 : P.upper_tail_sup 0 (a h) := (hC.valuation_ring_char Ω F P _).mp key
  have h_sum_le_tower : a (u - algebraMap Ω F c) = (D z)⁻¹ := by
    rw [ha, map_sub, D.map_algebraMap, hD, sub_zero, mul_one]
  have h_indicator_eq_2 : a (u - algebraMap Ω F c) = z * a h + h * 1 := by
    rw [hgh, Derivation.leibniz, ha z, inv_mul_cancel₀ h_frame_deriv_3, smul_eq_mul, smul_eq_mul]
  have independent_on_Z : P.upper_tail_sup 1 ((D z)⁻¹) := by
    rw [← h_sum_le_tower, h_indicator_eq_2]
    refine hC.multiplicative_to_additive_valuation Ω F P 1 _ _ ?_ ?_
    · simpa using P.field_valuation_mul hC.valuation_log_index_multiplicative_height_valuation_decompositio ((P.iff_le_valuation norm_nonneg_z).mpr hz.ge) homogeneous_degree_2
    · rw [mul_one]
      exact (P.iff_le_valuation height_bound_with_discriminant_height_and_lattice_definitions).mpr h_sum_nonneg
  rw [P.iff_le_valuation (inv_ne_zero h_frame_deriv_3), P.valuation_inv_negates hC.valuation_log_index_multiplicative_height_valuation_decompositio h_frame_deriv_3] at independent_on_Z
  rw [Finset.mem_coe, Finsupp.mem_support_iff, hK']
  omega

end

theorem main_result_instance_valuation_module_main_theorems : prop_chain_to_k := by
  intro hB Ω F _ _ _ _
  exact ⟨fun S hS => finset_valuation_properties hB.1 S hS, fun a E ha φ => scalar_mul_module_membership_iff hB.1 a E ha φ,
    fun u hu => ⟨finite_set_of_large_valuation_shift hB.1 u hu, valuation_positive_for_pair_finset hB.1 u hu⟩⟩

end bounded_height_framework.scheme_height_bounds.integral_element_structure
