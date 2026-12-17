import Proofs.tensor_norm_box_property
import Proofs.tensor_box_submodule_filtration

namespace bounded_height_framework.reduced_basis_valuation.integral_closure_condition_integral_closure_valuation_correspondence

open Module TensorProduct
open scoped NNReal Classical

theorem main_result_111 : implication_chain_b_lattice_reduction_valuation_main_results := by
  intro cl hm left_kernel_of_one_minus_eps L _ S n m t hsum
  obtain ⟨h_forall_k_j, hcusp, hgen, -, -, cone_witt_cond, -⟩ := hm.skel L S
  let E : ∀ v, divisor_data L (S.K v) := fun v => n • (S.X v).K + (n - 1) • S.indicator_divisor v
  let T : ∀ v, Finset (valuation_subring_data_reduced_basis_valuation L (S.K v)) := fun v =>
    (S.two_element_finset.filter fun β => β.1 = v).preimage (fun P : valuation_subring_data_reduced_basis_valuation L (S.K v) => (⟨v, P⟩ : S.dependent_pair_type))
      (fun a _ b _ h => by simpa using h)
  have hT : ∀ v P, P ∈ T v ↔ (⟨v, P⟩ : S.dependent_pair_type) ∈ S.two_element_finset := by
    intro v P
    exact ⟨fun h => (Finset.mem_filter.1 (Finset.mem_preimage.1 h)).1,
      fun h => Finset.mem_preimage.2 (Finset.mem_filter.2 ⟨h, rfl⟩)⟩
  have special_point_in_image : ∀ v P, P ∈ T v → (⟨v, P⟩ : S.dependent_pair_type) ∈ S.count_in_N := fun v P h =>
    (Finset.mem_filter.1 ((hT v P).1 h)).1
  have hE : ∀ v (P : valuation_subring_data_reduced_basis_valuation L (S.K v)), (⟨v, P⟩ : S.dependent_pair_type) ∈ S.count_in_N → E v P + 1 = n * ((S.X v).K P + 1) := by
    intro v P hP
    simp only [E, Finsupp.add_apply, Finsupp.smul_apply, smul_eq_mul, hcusp, if_pos hP]
    ring
  have submodule_eq_3 : ∀ β : S.dependent_pair_type, β ∈ S.count_in_N → β.2.to_fin_conversion (S.gen β ^ n) = n * ((S.X β.1).K β.2 + 1) := by
    intro β hβ
    rw [β.2.valuation_int_pow_scales cl.valuation_log_index_multiplicative_height_valuation_decompositio (hgen β).1, (hgen β).2, hcusp, if_pos hβ]
  have h_index_set_def : ∀ v, 0 < S.d v → ∃ f ∈ bounded_element_submodule L (E v), ∀ P ∈ T v, ∀ N ∈ Finset.Icc 1 (m ⟨v, P⟩),
      P.basis_enum P.frame_K_of_other_place N (f * S.gen ⟨v, P⟩ ^ n) = t ⟨v, P⟩ N := by
    intro v frame_derivative_formula
    refine left_kernel_of_one_minus_eps L (S.K v) (S.X v) (E v) (T v) (fun P => m ⟨v, P⟩) (fun P => S.gen ⟨v, P⟩ ^ n)
      (fun P N => t ⟨v, P⟩ N) ?_ ?_
    · intro P hP
      have extended_node_to_base := special_point_in_image v P hP
      refine ⟨zpow_ne_zero _ (hgen ⟨v, P⟩).1, ?_⟩
      show P.to_fin_conversion (S.gen ⟨v, P⟩ ^ n) = E v P + 1
      rw [submodule_eq_3 ⟨v, P⟩ extended_node_to_base, hE v P extended_node_to_base]
    · have total_coeff_degree : (E v).degree_2 = 2 * (genus_2 L (S.K v) : ℤ) - 2 + (n - 1) * S.d v := by
        have hd : S.d v = ((S.X v).K + S.indicator_divisor v).degree_2 := rfl
        rw [add_is_additive, cl.rank_formula_3] at hd
        show (n • (S.X v).K + (n - 1) • S.indicator_divisor v).degree_2 = _
        rw [add_is_additive, degree_smul, degree_smul, cl.rank_formula_3, hd]
        ring
      have hs : ∑ P ∈ T v, (m ⟨v, P⟩ : ℤ) = ∑ β ∈ S.two_element_finset with β.1 = v, (m β : ℤ) := by
        refine Finset.sum_preimage (fun P : valuation_subring_data_reduced_basis_valuation L (S.K v) => (⟨v, P⟩ : S.dependent_pair_type)) _ _ (fun β => (m β : ℤ)) fun β hβ hr => absurd ?_ hr
        obtain ⟨w, P⟩ := β
        have hw : w = v := (Finset.mem_filter.1 hβ).2
        subst hw
        exact ⟨P, rfl⟩
      have key : 2 * (genus_2 L (S.K v) : ℤ) - 2 < (E v).degree_2 - ∑ P ∈ T v, (m ⟨v, P⟩ : ℤ) := by
        rw [total_coeff_degree, hs]
        linarith [hsum v frame_derivative_formula]
      exact_mod_cast key
  choose f h_ne_zero_x hfc using h_index_set_def
  let y : ∀ i, S.K i := fun v => if h : 0 < S.d v then f v h else 0
  have h_z_nonzero : ∀ β ∈ S.count_in_N, β.2.val (y β.1 * S.gen β ^ n) = 0 := by
    intro β hβ
    apply β.2.val_one_eq cl.valuation_log_index_multiplicative_height_valuation_decompositio cl.multiplicative_to_additive_valuation cl.trivial_on_base cl.val_residue_approx
    rw [map_zero, sub_zero]
    by_cases h : 0 < S.d β.1
    · have hy : y β.1 = f β.1 h := dif_pos h
      rw [hy]
      have hf := h_ne_zero_x β.1 h
      rw [cl.valuation_ring_membership] at hf
      have hg : β.2.upper_tail_sup (n * ((S.X β.1).K β.2 + 1)) (S.gen β ^ n) := Or.inr (submodule_eq_3 β hβ).ge
      have h1 := β.2.field_valuation_mul cl.valuation_log_index_multiplicative_height_valuation_decompositio (hf β.2) hg
      refine β.2.val_mono_valuation_algebraic_properties_3 (le_of_eq ?_) h1
      have := hE β.1 β.2 hβ
      linarith
    · have hy : y β.1 = 0 := dif_neg h
      rw [hy, zero_mul]
      exact β.2.zero_base_valuation_arithmetic_laurent_series 1
  refine ⟨y, (cone_witt_cond n 0 y (fun β _ => by simp)).2 ⟨fun v => ?_, fun β hβ => ?_⟩, fun β hβ N hN => ?_⟩
  · by_cases h : 0 < S.d v
    · have hy : y v = f v h := dif_pos h
      rw [hy]
      have hle : E v ≤ n • (S.X v).K + (n • S.indicator_divisor v + (0 : ∀ i, divisor_data L (S.K i)) v) := fun P => by
        simp only [E, Finsupp.add_apply, Finsupp.smul_apply, smul_eq_mul, hcusp, Pi.zero_apply,
          add_zero]
        split_ifs <;> linarith
      exact frame_rank_monotone cl.valuation_ring_membership hle (h_ne_zero_x v h)
    · have hy : y v = 0 := dif_neg h
      rw [hy]
      exact Submodule.zero_mem _
  · rw [h_z_nonzero β hβ, h_z_nonzero (S.H_dominates_image β) (S.action_membership_equiv.2 hβ), mul_zero]
  · obtain ⟨v, P⟩ := β
    have frame_derivative_formula : 0 < S.d v := (Finset.mem_filter.1 hβ).2
    have wronskian_vanishing_membership : P ∈ T v := (hT v P).2 hβ
    have hy : y v = f v frame_derivative_formula := dif_pos frame_derivative_formula
    show P.basis_enum P.frame_K_of_other_place N (y v * S.gen ⟨v, P⟩ ^ n) = t ⟨v, P⟩ N
    rw [hy]
    exact hfc v frame_derivative_formula P wronskian_vanishing_membership N hN

end bounded_height_framework.reduced_basis_valuation.integral_closure_condition_integral_closure_valuation_correspondence
