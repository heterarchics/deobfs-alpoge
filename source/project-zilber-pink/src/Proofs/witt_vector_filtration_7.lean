import Proofs.support_weight_truncation

noncomputable section
namespace bounded_height_framework.E.diophantine_approximation_main_3
open entropy_decomposition_determinant entropy_decomposition_determinant.module_map_teichmuller.graded_ideal_witt_constructions MvPolynomial valuation_weight_filtration

section
variable {ι φ : Type} {s : ℕ} (p : ℕ) [Fact p.Prime] (K : Type) [CommRing K] (n k : ℕ) (τ : ι → ℝ)

def bounded_support_set (N : ℤ) : Set (spanning_communicator_condition (fun _ : index_type_v1 ι φ s => n)) :=
  {a | (indicator_nonneg_real p n k τ a : ℤ) ≤ N ∧ ∀ v, a v ≠ 0 → v.1.1 = zero_label ∧ 0 < v.1.2}

def weight_filtration_witt_vector_weight_filtration : step_function_structure_entropy_decomposition_determinant (main_hypotheses_bundle_automorphic_transfer_framework_2 K (fun _ : index_type_v1 ι φ s => n)) where
  F N := (restrictSupport K (bounded_support_set (ι := ι) (φ := φ) (s := s) p n k τ N)).toAddSubgroup
  one := by
    classical
    rw [Submodule.mem_toAddSubgroup, mem_restrictSupport_iff]
    intro a ha
    have h0 : a = 0 := by
      by_contra h
      exact (mem_support_iff.1 ha) (by rw [coeff_one, if_neg (Ne.symm h)])
    subst h0
    refine ⟨by simp [indicator_nonneg_real], fun v boolean_component_weight => absurd rfl boolean_component_weight⟩
  mul := by
    intro x y a b ha hb
    rw [Submodule.mem_toAddSubgroup, mem_restrictSupport_iff] at ha hb ⊢
    intro c hc
    obtain ⟨d, hd, e, he, rfl⟩ := product_support_decomposition_graded_ideal_witt_constructions hc
    obtain ⟨moller_column_decomposition, modular_difference_expression_derivative⟩ := ha hd
    obtain ⟨he1, e2_intertwining⟩ := hb he
    refine ⟨?_, fun v boolean_component_weight => ?_⟩
    · have : indicator_nonneg_real p n k τ (d + e) = indicator_nonneg_real p n k τ d + indicator_nonneg_real p n k τ e := by
        unfold indicator_nonneg_real; exact map_add _ d e
      rw [this]; push_cast; exact add_le_add moller_column_decomposition he1
    · rw [Finsupp.add_apply] at boolean_component_weight
      by_cases h : d v = 0
      · exact e2_intertwining v (by rw [h, zero_add] at boolean_component_weight; exact boolean_component_weight)
      · exact modular_difference_expression_derivative v h

variable {p K n k τ}

theorem filtration_membership_iff {N : ℤ} {x : main_hypotheses_bundle_automorphic_transfer_framework_2 K (fun _ : index_type_v1 ι φ s => n)} :
    x ∈ (weight_filtration_witt_vector_weight_filtration p K n k τ).F N ↔ ∀ a ∈ x.support, a ∈ bounded_support_set (ι := ι) (φ := φ) (s := s) p n k τ N := by
  show x ∈ (restrictSupport K _).toAddSubgroup ↔ _
  rw [Submodule.mem_toAddSubgroup, mem_restrictSupport_iff]
  exact ⟨fun h a ha => h ha, fun h a ha => h a ha⟩

theorem witt_vector_field_monotone : Monotone (weight_filtration_witt_vector_weight_filtration (ι := ι) (φ := φ) (s := s) p K n k τ).F := by
  intro x y hxy z hz
  rw [filtration_membership_iff] at hz ⊢
  intro a ha
  exact ⟨(hz a ha).1.trans hxy, (hz a ha).2⟩

theorem witt_vector_trunc_bound_integer (m : ℕ) (c : ℤ) :
    coeff_in_filter_scaled (weight_filtration_witt_vector_weight_filtration (ι := ι) (φ := φ) (s := s) p K n k τ) 0 m (c : WittVector p (main_hypotheses_bundle_automorphic_transfer_framework_2 K (fun _ : index_type_v1 ι φ s => n))) := by
  have e : (c : WittVector p (main_hypotheses_bundle_automorphic_transfer_framework_2 K (fun _ : index_type_v1 ι φ s => n))) = ring_hom_agreement_on_vanishing_elements p ℤ _ (c : WittVector p ℤ) := by
    rw [valuation_weight_filtration.ring_hom_agreement_on_vanishing_elements, map_intCast]
  classical
  rw [e]
  refine coeff_in_filter_scaled.ring_hom_agreement_on_vanishing_elements (fun d => ?_) _
  rw [filtration_membership_iff]
  intro a ha
  have hC : algebraMap ℤ (main_hypotheses_bundle_automorphic_transfer_framework_2 K (fun _ : index_type_v1 ι φ s => n)) d = C (d : K) := by
    rw [eq_intCast, ← map_intCast (C : K →+* main_hypotheses_bundle_automorphic_transfer_framework_2 K (fun _ : index_type_v1 ι φ s => n)) d]
  rw [hC] at ha
  have h0 : a = 0 := by
    by_contra h
    exact (mem_support_iff.1 ha) (by rw [coeff_C, if_neg (Ne.symm h)])
  subst h0
  exact ⟨by simp [indicator_nonneg_real], fun v boolean_component_weight => absurd rfl boolean_component_weight⟩

theorem witt_vector_trunc_bound_one (m : ℕ) : coeff_in_filter_scaled (weight_filtration_witt_vector_weight_filtration (ι := ι) (φ := φ) (s := s) p K n k τ) 1 m (witt_vector_indeterminate p K n) := by
  classical
  intro j _
  rw [witt_vector_indeterminate, WittVector.coeff_mk]
  split_ifs with h
  · rw [filtration_membership_iff]
    intro a ha
    have ha' : Finsupp.single (⟨(zero_label, j), h.2⟩ : tree_node_tree_pullback_submodule (fun _ : index_type_v1 ι φ s => n)) 1 = a := by
      by_contra kernel_nonzero
      exact (mem_support_iff.1 ha) (by erw [coeff_X', if_neg kernel_nonzero])
    subst ha'
    refine ⟨?_, fun v boolean_component_weight => ?_⟩
    · unfold indicator_nonneg_real
      erw [Finsupp.weight_apply, Finsupp.sum_single_index (by simp)]
      simp [nat_weight_function, zero_label]
    · erw [Finsupp.single_apply] at boolean_component_weight
      split_ifs at boolean_component_weight with hv'
      · subst hv'; exact ⟨rfl, h.1⟩
      · exact absurd rfl boolean_component_weight
  · exact zero_mem _

theorem witt_vector_trunc_bound_n_minus_one (m ceil_t_pow : ℕ) :
    coeff_in_filter_scaled (weight_filtration_witt_vector_weight_filtration (ι := ι) (φ := φ) (s := s) p K n k τ) ((n - 1 : ℕ) : ℤ) m (witt_frobenius_correction_poly p K n ceil_t_pow) := by
  unfold witt_frobenius_correction_poly
  refine coeff_in_filter_scaled.height_sum_le_bounded_arithmetic_instances_3 fun i hi => ?_
  have hi' : (i : ℤ) ≤ ((n - 1 : ℕ) : ℤ) := by
    have := Finset.mem_range.1 hi; omega
  have house_pow_le_pow_house := ((witt_vector_trunc_bound_one (ι := ι) (φ := φ) (s := s) (p := p) (K := K) (n := n) (k := k) (τ := τ) m).pow i).mono
    witt_vector_field_monotone (δ := ((n - 1 : ℕ) : ℤ)) (by simpa using hi')
  exact ((witt_vector_trunc_bound_integer m _).mul house_pow_le_pow_house).of_equality (zero_add _)

end

theorem witt_coefficient_support_intersection_holds : coeff_support_intersection := by
  intro ι φ _ _ n s k τ p _ K _ ceil_t_pow j hj
  have h := witt_vector_trunc_bound_n_minus_one (ι := ι) (φ := φ) (s := s) (p := p) (K := K) (n := n) (k := k) (τ := τ) j ceil_t_pow j le_rfl
  rw [filtration_membership_iff] at h
  refine Submodule.mem_inf.2 ⟨?_, ?_⟩
  · unfold support_bounded_submodule
    rw [mem_restrictSupport_iff]
    intro a ha
    have h1 := (h a ha).1
    show indicator_nonneg_real p n k τ a ≤ (n - 1) * p ^ j
    exact_mod_cast h1
  · rw [mem_restrictSupport_iff]
    intro a ha
    exact (h a ha).2

end bounded_height_framework.E.diophantine_approximation_main_3
