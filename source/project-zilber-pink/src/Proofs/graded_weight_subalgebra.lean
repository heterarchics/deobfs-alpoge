import Proofs.support_weight_truncation

open scoped BigOperators
noncomputable section
namespace bounded_height_framework.E.diophantine_approximation_main_3
open entropy_decomposition_determinant entropy_decomposition_determinant.module_map_teichmuller.graded_ideal_witt_constructions MvPolynomial

namespace graded_weight_subalgebra

section
variable {ι φ : Type} {s : ℕ} (p : ℕ) [Fact p.Prime] (K : Type) [Field K] (n k : ℕ) (τ : ι → ℝ)

def integer_weight_function_graded_weight_subalgebra (v : tree_node_tree_pullback_submodule (fun _ : index_type_v1 ι φ s => n)) : ℤ := ((nat_weight_function n k τ v.1.1 * p ^ v.1.2 : ℕ) : ℤ)

def filtered_subalgebra_def : valuation_weight_filtration.step_function_structure_entropy_decomposition_determinant (main_hypotheses_bundle_automorphic_transfer_framework_2 K (fun _ : index_type_v1 ι φ s => n)) where
  F x := (weightedHomogeneousSubmodule K (integer_weight_function_graded_weight_subalgebra (ι := ι) (φ := φ) (s := s) p n k τ) x).toAddSubgroup
  one := by
    change (1 : main_hypotheses_bundle_automorphic_transfer_framework_2 K _) ∈ weightedHomogeneousSubmodule K _ _
    rw [mem_weightedHomogeneousSubmodule]
    exact isWeightedHomogeneous_one _ _
  mul := by
    intro x y a b ha hb
    change _ ∈ weightedHomogeneousSubmodule K _ _ at ha hb ⊢
    rw [mem_weightedHomogeneousSubmodule] at ha hb ⊢
    exact ha.mul hb

theorem finsupp_weight_eq_int_cast (a : spanning_communicator_condition (fun _ : index_type_v1 ι φ s => n)) :
    Finsupp.weight (integer_weight_function_graded_weight_subalgebra p n k τ) a = (indicator_nonneg_real p n k τ a : ℤ) := by
  rw [indicator_nonneg_real, Finsupp.weight_apply, Finsupp.weight_apply, Finsupp.sum, Finsupp.sum, Nat.cast_sum]
  refine Finset.sum_congr rfl fun v _ => ?_
  simp [integer_weight_function_graded_weight_subalgebra]

theorem weighted_homogeneous_mem_submodule {F : main_hypotheses_bundle_automorphic_transfer_framework_2 K (fun _ : index_type_v1 ι φ s => n)} {N : ℕ}
    (h : F ∈ (filtered_subalgebra_def p K n k τ).F N) : F ∈ support_exact_submodule p K n k τ N := by
  change F ∈ weightedHomogeneousSubmodule K _ _ at h
  rw [mem_weightedHomogeneousSubmodule] at h
  rw [support_exact_submodule, mem_restrictSupport_iff]
  intro a ha
  have h' := h (mem_support_iff.1 ha)
  rw [finsupp_weight_eq_int_cast] at h'
  exact_mod_cast h'

theorem witt_vector_single_element (l : index_type_v1 ι φ s) (m : ℕ) :
    valuation_weight_filtration.coeff_in_filter_scaled (filtered_subalgebra_def p K n k τ) (nat_weight_function n k τ l) m (teichm_ller_lift p (fun _ : index_type_v1 ι φ s => n) K l) := by
  intro j _
  simp only [teichm_ller_lift, WittVector.coeff_mk]
  split_ifs with h
  · change _ ∈ weightedHomogeneousSubmodule K _ _
    rw [mem_weightedHomogeneousSubmodule]
    convert isWeightedHomogeneous_X K (integer_weight_function_graded_weight_subalgebra p n k τ) (⟨(l, j), h⟩ : tree_node_tree_pullback_submodule (fun _ : index_type_v1 ι φ s => n)) using 1
    simp [integer_weight_function_graded_weight_subalgebra]
  · exact zero_mem _

theorem extend_weight_to_target (E : ℕ) (a : ι →₀ ℕ) (h : Finsupp.weight (entropy_bound_function n k τ) a ≤ E) :
    Finsupp.weight (nat_weight_function (φ := φ) (s := s) n k τ)
      (Finsupp.mapDomain Sum.inl a + Finsupp.single (zero_label : index_type_v1 ι φ s) (E - Finsupp.weight (entropy_bound_function n k τ) a)) = E := by
  rw [map_add, Finsupp.weight_apply, Finsupp.weight_apply,
    Finsupp.sum_mapDomain_index (by simp) (by intros; simp [add_mul]), Finsupp.sum_single_index (by simp)]
  change (a.sum fun l c => c • entropy_bound_function n k τ l) + (E - Finsupp.weight (entropy_bound_function n k τ) a) • 1 = E
  rw [← Finsupp.weight_apply, smul_eq_mul, mul_one]
  omega

theorem weight_as_sum_over_support (S : index_type_v1 ι φ s →₀ ℕ) :
    ∑ v ∈ S.support, (S v : ℤ) * (nat_weight_function n k τ v : ℤ) = (Finsupp.weight (nat_weight_function n k τ) S : ℤ) := by
  rw [Finsupp.weight_apply, Finsupp.sum, Nat.cast_sum]
  refine Finset.sum_congr rfl fun v _ => ?_
  simp
end

section
variable {p : ℕ} [Fact p.Prime] {S : Type} [CommRing S] {Φ : valuation_weight_filtration.step_function_structure_entropy_decomposition_determinant S} {m : ℕ}

theorem filtration_at_zero (c : ℤ) : valuation_weight_filtration.coeff_in_filter_scaled Φ 0 m (c : WittVector p S) := by
  refine Int.induction_on c ?_ ?_ ?_
  · rw [Int.cast_zero]; exact valuation_weight_filtration.coeff_in_filter_scaled.integrable_zero_2
  · intro i ih
    rw [Int.cast_add, Int.cast_one]
    exact (ih.add valuation_weight_filtration.coeff_in_filter_scaled.one_2)
  · intro i ih
    rw [Int.cast_sub, Int.cast_one, sub_eq_add_neg]
    exact ih.add valuation_weight_filtration.coeff_in_filter_scaled.one_2.neg_2

theorem witt_vector_product_bound {σ : Type} (t : Finset σ) (f : σ → WittVector p S) (e : σ → ℕ) (γ : σ → ℤ)
    (h : ∀ v ∈ t, valuation_weight_filtration.coeff_in_filter_scaled Φ (γ v) m (f v)) :
    valuation_weight_filtration.coeff_in_filter_scaled Φ (∑ v ∈ t, (e v : ℤ) * γ v) m (∏ v ∈ t, f v ^ e v) := by
  classical
  induction t using Finset.induction_on with
  | empty => rw [Finset.prod_empty, Finset.sum_empty]; exact valuation_weight_filtration.coeff_in_filter_scaled.one_2
  | insert v t boolean_component_weight ih =>
    rw [Finset.prod_insert boolean_component_weight, Finset.sum_insert boolean_component_weight]
    exact ((h v (Finset.mem_insert_self _ _)).pow (e v)).mul
      (ih fun w hw => h w (Finset.mem_insert_of_mem hw))
end

end graded_weight_subalgebra

open graded_weight_subalgebra in
theorem wit_poly_support_bound_witt_vector_weight_filtration_3 : wit_poly_support_bound_witt_vector_weight_filtration_2 := by
  intro ι κ φ _ _ _ n s k τ ρ u p _ i j _
  apply weighted_homogeneous_mem_submodule
  have key : valuation_weight_filtration.coeff_in_filter_scaled (filtered_subalgebra_def (ι := ι) (φ := φ) (s := s) p (probabilistic_independence_bounds.positive_valuation_set p) n k τ)
      (p_ring (entropy_bound_function n k τ) (ρ i) : ℤ) j (combined_aeval_witt (s := s) p n k τ ρ u (Sum.inl i)) := by
    simp only [combined_aeval_witt, system_polynomials_witt_vector_weight_filtration, hom]
    rw [map_sum]
    refine valuation_weight_filtration.coeff_in_filter_scaled.height_sum_le_bounded_arithmetic_instances_3 fun a ha => ?_
    have hwt : Finsupp.weight (entropy_bound_function n k τ) a ≤ p_ring (entropy_bound_function n k τ) (ρ i) :=
      Finset.le_sup (f := fun a => Finsupp.weight (entropy_bound_function n k τ) a) ha
    rw [aeval_monomial, eq_intCast, Finsupp.prod]
    refine (filtration_at_zero _ |>.mul (witt_vector_product_bound _ _ _ (fun v => (nat_weight_function n k τ v : ℤ))
      fun v _ => witt_vector_single_element p _ n k τ v j)).of_equality ?_
    rw [zero_add, weight_as_sum_over_support, extend_weight_to_target (φ := φ) (s := s) n k τ _ a hwt]
  have h := key j le_rfl
  rw [Nat.cast_mul, Nat.cast_pow]
  exact h

end bounded_height_framework.E.diophantine_approximation_main_3
