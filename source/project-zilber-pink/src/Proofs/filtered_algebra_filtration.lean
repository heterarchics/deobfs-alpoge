module
public import Proofs.witt_polynomial_variable

@[expose] public section

noncomputable section
namespace entropy_decomposition_determinant.module_map_teichmuller.graded_ideal_witt_constructions.variable_filtration_witt_coefficient
open MvPolynomial valuation_weight_filtration

variable {p : ℕ} {ι : Type} {dep : ι → ℕ} {K : Type} [CommRing K] [DecidableEq ι]

theorem map_additivity_witt_vector_filtration_construction (a b : spanning_communicator_condition dep) : iterated_power_tower_bounded_height_finiteness p (a + b) = iterated_power_tower_bounded_height_finiteness p a + iterated_power_tower_bounded_height_finiteness p b := by
  ext l; exact map_add (Finsupp.weight _) a b

theorem map_zero_witt_vector_filtration_construction : iterated_power_tower_bounded_height_finiteness p (0 : spanning_communicator_condition dep) = 0 := by
  ext l; exact map_zero (Finsupp.weight _)

theorem finsupp_map_single (v : tree_node_tree_pullback_submodule dep) (l : ι) :
    iterated_power_tower_bounded_height_finiteness p (Finsupp.single v 1) l = if v.1.1 = l then p ^ v.1.2 else 0 := by
  rw [iterated_power_tower_bounded_height_finiteness, Finsupp.weight_single, one_smul]

variable (p dep K) in
def filtered_subalgebra_def (l : ι) : step_function_structure_entropy_decomposition_determinant (main_hypotheses_bundle_automorphic_transfer_framework_2 (main_hypotheses_bundle_automorphic_transfer_framework_2 K dep) dep) where
  F x :=
    { carrier := {G | ∀ I, ∀ a ∈ (G.coeff I).support, ((iterated_power_tower_bounded_height_finiteness p a l + iterated_power_tower_bounded_height_finiteness p I l : ℕ) : ℤ) = x}
      zero_mem' := fun I a ha => by simp at ha
      add_mem' := fun {G H} hG hH I a ha => by
        rw [AddMonoidAlgebra.coeff_add, Finsupp.add_apply] at ha
        rcases Finset.mem_union.mp (support_add ha) with h | h
        exacts [hG I a h, hH I a h]
      neg_mem' := fun {G} hG I a ha => hG I a (by simpa using ha) }
  one := by
    intro I a ha
    rw [coeff_one] at ha
    split_ifs at ha with h
    · subst h
      rw [← C_1] at ha
      rw [weighted_grading_homomorphism.constant_polynomial_support_is_zero ha, map_zero_witt_vector_filtration_construction]
      simp
    · simp at ha
  mul := by
    intro x y G H hG hH I a ha
    rw [coeff_mul] at ha
    obtain ⟨⟨I₁, I₂⟩, hI, ha'⟩ := Finset.mem_biUnion.mp (support_sum ha)
    obtain ⟨a₁, h₁, a₂, h₂, rfl⟩ := Finset.mem_add.mp (support_mul _ _ ha')
    have hI' : I₁ + I₂ = I := by simpa using hI
    rw [← hG I₁ a₁ h₁, ← hH I₂ a₂ h₂, ← hI', map_additivity_witt_vector_filtration_construction, map_additivity_witt_vector_filtration_construction]
    simp only [Pi.add_apply]
    push_cast
    ring

theorem nested_monomial_in_filtration (l : ι) (I a : spanning_communicator_condition dep) (c : K) :
    (monomial I (monomial a c) : main_hypotheses_bundle_automorphic_transfer_framework_2 (main_hypotheses_bundle_automorphic_transfer_framework_2 K dep) dep) ∈
      (filtered_subalgebra_def p dep K l).F (iterated_power_tower_bounded_height_finiteness p a l + iterated_power_tower_bounded_height_finiteness p I l : ℕ) := by
  intro J b hb
  have left_kernel_of_one_minus_eps : I = J := by_contra fun hIJ => by simp [coeff_monomial, hIJ] at hb
  subst left_kernel_of_one_minus_eps
  rw [coeff_monomial, if_pos rfl] at hb
  rw [Finset.mem_singleton.1 (support_monomial_subset hb)]

private theorem nested_monomial_in_filtration_int {l : ι} {I a : spanning_communicator_condition dep} {c : K} {x : ℤ}
    (h : ((iterated_power_tower_bounded_height_finiteness p a l + iterated_power_tower_bounded_height_finiteness p I l : ℕ) : ℤ) = x) :
    (monomial I (monomial a c) : main_hypotheses_bundle_automorphic_transfer_framework_2 (main_hypotheses_bundle_automorphic_transfer_framework_2 K dep) dep) ∈ (filtered_subalgebra_def p dep K l).F x := by
  rw [← h]
  exact nested_monomial_in_filtration l I a c

variable [Fact p.Prime]

theorem variable_monomial_in_filtration (l : ι) (v : tree_node_tree_pullback_submodule dep) :
    distance_bound_for_approximants_probabilistic_independence_bounds p dep K (X v) ∈ (filtered_subalgebra_def p dep K l).F ((if v.1.1 = l then p ^ v.1.2 else 0 : ℕ) : ℤ) := by
  have total_coeff_degree : ∀ i (hi : i < dep v.1.1), ((iterated_power_tower_bounded_height_finiteness p (Finsupp.single (mk_variable _ i hi) 1) l : ℕ) : ℤ) =
      (if v.1.1 = l then 1 else 0) * (p : ℤ) ^ i := fun i hi => by
    rw [finsupp_map_single]
    by_cases h : v.1.1 = l <;> simp [mk_variable, h]
  have h₁ : coeff_in_filter_scaled (filtered_subalgebra_def p dep K l) (if v.1.1 = l then 1 else 0) v.1.2
      (WittVector.map (C : main_hypotheses_bundle_automorphic_transfer_framework_2 K dep →+* main_hypotheses_bundle_automorphic_transfer_framework_2 (main_hypotheses_bundle_automorphic_transfer_framework_2 K dep) dep) (teichm_ller_lift p dep K v.1.1)) := fun i hi => by
    have hi' := hi.trans_lt v.2
    rw [WittVector.map_coeff, coeff_of_witt_poly_eq_X hi']
    exact nested_monomial_in_filtration_int (I := 0) (a := Finsupp.single (mk_variable _ i hi') 1) (c := (1 : K))
      (by rw [map_zero_witt_vector_filtration_construction, Pi.zero_apply, add_zero, total_coeff_degree])
  have h₂ : coeff_in_filter_scaled (filtered_subalgebra_def p dep K l) (if v.1.1 = l then 1 else 0) v.1.2
      (teichm_ller_lift p dep (main_hypotheses_bundle_automorphic_transfer_framework_2 K dep) v.1.1) := fun i hi => by
    have hi' := hi.trans_lt v.2
    rw [coeff_of_witt_poly_eq_X hi']
    exact nested_monomial_in_filtration_int (I := Finsupp.single (mk_variable _ i hi') 1) (a := 0) (c := (1 : K))
      (by rw [map_zero_witt_vector_filtration_construction, Pi.zero_apply, zero_add, total_coeff_degree])
  rw [witt_frobenius_coeff_decomp]
  convert (h₁.add h₂) v.1.2 le_rfl using 2
  by_cases h : v.1.1 = l <;> simp [h]

theorem monomial_in_filtration_variable_filtration_witt_coefficient_3 (l : ι) (b : spanning_communicator_condition dep) (c : K) :
    distance_bound_for_approximants_probabilistic_independence_bounds p dep K (monomial b c) ∈ (filtered_subalgebra_def p dep K l).F (iterated_power_tower_bounded_height_finiteness p b l) := by
  have hK : ∀ k : K, algebraMap K (main_hypotheses_bundle_automorphic_transfer_framework_2 (main_hypotheses_bundle_automorphic_transfer_framework_2 K dep) dep) k ∈ (filtered_subalgebra_def p dep K l).F 0 := fun k =>
    nested_monomial_in_filtration_int (I := 0) (a := 0) (c := k) (by rw [map_zero_witt_vector_filtration_construction]; rfl)
  rw [aeval_unique (distance_bound_for_approximants_probabilistic_independence_bounds p dep K)]
  refine step_function_structure_entropy_decomposition_determinant.valuation_filter_aeval_exact _ hK (fun v => ((if v.1.1 = l then p ^ v.1.2 else 0 : ℕ) : ℤ)) _ _ _
    (fun v _ => variable_monomial_in_filtration l v) fun a ha => ?_
  obtain rfl := Finset.mem_singleton.1 (support_monomial_subset ha)
  exact finsupp_weight_coe_int_valuation_weight_filtration a

theorem coeff_degree_decomposition {I a : spanning_communicator_condition dep} {Q : main_hypotheses_bundle_automorphic_transfer_framework_2 K dep} (ha : a ∈ ((distance_bound_for_approximants_probabilistic_independence_bounds p dep K Q).coeff I).support) :
    ∃ b ∈ Q.support, iterated_power_tower_bounded_height_finiteness p b = iterated_power_tower_bounded_height_finiteness p a + iterated_power_tower_bounded_height_finiteness p I := by
  rw [mem_support_iff, Q.as_sum, map_sum, coeff_sum, coeff_sum] at ha
  obtain ⟨b, hb, kernel_nonzero⟩ := Finset.exists_ne_zero_of_sum_ne_zero ha
  refine ⟨b, hb, funext fun l => ?_⟩
  exact_mod_cast (monomial_in_filtration_variable_filtration_witt_coefficient_3 l b _ I a (mem_support_iff.2 kernel_nonzero)).symm

end entropy_decomposition_determinant.module_map_teichmuller.graded_ideal_witt_constructions.variable_filtration_witt_coefficient
