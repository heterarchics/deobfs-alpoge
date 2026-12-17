module
public import Proofs.witt_vector_variables

@[expose] public section

noncomputable section
namespace entropy_decomposition_determinant.module_map_teichmuller.graded_ideal_witt_constructions.variable_filtration_witt_coefficient
open MvPolynomial valuation_weight_filtration

variable {p : ℕ} {ι : Type} {dep : ι → ℕ} {K : Type} [CommRing K] [DecidableEq ι]

theorem map_additive_on_ideal (a b : spanning_communicator_condition dep) : iterated_power_tower_bounded_height_finiteness p (a + b) = iterated_power_tower_bounded_height_finiteness p a + iterated_power_tower_bounded_height_finiteness p b :=
  funext fun _ => map_add _ a b

theorem weight_zero_is_zero : iterated_power_tower_bounded_height_finiteness p (0 : spanning_communicator_condition dep) = 0 :=
  funext fun _ => map_zero _

theorem map_single_ideal (v : tree_node_tree_pullback_submodule dep) (l : ι) :
    iterated_power_tower_bounded_height_finiteness p (Finsupp.single v 1) l = if v.1.1 = l then p ^ v.1.2 else 0 :=
  weighted_grading_homomorphism.weight_single_eq _ v

variable (p dep K) in
def filtered_subalgebra_def (l : ι) : step_function_structure_entropy_decomposition_determinant (computable_with_exp_bound (computable_with_exp_bound K dep) dep) where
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
      rw [weighted_grading_homomorphism.constant_poly_support_is_zero ha, weight_zero_is_zero]
      simp
    · simp at ha
  mul := by
    intro x y G H hG hH I a ha
    rw [coeff_mul] at ha
    obtain ⟨⟨I₁, I₂⟩, hI, ha'⟩ := Finset.mem_biUnion.mp (support_sum ha)
    obtain ⟨a₁, h₁, a₂, h₂, rfl⟩ := Finset.mem_add.mp (support_mul _ _ ha')
    have hI' : I₁ + I₂ = I := by simpa using hI
    rw [← hG I₁ a₁ h₁, ← hH I₂ a₂ h₂, ← hI', map_additive_on_ideal, map_additive_on_ideal]
    simp only [Pi.add_apply]
    push_cast
    ring

theorem monomial_in_filtration_variable_filtration_witt_coefficient_2 (l : ι) (I a : spanning_communicator_condition dep) (c : K) :
    (monomial I (monomial a c) : computable_with_exp_bound (computable_with_exp_bound K dep) dep) ∈ (filtered_subalgebra_def p dep K l).F (iterated_power_tower_bounded_height_finiteness p a l + iterated_power_tower_bounded_height_finiteness p I l : ℕ) := by
  intro I' a' ha
  rw [coeff_monomial] at ha
  split_ifs at ha with h
  · subst h
    rw [Finset.mem_singleton.1 (support_monomial_subset ha)]
  · simp at ha

variable [Fact p.Prime]

theorem variable_X_in_filtration (l : ι) (v : tree_node_tree_pullback_submodule dep) :
    frobenius_composition p dep K (X v) ∈ (filtered_subalgebra_def p dep K l).F ((if v.1.1 = l then p ^ v.1.2 else 0 : ℕ) : ℤ) := by
  have total_coeff_degree : ∀ t : tree_node_tree_pullback_submodule dep, ((iterated_power_tower_bounded_height_finiteness p (Finsupp.single t 1) l : ℕ) : ℤ) =
      (if t.1.1 = l then 1 else 0) * (p : ℤ) ^ t.1.2 := by
    intro t
    rw [map_single_ideal]
    split_ifs <;> simp
  have hw : coeff_in_filter_scaled (filtered_subalgebra_def p dep K l) (if v.1.1 = l then 1 else 0) v.1.2
      (WittVector.map (C : computable_with_exp_bound K dep →+* computable_with_exp_bound (computable_with_exp_bound K dep) dep) (teichm_ller_lift p dep K v.1.1)) := by
    intro i hi
    have hi' : i < dep v.1.1 := lt_of_le_of_lt hi v.2
    have h := monomial_in_filtration_variable_filtration_witt_coefficient_2 (p := p) l 0 (Finsupp.single (mk_variable _ i hi') 1) (1 : K)
    rw [weight_zero_is_zero, Pi.zero_apply, add_zero, total_coeff_degree] at h
    rw [WittVector.map_coeff, artin_schreier_polynomial_coeff hi']
    exact h
  have he : coeff_in_filter_scaled (filtered_subalgebra_def p dep K l) (if v.1.1 = l then 1 else 0) v.1.2 (teichm_ller_lift p dep (computable_with_exp_bound K dep) v.1.1) := by
    intro i hi
    have hi' : i < dep v.1.1 := lt_of_le_of_lt hi v.2
    have h := monomial_in_filtration_variable_filtration_witt_coefficient_2 (p := p) l (Finsupp.single (mk_variable _ i hi') 1) 0 (1 : K)
    rw [weight_zero_is_zero, Pi.zero_apply, zero_add, total_coeff_degree] at h
    rw [artin_schreier_polynomial_coeff hi']
    exact h
  have h := (hw.add he) v.1.2 le_rfl
  rw [frobenius_on_variable_variable_filtration_witt_coefficient]
  convert h using 2
  split_ifs <;> simp

theorem monomial_image_in_filtration (l : ι) (b : spanning_communicator_condition dep) (c : K) :
    frobenius_composition p dep K (monomial b c) ∈ (filtered_subalgebra_def p dep K l).F (iterated_power_tower_bounded_height_finiteness p b l) := by
  have hC : ∀ c : K, algebraMap K (computable_with_exp_bound (computable_with_exp_bound K dep) dep) c ∈ (filtered_subalgebra_def p dep K l).F 0 := fun c => by
    have h := monomial_in_filtration_variable_filtration_witt_coefficient_2 (p := p) l (0 : spanning_communicator_condition dep) 0 c
    rw [weight_zero_is_zero] at h
    exact h
  rw [aeval_unique (frobenius_composition p dep K)]
  refine step_function_structure_entropy_decomposition_determinant.aeval_in_filtered_ring_exact_weight _ hC (fun v => ((if v.1.1 = l then p ^ v.1.2 else 0 : ℕ) : ℤ)) _ _ _
    (fun v _ => variable_X_in_filtration l v) fun a ha => ?_
  rw [Finset.mem_singleton.1 (support_monomial_subset ha)]
  exact weight_nat_to_int_cast b

theorem coeff_support_factorization {I a : spanning_communicator_condition dep} {Q : computable_with_exp_bound K dep} (ha : a ∈ ((frobenius_composition p dep K Q).coeff I).support) :
    ∃ b ∈ Q.support, iterated_power_tower_bounded_height_finiteness p b = iterated_power_tower_bounded_height_finiteness p a + iterated_power_tower_bounded_height_finiteness p I := by
  rw [Q.as_sum, map_sum, coeff_sum] at ha
  obtain ⟨b, hb, hab⟩ := Finset.mem_biUnion.mp (support_sum ha)
  refine ⟨b, hb, funext fun l => ?_⟩
  exact_mod_cast (monomial_image_in_filtration l b _ I a hab).symm

end entropy_decomposition_determinant.module_map_teichmuller.graded_ideal_witt_constructions.variable_filtration_witt_coefficient
