module
public import Proofs.witt_frobenius_endomorphism

@[expose] public section

open scoped BigOperators
noncomputable section
namespace bounded_height_framework_2
namespace weight_filtration_graded_family
open entropy_decomposition_determinant entropy_decomposition_determinant.module_map_teichmuller.graded_ideal_witt_constructions MvPolynomial

section gen
variable {p : ℕ} [Fact p.Prime] {K : Type} [CommRing K] {σ : Type} {dep : σ → ℕ}

theorem one_in_weight_filtration (ω : σ → ℝ) : (1 : computable_with_exp_bound K dep) ∈ weight_eq_submodule p dep K ω 0 := by
  have h := pow_mem_valuation_set_graded_ideal_witt_constructions_4 (zero_mem (weight_eq_submodule p dep K ω 0)) 0
  simpa using h

theorem prod_in_weight_space {ω : σ → ℝ} {α : Type} (s : Finset α) (g : α → computable_with_exp_bound K dep) (e : α → ℝ)
    (h : ∀ i ∈ s, g i ∈ weight_eq_submodule p dep K ω (e i)) : ∏ i ∈ s, g i ∈ weight_eq_submodule p dep K ω (∑ i ∈ s, e i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using one_in_weight_filtration (p := p) (K := K) (dep := dep) ω
  | insert i s hi ih =>
    rw [Finset.prod_insert hi, Finset.sum_insert hi]
    exact mul_mem_valuation_set_graded_ideal_witt_constructions_4 (h i (Finset.mem_insert_self _ _)) (ih fun j hj => h j (Finset.mem_insert_of_mem hj))

theorem variable_in_valuation_module (ω : σ → ℝ) (v : tree_node_tree_pullback_submodule dep) : (X v : computable_with_exp_bound K dep) ∈ weight_eq_submodule p dep K ω (ω v.1.1 * adjugate_times_eval p v) := by
  rw [mem_valuation_set_iff_val_eq]
  intro a ha
  have ha' : a ∈ (monomial (Finsupp.single v 1) (1 : K)).support := ha
  rw [Finset.mem_singleton.1 (support_monomial_subset ha'), degree_2, Finsupp.weight_single, one_smul]

theorem constant_in_weight_filtration (ω : σ → ℝ) (x : K) : (C x : computable_with_exp_bound K dep) ∈ weight_eq_submodule p dep K ω 0 := by
  rw [mem_valuation_set_iff_val_eq]
  intro a ha
  rw [C_apply] at ha
  rw [Finset.mem_singleton.1 (support_monomial_subset ha), degree_2, map_zero]

variable (p K dep) in
def graded_family_from_scaled_valuation (ω : σ → ℝ) (c : ℝ) : valuation_weight_filtration.step_function_structure_entropy_decomposition_determinant (computable_with_exp_bound K dep) where
  F γ := (weight_eq_submodule p dep K ω (c * γ)).toAddSubgroup
  one := by
    rw [Submodule.mem_toAddSubgroup]
    simpa using one_in_weight_filtration (p := p) (K := K) (dep := dep) ω
  mul := by
    intro x y a b ha hb
    rw [Submodule.mem_toAddSubgroup] at ha hb ⊢
    have h := mul_mem_valuation_set_graded_ideal_witt_constructions_4 ha hb
    rw [Int.cast_add, mul_add]
    exact h

theorem graded_family_membership_iff {ω : σ → ℝ} {c : ℝ} {γ : ℤ} {x : computable_with_exp_bound K dep} :
    x ∈ (graded_family_from_scaled_valuation p K dep ω c).F γ ↔ x ∈ weight_eq_submodule p dep K ω (c * γ) := Iff.rfl
end gen

section lin
variable {p : ℕ} [Fact p.Prime] {K : Type} [CommRing K] {ι : Type} {d n : ℕ}

abbrev prime_power_scaled_graded_family (p : ℕ) [Fact p.Prime] (K : Type) [CommRing K] (ι : Type) (d n : ℕ) (ω : ι → ℝ) (l : ι) :
    valuation_weight_filtration.step_function_structure_entropy_decomposition_determinant (computable_with_exp_bound K (fun _ : ι × Fin d => n)) :=
  graded_family_from_scaled_valuation p K (fun _ : ι × Fin d => n) (fun q => ω q.1) (ω l * ((p : ℝ) / (p : ℝ) ^ n))

omit [Fact p.Prime] in
theorem finsupp_degree_eq_sum_monomial_lemmas (ω : ι → ℝ) (l : ι) (j : ℕ) :
    ω l * ((p : ℝ) / (p : ℝ) ^ n) * (((1 * (p : ℤ) ^ j : ℤ)) : ℝ) = ω l * ((p : ℝ) ^ (j + 1) / (p : ℝ) ^ n) := by
  push_cast
  rw [pow_succ]
  ring

theorem ghost_component_verschiebung_property (ω : ι → ℝ) (l : ι) (a : Fin d) (m : ℕ) :
    valuation_weight_filtration.coeff_in_filter_scaled (prime_power_scaled_graded_family p K ι d n ω l) 1 m (teichm_ller_lift p (fun _ : ι × Fin d => n) K (l, a)) := by
  intro j _
  rw [graded_family_membership_iff]
  simp only [teichm_ller_lift, WittVector.coeff_mk]
  split_ifs with h
  · have hx := variable_in_valuation_module (p := p) (K := K) (dep := fun _ : ι × Fin d => n) (fun q : ι × Fin d => ω q.1) (⟨((l, a), j), h⟩ : tree_node_tree_pullback_submodule (fun _ : ι × Fin d => n))
    rw [finsupp_degree_eq_sum_monomial_lemmas]
    exact hx
  · exact zero_mem _

theorem constant_witt_vector_in_graded_family (ω : ι → ℝ) (l : ι) (m : ℕ) (c : WittVector p K) :
    valuation_weight_filtration.coeff_in_filter_scaled (prime_power_scaled_graded_family p K ι d n ω l) 0 m (WittVector.map (C : K →+* computable_with_exp_bound K (fun _ : ι × Fin d => n)) c) := by
  intro j _
  rw [graded_family_membership_iff, WittVector.map_coeff]
  simpa using constant_in_weight_filtration (p := p) (dep := fun _ : ι × Fin d => n) (fun q : ι × Fin d => ω q.1) (c.coeff j)

theorem sum_witt_teichmuller_in_graded_family (ω : ι → ℝ) (l : ι) (m : ℕ) (c : Fin d → WittVector p K) :
    valuation_weight_filtration.coeff_in_filter_scaled (prime_power_scaled_graded_family p K ι d n ω l) 1 m
      (∑ a : Fin d, WittVector.map (C : K →+* computable_with_exp_bound K (fun _ : ι × Fin d => n)) (c a) *
        teichm_ller_lift p (fun _ : ι × Fin d => n) K (l, a)) :=
  valuation_weight_filtration.coeff_in_filter_scaled.G_sum fun a _ => ((constant_witt_vector_in_graded_family ω l m (c a)).mul (ghost_component_verschiebung_property ω l a m)).computable_rep_preserved_under_eq (zero_add 1)

theorem coefficient_in_scaled_valuation (ω : ι → ℝ) (c : Fin d → Fin d → WittVector p K) (v : tree_node_tree_pullback_submodule (fun _ : ι × Fin d => n)) :
    (∑ a : Fin d, WittVector.map (C : K →+* computable_with_exp_bound K (fun _ : ι × Fin d => n)) (c v.1.1.2 a) *
        teichm_ller_lift p (fun _ : ι × Fin d => n) K (v.1.1.1, a)).coeff v.1.2 ∈
      weight_eq_submodule p (fun _ : ι × Fin d => n) K (fun q => ω q.1) ((fun q : ι × Fin d => ω q.1) v.1.1 * adjugate_times_eval p v) := by
  have h := sum_witt_teichmuller_in_graded_family (n := n) ω v.1.1.1 v.1.2 (c v.1.1.2) v.1.2 le_rfl
  rw [graded_family_membership_iff, finsupp_degree_eq_sum_monomial_lemmas] at h
  exact h
end lin
end weight_filtration_graded_family

open entropy_decomposition_determinant entropy_decomposition_determinant.module_map_teichmuller.graded_ideal_witt_constructions MvPolynomial weight_filtration_graded_family in
theorem main_result_instance_bounded_height_framework : monomial_norm_membership := by
  intro p _ K _ ι d n c ω a
  simp only [witt_frobenius_endomorphism, ev, aeval_monomial, map_one, one_mul, Finsupp.prod]
  have e : degree_2 p (fun q : ι × Fin d => ω q.1) a =
      ∑ v ∈ a.support, (a v : ℝ) * ((fun q : ι × Fin d => ω q.1) v.1.1 * adjugate_times_eval p v) := by
    simp only [degree_2, Finsupp.weight_apply, Finsupp.sum, nsmul_eq_mul]
  rw [e]
  exact prod_in_weight_space _ _ _ fun v _ => pow_mem_valuation_set_graded_ideal_witt_constructions_4 (coefficient_in_scaled_valuation ω c v) (a v)

end bounded_height_framework_2
