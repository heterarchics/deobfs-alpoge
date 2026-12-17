import Proofs.witt_vector_filtration_3

noncomputable section
namespace bounded_height_framework_2.witt_vector_valuation_filtration.finsupp_domain_reindex
open MvPolynomial entropy_decomposition_determinant.module_map_teichmuller.graded_ideal_witt_constructions bounded_height_framework_2.V bounded_height_framework_2.V.four_distinct_indices bounded_height_framework_2.witt_vector_valuation_filtration

variable {p : ℕ} [Fact p.Prime]

def finsupp_map_domain_reindex {κ κ' : Type} (n : ℕ) (f : κ' → κ) (v : tree_node_tree_pullback_submodule fun _ : κ' => n) : tree_node_tree_pullback_submodule fun _ : κ => n :=
  ⟨(f v.1.1, v.1.2), v.2⟩

omit [Fact p.Prime] in
theorem weighted_sum_map_domain_scaling {κ κ' : Type} {n : ℕ} (f : κ' → κ) (a : spanning_communicator_condition fun _ : κ' => n) :
    degree_2 p (1 : κ → ℝ) (Finsupp.mapDomain (finsupp_map_domain_reindex n f) a) = degree_2 p 1 a := by
  unfold degree_2
  rw [Finsupp.weight_apply, Finsupp.weight_apply]
  exact (Finsupp.sum_mapDomain_index (h := fun (i : tree_node_tree_pullback_submodule fun _ : κ => n) (c : ℕ) => c • ((1 : κ → ℝ) i.1.1 * adjugate_times_eval p i))
    (fun _ => zero_smul _ _) (fun _ _ _ => add_smul _ _ _)).trans rfl

theorem polynomial_renormunder_rename {κ κ' R : Type} [CommRing R] {n : ℕ} (f : κ' → κ) {γ γ' : ℝ} (h : γ ≤ γ')
    {P : computable_with_exp_bound R fun _ : κ' => n} (hP : P ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p (fun _ : κ' => n) R 1 γ) :
    rename (finsupp_map_domain_reindex n f) P ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p (fun _ : κ => n) R 1 γ' := by
  rw [mem_closed_sublevel_iff] at hP ⊢
  intro b hb
  obtain ⟨u, rfl, hu⟩ := coeff_rename_ne_zero _ P b (mem_support_iff.1 hb)
  rw [weighted_sum_map_domain_scaling]
  exact (hP u (mem_support_iff.2 hu)).trans h

theorem polynomial_renorm_preserved {κ κ' R : Type} [CommRing R] {n : ℕ} (f : κ' → κ) {γ : ℝ} {P : computable_with_exp_bound R fun _ : κ' => n}
    (hP : P ∈ weight_ge_submodule_graded_ideal_witt_constructions_2 p (fun _ : κ' => n) R 1 γ) : rename (finsupp_map_domain_reindex n f) P ∈ weight_ge_submodule_graded_ideal_witt_constructions_2 p (fun _ : κ => n) R 1 γ := by
  rw [mem_closed_superlevel_iff] at hP ⊢
  intro b hb
  obtain ⟨u, rfl, hu⟩ := coeff_rename_ne_zero _ P b (mem_support_iff.1 hb)
  rw [weighted_sum_map_domain_scaling]
  exact hP u (mem_support_iff.2 hu)

end finsupp_domain_reindex

open MvPolynomial

theorem module_instance_witt_vector_valuation_filtration_3_3 : finsupp_domain_reindex := by
  intro p _ K S κ κ' _ _ _ n k k' r e hk y hy
  obtain ⟨P, hP, rfl⟩ := Submodule.mem_map.1 hy
  refine Submodule.mem_map.2 ⟨rename (finsupp_domain_reindex.finsupp_map_domain_reindex n e) P,
    ⟨finsupp_domain_reindex.polynomial_renorm_preserved e hP.1, finsupp_domain_reindex.polynomial_renormunder_rename e (Nat.cast_le.2 hk) hP.2⟩, ?_⟩
  show aeval _ (rename _ P) = aeval _ P
  rw [aeval_rename]
  rfl

end bounded_height_framework_2.witt_vector_valuation_filtration
