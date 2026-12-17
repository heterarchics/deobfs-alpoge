import Proofs.degree_submodule_bound

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section

namespace bounded_height_framework.algebraic_number_theory_minkowski.entropy_admissibility.degree_bound_main_assembly
open entropy_decomposition_determinant NumberField bounded_height_framework.algebraic_number_theory_minkowski bounded_height_framework.algebraic_number_theory_minkowski.sieve_bilinear_intersection_axioms entropy_decomposition_determinant.matrix_step_filtration_foundations matroid_structure_entropy_decomposition_determinant_4.Sub

namespace degree_additivity_properties
variable (A : masking_structure) {ι κ : Type} [Fintype ι] [Fintype κ]

theorem degree_preserved_under_reindex (e : ι ≃ κ) {S : A.M.Sub ι} (hS : A.B.toadmissible_structure_entropy_decomposition_determinant.sub_module_closure_inductive S) {T : A.M.Sub κ}
    (h : ∀ x, x ∈ T.1 ↔ (fun i => x (e i)) ∈ S.1) : A.dg.deg T = A.dg.deg S := by
  rw [← A.dg.reindex e S hS]
  have act : ∀ x : ι → A.M.W, multiplicative_action_instance A.M.W (equivalence_permutation_matrix A.F e) x = fun k => x (e.symm k) :=
    matrix_selection_composition e.symm _ (fun k => by simp [equivalence_permutation_matrix]) fun k i hi => by
      simp only [equivalence_permutation_matrix, ite_eq_right_iff, one_ne_zero, imp_false]
      exact fun he => hi (by rw [← he, Equiv.symm_apply_apply])
  refine congrArg _ (sub_ext_submodule_lattice_operations fun x => (h x).trans ?_)
  constructor
  · exact fun hx => ⟨_, hx, by simp [act]⟩
  · rintro ⟨y, hy, rfl⟩
    simpa [act] using hy

theorem degree_of_empty_index_is_zero [IsEmpty ι] (S : A.M.Sub ι) : A.dg.deg S = 0 := by
  have eq : ∀ S' : A.M.Sub ι, S' = ⊥ := fun S' => sub_ext_submodule_lattice_operations fun x => by
    rw [Subsingleton.elim x 0]
    exact ⟨fun _ => (⊥ : A.M.Sub ι).1.zero_mem, fun _ => S'.1.zero_mem⟩
  have hS : A.B.toadmissible_structure_entropy_decomposition_determinant.sub_module_closure_inductive S := eq S ▸ matroid_structure_entropy_decomposition_determinant_4.sub_module_closure_inductive.bot ι
  have h := A.dg.reindex (Equiv.equivOfIsEmpty (ι ⊕ ι) ι) _ (matroid_structure_entropy_decomposition_determinant_4.sub_module_closure_inductive.sum_submodule hS hS)
  rw [eq (matroid_structure_entropy_decomposition_determinant_4.Sub.map _ _), ← eq S, A.dg.sum_submodule S S hS hS] at h
  linarith

theorem degree_subprod_eq_sum (J : Type) [Fintype J] : ∀ S : J → A.M.Sub ι, (∀ j, A.B.toadmissible_structure_entropy_decomposition_determinant.sub_module_closure_inductive (S j)) →
    A.dg.deg (matroid_structure_entropy_decomposition_determinant_4.Sub.iInf_mem_x S : A.M.Sub (ι × J)) = ∑ j, A.dg.deg (S j) := by
  refine Fintype.induction_empty_option (P := fun J _ => ∀ S : J → A.M.Sub ι,
    (∀ j, A.B.toadmissible_structure_entropy_decomposition_determinant.sub_module_closure_inductive (S j)) → A.dg.deg (matroid_structure_entropy_decomposition_determinant_4.Sub.iInf_mem_x S : A.M.Sub (ι × J)) = ∑ j, A.dg.deg (S j))
    ?_ ?_ ?_ J
  · intro J J' _ e ih S hS
    let := Fintype.ofEquiv J' e.symm
    rw [← e.sum_comp, ← ih _ fun j => hS (e j)]
    refine degree_preserved_under_reindex A ((Equiv.refl ι).prodCongr e) (matroid_structure_entropy_decomposition_determinant_4.sub_module_closure_inductive.iInf_mem_x fun j => hS (e j)) fun x => ?_
    rw [mem_sub_iSup, mem_sub_iSup]
    exact (e.forall_congr_right (q := fun j => (fun i => x (i, j)) ∈ (S j).1)).symm
  · exact fun S _ => (degree_of_empty_index_is_zero A _).trans Finset.sum_empty.symm
  · intro J _ ih S hS
    have hS' : ∀ j, A.B.toadmissible_structure_entropy_decomposition_determinant.sub_module_closure_inductive (S (some j)) := fun j => hS _
    rw [Fintype.sum_option, ← ih _ hS', ← A.dg.sum_submodule _ _ (hS none) (matroid_structure_entropy_decomposition_determinant_4.sub_module_closure_inductive.iInf_mem_x hS')]
    let e : ι ⊕ ι × J ≃ ι × Option J :=
      { toFun := Sum.elim (fun i => (i, none)) fun p => (p.1, some p.2)
        invFun := fun p => p.2.elim (.inl p.1) fun j => .inr (p.1, j)
        left_inv := by rintro (i | p) <;> rfl
        right_inv := by rintro ⟨i, _ | j⟩ <;> rfl }
    refine degree_preserved_under_reindex A e (matroid_structure_entropy_decomposition_determinant_4.sub_module_closure_inductive.sum_submodule (hS none) (matroid_structure_entropy_decomposition_determinant_4.sub_module_closure_inductive.iInf_mem_x hS')) fun x => ?_
    rw [mem_sub_iSup, mem_sub_sup, mem_sub_iSup, Option.forall]
    rfl

theorem degree_union_sum {U : ι → A.M.Sub Unit} (h : ∀ j, A.B.toadmissible_structure_entropy_decomposition_determinant.sub_module_closure_inductive (U j)) :
    A.dg.deg (matrix_step_filtration_foundations.singletons_iInf U) = ∑ j, A.dg.deg (U j) := by
  rw [← degree_subprod_eq_sum A ι U h]
  refine degree_preserved_under_reindex A (Equiv.uniqueProd ι Unit) (matroid_structure_entropy_decomposition_determinant_4.sub_module_closure_inductive.iInf_mem_x h) fun x => ?_
  rw [mem_sub_iSup, matrix_step_filtration_foundations.pi_mem_iff_forall]
  rfl

theorem derivative_as_step_sum (y : A.M.F) {R : ℕ} (hy : is_step_function_matrix_step_filtration_foundations y R) :
    A.D y = -∑ j ∈ Finset.range (2 * R), A.degree_2 (y.step ((R : ℝ) - j)) := by
  rw [masking_structure.D, hy.integral_equals_finite_sum A.degree_2 A.algebraic_independence_from_number_field A.degree_top_eq_zero_height_and_prime_bounds_2,
    matrix_submodule_construction.sum_Ioc_reindex_matrix_submodule_construction_3 R fun a => A.degree_2 (y.step a)]

end degree_additivity_properties

open degree_additivity_properties in
theorem main_result_instance_degree_bound_main_assembly : degree_additivity_properties := by
  intro A k E
  rw [matrix_submodule_construction.lam, degree_union_sum A (U := fun i : matrix_submodule_construction.branch_cover_hypotheses_bundle E.R => (E.z i.1).step ((E.R i.1 : ℝ) - (i.2 : ℕ)))
    fun i => (E.fin i.1).2 _, Fintype.sum_sigma]
  refine Finset.sum_congr rfl fun v _ => ?_
  rw [derivative_as_step_sum A (E.z v) (E.int v), neg_neg, Finset.sum_range]
  rfl

end bounded_height_framework.algebraic_number_theory_minkowski.entropy_admissibility.degree_bound_main_assembly
