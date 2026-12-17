import Proofs.valuation_subspace_map

namespace bounded_height_framework.reduced_basis_valuation.lattice_reduction_core

open scoped Classical NNReal

theorem implication_i_proof : statement_triple_implies_k := by
  intro cl co la en color_branch_selection k F _ _ _ _ X d u a a' D D' z z' N N' ha ha' hp hp' hd kernel_nonzero
  have nm : ∀ P ∈ D', P ∉ D := fun P h => Finset.disjoint_right.1 hd h
  have hz : ∀ P ∈ D ∪ D', P.to_fin_conversion (if P ∈ D then z P else z' P) = 1 := fun P hP => by
    split_ifs with h
    exacts [(hp.1 P h).1, (hp'.1 P (by simpa [h] using hP)).1]
  obtain ⟨p1, e1⟩ := en k F X d a D (D ∪ D') z _ N (N + N' + 1) ha hp Finset.subset_union_left (by omega)
    (fun P h => if_pos h) hz
  obtain ⟨p2, e2⟩ := en k F X _ a' D' (D ∪ D') z' _ N' (N + N' + 1) ha' hp' Finset.subset_union_right (by omega)
    (fun P h => if_neg (nm P h)) hz
  obtain ⟨f, hf⟩ : ∃ f, node_image X f = a' + algebraMap k F (-u) • a := ⟨_, by
    rw [map_neg, neg_smul, ← sub_eq_add_neg, eq_sub_iff_add_eq']
    exact (((la k F X).2.2.2 _ _ (derivation_smul_preserves ha u)).1 a' ha').symm⟩
  obtain ⟨σ, hσ⟩ := color_branch_selection k F X f _ _ _ (kernel_nonzero.mono Finset.subset_union_right) (hf ▸ p2.add cl (p1.smul cl _))
  refine ⟨σ, fun n hn r q τ τ' hq ⟨e, he, h⟩ ⟨e', coroot_commutes_with_other_e, h'⟩ => ?_⟩
  have proj_omega_action : ∀ P ∈ D ∪ D', divisor_chart_data X n P (if P ∈ D then z P else z' P) (if P ∈ D then e P else e' P) := fun P hP => by
    split_ifs with c
    exacts [he P c, coroot_commutes_with_other_e P (by simpa [c] using hP)]
  have int_to_mv_polynomial_map : ∀ i, q i ∈ X.R n 0 := fun i => hq.2 ▸ Submodule.subset_span ⟨i, rfl⟩
  obtain ⟨m, m1, double_poly_map⟩ := e1 n e _ r q τ (fun P h => if_pos h) proj_omega_action int_to_mv_polynomial_map h
  obtain ⟨m', h_mem_lattice, h_mem_lattice_2⟩ := e2 n e' _ r q τ' (fun P h => if_neg (nm P h)) proj_omega_action int_to_mv_polynomial_map h'
  have ap : ∀ g, node_image X f g = a' g + (-u) • a g := fun g => by rw [hf, Algebra.smul_def]; rfl
  have li : ∀ g, twisted_derivation_apply_lattice_reduction_core X n (node_image X f) g = twisted_derivation_apply_lattice_reduction_core X n a' g + (-u) • twisted_derivation_apply_lattice_reduction_core X n a g := fun g => by
    simp only [twisted_derivation_apply_lattice_reduction_core, ap, map_add, X.D.map_smul, smul_add, mul_add, add_mul, mul_smul_comm, smul_mul_assoc]
    ring
  have lc : ∀ P ∈ D ∪ D', ∀ i g, dual_coefficient_map X n (if P ∈ D then z P else z' P) P i (twisted_derivation_apply_lattice_reduction_core X n (node_image X f) g) = _ :=
    fun P hP i g => by rw [li, ← linear_map_apply_eq_eval_scaled_polynomial X co (hz P hP), map_add, map_smul, linear_map_apply_eq_eval_scaled_polynomial, linear_map_apply_eq_eval_scaled_polynomial, smul_eq_mul]
  refine eq_add_of_sub_eq' (Eq.trans (by ring) (hσ n hn r q (τ' + -u * τ) hq ⟨_, proj_omega_action, m' + (-u) • m, fun i => ?_, ?_⟩))
  · simp only []
    rw [Finset.sum_congr (s₁ := D ∪ D') rfl fun P hP => Finset.sum_congr rfl fun j _ => by rw [lc P hP], li]
    refine (congrArg₂ (fun x y => x + (-u) • y) (h_mem_lattice i) (m1 i)).trans ?_
    simp only [smul_add, Finset.smul_sum, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, add_smul, mul_smul,
      Finset.sum_add_distrib]
    abel
  · rw [double_poly_map, h_mem_lattice_2, Matrix.trace_add, Matrix.trace_smul, mul_add, add_add_add_comm, Finset.mul_sum,
      ← Finset.sum_add_distrib]
    refine congrArg _ (Finset.sum_congr rfl fun P hP => ?_)
    rw [Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    simp only []
    rw [lc P hP, ap, (co k F X P _ (hz P hP)).1, (co k F X P _ (hz P hP)).2.1]
    ring

end bounded_height_framework.reduced_basis_valuation.lattice_reduction_core
