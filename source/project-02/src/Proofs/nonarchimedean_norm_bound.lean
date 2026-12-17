import Proofs.constrained_solution_lattice
import Proofs.valuation_scaling_properties
import Proofs.valuation_lattice_reduction_2

namespace bounded_height_framework.reduced_basis_valuation.lattice_reduction_dimension_formula

open Module lattice_reduction_core
open scoped Classical NNReal

theorem max_coeff_sum_le.norm_sum_le_sup {Ω V : Type} [Field Ω] [AddCommGroup V] [Module Ω V] {b : Valuation Ω ℝ≥0} {ν : V → ℝ≥0}
    {W : Submodule Ω V} (h : has_orthogonal_basis b ν W) {κ : Type} [Fintype κ] (c : κ → Ω) (q : κ → V) (s : ℝ≥0)
    (hc : ∀ i, b (c i) ≤ s) (hq : ∀ i, q i ∈ W ∧ ν (q i) ≤ 1) : ν (∑ i, c i • q i) ≤ s := by
  obtain ⟨r, e, rfl, hon⟩ := h
  choose x hx using fun i => (Submodule.mem_span_range_iff_exists_fun Ω).1 (hq i).1
  rw [show ∑ i, c i • q i = ∑ j, (∑ i, c i * x i j) • e j by
    simp only [← hx, Finset.smul_sum, Finset.sum_smul, mul_smul]
    exact Finset.sum_comm, hon]
  refine Finset.sup_le fun j _ => b.map_sum_le fun i _ => ?_
  rw [map_mul]
  exact (mul_le_of_le_one_right' (((orthonormal_basis_norm_bound hon).2 _ j).trans (hx i ▸ (hq i).2))).trans (hc i)

theorem opaque_four_hypothesis_implication : prop_l_implication_chain_four_hypotheses := by
  intro grothendieck_group teichmuller_rep_eval coordinate_cell hb L Ω F _ _ _ _ _ _ t ht hg C n hn b q hq
  have poly_ring : ∀ γ (a : Ω) f, C.ρ γ (a • f) = γ a • C.ρ γ f := fun γ a f => by
    rw [Algebra.smul_def, map_mul, C.aeval_intertwining, Algebra.smul_def]
  have one : ∀ n b, ∀ q ∈ C.X.R n 0, (∀ γ, C.ρ γ q = q) → C.ν n b q ≤ 1 → C.hat n b q ≤ 1 := fun n b q h1 h2 h3 =>
    csInf_le' ⟨1, fun _ => 1, fun _ => q, fun _ => ⟨h1, h2, h3⟩, by simp, by simp⟩
  obtain ⟨r, e, he, inv, le_of_eq_translate, hon, rat⟩ := hb L Ω F t ht hg C b n hn
  have em : ∀ j, e j ∈ C.X.R n 0 := fun j => he ▸ Submodule.subset_span ⟨j, rfl⟩
  obtain ⟨x, rfl⟩ := (Submodule.mem_span_range_iff_exists_fun Ω).1 (he.ge hq)
  refine ⟨max_coeff_sum_le.norm_sum_le_sup (coordinate_cell L Ω F t ht hg C b n hn).1 _ _ _ ((orthonormal_basis_norm_bound hon).2 x) fun j => ⟨em j, le_of_eq_translate j⟩, fun h => ?_,
    fun γ b' h => ?_, fun n' hn' q' hq' => ?_⟩
  · rw [hon]
    rcases (Finset.univ : Finset (Fin r)).eq_empty_or_nonempty with h0 | h0
    · exact ⟨0, zero_mem _, by simp [h0]⟩
    · obtain ⟨j, -, hj⟩ := Finset.exists_mem_eq_sup _ h0 fun j => b.1 (x j)
      exact ⟨_, rat x h j, hj⟩
  · have mv : ∀ q, C.ν n b' q = C.ν n b (C.ρ γ q) :=
      (teichmuller_rep_eval Ω F C.X ⟨C.ρ γ, γ.toRingEquiv, C.aeval_intertwining γ⟩ (C.fix γ)).2.2 n b.1 b'.1 h
    obtain ⟨r', e', coroot_commutes_with_other_e, inv', inv_bound, h_eigen, -⟩ := hb L Ω F t ht hg C b' n hn
    refine ⟨mv _, le_antisymm ?_ ?_⟩
    · simp only [map_sum, poly_ring, inv]
      exact max_coeff_sum_le.norm_sum_le_sup ⟨_, _, coroot_commutes_with_other_e, h_eigen⟩ _ _ _ (fun j => (h _).le.trans ((orthonormal_basis_norm_bound hon).2 (fun j => γ (x j)) j))
        fun j => ⟨em j, one n b' _ (em j) (inv · j) (by rw [mv, inv]; exact le_of_eq_translate j)⟩
    · obtain ⟨x', hx'⟩ := (Submodule.mem_span_range_iff_exists_fun Ω).1 (coroot_commutes_with_other_e.ge hq)
      have em' : ∀ j, e' j ∈ C.X.R n 0 := fun j => coroot_commutes_with_other_e ▸ Submodule.subset_span ⟨j, rfl⟩
      rw [← hx']
      simp only [map_sum, poly_ring, inv']
      exact max_coeff_sum_le.norm_sum_le_sup ⟨_, _, he, hon⟩ _ _ _ (fun j => (h _).ge.trans ((orthonormal_basis_norm_bound h_eigen).2 x' j))
        fun j => ⟨em' j, one n b _ (em' j) (inv' · j) (by rw [← inv' γ, ← mv]; exact inv_bound j)⟩
  · obtain ⟨r', e', coroot_commutes_with_other_e, inv', inv_bound, h_eigen, -⟩ := hb L Ω F t ht hg C b n' hn'
    obtain ⟨r₂, e₂, he₂, -, -, h_second_component_25, -⟩ := hb L Ω F t ht hg C b (n + n') (by omega)
    obtain ⟨x', rfl⟩ := (Submodule.mem_span_range_iff_exists_fun Ω).1 (coroot_commutes_with_other_e.ge hq')
    rw [Finset.sum_mul_sum, ← Fintype.sum_prod_type']
    simp only [smul_mul_smul_comm]
    refine max_coeff_sum_le.norm_sum_le_sup ⟨_, _, he₂, h_second_component_25⟩ _ _ _ (fun y => ?_) fun y => ?_
    · rw [map_mul]
      exact mul_le_mul' ((orthonormal_basis_norm_bound hon).2 x _) ((orthonormal_basis_norm_bound h_eigen).2 x' _)
    · obtain ⟨h1, h2⟩ := (coordinate_cell L Ω F t ht hg C b n hn).2 n' hn' _ (em y.1) _
        (coroot_commutes_with_other_e ▸ Submodule.subset_span ⟨y.2, rfl⟩ : e' y.2 ∈ _)
      exact ⟨h1, one _ b _ h1 (fun γ => by rw [map_mul, inv, inv']) (h2.trans (mul_le_one' (le_of_eq_translate _) (inv_bound _)))⟩

end bounded_height_framework.reduced_basis_valuation.lattice_reduction_dimension_formula
