import Proofs.valuation_ring_hom_props_3
import Proofs.valuation_height_axioms

noncomputable section

namespace bounded_height_framework.reduced_basis_valuation.nonarchimedean_seminorm_submodule

open bounded_height_framework.reduced_basis_valuation
open scoped NNReal

variable {Ω V : Type} [Field Ω] [AddCommGroup V] [Module Ω V] {v : Valuation Ω ℝ≥0} {μ : V → ℝ≥0}
  {W : Submodule Ω V}

structure nonarchimedean_seminorm_on_submodule (v : Valuation Ω ℝ≥0) (μ : V → ℝ≥0) (W : Submodule Ω V) : Prop where
  add_le : ∀ x ∈ W, ∀ y ∈ W, μ (x + y) ≤ max (μ x) (μ y)
  smul : ∀ (c : Ω), ∀ x ∈ W, μ (c • x) = v c * μ x
  eq_zero : ∀ x ∈ W, μ x = 0 → x = 0

theorem nonarchimedean_seminorm_on_submodule.nonarchimedean_seminorm_from (h : has_orthogonal_basis v μ W) : nonarchimedean_seminorm_on_submodule v μ W := by
  obtain ⟨r, f, rfl, hf⟩ := h
  refine ⟨fun x hx y hy => hf.c_plus_8_le_C hx hy, fun c x hx => hf.smul c hx, fun x hx h0 => ?_⟩
  obtain ⟨a, rfl⟩ := orthogonal_basis.basis_image_in_span x hx
  rw [hf] at h0
  have ha : ∀ i, a i = 0 := by
    intro i
    have hle := Finset.le_sup (f := fun j => v (a j)) (Finset.mem_univ i)
    rw [h0] at hle
    exact (Valuation.zero_iff v).mp (le_antisymm hle (by positivity))
  simp [ha]

theorem nonarchimedean_seminorm_on_submodule.witt_map_zero (h : nonarchimedean_seminorm_on_submodule v μ W) : μ 0 = 0 := by
  simpa using h.smul 0 0 W.zero_mem

theorem nonarchimedean_seminorm_on_submodule.neg_mem_2 (h : nonarchimedean_seminorm_on_submodule v μ W) {x : V} (hx : x ∈ W) : μ (-x) = μ x := by
  simpa using h.smul (-1) x hx

theorem nonarchimedean_seminorm_on_submodule.norm_sum_le_sup (h : nonarchimedean_seminorm_on_submodule v μ W) {ι : Type} (s : Finset ι) (z : ι → V) (hz : ∀ i, z i ∈ W) :
    μ (∑ i ∈ s, z i) ≤ s.sup fun i => μ (z i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [h.witt_map_zero]
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sup_insert]
    exact (h.add_le _ (hz a) _ (Submodule.sum_mem _ fun i _ => hz i)).trans (max_le_max le_rfl ih)

theorem nonarchimedean_seminorm_on_submodule.norm_add_eq_max_submodule (h : nonarchimedean_seminorm_on_submodule v μ W) {U : Submodule Ω V} (hU : U ≤ W) {x : V} (hx : x ∈ W)
    (hd : ∀ u ∈ U, μ x ≤ μ (x + u)) {u : V} (hu : u ∈ U) : μ (x + u) = max (μ x) (μ u) := by
  refine le_antisymm (h.add_le x hx u (hU hu)) (max_le (hd u hu) ?_)
  have h1 := h.add_le (x + u) (W.add_mem hx (hU hu)) (-x) (W.neg_mem hx)
  have hs : x + u + -x = u := by abel
  rw [hs, h.neg_mem_2 hx, max_eq_left (hd u hu)] at h1
  exact h1

theorem admissible_family_local_condition (hS : valuation_lattice_structure Ω V V v) (hW : has_orthogonal_basis v μ W) {U : Submodule Ω V} (hU : U ≤ W) {y : V}
    (hy : y ∈ W) : ∃ u ∈ U, ∀ u' ∈ U, μ (y - u) ≤ μ (y - u') := by
  obtain ⟨r, s, e, e', h_analytic_at_6, term_gydzxv, h_witness_3⟩ := hS.sub μ W U hW hU
  rw [← term_gydzxv] at hy
  obtain ⟨a, rfl⟩ := orthogonal_basis.basis_image_in_span y hy
  have key : ∀ d : Fin r → Ω, ∑ l, a l • Fin.append e e' l - ∑ i, d i • e i =
      ∑ l, (Fin.append (fun i => a (Fin.castAdd s i) - d i) fun i => a (Fin.natAdd r i)) l •
        Fin.append e e' l := by
    intro d
    simp only [Fin.sum_univ_add, Fin.append_left, Fin.append_right, sub_smul, Finset.sum_sub_distrib]
    abel
  refine ⟨∑ i, a (Fin.castAdd s i) • e i, ?_, fun u' hu' => ?_⟩
  · rw [← h_analytic_at_6]
    exact Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)
  rw [← h_analytic_at_6] at hu'
  obtain ⟨c, rfl⟩ := orthogonal_basis.basis_image_in_span u' hu'
  have ceiling_quotient_formula := key fun i => a (Fin.castAdd s i)
  beta_reduce at ceiling_quotient_formula
  rw [ceiling_quotient_formula, key c, h_witness_3, h_witness_3]
  apply Finset.sup_le
  intro l _
  refine Fin.addCases (fun i => ?_) (fun i => ?_) l
  · simp
  · refine le_trans (le_of_eq ?_) (Finset.le_sup (Finset.mem_univ (Fin.natAdd r i)))
    simp

end bounded_height_framework.reduced_basis_valuation.nonarchimedean_seminorm_submodule
