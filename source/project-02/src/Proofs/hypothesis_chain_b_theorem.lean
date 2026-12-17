import Proofs.eigenvalue_decomposition
import Proofs.valuation_scaling_properties
import Proofs.valuation_ring_hom_props_3

noncomputable section

namespace bounded_height_framework.reduced_basis_valuation.lattice_reduction_main

open Module Finset
open scoped NNReal Classical

theorem hypothesis_chain_b_theorem : prop_hypothesis_chain_four := by
  intro hA hM hF hL L Ω F _ _ _ _ _ _ t hb hg X b S M hm full_closure_witness r q homogeneous_submodule_as_span hon
  have hV := hm.tocompatible_valuation_axioms
  obtain ⟨-, -, -, pair_four_eq_and, pair_five_eq_ex⟩ := hF L Ω F t hb hg X b S M hm
  have f2 := (hL L Ω F t hb hg X b S M hm).2
  have hq : ∀ j, q j ∈ X.R 2 0 := fun j => homogeneous_submodule_as_span ▸ Submodule.subset_span ⟨j, rfl⟩
  have hle : ∀ y ∈ X.R 2 0, ∀ i, M.minimal_bound_implies_main X 2 i y ≤ frame_sup_norm_reduced_basis_valuation X 2 b.1 y := fun y hy i => by
    rw [pair_four_eq_and 2 one_le_two y hy]
    exact le_sup (f := fun i => M.minimal_bound_implies_main X 2 i y) (mem_univ i)
  have h1 : ∀ j i, M.minimal_bound_implies_main X 2 i (q j) ≤ 1 := fun j i => (hle _ (hq j) i).trans (hon.apply j).le
  have comb : ∀ (a : Fin r → Ω) (η : Fin r → L), (∀ j, b.1 (a j - algebraMap L Ω (η j)) < 1) →
      (∀ i, M.minimal_bound_implies_main X 2 i (∑ j, a j • q j) ≤ 1) ∧ M.scaled_reduction X 2 (∑ j, a j • q j) = ∑ j, η j • M.scaled_reduction X 2 (q j) := by
    intro a η h
    have h2 : ∀ i, ∀ j ∈ univ, M.v i ((a j • q j) / X.D (M.z i) ^ (2 : ℤ)) ≤ 1 := fun i j _ => by
      have := b.1.map_add_le (h j).le (b.b_algebraMap_le_one (η j))
      rw [sub_add_cancel] at this
      rw [Algebra.smul_def, mul_div_assoc, map_mul, hV.ext]
      exact mul_le_one' this (h1 j i)
    refine ⟨fun i => ?_, funext fun i => ?_⟩
    · rw [reduction_problem_data.minimal_bound_implies_main, sum_div]
      exact (M.v i).map_sum_le (h2 i)
    · rw [reduction_problem_data.scaled_reduction, sum_div, (hV.red_sum_integral _ _ (h2 i)).1, Finset.sum_apply]
      exact sum_congr rfl fun j _ => congrFun (f2 _ _ _ (h1 j) (h j)) i
  refine ⟨h1, Fintype.linearIndependent_iff.2 fun g hg j => ?_, le_antisymm (Submodule.span_le.2 ?_) fun y hy => ?_⟩
  · obtain ⟨c1, c2⟩ := comb (fun j => algebraMap L Ω (g j)) g fun j => by simp
    have matrix_divisibility_implies_subspace_preservation : frame_sup_norm_reduced_basis_valuation X 2 b.1 (∑ j, algebraMap L Ω (g j) • q j) < 1 := by
      rw [pair_four_eq_and 2 one_le_two _ (Submodule.sum_mem _ fun j _ => Submodule.smul_mem _ _ (hq j)),
        Finset.sup_lt_iff (by exact zero_lt_one)]
      exact fun i _ => (hV.extend_valuation_zero i _ (c1 i)).1 (congrFun (c2.trans hg) i)
    rw [hon] at matrix_divisibility_implies_subspace_preservation
    by_contra h
    exact (b.b_algebraMap_ne_zero h).not_lt ((le_sup (f := fun j => b.1 (algebraMap     L Ω (g j))) (mem_univ j)).trans_lt matrix_divisibility_implies_subspace_preservation)
  · rintro _ ⟨j, rfl⟩
    have := (pair_five_eq_ex 2 0 fun x hx => (hx rfl).elim).1 _ (hq j) (h1 j)
    rwa [show M.push 0 = 0 from funext M.push_zero] at this
  · obtain ⟨y, parameter_y_at_least_one, y2, rfl⟩ := hM.surjective_cover L Ω F t hb hg X b S M hm full_closure_witness 2 le_rfl y hy
    obtain ⟨a, rfl⟩ := orthogonal_basis.basis_image_in_span y (homogeneous_submodule_as_span ▸ parameter_y_at_least_one)
    rw [hon] at y2
    choose η hη using fun j => (hA.mean L Ω t hb).residue b (a j)
      ((le_sup (f := fun j => b.1 (a j)) (mem_univ j)).trans y2)
    rw [(comb a η hη).2]
    exact Submodule.sum_mem _ fun j _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨j, rfl⟩)

end bounded_height_framework.reduced_basis_valuation.lattice_reduction_main
