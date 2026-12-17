import Proofs.tensor_norm_box_property
import Proofs.tensor_box_submodule_filtration

namespace bounded_height_framework.reduced_basis_valuation.integral_closure_condition_integral_closure_valuation_correspondence

open Module TensorProduct
open scoped NNReal Classical

theorem implication_chain_of_six_propositions_lattice_reduction_valuation_main_results : implication_chain_d_lattice_reduction_valuation_main_results := by
  intro hA h_map_sum hT hV hR L Ω F _ _ _ _ _ _ t ht hg X b S M hM a a' i ha ha' hF
  obtain ⟨v₀⟩ : Nonempty S.ι := S.pos
  have red := (hR L Ω F t ht hg X b S M hM).2
  have energy_vector : ∀ n : ℤ, 1 ≤ n → has_orthogonal_basis b.1 (frame_sup_norm_reduced_basis_valuation X n b.1) (X.R n 0) := fun n hn => ((red n v₀).2.2.2.1 hn).1
  obtain ⟨hτ, hball, -⟩ := hT Ω F F b.1 _ _ _ _ (energy_vector a (by omega)) (energy_vector a' (by omega))
  have hS : has_orthogonal_basis b.1 (tensor_product_valuation b.1 (frame_sup_norm_reduced_basis_valuation X a b.1) (frame_sup_norm_reduced_basis_valuation X a' b.1) (X.R a 0) (X.R a' 0)) (box_kernel_intersection X a a' i) := by
    obtain ⟨r, s, e, e', he, -, hon⟩ := (hA.norm Ω (F ⊗[Ω] F) F b.1).sub _ _ (box_kernel_intersection X a a' i) hτ inf_le_left
    refine ⟨r, e, he, fun x => ?_⟩
    have := hon (Fin.append x 0)
    rw [Fin.sum_univ_add] at this
    simp only [Fin.append_left, Fin.append_right, Pi.zero_apply, zero_smul, Finset.sum_const_zero, add_zero] at this
    rw [this]
    refine le_antisymm (Finset.sup_le fun m _ => ?_) (Finset.sup_le fun m _ => ?_)
    · refine Fin.addCases (fun m => ?_) (fun m => ?_) m
      · rw [Fin.append_left]
        exact Finset.le_sup (f := fun m => b.1 (x m)) (Finset.mem_univ m)
      · simp
    · simpa using Finset.le_sup (f := fun m => b.1 (Fin.append x (0 : Fin s → Ω) m)) (Finset.mem_univ (Fin.castAdd s m))
  obtain ⟨hq, hpre⟩ := (hA.norm Ω (F ⊗[Ω] F) F b.1).valuation_preserved_2 _ (iterated_derivation_tensor_map X.D i) _ hS
  rw [hF] at hq hpre
  obtain ⟨r, e, c, he, hon, h_eigen, hd⟩ := (hA.norm Ω F F b.1).common _ _ _ (energy_vector (a + a' + i) (by omega)) hq
  have mem : ∀ l, c l • e l ∈ X.R (a + a' + i) 0 := fun l =>
    Submodule.smul_mem _ _ (he ▸ Submodule.subset_span ⟨l, rfl⟩)
  have lead : ∀ l, ∃ s ∈ valuation_box_kernel_set X b.1 a a' i, iterated_derivation_tensor_map X.D i s = c l • e l := fun l => by
    obtain ⟨s, hs, h₁, h₂⟩ := hpre _ (mem l)
    exact ⟨s, ⟨hball s hs.1 (h₂.trans (valuation_basis_eq_one h_eigen l)).le, hs.2⟩, h₁⟩
  refine ⟨r, e, c, ⟨he, hon, fun l => ⟨fun h => ?_, ?_⟩, lead⟩, hd⟩
  · exact (basis_linear_independent_lattice_reduction_valuation_main_results h_eigen).ne_zero l (by simp [h])
  · obtain ⟨s, hs, h₁⟩ := lead l
    rw [← valuation_scaled_basis_eq_bound hon (c l) l, (h_map_sum L Ω F t ht hg X b S M hM).2.2.2.1 _ (by omega) _ (mem l), ← h₁]
    refine Finset.sup_le fun v _ => (hV L Ω F t ht hg X b S M hM a a' i v).1 s (span_box_monotone ?_ ?_ hs.1) hs.2
    · exact fun q hq => (((red a v).2.2.2.1 (by omega)).2 q hq.1).trans hq.2
    · exact fun q hq => (((red a' v).2.2.2.1 (by omega)).2 q hq.1).trans hq.2

end bounded_height_framework.reduced_basis_valuation.integral_closure_condition_integral_closure_valuation_correspondence
