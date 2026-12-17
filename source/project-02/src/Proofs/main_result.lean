import Proofs.eigenvalue_decomposition
import Proofs.valuation_reduction_map_2
import Proofs.valuation_ring_hom_props_3

noncomputable section

namespace bounded_height_framework.reduced_basis_valuation.lattice_reduction_main

open Module Finset
open scoped NNReal Classical

theorem main_result_24 : prop5_hypothesis_chain_d_variant := by
  intro hE hT hF hR L Ω F _ _ _ _ _ _ t hb hg C b S M hm full_closure_witness _ N' e u ζ γ G r q c ht h_main_bound_4 hrep hq hc
  have hc0 : ∀ j, c j ≠ 0 := fun j h => hq.on.linear_independent_preserved.ne_zero j (by rw [h, zero_smul])
  have homogeneous_submodule_as_span : Submodule.span Ω (Set.range fun j => c j • q j) = C.X.R 2 0 := by
    rw [← hq.span]
    refine le_antisymm (Submodule.span_le.2 ?_) (Submodule.span_le.2 ?_) <;> rintro _ ⟨j, rfl⟩
    · exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨j, rfl⟩)
    · exact (Submodule.smul_mem_iff _ (hc0 j)).1 (Submodule.subset_span ⟨j, rfl⟩)
  obtain ⟨frame_derivative_formula, hli, hs⟩ := hR L Ω F t hb hg C.X b S M hm full_closure_witness r _ homogeneous_submodule_as_span hq.on
  obtain ⟨f1, f2⟩ := hF L Ω F t hb hg C.X b S M hm
  have hn : ∀ j, ∃ n : ℕ, n < e ∧ neg_log (b.1 (c j)) = n * neg_log (b.1 u) := fun j => by
    obtain ⟨n, h⟩ := ht.int _ (hc j)
    obtain ⟨h1, h2⟩ := hq.size j
    rw [h] at h1 h2
    rw [← ht.size.2] at h2
    have h3 : (0 : ℝ) ≤ n := nonneg_of_mul_nonneg_left h1 ht.size.1
    have h4 : (n : ℝ) < e := lt_of_mul_lt_mul_right h2 ht.size.1.le
    lift n to ℕ using by exact_mod_cast h3
    exact ⟨n, by exact_mod_cast h4, by exact_mod_cast h⟩
  choose n kernel_nonzero hn using hn
  have eigenvalue_lower_bound : ∀ j, G.T (M.scaled_reduction C.X 2 (c j • q j)) = ζ ^ n j • M.scaled_reduction C.X 2 (c j • q j) := fun j => by
    have h1 := (hT L Ω t hb C.N N' b).2 e u ζ γ ht 1 (n j) (c j) (hc0 j) (hn j)
    rw [pow_one, one_mul] at h1
    rw [← f1 (equivalence_instance C γ) G h_main_bound_4 (C.fix γ) _ (frame_derivative_formula j), ← f2 _ _ _ (frame_derivative_formula j) h1]
    congr 1
    change C.ρ γ _ = _
    rw [smul_smul, div_mul_cancel₀ _ (hc0 j), Algebra.smul_def, map_mul, C.aeval_intertwining, hq.inv, Algebra.smul_def]
  obtain ⟨a1, a2⟩ := ((hE L _ e ζ _ _ hrep).2.2 _ _ n hli
    (fun j => hs ▸ Submodule.subset_span ⟨j, rfl⟩) eigenvalue_lower_bound).2 hs
  have he : (e : ℝ) ≠ 0 := by exact_mod_cast ht.pos.ne'
  refine ⟨?_, ?_⟩
  · rw [galois_descent_data_lattice_reduction_main.A, a1, sum_mul]
    refine sum_congr rfl fun j _ => ?_
    rw [Nat.mod_eq_of_lt (kernel_nonzero j), hn, ← ht.size.2]
    field_simp
  · rw [a2]
    congr 2
    ext j
    simp [Nat.mod_eq_of_lt (kernel_nonzero j), hn j, ht.size.1.ne']

end bounded_height_framework.reduced_basis_valuation.lattice_reduction_main
