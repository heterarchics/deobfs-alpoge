import Proofs.hahn_series_algebra

noncomputable section

open Set Filter Polynomial
open scoped LaurentSeries

namespace bounded_height_framework.height_bound_conjectures_2.discriminant_fiber_algebra
open integral_covering_and_lifting

private theorem coeff_shift_preserves_degree {M : Type} [AddCommGroup M] [Module ℂ M] (ι : M →ₗ[ℂ] ℂ⸨X⸩) {y : M} {m : ℕ}
    (hy : pole_bound_property m (ι y)) (hc : (ι y).coeff (-m) ≠ 0) : leading_term_at_k m (ι (((ι y).coeff (-m))⁻¹ • y)) := by
  rw [map_smul]
  exact ⟨by rw [HahnSeries.coeff_smul, smul_eq_mul, inv_mul_cancel₀ hc], hy.smul _⟩

theorem quotient_rank_formula_discriminant_fiber_algebra {M : Type} [AddCommGroup M] [Module ℂ M] (ι : M →ₗ[ℂ] ℂ⸨X⸩) (N : Submodule ℂ M)
    (h0 : ∀ y, pole_bound_property (-1) (ι y) → y ∈ N) : Module.rank ℂ (M ⧸ N) =
      Cardinal.mk ↥({j : ℕ | ∃ y, leading_term_at_k j (ι y)} \ {j : ℕ | ∃ y ∈ N, leading_term_at_k j (ι y)}) := by
  classical
  set S := {j : ℕ | ∃ y, leading_term_at_k j (ι y)} \ {j : ℕ | ∃ y ∈ N, leading_term_at_k j (ι y)}
  choose v frame_derivative_formula using fun j : S => j.2.1
  have hli : LinearIndependent ℂ fun j => N.mkQ (v j) := by
    refine linearIndependent_iff'.2 fun s c hc => ?_
    by_contra kernel_nonzero
    push Not at kernel_nonzero
    obtain ⟨i, hi, hmax⟩ := (s.filter fun i => c i ≠ 0).exists_max_image Subtype.val
      (let ⟨i, h⟩ := kernel_nonzero; ⟨i, Finset.mem_filter.2 h⟩)
    obtain ⟨hi, hci⟩ := Finset.mem_filter.1 hi
    have htop : ∀ j ∈ s, i.1 < j.1 → c j = 0 := fun j hj hlt => by_contra fun h =>
      absurd (hmax j (Finset.mem_filter.2 ⟨hj, h⟩)) (not_le.2 hlt)
    have hz : ∑ j ∈ s, c j • v j ∈ N := by
      rw [← Submodule.Quotient.mk_eq_zero, ← Submodule.mkQ_apply, map_sum]
      simpa only [map_smul] using hc
    have hι : ι (∑ j ∈ s, c j • v j) = ∑ j ∈ s, c j • ι (v j) := by simp only [map_sum, map_smul]
    refine i.2.2 ⟨_, N.smul_mem _ hz, coeff_shift_preserves_degree ι ?_ ?_⟩
    · rw [hι]
      exact finite_support_linear_combination (fun j _ => frame_derivative_formula j) fun j hj h => htop j hj (by exact_mod_cast h)
    · rwa [hι, coeff_finset_sum_smul Subtype.val_injective.injOn (fun j _ => frame_derivative_formula j) hi htop]
  have homogeneous_submodule_as_span : ∀ (m : ℕ) y, pole_bound_property (m - 1) (ι y) → N.mkQ y ∈ Submodule.span ℂ (range fun j => N.mkQ (v j)) := by
    intro m
    induction m with
    | zero =>
      intro y hy
      rw [Submodule.mkQ_apply, (Submodule.Quotient.mk_eq_zero N).2 (h0 y (by simpa using hy))]
      exact Submodule.zero_mem _
    | succ m ih =>
      intro y hy
      replace hy : pole_bound_property m (ι y) := by simpa using hy
      by_cases hc : (ι y).coeff (-m) = 0
      · exact ih y (hy.valuation_decrease hc)
      obtain ⟨z, hz, hs⟩ : ∃ z, leading_term_at_k m (ι z) ∧ N.mkQ z ∈ Submodule.span ℂ (range fun j => N.mkQ (v j)) := by
        by_cases hm : ∃ z ∈ N, leading_term_at_k m (ι z)
        · obtain ⟨z, h_kappa_in_set, hz⟩ := hm
          exact ⟨z, hz, by
            rw [Submodule.mkQ_apply, (Submodule.Quotient.mk_eq_zero N).2 h_kappa_in_set]; exact Submodule.zero_mem _⟩
        · exact ⟨v ⟨m, ⟨_, coeff_shift_preserves_degree ι hy hc⟩, hm⟩, frame_derivative_formula _, Submodule.subset_span ⟨_, rfl⟩⟩
      have := ih (y - (ι y).coeff (-m) • z) (by rw [map_sub, map_smul]; exact hz.has_finite_support_reduce hy)
      rw [map_sub, map_smul] at this
      simpa using Submodule.add_mem _ this (Submodule.smul_mem _ ((ι y).coeff (-m)) hs)
  refine (Module.Basis.mk hli fun q _ => ?_).mk_eq_rank''.symm
  obtain ⟨y, rfl⟩ := N.mkQ_surjective q
  obtain ⟨m, hm⟩ := valuation_exists_nat (ι y)
  exact homogeneous_submodule_as_span (m + 1) y (by simpa using hm)

end bounded_height_framework.height_bound_conjectures_2.discriminant_fiber_algebra
