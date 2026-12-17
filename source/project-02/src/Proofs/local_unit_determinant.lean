import Proofs.valuation_determinant_bounds

noncomputable section

namespace bounded_height_framework.scheme_height_bounds.Loc

open scoped NNReal Classical

theorem local_unit_determinant_selection_localization_main_results_2 : local_unit_determinant_selection_prop := by
  intro k _ β q r m hm hind
  let O := β.valuationSubring
  let F := IsLocalRing.ResidueField O
  let h_aeval_in_o : Fin r → Fin q → O := fun a j => ⟨m a j, hm a j⟩
  let N : Matrix (Fin r) (Fin q) F := fun a j => IsLocalRing.residue O (h_aeval_in_o a j)
  have sum_cast_mul : ∀ (c : Fin q → O) (a : Fin r), ((∑ j, c j * h_aeval_in_o a j : O) : k) = ∑ j, (c j : k) * m a j :=
    fun c a => map_sum O.subtype (fun j => c j * h_aeval_in_o a j) Finset.univ
  have hcol : ∀ c : Fin q → F, (∀ a, ∑ j, c j * N a j = 0) → c = 0 := by
    intro c hc
    choose c' hc' using fun j => IsLocalRing.residue_surjective (R := O) (c j)
    have key := hind (fun j => (c' j : k)) (fun j => (c' j).2) fun a => by
      have h1 : IsLocalRing.residue O (∑ j, c' j * h_aeval_in_o a j) = 0 := by
        rw [map_sum]
        simpa only [map_mul, hc'] using hc a
      rw [IsLocalRing.residue_eq_zero_iff, Valuation.mem_maximalIdeal_iff, sum_cast_mul] at h1
      exact h1
    funext j
    rw [← hc' j, Pi.zero_apply, IsLocalRing.residue_eq_zero_iff, Valuation.mem_maximalIdeal_iff]
    exact key j
  have h_deformation : Submodule.span F (Set.range N) = ⊤ := by
    by_contra kernel_nonzero
    obtain ⟨f, rational_in_zmultiples_implies_zero, hf⟩ := Submodule.exists_le_ker_of_lt_top _ (lt_top_iff_ne_top.2 kernel_nonzero)
    have hfx : ∀ x : Fin q → F, f x = ∑ j, x j * f (Pi.single j 1) := fun x => by
      conv_lhs => rw [← Finset.univ_sum_single x]
      simp only [map_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [← smul_eq_mul, ← map_smul]
      congr 1
      ext i
      by_cases h : i = j <;> simp [h]
    have hz := hcol (fun j => f (Pi.single j 1)) fun a => by
      have : f (N a) = 0 := hf (Submodule.subset_span ⟨a, rfl⟩)
      rw [hfx] at this
      simpa only [mul_comm] using this
    exact rational_in_zmultiples_implies_zero (LinearMap.ext fun x => by rw [hfx x]; simp [congrFun hz])
  obtain ⟨κ, a, -, homogeneous_submodule_as_span, hli⟩ := exists_linearIndependent' F N
  have lin_indep_bound : ⊤ ≤ Submodule.span F (Set.range (N ∘ a)) := by rw [homogeneous_submodule_as_span, h_deformation]
  let e : Fin q ≃ κ := (Pi.basisFun F (Fin q)).indexEquiv (Module.Basis.mk hli lin_indep_bound)
  refine ⟨a ∘ e, ?_⟩
  let T : Matrix (Fin q) (Fin q) O := Matrix.of fun i j => h_aeval_in_o (a (e i)) j
  have hS : IsUnit ((IsLocalRing.residue O).mapMatrix T) :=
    Matrix.linearIndependent_rows_iff_isUnit.1 (hli.comp e e.injective)
  have hT : IsLocalRing.residue O T.det ≠ 0 := by
    rw [RingHom.map_det]
    exact ((Matrix.isUnit_iff_isUnit_det _).1 hS).ne_zero
  have hk : ((T.det : O) : k) = (Matrix.of fun i j => m ((a ∘ e) i) j).det := by
    rw [show ((T.det : O) : k) = O.subtype T.det from rfl, RingHom.map_det]
    rfl
  rw [← hk]
  refine le_antisymm T.det.2 (not_lt.1 fun hlt => hT ?_)
  rw [IsLocalRing.residue_eq_zero_iff, Valuation.mem_maximalIdeal_iff]
  exact hlt

end bounded_height_framework.scheme_height_bounds.Loc
