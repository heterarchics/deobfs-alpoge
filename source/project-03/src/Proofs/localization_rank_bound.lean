module
public import Proofs.localization_transfer

@[expose] public section

noncomputable section

namespace bounded_height_framework.gaussian_theta_transformations.valuation_ring_division_transfer

open bounded_height_framework.graded_localization_algebra

variable {A B K ι : Type} [CommRing A] [CommRing B] [Field K] [Algebra A B] [Algebra A K]
  [Algebra B K] [IsScalarTower A B K] (M : Submonoid A) [IsLocalization M B] (y : ι → K) (m : ℕ)

private lemma element_clearing_denominator {t : K} (ht : t ∈ span_power B y m) :
    ∃ u ∈ M, u • t ∈ span_power A y m := by
  let P : Submodule B K :=
    { carrier := {t | ∃ u ∈ M, u • t ∈ span_power A y m}
      add_mem' := by
        rintro a b ⟨u, hu, ha⟩ ⟨v, boolean_component_weight, hb⟩
        refine ⟨v * u, M.mul_mem boolean_component_weight hu, ?_⟩
        rw [smul_add, mul_smul, mul_comm, mul_smul]
        exact add_mem (Submodule.smul_mem _ v ha) (Submodule.smul_mem _ u hb)
      zero_mem' := ⟨1, M.one_mem, by simp⟩
      smul_mem' := by
        rintro b a ⟨u, hu, ha⟩
        obtain ⟨⟨c, v⟩, hc⟩ := IsLocalization.surj M b
        have hc' : algebraMap B K b * algebraMap A K v = algebraMap A K c := by
          rw [IsScalarTower.algebraMap_apply A B K, IsScalarTower.algebraMap_apply A B K c,
            ← map_mul, hc]
        refine ⟨v * u, M.mul_mem v.2 hu, ?_⟩
        have h : ((v : A) * u) • b • a = c • u • a := by
          simp only [Algebra.smul_def, map_mul]
          linear_combination (algebraMap A K u * a) * hc'
        rw [h]
        exact Submodule.smul_mem _ c ha }
  have hle : span_power B y m ≤ P := by
    rw [span_power, Submodule.span_pow, Submodule.span_le]
    intro x hx
    refine ⟨1, M.one_mem, ?_⟩
    rw [one_smul, span_power, Submodule.span_pow]
    exact Submodule.subset_span hx
  exact hle ht

private lemma finite_set_common_denominator_valuation_ring_division_transfer (s : Finset (span_power B y m)) :
    ∃ u ∈ M, ∀ t ∈ s, u • (t : K) ∈ span_power A y m := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨1, M.one_mem, by simp⟩
  | insert t s _ ih =>
    obtain ⟨u, hu, h⟩ := ih
    obtain ⟨v, boolean_component_weight, ht⟩ := element_clearing_denominator M y m t.2
    refine ⟨v * u, M.mul_mem boolean_component_weight hu, fun x hx => ?_⟩
    rcases Finset.mem_insert.1 hx with rfl | hx
    · rw [mul_comm, mul_smul]
      exact Submodule.smul_mem _ u ht
    · rw [mul_smul]
      exact Submodule.smul_mem _ v (h x hx)

theorem localization_module_rank_bound_valuation_ring_division_transfer_3 : localization_module_rank_bound_valuation_ring_division_transfer_2 := by
  intro A B K ι _ _ _ _ _ _ _ _ M _ y m r hA _ hr
  subst hr
  have := hA.isDomain (algebraMap A K)
  have := (algebraMap B K).domain_nontrivial
  have : Module.Finite A (span_power A y m) := Module.Finite.iff_fg.2 (graded_piece_finitely_generated y m)
  refine rank_le fun s hs => ?_
  obtain ⟨u, hu, hs'⟩ := finite_set_common_denominator_valuation_ring_division_transfer M y m s
  have hu0 : (u : A) ≠ 0 := by
    rintro rfl
    simpa using IsLocalization.map_units B (⟨0, hu⟩ : M)
  let f : s → span_power A y m := fun t => ⟨u • ((t : span_power B y m) : K), hs' t t.2⟩
  have hf : LinearIndependent A f := by
    refine linearIndependent_iff'.2 fun t g hsum i hi => ?_
    have hsum' : ∑ j ∈ t, algebraMap A B (g j * u) • (j : span_power B y m) = 0 := by
      have h := congrArg (fun z : span_power A y m => (z : K)) hsum
      simp only [Submodule.coe_sum, Submodule.coe_smul, f, Submodule.coe_zero] at h
      apply Subtype.ext
      simpa [Submodule.coe_sum, algebraMap_smul, mul_smul] using h
    have h := congrArg (algebraMap B K) (linearIndependent_iff'.1 hs t _ hsum' i hi)
    rw [← IsScalarTower.algebraMap_apply, map_zero, map_eq_zero_iff _ hA] at h
    exact (mul_eq_zero.1 h).resolve_right hu0
  simpa using hf.fintype_card_le_finrank

end bounded_height_framework.gaussian_theta_transformations.valuation_ring_division_transfer
