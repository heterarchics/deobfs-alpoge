module
public import Proofs.localization_transfer

@[expose] public section

noncomputable section

namespace bounded_height_framework.gaussian_theta_transformations.valuation_ring_division_transfer

open bounded_height_framework.graded_localization_algebra

variable {A B K ι : Type} [CommRing A] [CommRing B] [Field K] [Algebra A B] [Algebra A K]
  [Algebra B K] [IsScalarTower A B K] (M : Submonoid A) [IsLocalization M B] (y : ι → K) (m : ℕ)

variable (A B) in
private theorem localized_module_subset_restrictScalars :
    span_power A y m ≤ (span_power B y m).restrictScalars A := by
  rw [span_power, span_power, Submodule.span_pow, Submodule.span_pow]
  exact Submodule.span_le_restrictScalars A B _

private theorem element_clearing_denominator {t : K} (ht : t ∈ span_power B y m) :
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

variable (A B) in
private def localized_module_inclusion_map : span_power A y m →ₗ[A] span_power B y m where
  toFun t := ⟨t, localized_module_subset_restrictScalars A B y m t.2⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

private theorem localized_module_is_localized :
    IsLocalizedModule M (localized_module_inclusion_map A B y m) := by
  refine ⟨fun s => ?_, fun t => ?_, fun {x₁ x₂} e => ⟨1, ?_⟩⟩
  · obtain ⟨u, hu⟩ := IsLocalization.map_units B s
    have e : ⇑(algebraMap A (Module.End A (span_power B y m)) s) = fun a => u • a := by
      ext a
      rw [Module.algebraMap_end_apply, Units.smul_def, hu, algebraMap_smul]
    rw [Module.End.isUnit_iff, e]
    exact MulAction.bijective u
  · obtain ⟨u, hu, ht⟩ := element_clearing_denominator M y m t.2
    exact ⟨(⟨_, ht⟩, ⟨u, hu⟩), rfl⟩
  · rw [one_smul, one_smul]
    exact Subtype.ext (congrArg (fun z : span_power B y m => (z : K)) e)

theorem localization_preserves_module_decomposition_valuation_ring_division_transfer_3 : localization_preserves_module_decomposition_valuation_ring_division_transfer_2 := by
  intro A B K ι J _ _ _ _ _ _ _ _ M _ y m l ⟨s, hs⟩
  have := localized_module_is_localized (B := B) M y m
  have hbc := IsLocalizedModule.isBaseChange M B (localized_module_inclusion_map A B y m)
  let l' j := hbc.lift ((Algebra.linearMap A B).comp (l j))
  refine ⟨l', fun j t ht => ⟨localized_module_subset_restrictScalars A B y m ht, hbc.lift_eq _ ⟨t, ht⟩⟩,
    fun j => localized_module_inclusion_map A B y m (s j), fun t => ?_⟩
  have key : LinearMap.id =
      ∑ j, (l' j).smulRight (localized_module_inclusion_map A B y m (s j)) := by
    refine hbc.algHom_ext _ _ fun t => ?_
    conv_lhs => rw [LinearMap.id_apply, hs t, map_sum]
    simp [l', hbc.lift_eq, algebraMap_smul]
  simpa using LinearMap.congr_fun key t

end bounded_height_framework.gaussian_theta_transformations.valuation_ring_division_transfer
