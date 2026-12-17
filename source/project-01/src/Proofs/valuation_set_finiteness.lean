import Proofs.valuation_wronskian_implications

noncomputable section

namespace bounded_height_framework_2.schneider_transcendence_height

namespace valuation_set_finiteness

variable {k L : Type} [Field k] [Field L] [Algebra k L] {O : ValuationSubring L} {l : L → ℚ}

theorem valuation_construction_monotone_in_set {A B : Set L} (h : A ⊆ B) : extended_span k O l A ≤ extended_span k O l B :=
  Submodule.span_mono (Set.union_subset_union_left _ (Set.image_mono (Set.sdiff_subset_sdiff_left h)))

theorem valuation_set_finite_witness {A : Set L} {x : Ω[L⁄k] × L} (hx : x ∈ extended_span k O l A) :
    ∃ S : Finset L, (S : Set L) ⊆ A ∧ x ∈ extended_span k O l S := by
  classical
  induction hx using Submodule.span_induction with
  | mem x hx =>
    rcases hx with ⟨z, ⟨hz, norm_nonneg_z⟩, rfl⟩ | ⟨c, hc, rfl⟩
    · exact ⟨{z}, by simpa using hz, Submodule.subset_span (Or.inl ⟨z, ⟨by simp, norm_nonneg_z⟩, rfl⟩)⟩
    · exact ⟨∅, by simp, Submodule.subset_span (Or.inr ⟨c, hc, rfl⟩)⟩
  | zero => exact ⟨∅, by simp, zero_mem _⟩
  | add x y _ _ hx hy =>
    obtain ⟨S, hS, hxS⟩ := hx
    obtain ⟨S', hS', hyS⟩ := hy
    refine ⟨S ∪ S', by simpa using ⟨hS, hS'⟩, add_mem ?_ ?_⟩
    · exact valuation_construction_monotone_in_set (by simp) hxS
    · exact valuation_construction_monotone_in_set (by simp) hyS
  | smul a x _ hx =>
    obtain ⟨S, hS, hxS⟩ := hx
    exact ⟨S, hS, Submodule.smul_mem _ a hxS⟩

theorem valuation_set_finite_image {A : Set L} (T : Finset L) (f : L → Ω[L⁄k] × L)
    (h : ∀ z ∈ T, z ≠ 0 → f z ∈ extended_span k O l A) :
    ∃ S : Finset L, (S : Set L) ⊆ A ∧ ∀ z ∈ T, z ≠ 0 → f z ∈ extended_span k O l S := by
  classical
  have key : ∀ z ∈ T, ∃ S : Finset L, (S : Set L) ⊆ A ∧ (z ≠ 0 → f z ∈ extended_span k O l S) := by
    intro z hz
    by_cases norm_nonneg_z : z = 0
    · exact ⟨∅, by simp, fun h => (h norm_nonneg_z).elim⟩
    · obtain ⟨S, hS, hm⟩ := valuation_set_finite_witness (h z hz norm_nonneg_z)
      exact ⟨S, hS, fun _ => hm⟩
  choose! S hS hm using key
  refine ⟨T.biUnion S, ?_, fun z hz norm_nonneg_z => valuation_construction_monotone_in_set ?_ (hm z hz norm_nonneg_z)⟩
  · intro x hx
    obtain ⟨z, hz, hxz⟩ := Finset.mem_biUnion.1 hx
    exact hS z hz hxz
  · exact Finset.coe_subset.2 (Finset.subset_biUnion_of_mem S hz)

theorem alg_hom_maps_into_submodule {E T : Set L} (h0 : (0 : L) ∈ E) {r : (Ω[L⁄k] × L) →ₗ[L] Ω[L⁄k] × L}
    (hr : projection_property_schneider_transcendence_height k O l E T r) {x : Ω[L⁄k] × L} (hx : x ∈ extended_span k O l T) :
    r x ∈ extended_span k O l E := by
  induction hx using Submodule.span_induction with
  | mem x hx =>
    rcases hx with ⟨z, ⟨hz, norm_nonneg_z⟩, rfl⟩ | ⟨c, hc, rfl⟩
    · exact hr.2 z hz norm_nonneg_z
    · have := hr.1 0 h0 c
      rw [map_zero] at this
      rw [this]
      exact Submodule.subset_span (Or.inr ⟨c, hc, rfl⟩)
  | zero => simp
  | add x y _ _ hx hy => simpa using add_mem hx hy
  | smul a x _ hx =>
    rw [LinearMap.map_smul_of_tower]
    exact Submodule.smul_mem _ a hx

variable [CharZero k] [IsAlgClosed L]

theorem bounded_linear_map_exists (h_prop_4 : hensel_type_factorization) (h_symplectic_invariance : transcendental_projection_existence) (E : IntermediateField k L)
    (hk : ∀ a : k, algebraMap k L a ∈ O) (hl : valuation_function_property O l) (s : Finset L) :
    ∀ T : Finset L, (∀ z ∈ T, IsAlgebraic (IntermediateField.adjoin k ((E : Set L) ∪ s)) z) →
      ∃ r, projection_property_schneider_transcendence_height k O l E T r := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    intro T hT
    refine ⟨LinearMap.id, fun _ _ _ => rfl, fun z hz norm_nonneg_z => valuation_construction_monotone_in_set ?_ (h_prop_4 k L O l _ z hk hl norm_nonneg_z (hT z hz))⟩
    have hle : IntermediateField.adjoin k ((E : Set L) ∪ ↑(∅ : Finset L)) ≤ E :=
      IntermediateField.adjoin_le_iff.2 (by simp)
    exact fun x hx => hle hx
  | insert t s ht ih =>
    intro T hT
    set F' := IntermediateField.adjoin k ((E : Set L) ∪ s)
    let weighted_finsupp_sum_def : IntermediateField k L := (algebraicClosure F' L).restrictScalars k
    have : IsAlgClosed weighted_finsupp_sum_def := (algebraicClosure.isAlgClosure (F := F') (E := L)).isAlgClosed
    have fourier_parity_2 : ∀ x ∈ F', x ∈ weighted_finsupp_sum_def := fun x hx =>
      mem_algebraicClosure_iff.2 (isAlgebraic_algebraMap (⟨x, hx⟩ : F'))
    have h_in_modular_form : ∀ y ∈ E, y ∈ weighted_finsupp_sum_def := fun y hy => fourier_parity_2 y (IntermediateField.subset_adjoin k _ (Or.inl hy))
    have y_in_parity : ∀ y ∈ s, y ∈ weighted_finsupp_sum_def := fun y hy => fourier_parity_2 y (IntermediateField.subset_adjoin k _ (Or.inr hy))
    obtain ⟨r1, h_exists_linear_map, hr1⟩ : ∃ r1 : (Ω[L⁄k] × L) →ₗ[L] Ω[L⁄k] × L,
        (∀ y ∈ weighted_finsupp_sum_def, ∀ c, r1 (KaehlerDifferential.D k L y, c) = (KaehlerDifferential.D k L y, c)) ∧
          ∀ z ∈ T, z ≠ 0 → r1 (log_derivatives k z, (l z : L)) ∈ extended_span k O l weighted_finsupp_sum_def := by
      by_cases htF : IsAlgebraic F' t
      · have h_in_alg_closure : t ∈ weighted_finsupp_sum_def := mem_algebraicClosure_iff.2 htF
        have hle : IntermediateField.adjoin k ((E : Set L) ∪ ↑(insert t s)) ≤ weighted_finsupp_sum_def := by
          rw [IntermediateField.adjoin_le_iff]
          rintro x (hx | hx)
          · exact h_in_modular_form x hx
          · rw [Finset.coe_insert] at hx
            rcases hx with rfl | hx
            · exact h_in_alg_closure
            · exact y_in_parity x hx
        refine ⟨LinearMap.id, fun _ _ _ => rfl, fun z hz norm_nonneg_z => ?_⟩
        exact h_prop_4 k L O l weighted_finsupp_sum_def z hk hl norm_nonneg_z
          (IsAlgebraic.tower_top_of_subalgebra_le (R := k) (S := L) (B := weighted_finsupp_sum_def.toSubalgebra) hle (hT z hz))
      · have pred_trace : Transcendental weighted_finsupp_sum_def t := Transcendental.algebraicClosure htF
        let G : IntermediateField k L := (IntermediateField.adjoin weighted_finsupp_sum_def {t}).restrictScalars k
        have h_modular_form_in_g : ∀ y ∈ weighted_finsupp_sum_def, y ∈ G := fun y hy =>
          IntermediateField.algebraMap_mem (IntermediateField.adjoin weighted_finsupp_sum_def {t}) (⟨y, hy⟩ : weighted_finsupp_sum_def)
        have hle : IntermediateField.adjoin k ((E : Set L) ∪ ↑(insert t s)) ≤ G := by
          rw [IntermediateField.adjoin_le_iff]
          rintro x (hx | hx)
          · exact h_modular_form_in_g x (h_in_modular_form x hx)
          · rw [Finset.coe_insert] at hx
            rcases hx with rfl | hx
            · exact IntermediateField.subset_adjoin weighted_finsupp_sum_def {x} (Set.mem_singleton x)
            · exact h_modular_form_in_g x (y_in_parity x hx)
        have hG : ∀ z ∈ T, z ≠ 0 → (log_derivatives k z, (l z : L)) ∈ extended_span k O l G := fun z hz norm_nonneg_z =>
          h_prop_4 k L O l G z hk hl norm_nonneg_z
            (IsAlgebraic.tower_top_of_subalgebra_le (R := k) (S := L) (B := G.toSubalgebra) hle (hT z hz))
        obtain ⟨S, h_s_upper_bound, hS⟩ := valuation_set_finite_image T (fun z => (log_derivatives k z, (l z : L))) hG
        obtain ⟨r1, h_exists_linear_map, hr1⟩ := h_symplectic_invariance k L O l weighted_finsupp_sum_def t S hk hl pred_trace fun z hz => h_s_upper_bound hz
        exact ⟨r1, h_exists_linear_map, fun z hz norm_nonneg_z => alg_hom_maps_into_submodule (zero_mem weighted_finsupp_sum_def) ⟨h_exists_linear_map, hr1⟩ (hS z hz norm_nonneg_z)⟩
    obtain ⟨S, h_valuation_set_finite, hS⟩ := valuation_set_finite_image T (fun z => r1 (log_derivatives k z, (l z : L))) hr1
    obtain ⟨r2, h_r2_exists, norm_inv_two_real_le_one⟩ := ih S fun z hz => mem_algebraicClosure_iff.1 (h_valuation_set_finite hz)
    refine ⟨r2 ∘ₗ r1, fun y hy c => ?_, fun z hz norm_nonneg_z => alg_hom_maps_into_submodule (zero_mem E) ⟨h_r2_exists, norm_inv_two_real_le_one⟩ (hS z hz norm_nonneg_z)⟩
    rw [LinearMap.comp_apply, h_exists_linear_map y (h_in_modular_form y hy), h_r2_exists y hy]

end valuation_set_finiteness

open valuation_set_finiteness in
theorem retraction_property_holds : chart_compatible_derivations := by
  intro h_prop_4 h_symplectic_invariance k L _ _ _ _ _ O l E T hk hl
  exact bounded_linear_map_exists h_prop_4 h_symplectic_invariance E hk hl T T fun z hz =>
    isAlgebraic_algebraMap (⟨z, IntermediateField.subset_adjoin k _ (Or.inr hz)⟩ :
      IntermediateField.adjoin k ((E : Set L) ∪ T))

end bounded_height_framework_2.schneider_transcendence_height
