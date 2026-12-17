import Proofs.schanuel_main_implications

noncomputable section

namespace bounded_height_framework.schanuel_main

open bounded_height_framework.height_valuation_transfer

namespace transcendence_basis_restriction

open bounded_height_framework.V.extended_scheme_height_properties

def make_instance {L K : Type} [Field L] [Field K] [Algebra L K] (E : IntermediateField L K)
    (X : auxiliary_polynomial_system_height_bound_transcendence L K) : auxiliary_polynomial_system_height_bound_transcendence E K where
  M := X.M
  x := X.x
  x_zero := X.x_zero
  x_ne := X.x_ne
  adjoin_eq_top_4 := by
    rw [eq_top_iff]
    intro z _
    have hz : z ∈ IntermediateField.adjoin L (Set.range X.x) := X.adjoin_eq_top_4 ▸ trivial
    have hle : IntermediateField.adjoin L (Set.range X.x) ≤
        (IntermediateField.adjoin E (Set.range X.x)).restrictScalars L :=
      IntermediateField.adjoin_le_iff.mpr (IntermediateField.subset_adjoin E _)
    exact hle hz

theorem subset_transcendence_basis_is_transcendence_basis {L K : Type} [Field L] [Field K] [Algebra L K] {n p : ℕ} (τ : Fin n → K)
    (hτ : IsTranscendenceBasis L τ) (J : Fin p → Fin n) (left_kernel_of_one_minus_eps : Function.Injective J) :
    IsTranscendenceBasis (IntermediateField.adjoin L (τ '' (Set.range J)ᶜ)) (τ ∘ J) := by
  set E := IntermediateField.adjoin L (τ '' (Set.range J)ᶜ) with hE
  have hind : AlgebraicIndependent E (τ ∘ J) := by
    have h := ((AlgebraicIndependent.iff_adjoin_image_compl (Set.range J)).mp hτ.1).2
    have h' : AlgebraicIndependent E (fun i : Set.range J => τ i) :=
      IntermediateField.algebraicIndependent_adjoin_iff.mpr h
    have hc : (fun i : Set.range J => τ i) ∘ Equiv.ofInjective J left_kernel_of_one_minus_eps = τ ∘ J := by
      funext k
      simp
    exact (algebraicIndependent_equiv' (Equiv.ofInjective J left_kernel_of_one_minus_eps) hc).mpr h'
  refine hind.isTranscendenceBasis_iff_isAlgebraic.mpr ⟨fun x => ?_⟩
  have hle : Algebra.adjoin L (Set.range τ) ≤
      (Algebra.adjoin E (Set.range (τ ∘ J))).restrictScalars L := by
    rw [Algebra.adjoin_le_iff]
    rintro _ ⟨i, rfl⟩
    rw [SetLike.mem_coe, Subalgebra.mem_restrictScalars]
    by_cases hi : i ∈ Set.range J
    · obtain ⟨k, rfl⟩ := hi
      have hk : τ (J k) = (τ ∘ J) k := rfl
      rw [hk]
      exact Algebra.subset_adjoin (Set.mem_range_self k)
    · have hmem : τ i ∈ E := IntermediateField.subset_adjoin _ _ ⟨i, hi, rfl⟩
      have h2 : algebraMap E K ⟨τ i, hmem⟩ = τ i := rfl
      rw [← h2]
      exact Subalgebra.algebraMap_mem _ _
  exact (hτ.isAlgebraic.1 x).tower_top_of_subalgebra_le hle

end transcendence_basis_restriction

theorem transcendence_basis_restriction : prop_implication_o_schanuel_main := by
  intro trdeg wedge_well_defined dual transport extend embed map_polynomial_to_complex closed L K _ _ _ _ t p c y hX nonvanishing_log_representation
  have : CharZero L := (algebraMap L ℂ).charZero
  obtain ⟨n, τ, hτ⟩ := trdeg L K hX
  obtain ⟨D, hD⟩ := (dual L K n τ).1 hτ
  have key : ∀ J : Fin (p + 1) → Fin n, Function.Injective J →
      ∑ a, reindexed_matrix_det (D ∘ J) (Fin.cons (c a) (y a) : Fin (p + 1) → K) = 0 := by
    intro J left_kernel_of_one_minus_eps
    classical
    set E : IntermediateField L K := IntermediateField.adjoin L (τ '' (Set.range J)ᶜ) with hE
    obtain ⟨X⟩ := hX
    obtain ⟨e⟩ := embed L K E ⟨X⟩
    let _ : Algebra E ℂ := e.toAlgebra
    obtain ⟨K', _, _, φ, hφ, hX', h_result_2⟩ :=
      map_polynomial_to_complex E K (p + 1) (τ ∘ J) ⟨transcendence_basis_restriction.make_instance E X⟩ (transcendence_basis_restriction.subset_transcendence_basis_is_transcendence_basis τ hτ J left_kernel_of_one_minus_eps)
    obtain ⟨D', hD'⟩ := (dual ℂ K' (p + 1) (φ ∘ τ ∘ J)).1 h_result_2
    have hbase : ∀ a : L, φ (algebraMap L K a) ∈ Set.range (algebraMap ℂ K') := by
      intro a
      have h := hφ (algebraMap L E a)
      rw [← IsScalarTower.algebraMap_apply] at h
      exact ⟨_, h.symm⟩
    have imaginary_part_lower : has_bounded_lift (submodule_2 ℂ (φ ∘ c) (fun a => φ ∘ y a)) := by
      intro O' h_comap_bound
      obtain ⟨t', c', y', hc', heq⟩ := nonvanishing_log_representation (O'.comap φ) (fun a => by
        obtain ⟨b, hb⟩ := hbase a
        show φ _ ∈ O'
        rw [← hb]
        exact h_comap_bound b)
      refine ⟨t', φ ∘ c', fun a => φ ∘ y' a, fun a => hc' a, ?_⟩
      rw [transport L K ℂ K' φ p t t' c y _ y' hbase heq]
      congr 1
      funext a
      simp [map_div₀, map_prod]
    have hsrc := closed p K' t (φ ∘ c) (fun a => φ ∘ y a) D' (φ ∘ τ ∘ J) hX' ⟨_, h_result_2⟩ imaginary_part_lower hD'
    have homogeneous_poly_deriv_at_zero : ∀ j w, D' j (φ w) = φ (D (J j) w) := by
      intro j w
      rw [extend L K ℂ K' φ n D τ (D' j) w hbase hD]
      rw [Finset.sum_eq_single (J j)]
      · rw [show φ (τ (J j)) = (φ ∘ τ ∘ J) j from rfl, hD'.1 j j]
        simp
      · intro i _ hi
        by_cases h_not_mem : i ∈ Set.range J
        · obtain ⟨k, rfl⟩ := h_not_mem
          have hkj : j ≠ k := fun h => hi (h ▸ rfl)
          rw [show φ (τ (J k)) = (φ ∘ τ ∘ J) k from rfl, hD'.1 j k]
          simp [hkj]
        · have hmem : τ i ∈ E := IntermediateField.subset_adjoin _ _ ⟨i, h_not_mem, rfl⟩
          have h := hφ ⟨τ i, hmem⟩
          have h2 : algebraMap E K ⟨τ i, hmem⟩ = τ i := rfl
          rw [h2] at h
          rw [h, Derivation.map_algebraMap, mul_zero]
      · intro h
        exact absurd (Finset.mem_univ _) h
    have h_det_formula : ∀ v : Fin (p + 1) → K, φ (reindexed_matrix_det (D ∘ J) v) = reindexed_matrix_det D' (φ ∘ v) := by
      intro v
      unfold reindexed_matrix_det
      rw [RingHom.map_det]
      congr 1
      ext a i
      simp [homogeneous_poly_deriv_at_zero]
    apply φ.injective
    rw [map_sum, map_zero]
    unfold evaluated_atom at hsrc
    rw [← hsrc]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [h_det_formula]
    congr 1
    funext i
    refine Fin.cases ?_ (fun k => ?_) i <;> simp
  have h := ((wedge_well_defined L K (p + 1)).2 t 0 (fun _ => 1) (fun a => Fin.cons (c a) (y a))
    Fin.elim0 Fin.elim0).2 n D τ hD (fun J left_kernel_of_one_minus_eps => by simpa using key J left_kernel_of_one_minus_eps)
  simpa [submodule_2] using h

end bounded_height_framework.schanuel_main
