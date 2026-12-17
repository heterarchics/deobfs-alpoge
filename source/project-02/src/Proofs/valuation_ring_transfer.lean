import Proofs.valuation_taylor_transfer

noncomputable section

namespace bounded_height_framework.reduced_basis_valuation.derivation_extension_lattice_reduction.valuation_derivation_transfer

open bounded_height_framework.reduced_basis_valuation

section Ext

variable {k F k' F' : Type} [Field k] [Field F] [Algebra k F] [alg_closed_char_zero_with_transcendental_ext k F] [Field k'] [Field F']
  [Algebra k' F']

omit [alg_closed_char_zero_with_transcendental_ext k F] in
theorem valuation_transfer_along_ring_hom_valuation_derivation_transfer_2 (j : F →+* F') (P : valuation_subring_data_reduced_basis_valuation k F) (P' : valuation_subring_data_reduced_basis_valuation k' F')
    (hP : ∀ f, P'.to_fin_conversion (j f) = P.to_fin_conversion f) (n : ℤ) (f : F) : P'.upper_tail_sup n (j f) ↔ P.upper_tail_sup n f := by
  unfold valuation_subring_data_reduced_basis_valuation.upper_tail_sup
  rw [hP, map_eq_zero_iff j j.injective]

theorem valuation_unit_compatibility [alg_closed_char_zero_with_transcendental_ext k' F'] (hL : conjecture_bundle_reduced_basis_valuation) (i : k →+* k') (j : F →+* F')
    (hc : ∀ c, j (algebraMap k F c) = algebraMap k' F' (i c)) (P : valuation_subring_data_reduced_basis_valuation k F) (P' : valuation_subring_data_reduced_basis_valuation k' F')
    (hP : ∀ f, P'.to_fin_conversion (j f) = P.to_fin_conversion f) {z : F} (hz : P.to_fin_conversion z = 1) (f : F) (l : ℤ) :
    P'.basis_enum (j z) l (j f) = i (P.basis_enum z l f) := by
  by_cases hl : l < P.to_fin_conversion f
  · have hl' : l < P'.to_fin_conversion (j f) := by rwa [hP]
    simp [valuation_subring_data_reduced_basis_valuation.basis_enum, hl, hl']
  have hz' : P'.to_fin_conversion (j z) = 1 := by rw [hP, hz]
  have he := congrArg j (valuation_taylor_expansion P hz f ((l - P.to_fin_conversion f).toNat + 1))
  simp only [map_add, map_sum, map_mul, map_zpow₀, hc] at he
  have hg := (valuation_transfer_along_ring_hom_valuation_derivation_transfer_2 j P P' hP 0 _).mpr (higher_valuation_divisibility hL P hz f ((l - P.to_fin_conversion f).toNat + 1))
  exact (hL.partial_sum_coeff_recovery k' F' P' (j z) (j f) _ (P.to_fin_conversion f) _ (fun l => i (P.basis_enum z l f)) hz' hg
    (by omega) he).2 l (by simp only [Finset.mem_Ico]; omega)

end Ext

theorem flatness_and_rank_transfer_from_lattice_axioms (hL : conjecture_bundle_reduced_basis_valuation) (hA : transfer_properties) (hB : frame_transfer_derivation_extension_lattice_reduction) : flatness_and_rank_transfer := by
  intro k F k' F' _ _ _ _ _ _ _ _ i j hE d a d' a' hl hl' hc
  obtain ⟨h_hom_bound, -, -, -, intertwining_structured_decomposition_partition_3, hex, -, -⟩ := hA k F k' F' i j hE
  have hgen : ∀ P' : valuation_subring_data_reduced_basis_valuation k' F', (∀ f, P'.upper_tail_sup 0 (j f)) → ∀ z, P'.to_fin_conversion z = 1 → P'.upper_tail_sup 0 (a' z) := by
    intro P' hP' z hz
    refine derivation_preserves_positivity hL P' d' a' hl' (Algebra.adjoin k' (Set.range j)).toSubring ?_ ?_ ?_ hz
    · intro f hf
      refine Algebra.adjoin_induction (p := fun x _ => a' x ∈ Algebra.adjoin k' (Set.range j))
        ?_ ?_ ?_ ?_ hf
      · rintro _ ⟨g, rfl⟩
        rw [hc]
        exact Algebra.subset_adjoin ⟨a g, rfl⟩
      · intro c
        rw [hl' c]
        exact Subalgebra.algebraMap_mem _ _
      · intro x y _ _ hx hy
        rw [map_add]
        exact add_mem hx hy
      · intro x y hx hy hx' hy'
        rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul]
        exact add_mem (mul_mem hx hy') (mul_mem hy hx')
    · intro f hf
      refine (hL.valuation_ring_char k' F' P' f).mp ?_
      refine Algebra.adjoin_induction (p := fun x _ => x ∈ P'.R) ?_ ?_ ?_ ?_ hf
      · rintro _ ⟨g, rfl⟩
        exact (hL.valuation_ring_char k' F' P' _).mpr (hP' g)
      · exact P'.h_algebra_map_mem_3
      · intro x y _ _ hx hy
        exact add_mem hx hy
      · intro x y _ _ hx hy
        exact mul_mem hx hy
    · intro y
      have hy : y ∈ IntermediateField.adjoin k' (Set.range j) := by rw [hE.gen]; trivial
      exact IntermediateField.mem_adjoin_iff_div.mp hy
  refine ⟨⟨fun hF P' => ?_, fun hF' P => ?_⟩, ?_⟩
  · rcases intertwining_structured_decomposition_partition_3 P' with ⟨P, hP⟩ | hg
    · have hz := P.valuation_uniformizer_val hL.h_val_surjective
      have hz' : P'.to_fin_conversion (j P.frame_K_of_other_place) = 1 := by rw [hP, hz]
      have h1 : P'.upper_tail_sup 0 (a' (j P.frame_K_of_other_place)) := by
        rw [hc]
        exact (valuation_transfer_along_ring_hom_valuation_derivation_transfer_2 j P P' hP 0 _).mpr (hF P)
      exact step_bound_transfer hL P' d' a' hl' hz' (P'.valuation_uniformizer_val hL.h_val_surjective) h1
    · exact hgen P' hg _ (P'.valuation_uniformizer_val hL.h_val_surjective)
  · obtain ⟨P', hP', -⟩ := hex P
    have hz' : P'.to_fin_conversion (j P.frame_K_of_other_place) = 1 := by rw [hP', P.valuation_uniformizer_val hL.h_val_surjective]
    have h1 := step_bound_transfer hL P' d' a' hl' (P'.valuation_uniformizer_val hL.h_val_surjective) hz' (hF' P')
    rw [hc] at h1
    exact (valuation_transfer_along_ring_hom_valuation_derivation_transfer_2 j P P' hP' 0 _).mp h1
  intro X X' hx q hq
  obtain ⟨X'', hx'', size_l_bound, hR''⟩ := hB k F k' F' i j hE X
  have h_idempotent_eq : X' = X'' := by
    have hD := hL.derivation_scaling_value k' F' X''.D X'.D X''.x X''.hD
    rw [hx'', ← hx, X'.hD, one_smul] at hD
    have hxx : X'.x = X''.x := by rw [hx, hx'']
    cases X'
    cases X''
    simp only [Frame.mk.injEq]
    exact ⟨hxx, hD⟩
  subst h_idempotent_eq
  have hq' : j q ∈ X'.R 2 0 := by
    rw [hR'' 2]
    exact Submodule.subset_span ⟨q, hq, rfl⟩
  let φ : valuation_subring_data_reduced_basis_valuation k F → valuation_subring_data_reduced_basis_valuation k' F' := fun P => (hex P).exists.choose
  have hφ : ∀ P f, (φ P).to_fin_conversion (j f) = P.to_fin_conversion f := fun P => (hex P).exists.choose_spec
  have hinj : Function.Injective φ := by
    intro P Q h
    have hPQ : ∀ f, P.to_fin_conversion f = Q.to_fin_conversion f := fun f => by rw [← hφ P f, ← hφ Q f, h]
    apply valuation_subring_data_reduced_basis_valuation.divisor_eq_of_same_radical
    ext f
    rw [hL.valuation_ring_char k F P f, hL.valuation_ring_char k F Q f]
    unfold valuation_subring_data_reduced_basis_valuation.upper_tail_sup
    rw [hPQ]
  have hsub : ∀ P' ∈ Function.support
      (fun P' : valuation_subring_data_reduced_basis_valuation k' F' => X'.residue_map_abbrev P' (j q * a' P'.frame_K_of_other_place / X'.D P'.frame_K_of_other_place)),
      P' ∈ Set.range φ := by
    intro P' kernel_nonzero
    rcases intertwining_structured_decomposition_partition_3 P' with ⟨P, hP⟩ | hg
    · exact ⟨P, (hex P).unique (hφ P) hP⟩
    · exact absurd (valuation_vanishes_outside_poles hL X' a' hq' P' (P'.valuation_uniformizer_val hL.h_val_surjective)
        (hgen P' hg _ (P'.valuation_uniformizer_val hL.h_val_surjective))) kernel_nonzero
  have log_height_bound : ∀ P : valuation_subring_data_reduced_basis_valuation k F, X'.residue_map_abbrev (φ P) (j q * a' (φ P).frame_K_of_other_place / X'.D (φ P).frame_K_of_other_place) =
      i (X.residue_map_abbrev P (q * a P.frame_K_of_other_place / X.D P.frame_K_of_other_place)) := by
    intro P
    have hz := P.valuation_uniformizer_val hL.h_val_surjective
    have hw : (φ P).to_fin_conversion (j P.frame_K_of_other_place) = 1 := by rw [hφ, hz]
    have hz' := (φ P).valuation_uniformizer_val hL.h_val_surjective
    rw [derivation_valuation_equality_valuation_derivation_transfer_2 hL X' d' a' hl' hq' (φ P) hz' hw]
    unfold Frame.residue_map_abbrev
    rw [hL.residue_independence k' F' X' (φ P) _ _ _ hz' hw, hc, size_l_bound, ← map_mul, ← map_div₀, ← map_div₀]
    exact valuation_unit_compatibility hL i j hE.comm P (φ P) (hφ P) hz _ _
  unfold frame_deriv_sum
  rw [← finsum_mem_univ, finsum_mem_inter_support_eq' _ Set.univ (Set.range φ)
    (fun P' hP' => ⟨fun _ => hsub P' hP', fun _ => trivial⟩), finsum_mem_range hinj,
    finsum_congr log_height_bound]
  exact (i.toAddMonoidHom.map_finsum_of_injective i.injective _).symm

end bounded_height_framework.reduced_basis_valuation.derivation_extension_lattice_reduction.valuation_derivation_transfer

namespace bounded_height_framework.reduced_basis_valuation.derivation_extension_lattice_reduction

theorem triple_axioms_imply_flatness_rank_transfer : triple_implication_to_derivation_extension_lattice_reduction_2 := fun hL hA hB => valuation_derivation_transfer.flatness_and_rank_transfer_from_lattice_axioms hL hA hB

end bounded_height_framework.reduced_basis_valuation.derivation_extension_lattice_reduction
