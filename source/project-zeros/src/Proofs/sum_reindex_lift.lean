module
public import Proofs.tower_measure_compatibility
public import Proofs.residue_sieve_approximation
public import Proofs.action_distance_zmod_shift
public import Proofs.shear_matrix_equidistribution
public import Proofs.product_metric_decomp
public import Proofs.cone_tendsto_product_dist
public import Proofs.finset_sum_cone_lemmas
public import Proofs.finset_sum_pairing_identities
public import Proofs.probabilistic_independence_bounds_4
public import Proofs.independent_family_props

@[expose] public section

open scoped NNReal BigOperators

noncomputable section

namespace spectral_character_approximation.normalization_structure.cone_construction_equidistribution.sum_reindexing_and_lifting

open additive_combinatorics_sieve entropy_decomposition_determinant entropy_decomposition_determinant.probabilistic_independence_bounds normed_smul_metric_space spectral_character_approximation.matrix_word_data

private theorem reindex_sum_via_unit {w : additive_combinatorics_sieve.main_construction_data_additive_combinatorics_sieve} {κ : ℕ} {K : Set w.A.M.F} (hK : convex_hull_like_set K) (u : Fin κ → w.A.M.F)
    (hu : ∀ j, u j ∈ K) : span_of_finset_pairwise Finset.univ u = span_of_finset_pairwise Finset.univ fun φ : Unit × Fin κ => u φ.2 := by
  refine hK.sum_equality_from_pairing (fun j _ => hu j) (fun φ _ => hu φ.2) fun z _ => ?_
  simp only [Fintype.sum_prod_type, Fintype.sum_unique] <;> rfl

private theorem fubini_univ_swap {w : additive_combinatorics_sieve.main_construction_data_additive_combinatorics_sieve} {κ m : ℕ} {K : Set w.A.M.F} (hK : convex_hull_like_set K)
    (u : (Unit × Fin κ) × Fin (m + 1) → w.A.M.F) (hu : ∀ α, u α ∈ K) :
    span_of_finset_pairwise Finset.univ u =
      span_of_finset_pairwise Finset.univ fun j : Fin κ => span_of_finset_pairwise Finset.univ fun β : Unit × Fin (m + 1) => u (((), j), β.2) := by
  refine hK.sum_equality_from_pairing (fun α _ => hu α) (fun j _ => hK.finsum_mem_cone fun β _ => hu _) fun z hz => ?_
  rw [Finset.sum_congr rfl fun j _ => hK.pairing_finset_sum hz fun β _ => hu _]
  simp only [Fintype.sum_prod_type, Fintype.sum_unique] <;> rfl

theorem lifting_bound_to_fin_kappa {w : additive_combinatorics_sieve.main_construction_data_additive_combinatorics_sieve} {m κ q' N₁ : ℕ} [NeZero q'] [NeZero N₁]
    (ξ : approximation_data_field_sieve_construction w (Unit × Fin (m + 1) → ZMod q')) (ζ : Unit × Fin (m + 1) → approximation_data_field_sieve_construction w (ZMod N₁)) (c s : ℝ≥0) {δ : ℝ}
    (h : Le (zmod_shift_add (Q := fun _ : spectral_character_approximation.pairing_pattern_structure.index_type_sieve_approximation_main_theorems Unit κ m => q') (q := fun _ : spectral_character_approximation.pairing_pattern_structure.index_type_sieve_approximation_main_theorems Unit κ m => N₁))
      (matrix_word_data.preimage_2 (sieve_equidistribution.zmod_product_reindex fun _ : (Unit × Fin κ) × Fin (m + 1) => q')
        (matrix_word_data.equiv_is_valid (sieve_equidistribution.zmod_product_reindex fun _ : (Unit × Fin κ) × Fin (m + 1) => q'))
        (approximation_data_field_sieve_construction.iInf_mem_x fun _ : Unit × Fin κ => ξ))
      (matrix_word_data.add (approximation_data_field_sieve_construction.scaled_cycle c) (approximation_data_field_sieve_construction.smul s (approximation_data_field_sieve_construction.iInf_mem_x fun α : spectral_character_approximation.pairing_pattern_structure.index_type_sieve_approximation_main_theorems Unit κ m => ζ ((), α.2)))) δ) :
    Le (fun (a : Fin κ → Unit × Fin (m + 1) → ZMod q') (d : Fin κ → Unit × Fin (m + 1) → ZMod N₁) j =>
        zmod_shift_add (a j) (d j))
      (approximation_data_field_sieve_construction.iInf_mem_x fun _ : Fin κ => ξ)
      (approximation_data_field_sieve_construction.iInf_mem_x fun _ : Fin κ => approximation_data_field_sieve_construction.cycle_add (approximation_data_field_sieve_construction.iInf_mem_x fun _ : Unit × Fin (m + 1) => approximation_data_field_sieve_construction.scaled_cycle c)
        (approximation_data_field_sieve_construction.smul s (approximation_data_field_sieve_construction.iInf_mem_x ζ))) δ := by
  obtain ⟨-, h2⟩ := h
  have hbij : ∀ d : Fin κ → Unit × Fin (m + 1) → ZMod N₁,
      Function.Bijective fun a : Fin κ → Unit × Fin (m + 1) → ZMod q' => fun j => zmod_shift_add (a j) (d j) := by
    intro d
    refine ⟨fun a b hab => ?_, fun b => ⟨fun j β => b j β - ((d j β).val : ZMod q'), ?_⟩⟩
    · funext j β
      have := congrFun (congrFun hab j) β
      simpa [zmod_shift_add] using this
    · funext j β
      simp [zmod_shift_add]
  refine ⟨hbij, fun A X h_mul_le_16 => ?_⟩
  beta_reduce
  obtain ⟨hA, hX, h_bounds⟩ := indep_pair_iff_probabilistic_independence_bounds_3.mp h_mul_le_16
  have hM : uniform_random_variable (fun o j => zmod_shift_add (A o j) (X o j)) :=
    (Indep.rel_update hA h_bounds fun d => Equiv.ofBijective _ (hbij d)).1
  let inverse_complexity_factor : ∀ R : Type, (Fin κ → Unit × Fin (m + 1) → R) ≃ ((Unit × Fin κ) × Fin (m + 1) → R) := fun R =>
    { toFun := fun a α => a α.1.2 ((), α.2), invFun := fun b j β => b (((), j), β.2),
      left_inv := fun _ => rfl, right_inv := fun _ => rfl }
  set A' : product_finite_type → (Unit × Fin κ) × Fin (m + 1) → ZMod q' := fun o α => A o α.1.2 ((), α.2) with hA'
  set X' : product_finite_type → (Unit × Fin κ) × Fin (m + 1) → ZMod N₁ := fun o α => X o α.1.2 ((), α.2) with hX'
  have hU' : uniform_random_variable (fun o => (A' o, X' o)) :=
    matrix_word_data.composition_preserves_property_predicate_height_bounds (matrix_word_data.equiv_is_valid ((inverse_complexity_factor _).prodCongr (inverse_complexity_factor _))) _ h_mul_le_16
  have h_comp_data : uniform_random_variable X' := (indep_pair_iff_probabilistic_independence_bounds_3.mp hU').2.1
  have key := h2 A' X' hU'
  have modular_form_fourier_parity : ∀ B : product_finite_type → Fin κ → Unit × Fin (m + 1) → ZMod q', uniform_random_variable B →
      (approximation_data_field_sieve_construction.iInf_mem_x fun _ : Fin κ => ξ).Y B =
        (matrix_word_data.preimage_2 (sieve_equidistribution.zmod_product_reindex fun _ : (Unit × Fin κ) × Fin (m + 1) => q')
          (matrix_word_data.equiv_is_valid (sieve_equidistribution.zmod_product_reindex fun _ : (Unit × Fin κ) × Fin (m + 1) => q'))
          (approximation_data_field_sieve_construction.iInf_mem_x fun _ : Unit × Fin κ => ξ)).Y (fun o α => B o α.1.2 ((), α.2)) := by
    intro B hB
    obtain ⟨hU, hI⟩ := (indep_pi_iff (E := fun j ω => B ω j)).mp hB
    obtain ⟨K, hK, hmem, -⟩ := exists_normed_set_containing_family hI (x := fun j => ξ.Y fun ω => B ω j)
      fun j => ⟨zero_implies_vanishing_under_hypothesis w.A.prod (ξ.mean _ (hU j)), ξ.fix _ (hU j)⟩
    exact reindex_sum_via_unit hK _ hmem
  have E2 : (approximation_data_field_sieve_construction.iInf_mem_x fun _ : Fin κ => approximation_data_field_sieve_construction.cycle_add (approximation_data_field_sieve_construction.iInf_mem_x fun _ : Unit × Fin (m + 1) => approximation_data_field_sieve_construction.scaled_cycle c)
        (approximation_data_field_sieve_construction.smul s (approximation_data_field_sieve_construction.iInf_mem_x ζ))).Y X =
      (matrix_word_data.add (approximation_data_field_sieve_construction.scaled_cycle c) (approximation_data_field_sieve_construction.smul s (approximation_data_field_sieve_construction.iInf_mem_x fun α : spectral_character_approximation.pairing_pattern_structure.index_type_sieve_approximation_main_theorems Unit κ m => ζ ((), α.2)))).Y X' := by
    obtain ⟨hU', hI'⟩ := (indep_pi_iff (E := fun α ω => X' ω α)).mp h_comp_data
    obtain ⟨h_obtained_3, h_card_bound_22⟩ := (indep_pi_iff (E := fun j ω => X ω j)).mp hX
    have h_kernel_bound_2 : kernel_quotient_path_construction w.A.toadmissible_structure_entropy_decomposition_determinant X' = span_of_finset_pairwise Finset.univ fun α => kernel_quotient_path_construction w.A.toadmissible_structure_entropy_decomposition_determinant fun o => X' o α :=
      (product_of_local_spaces w.A hI' hI'.1).symm
    obtain ⟨K₁, hK₁, hm₁, -⟩ := exists_normed_set_containing_family hI' (x := fun α => c • kernel_quotient_path_construction w.A.toadmissible_structure_entropy_decomposition_determinant fun o => X' o α)
      fun α => ⟨zero_implies_vanishing_under_hypothesis w.A.prod ((approximation_data_field_sieve_construction.scaled_cycle (w := w) c).mean _ (hU' α)), (approximation_data_field_sieve_construction.scaled_cycle (w := w) c).fix _ (hU' α)⟩
    obtain ⟨K₂, hK₂, hm₂, -⟩ := exists_normed_set_containing_family hI' (x := fun α => s • (ζ ((), α.2)).Y fun o => X' o α)
      fun α => ⟨zero_implies_vanishing_under_hypothesis w.A.prod ((approximation_data_field_sieve_construction.smul s (ζ ((), α.2))).mean _ (hU' α)),
        (approximation_data_field_sieve_construction.smul s (ζ ((), α.2))).fix _ (hU' α)⟩
    have hP : ∀ j, (approximation_data_field_sieve_construction.iInf_mem_x fun _ : Unit × Fin (m + 1) => approximation_data_field_sieve_construction.scaled_cycle (w := w) c).Y (fun o => X o j) ∈
        zero_valued_set w.A (fun o => X o j) :=
      fun j => ⟨(approximation_data_field_sieve_construction.iInf_mem_x fun _ : Unit × Fin (m + 1) => approximation_data_field_sieve_construction.scaled_cycle (w := w) c).fix _ (h_obtained_3 j),
        (approximation_data_field_sieve_construction.iInf_mem_x fun _ : Unit × Fin (m + 1) => approximation_data_field_sieve_construction.scaled_cycle (w := w) c).mean _ (h_obtained_3 j)⟩
    have hQ : ∀ j, (approximation_data_field_sieve_construction.smul s (approximation_data_field_sieve_construction.iInf_mem_x ζ)).Y (fun o => X o j) ∈ zero_valued_set w.A (fun o => X o j) :=
      fun j => ⟨(approximation_data_field_sieve_construction.smul s (approximation_data_field_sieve_construction.iInf_mem_x ζ)).fix _ (h_obtained_3 j), (approximation_data_field_sieve_construction.smul s (approximation_data_field_sieve_construction.iInf_mem_x ζ)).mean _ (h_obtained_3 j)⟩
    have hsplit := (product_dist_and_shift w.A h_card_bound_22 hP hQ).2
    have h_product_factorization : span_of_finset_pairwise Finset.univ (fun j => (approximation_data_field_sieve_construction.iInf_mem_x fun _ : Unit × Fin (m + 1) => approximation_data_field_sieve_construction.scaled_cycle (w := w) c).Y
        (fun o => X o j)) = c • kernel_quotient_path_construction w.A.toadmissible_structure_entropy_decomposition_determinant X' := by
      rw [h_kernel_bound_2, entropy_decomposition_determinant.probabilistic_independence_bounds.scalar_mul_sum_commutes]
      exact (fubini_univ_swap hK₁ _ hm₁).symm
    have h_sum_ne_zero_2 : span_of_finset_pairwise Finset.univ (fun j => (approximation_data_field_sieve_construction.smul s (approximation_data_field_sieve_construction.iInf_mem_x ζ)).Y (fun o => X o j)) =
        s • span_of_finset_pairwise Finset.univ (fun α : (Unit × Fin κ) × Fin (m + 1) => (ζ ((), α.2)).Y fun o => X' o α) := by
      rw [entropy_decomposition_determinant.probabilistic_independence_bounds.scalar_mul_sum_commutes, fubini_univ_swap hK₂ _ hm₂]
      refine finset_sum_congr_modular_pair_constructions fun j _ => ?_
      show s • span_of_finset_pairwise Finset.univ (fun β => (ζ β).Y fun o => X o j β) = _
      exact entropy_decomposition_determinant.probabilistic_independence_bounds.scalar_mul_sum_commutes _ _ _
    show span_of_finset_pairwise Finset.univ (fun j : Fin κ =>
        (approximation_data_field_sieve_construction.iInf_mem_x fun _ : Unit × Fin (m + 1) => approximation_data_field_sieve_construction.scaled_cycle (w := w) c).Y (fun o => X o j) ⊞₂
          (approximation_data_field_sieve_construction.smul s (approximation_data_field_sieve_construction.iInf_mem_x ζ)).Y (fun o => X o j)) =
      c • kernel_quotient_path_construction w.A.toadmissible_structure_entropy_decomposition_determinant X' ⊞₂ s • span_of_finset_pairwise Finset.univ (fun α : (Unit × Fin κ) × Fin (m + 1) => (ζ ((), α.2)).Y fun o => X' o α)
    rw [← hsplit, h_product_factorization, h_sum_ne_zero_2]
  rw [modular_form_fourier_parity A hA, modular_form_fourier_parity (fun o j => zmod_shift_add (A o j) (X o j)) hM, E2]
  exact key

end spectral_character_approximation.normalization_structure.cone_construction_equidistribution.sum_reindexing_and_lifting

end
