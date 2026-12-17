module

public import Proofs.automorphism_energy
import Proofs.product_metric_space_dist
import Proofs.probabilistic_independence_bounds_4
import Proofs.good_regime_eventual_bounds
import Proofs.independent_family_props
import Proofs.event_probability_bounds
import Proofs.convex_cone_projection
import Proofs.convex_finsum_properties
import Proofs.normed_cone_structure
import Proofs.finset_sum_cone_lemmas

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace spectral_character_approximation.sieve_data_structure_spectral_character_approximation
open entropy_decomposition_determinant entropy_decomposition_determinant.probabilistic_independence_bounds normed_smul_metric_space additive_combinatorics_sieve additive_combinatorics_sieve.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] {w : additive_combinatorics_sieve.Field.field_galois_approximation.main_construction_data_additive_combinatorics_sieve L}

theorem independent_sum_insert {ν : Type} [Fintype ν] [DecidableEq ν] {Γ : ν → Type} [∀ i, Fintype (Γ i)]
    {X : ∀ i, product_finite_type → Γ i} (hX : uniform_random_variable (fun o i => X i o)) (y : ν → w.W.M.F) (hy : ∀ i, is_nonpositive_on_special_set (y i)) (hf : ∀ i, stabilizer_of_coloring (X i) (y i))
    {s : Finset ν} {i : ν} (hi : i ∉ s) : span_of_finset_pairwise (insert i s) y = y i ⊞₂ span_of_finset_pairwise s y := by
  have hI : mutually_independent X := (indep_pi_iff.mp hX).2
  haveI := w.toExt.is_dense_field_ext
  obtain ⟨K, hK, y_hyp, -⟩ := exists_normed_set_containing_family (W := w.W) hI (x := y) (fun i => ⟨hy i, hf i⟩)
  unfold span_of_finset_pairwise
  rw [kernel_distance_bounds.foldr_perm_invariant hK (List.Perm.map y (Finset.toList_insert hi))
    (fun x hx => by obtain ⟨j, -, rfl⟩ := List.mem_map.mp hx; exact y_hyp j)]
  rfl

theorem option_indexed_sum_decomposition {ν : Type} [Fintype ν] [DecidableEq ν] {Γ : Option ν → Type} [∀ i, Fintype (Γ i)]
    {X : ∀ i, product_finite_type → Γ i} (hX : uniform_random_variable (fun o i => X i o)) (y : Option ν → w.W.M.F) (hy : ∀ i, is_nonpositive_on_special_set (y i))
    (hf : ∀ i, stabilizer_of_coloring (X i) (y i)) :
    span_of_finset_pairwise Finset.univ y = y none ⊞₂ span_of_finset_pairwise Finset.univ fun i => y (some i) := by
  have hI : mutually_independent X := (indep_pi_iff.mp hX).2
  haveI := w.toExt.is_dense_field_ext
  obtain ⟨K, hK, y_hyp, -⟩ := exists_normed_set_containing_family (W := w.W) hI (x := y) (fun i => ⟨hy i, hf i⟩)
  have hu : (Finset.univ : Finset (Option ν)) = insert none (Finset.univ.map Function.Embedding.some) := by
    ext i; cases i <;> simp
  rw [hu, independent_sum_insert hX y hy hf (by simp), convex_finset_sum_and_digit_independence.sum_embedding_map hK Function.Embedding.some
    (fun i _ => y_hyp _)]
  rfl

theorem independent_sum_sum_type_decompose {ν ν' : Type} [Fintype ν] [DecidableEq ν] [Fintype ν'] [DecidableEq ν']
    {Γ : ν ⊕ ν' → Type} [∀ i, Fintype (Γ i)] {X : ∀ i, product_finite_type → Γ i} (hX : uniform_random_variable (fun o i => X i o))
    (y : ν ⊕ ν' → w.W.M.F) (hy : ∀ i, is_nonpositive_on_special_set (y i)) (hf : ∀ i, stabilizer_of_coloring (X i) (y i)) :
    span_of_finset_pairwise Finset.univ y = (span_of_finset_pairwise Finset.univ fun i => y (Sum.inl i)) ⊞₂ span_of_finset_pairwise Finset.univ fun i => y (Sum.inr i) := by
  have hI : mutually_independent X := (indep_pi_iff.mp hX).2
  haveI := w.toExt.is_dense_field_ext
  obtain ⟨K, hK, y_hyp, -⟩ := exists_normed_set_containing_family (W := w.W) hI (x := y) (fun i => ⟨hy i, hf i⟩)
  have hmem : ∀ l : List (ν ⊕ ν'), (l.map y).foldr (· ⊞₂ ·) 0 ∈ K := by
    intro l
    induction l with
    | nil => exact hK.zero
    | cons a l ih => exact hK.box _ (y_hyp a) _ ih
  have h_foldr_zero : ∀ (l : List (ν ⊕ ν')) (B : w.W.M.F), B ∈ K →
      (l.map y).foldr (· ⊞₂ ·) B = (l.map y).foldr (· ⊞₂ ·) 0 ⊞₂ B := by
    intro l B hB
    induction l with
    | nil => simp
    | cons a l ih =>
      simp only [List.map_cons, List.foldr_cons, ih]
      exact (normed_smul_metric_space.convex_hull_like_set.associativity_x hK (y_hyp a) (hmem l) hB).symm
  have dg_deg_bot_eq : (Finset.univ : Finset (ν ⊕ ν')).toList.Perm
      ((Finset.univ : Finset ν).toList.map Sum.inl ++ (Finset.univ : Finset ν').toList.map Sum.inr) := by
    refine (List.perm_ext_iff_of_nodup (Finset.nodup_toList _) ?_).mpr ?_
    · refine List.Nodup.append ((Finset.nodup_toList _).map Sum.inl_injective)
        ((Finset.nodup_toList _).map Sum.inr_injective) ?_
      simp [List.Disjoint]
    · intro i; cases i <;> simp
  unfold span_of_finset_pairwise
  rw [kernel_distance_bounds.foldr_perm_invariant hK (List.Perm.map y dg_deg_bot_eq)
    (fun x hx => by obtain ⟨j, -, rfl⟩ := List.mem_map.mp hx; exact y_hyp j)]
  rw [List.map_append, List.foldr_append, h_foldr_zero _ _ (hmem _)]
  simp [List.map_map, Function.comp_def]

theorem independent_sum_preserves_condition {ν : Type} [Fintype ν] [DecidableEq ν] {Γ : ν → Type} [∀ i, Fintype (Γ i)]
    {X : ∀ i, product_finite_type → Γ i} (hX : uniform_random_variable (fun o i => X i o)) (y : ν → w.W.M.F) (hy : ∀ i, is_nonpositive_on_special_set (y i)) (hf : ∀ i, stabilizer_of_coloring (X i) (y i)) :
    is_nonpositive_on_special_set (span_of_finset_pairwise Finset.univ y) := by
  have hI : mutually_independent X := (indep_pi_iff.mp hX).2
  haveI := w.toExt.is_dense_field_ext
  obtain ⟨hN, -, -, -⟩ := full_fold_box_metric_identities (W := w.W) (Z' := fun _ : product_finite_type => ()) hI
    (modular_update_probability.indep_trivial (Loc.iInf_mem_x hI.1)) (fun i => additive_combinatorics_sieve.Field.field_galois_approximation.constrained_set_product_distance.nonempty_constrained_set w.tomasking_structure (X i))
    (fun i x hx => ⟨hx.2, hx.1⟩) (x := y) (x' := y) (fun i => ⟨hf i, hy i⟩) (fun i => ⟨hf i, hy i⟩)
    (y := 0) (y' := 0) (filtration_data_field_galois_approximation.holds_for_zero_good_regime_eventual_bounds _) (filtration_data_field_galois_approximation.holds_for_zero_good_regime_eventual_bounds _)
  exact hN

theorem measurable_product_map {ν : Type} [Fintype ν] [DecidableEq ν] {Γ : ν → Type} [∀ i, Fintype (Γ i)]
    {X : ∀ i, product_finite_type → Γ i} (hX : uniform_random_variable (fun o i => X i o)) (y : ν → w.W.M.F) (hy : ∀ i, is_nonpositive_on_special_set (y i)) (hf : ∀ i, stabilizer_of_coloring (X i) (y i)) :
    stabilizer_of_coloring (fun o i => X i o) (span_of_finset_pairwise Finset.univ y) := by
  intro g hg
  rw [smul_finite_sum]
  refine finset_sum_congr_modular_pair_constructions fun i _ => ?_
  have key : loc_action g (X i) = X i :=
    congrArg (fun W : product_finite_type → (∀ j, Γ j) => (fun v : (∀ j, Γ j) => v i) ∘ W) hg
  exact hf i g key

end spectral_character_approximation.sieve_data_structure_spectral_character_approximation
