module
public import Proofs.field_sieve_construction
public import Proofs.galois_sieve_approximation
public import Proofs.pairwise_independence_sum
public import Proofs.independent_family_properties

namespace entropy_decomposition_determinant.structure_equiv_lift
end entropy_decomposition_determinant.structure_equiv_lift
open entropy_decomposition_determinant.structure_equiv_lift

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace additive_combinatorics_sieve.Field.field_galois_approximation.approximation_error_and_lift.galois_approximation_and_cone_norm
open entropy_decomposition_determinant entropy_decomposition_determinant.probabilistic_independence_bounds normed_smul_metric_space additive_combinatorics_sieve.Field additive_combinatorics_sieve.Field.field_galois_approximation

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] (w : main_construction_data_additive_combinatorics_sieve L)

theorem foldr_preserves {K : Type} [Field K] {W : admissible_structure_entropy_decomposition_determinant K} {ι Γ : Type} (Z : saturation_set → Γ) (l : List ι)
    (u : ι → W.M.F) (hu : ∀ i ∈ l, stabilizer_of_coloring Z (u i)) : stabilizer_of_coloring Z ((l.map u).foldr (· ⊞₂ ·) 0) := by
  induction l with
  | nil => exact (fixed_set_of_cocycle_nonempty_closed (X := W.M.F) Z).1.zero
  | cons i l ih =>
    rw [List.map_cons, List.foldr_cons]
    exact (fixed_set_of_cocycle_nonempty_closed (X := W.M.F) Z).1.box _ (hu i List.mem_cons_self) _
      (ih fun j hj => hu j (List.mem_cons_of_mem _ hj))

theorem cone_squared_norm_identity_galois_approximation_and_cone_norm (P : Nat.Primes) (h7 : 7 ≤ (P : ℕ)) {n : ℕ} {ι : Type} [Fintype ι] [DecidableEq ι]
    (s : Finset ι) {a : ι → ℕ → ℝ → ℝ≥0} (ha : ∀ i ∈ s, decreasing_truncated_sequence_prop n (a i))
    {E : ι → saturation_set → ZMod ((P : ℕ) ^ n)} (hE : proper_analytic_action_data (fun o i => E i o)) :
    p_adic_norm_formula (span_of_finset_pairwise s fun i => w.omega_is_good.span_membership_set P n (a i) (E i)) ^ 2 = ∑ i ∈ s, Cone.inner_product_of_Z_up P n (a i) (a i) := by
  have hcone : (fun i => w.omega_is_good.span_membership_set P n (a i) (E i)) =
      fun i => (w.omega_is_good.core P).core_morphism_map (mollifier_function_construction (w.omega_is_good.sys P h7) n (a i) (E i)) := by
    funext i
    unfold additive_combinatorics_sieve.main_construction_data_additive_combinatorics_sieve.span_membership_set
    rw [dif_pos h7]
  rw [hcone, ← Core.core_linear_map (w.omega_is_good.core P) s fun i => mollifier_function_construction (w.omega_is_good.sys P h7) n (a i) (E i), ((w.omega_is_good.core P).embedding_preserves_gram_and_norm _ 0).2,
    ← Finset.sum_map_toList s fun i => Cone.inner_product_of_Z_up P n (a i) (a i)]
  unfold span_of_finset_pairwise
  have hl : ∀ i ∈ s.toList, decreasing_truncated_sequence_prop n (a i) := fun i hi => ha i (Finset.mem_toList.1 hi)
  have hnd := s.nodup_toList
  generalize s.toList = l at hl hnd
  induction l with
  | nil => simp
  | cons i l ih =>
    rw [List.map_cons, List.foldr_cons, List.map_cons, List.sum_cons, norm_sq_expansion]
    have hi : i ∉ l := (List.nodup_cons.1 hnd).1
    have hN := ((w.omega_is_good.sys P h7).cone_nonempty_and_members_in_E (proper_analytic_action_data.one_2 hE i)).2 _
      (Cone.cone_construction_forms_cone (w.omega_is_good.sys P h7) (E := E i) (hl i List.mem_cons_self))
    have hind : Indep (E i) fun o (t : {j // j ∈ l}) => E t.1 o :=
      proper_analytic_action_data.indep_element_vs_rest hE fun t h => hi (h ▸ t.2)
    have hfix := foldr_preserves (fun o (t : {j // j ∈ l}) => E t.1 o) l
      (fun j => mollifier_function_construction (w.omega_is_good.sys P h7) n (a j) (E j)) fun j hj =>
        (((w.omega_is_good.sys P h7).cone_nonempty_and_members_in_E (proper_analytic_action_data.one_2 hE j)).2 _
          (Cone.cone_construction_forms_cone (w.omega_is_good.sys P h7) (E := E j) (hl j (List.mem_cons_of_mem _ hj)))).2.mono
          fun o o' h => congrFun h ⟨j, hj⟩
    rw [inner_indep_families_zero hind hN.1 hN.2 hfix, ← norm_sq_eq_sq_norm,
      Cone.cone_inner_product_formula (w.omega_is_good.sys P h7) (hl i List.mem_cons_self) (hl i List.mem_cons_self) (proper_analytic_action_data.one_2 hE i),
      ih (fun j hj => hl j (List.mem_cons_of_mem _ hj)) (List.nodup_cons.1 hnd).2]
    ring

end additive_combinatorics_sieve.Field.field_galois_approximation.approximation_error_and_lift.galois_approximation_and_cone_norm
