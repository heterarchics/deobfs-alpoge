module
public import Proofs.tower_measure_compatibility
public import Proofs.shear_matrix_equidistribution
public import Proofs.cone_tendsto_product_dist
import Proofs.product_metric_decomp
import Proofs.independent_family_props
import Proofs.normed_cone_structure

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace spectral_character_approximation.normalization_structure.approximation_algebraic_identities
open additive_combinatorics_sieve entropy_decomposition_determinant entropy_decomposition_determinant.probabilistic_independence_bounds normed_smul_metric_space spectral_character_approximation.cone_evaluation_bounds spectral_character_approximation.Filter spectral_character_approximation.matrix_word_data

variable {w : additive_combinatorics_sieve.main_construction_data_additive_combinatorics_sieve}

theorem foldr_sum_in_module {Γ ι : Type} (Z : product_finite_type → Γ) (l : List ι) (u : ι → w.A.M.F)
    (hu : ∀ i, u i ∈ zero_valued_set w.A Z) : (l.map u).foldr (· ⊞₂ ·) 0 ∈ zero_valued_set w.A Z := by
  induction l with
  | nil => exact (admissible_set_property w.A Z).zero
  | cons i l ih => exact (admissible_set_property w.A Z).box _ (hu i) _ ih

theorem foldr_sum_commutes_with_finset_prod {κ ι : Type} [Fintype κ] {Γ : κ → Type} {Z : ∀ k, product_finite_type → Γ k} (one_point_weighted_sum_probabilistic_independence_bounds : mutually_independent Z)
    (l : List ι) (u : κ → ι → w.A.M.F) (hu : ∀ k i, u k i ∈ zero_valued_set w.A (Z k)) :
    span_of_finset_pairwise Finset.univ (fun k => (l.map (u k)).foldr (· ⊞₂ ·) 0) =
      (l.map fun i => span_of_finset_pairwise Finset.univ fun k => u k i).foldr (· ⊞₂ ·) 0 := by
  induction l with
  | nil =>
    show (Finset.univ.toList.map fun _ : κ => (0 : w.A.M.F)).foldr (· ⊞₂ ·) 0 = 0
    induction (Finset.univ : Finset κ).toList with
    | nil => rfl
    | cons k l ih =>
      show (0 : w.A.M.F) ⊞₂ (l.map fun _ : κ => (0 : w.A.M.F)).foldr (· ⊞₂ ·) 0 = 0
      rw [ih, normed_smul_metric_space.op_zero_right]
  | cons i l ih =>
    show span_of_finset_pairwise Finset.univ (fun k => u k i ⊞₂ (l.map (u k)).foldr (· ⊞₂ ·) 0) =
      span_of_finset_pairwise Finset.univ (fun k => u k i) ⊞₂ (l.map fun i => span_of_finset_pairwise Finset.univ fun k => u k i).foldr (· ⊞₂ ·) 0
    rw [← ih]
    exact ((product_dist_and_shift w.A one_point_weighted_sum_probabilistic_independence_bounds (fun k => hu k i)
      fun k => foldr_sum_in_module (Z k) l (u k) fun j => hu k j).2).symm

theorem foldr_sum_all_zero {ι : Type} (l : List ι) (f : ι → w.A.M.F) (h : ∀ c ∈ l, f c = 0) :
    (l.map f).foldr (· ⊞₂ ·) 0 = 0 := by
  induction l with
  | nil => rfl
  | cons c l ih =>
    show f c ⊞₂ (l.map f).foldr (· ⊞₂ ·) 0 = 0
    rw [h c List.mem_cons_self, ih fun d hd => h d (List.mem_cons_of_mem _ hd), normed_smul_metric_space.op_zero_right]

theorem foldr_sum_single_nonzero {ι : Type} (l : List ι) (hl : l.Nodup) (f : ι → w.A.M.F) {b : ι} (hb : b ∈ l)
    (h0 : ∀ c ∈ l, c ≠ b → f c = 0) : (l.map f).foldr (· ⊞₂ ·) 0 = f b := by
  induction l with
  | nil => exact absurd hb List.not_mem_nil
  | cons c l ih =>
    show f c ⊞₂ (l.map f).foldr (· ⊞₂ ·) 0 = f b
    obtain ⟨nonvanishing_persists_on_closed_ball_valuation_transfer_conjugat, hl'⟩ := List.nodup_cons.1 hl
    by_cases hcb : c = b
    · subst hcb
      rw [foldr_sum_all_zero l f fun d hd => h0 d (List.mem_cons_of_mem _ hd) fun e => nonvanishing_persists_on_closed_ball_valuation_transfer_conjugat (e ▸ hd), normed_smul_metric_space.op_zero_right]
    · have hbl : b ∈ l := by
        rcases List.mem_cons.1 hb with e | e
        · exact absurd e.symm hcb
        · exact e
      rw [h0 c List.mem_cons_self hcb, ih hl' hbl fun d hd => h0 d (List.mem_cons_of_mem _ hd), op_commutativity,
        normed_smul_metric_space.op_zero_right]

theorem chinese_remainder_product_identity {Φ : Type} [Fintype Φ] [DecidableEq Φ] {r : ℕ} {q : Φ × Fin (r + 1) → ℕ}
    [∀ α, NeZero (q α)] (F : ∀ α : Φ × Fin (r + 1), approximation_data_field_sieve_construction w (ZMod (q α))) :
    corner_distance_structure (approximation_data_field_sieve_construction.iInf_mem_x F) (preimage_2 (sieve_equidistribution.zmod_product_reindex q) (matrix_word_data.equiv_is_valid (sieve_equidistribution.zmod_product_reindex q))
      (approximation_data_field_sieve_construction.iInf_mem_x fun φ => approximation_data_field_sieve_construction.iInf_mem_x fun β : Unit × Fin (r + 1) => F (φ, β.2))) 0 := by
  intro X hX
  refine (dist_eq_zero.2 ?_).le
  obtain ⟨proper_analytic_action_4, hI⟩ := (indep_pi_iff (E := fun α o => X o α)).1 hX
  have hmem : ∀ α, (F α).Y (fun o => X o α) ∈ zero_valued_set w.A (fun o => X o α) := fun α =>
    ⟨(F α).fix _ (proper_analytic_action_4 α), (F α).mean _ (proper_analytic_action_4 α)⟩
  have h0 : ∀ α, (0 : w.A.M.F) ∈ zero_valued_set w.A (fun o => X o α) := fun α =>
    (admissible_set_property w.A _).zero
  set x : ∀ α : Φ × Fin (r + 1), w.A.M.F := fun α => (F α).Y fun o => X o α with hx
  have h_weierstrass_eval : ∀ (P : Φ × Fin (r + 1) → Prop) [DecidablePred P] α,
      (if P α then x α else 0) ∈ zero_valued_set w.A (fun o => X o α) := by
    intro P _ α
    split_ifs
    · exact hmem α
    · exact h0 α
  have hA : span_of_finset_pairwise Finset.univ x = span_of_finset_pairwise Finset.univ fun φ : Φ =>
      span_of_finset_pairwise Finset.univ fun α : Φ × Fin (r + 1) => if α.1 = φ then x α else 0 := by
    have e := foldr_sum_commutes_with_finset_prod hI (Finset.univ : Finset Φ).toList
      (fun α φ => if α.1 = φ then x α else 0) fun α φ => h_weierstrass_eval (fun β => β.1 = φ) α
    refine (Eq.trans ?_ e).trans rfl
    refine finset_sum_congr_modular_pair_constructions fun α _ => ?_
    rw [foldr_sum_single_nonzero _ (Finset.nodup_toList _) _ (Finset.mem_toList.2 (Finset.mem_univ α.1))
      fun c _ hc => if_neg fun e => hc e.symm, if_pos rfl]
  have hB : ∀ φ : Φ, (span_of_finset_pairwise Finset.univ fun α : Φ × Fin (r + 1) => if α.1 = φ then x α else 0) =
      span_of_finset_pairwise Finset.univ fun β : Unit × Fin (r + 1) => x (φ, β.2) := by
    intro φ
    have e := foldr_sum_commutes_with_finset_prod hI (Finset.univ : Finset (Unit × Fin (r + 1))).toList
      (fun α β => if α = (φ, β.2) then x α else 0) fun α β => h_weierstrass_eval (fun γ => γ = (φ, β.2)) α
    refine (Eq.trans ?_ e).trans ?_
    · refine finset_sum_congr_modular_pair_constructions fun α _ => ?_
      by_cases hα : α.1 = φ
      · rw [if_pos hα, foldr_sum_single_nonzero _ (Finset.nodup_toList _) _
          (Finset.mem_toList.2 (Finset.mem_univ ((), α.2))) fun c _ hc => if_neg fun e => hc ?_]
        · split_ifs with h
          · rfl
          · exact (h (Prod.ext_iff.2 ⟨hα, rfl⟩)).elim
        · exact Prod.ext (Subsingleton.elim _ _) (by rw [e])
      · rw [if_neg hα, foldr_sum_all_zero _ _ fun c _ => if_neg fun e => hα (by rw [e])]
    · show ((Finset.univ : Finset (Unit × Fin (r + 1))).toList.map _).foldr (· ⊞₂ ·) 0 =
        ((Finset.univ : Finset (Unit × Fin (r + 1))).toList.map _).foldr (· ⊞₂ ·) 0
      congr 2
      funext β
      exact (foldr_sum_single_nonzero _ (Finset.nodup_toList _) (fun k => if k = (φ, β.2) then x k else 0)
        (Finset.mem_toList.2 (Finset.mem_univ (φ, β.2))) fun c _ hc => if_neg hc).trans (if_pos rfl)
  show span_of_finset_pairwise Finset.univ x = span_of_finset_pairwise Finset.univ fun φ : Φ => span_of_finset_pairwise Finset.univ fun β : Unit × Fin (r + 1) =>
    (F (φ, β.2)).Y fun o => X o (φ, β.2)
  rw [hA]
  exact finset_sum_congr_modular_pair_constructions fun φ _ => hB φ

end spectral_character_approximation.normalization_structure.approximation_algebraic_identities
