module

public import Proofs.permutation_action_renaming

@[expose] public section

noncomputable section
namespace entropy_decomposition_determinant.probabilistic_independence_bounds.kernel_distance_bounds

variable {Γ Δ Θ : Type}

theorem disjoint_decomposition_existence (I₁ A : Finset pair_index_type_entropy_decomposition_determinant) : ∃ (σ : ℕ → equiv_relabeling_as_monodromy_matrix) (J : ℕ → Finset pair_index_type_entropy_decomposition_determinant),
    (∀ i, related_by_perm_on_finset (σ i) I₁ (J i)) ∧ (∀ i, Disjoint (J i) (I₁ ∪ A)) ∧
      Pairwise fun i i' => Disjoint (J i) (J i') := by
  choose σ J exists_independent_single_family depends_on_union_smul using exists_disjoint_renaming I₁
  let used : ℕ → Finset pair_index_type_entropy_decomposition_determinant := fun n => Nat.rec A (fun _ B => B ∪ J B) n
  have step : ∀ n, used (n + 1) = used n ∪ J (used n) := fun _ => rfl
  have mono : Monotone used := monotone_nat_of_le_succ fun n => step n ▸ Finset.subset_union_left
  have lt : ∀ i i', i < i' → Disjoint (J (used i)) (J (used i')) := fun i i' h =>
    ((exists_independent_single_family (used i')).mono_right (le_trans (le_trans Finset.subset_union_right (mono h))
      Finset.subset_union_right)).symm
  refine ⟨fun i => σ (used i), fun i => J (used i), fun i => depends_on_union_smul _, fun i => ?_, fun i i' h => ?_⟩
  · exact (exists_independent_single_family (used i)).mono_right (Finset.union_subset_union le_rfl (mono i.zero_le))
  · exact (lt_or_gt_of_ne h).elim (lt i i') fun h' => (lt i' i h').symm

private theorem prob_congr_modular_update_probability_2 {A B : product_finite_type → Prop} (h : ∀ ω, A ω ↔ B ω) : probability_x A = probability_x B :=
  congrArg probability_x (funext fun ω => propext (h ω))

private theorem prob_empty {A : product_finite_type → Prop} (h : ∀ ω, ¬A ω) : probability_x A = 0 := by
  rw [prob_congr_modular_update_probability_2 (B := fun _ => False) fun ω => iff_false_intro (h ω)]
  simp [probability_x]

theorem independence_transfer_renaming_fixed_point_projection_2 {V : product_finite_type → Θ} {Z : product_finite_type → Γ} {W : product_finite_type → Δ} (h : Indep W V) (morphism_evaluation_at_points : measurable_wrt Z V) :
    conditionally_independent V (computable_pair_computable_function_closure_5_2 Z W) Z := by
  have h_loc_z : Loc Z := h.2.1.pair_is_dependent morphism_evaluation_at_points
  refine ⟨h.2.1, h_loc_z.computable_pair_computable_function_closure_5_2 h.1, h_loc_z, fun c ⟨z, w⟩ e => ?_⟩
  by_cases hz : z = e
  · subst hz
    have h₁ := (h.mono (Y := W) (Y' := computable_pair_computable_function_closure_5_2 V Z) (fun _ _ e => e) fun _ _ e => Prod.ext e (morphism_evaluation_at_points _ _ e)).2.2 w (c, z)
    have h₂ := (h.mono (Y := W) (fun _ _ e => e) morphism_evaluation_at_points).2.2 w z
    simp only [Prod.mk.injEq] at h₁ ⊢
    rw [prob_congr_modular_update_probability_2 (A := fun ω => V ω = c ∧ (Z ω = z ∧ W ω = w) ∧ Z ω = z) (B := fun ω => W ω = w ∧ V ω = c ∧ Z ω = z)
        fun ω => by tauto, h₁,
      prob_congr_modular_update_probability_2 (A := fun ω => (Z ω = z ∧ W ω = w) ∧ Z ω = z) (B := fun ω => W ω = w ∧ Z ω = z) fun ω => by tauto, h₂]
    ring
  · have none : ∀ ω, ¬(computable_pair_computable_function_closure_5_2 Z W ω = (z, w) ∧ Z ω = e) := fun ω h => hz ((congrArg Prod.fst h.1).symm.trans h.2)
    rw [prob_empty none, prob_empty fun ω h => none ω h.2, zero_mul, mul_zero]

theorem indep_implies_trivial_indep {Z : product_finite_type → Γ} {Z' : product_finite_type → Δ} (h : Indep Z Z') : conditionally_independent Z Z' fun _ => () :=
  ⟨h.1, h.2.1, ⟨∅, fun _ _ _ => rfl⟩, fun c z _ => by simpa [probability_x] using h.2.2 c z⟩

def proper_subtree (Z : product_finite_type → Γ) (W : ℕ → product_finite_type → Δ) (i N : ℕ) : product_finite_type → Γ × ({l // l < N ∧ l ≠ i} → Δ) :=
  computable_pair_computable_function_closure_5_2 Z fun ω l => W l ω

theorem measurable_wrt_pair_process {Z : product_finite_type → Γ} {W : ℕ → product_finite_type → Δ} {i N j : ℕ} (hj : j < N) (hi : j ≠ i) :
    measurable_wrt (computable_pair_computable_function_closure_5_2 Z (W j)) (proper_subtree Z W i N) :=
  fun _ _ e => Prod.ext (congrArg Prod.fst e :) (congrFun (congrArg Prod.snd e) ⟨j, hj, hi⟩)

theorem indep_from_prior_family {Z : product_finite_type → Γ} {W : ℕ → product_finite_type → Δ} (h : ∀ i, Indep (W i) (computable_pair_computable_function_closure_5_2 Z fun ω (l : Fin i) => W l ω))
    (i N : ℕ) : Indep (W i) (proper_subtree Z W i N) := by
  induction N with
  | zero => exact (h i).mono (fun _ _ e => e) fun _ _ e => Prod.ext (congrArg Prod.fst e :) (funext fun l => by omega)
  | succ N ih =>
    by_cases hN : N ≤ i
    · exact (h i).mono (fun _ _ e => e) fun _ _ e => Prod.ext (congrArg Prod.fst e :)
        (funext fun l => congrFun (congrArg Prod.snd e) ⟨l, by omega⟩)
    · have new : Indep (W N) (computable_pair_computable_function_closure_5_2 (W i) (proper_subtree Z W i N)) := (h N).mono (fun _ _ e => e) fun _ _ e =>
        Prod.ext (congrFun (congrArg Prod.snd e) ⟨i, by omega⟩) (Prod.ext (congrArg Prod.fst e :)
          (funext fun l => congrFun (congrArg Prod.snd e) ⟨l, l.2.1⟩))
      refine (new.shift_assoc ih).2.mono (fun _ _ e => e) fun ω ω' e => Prod.ext (congrArg (·.2.1) e) (funext fun l => ?_)
      by_cases hl : l.1 = N
      · have last : W N ω = W N ω' := congrArg Prod.fst e
        exact show W l ω = W l ω' by rw [hl, last]
      · exact congrFun (congrArg (·.2.2) e) ⟨l, by omega, l.2.2⟩

end entropy_decomposition_determinant.probabilistic_independence_bounds.kernel_distance_bounds
