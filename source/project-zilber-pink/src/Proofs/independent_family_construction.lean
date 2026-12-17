module
public import Proofs.renaming_agreement_properties
@[expose] public section
noncomputable section
namespace entropy_decomposition_determinant.probabilistic_independence_bounds.kernel_distance_bounds
open independent_family_measure
variable {Γ Δ Θ : Type}
theorem existence_of_disjoint_families (I₁ A : Finset pair_index_type_entropy_decomposition_determinant) : ∃ (σ : ℕ → equiv_relabeling_as_monodromy_matrix) (J : ℕ → Finset pair_index_type_entropy_decomposition_determinant),
    (∀ i, related_by_perm_on_finset (σ i) I₁ (J i)) ∧ (∀ i, Disjoint (J i) (I₁ ∪ A)) ∧
      Pairwise fun i i' => Disjoint (J i) (J i') := by
  choose g J left_kernel_of_one_minus_eps using exists_disjoint_extension I₁
  let R : ℕ → Finset pair_index_type_entropy_decomposition_determinant := fun n => n.rec A fun _ S => S ∪ J S
  have mono : Monotone R := monotone_nat_of_le_succ fun _ => Finset.subset_union_left
  exact ⟨_, _, fun n => (left_kernel_of_one_minus_eps (R n)).2, fun n => (left_kernel_of_one_minus_eps _).1.mono_right (Finset.union_subset_union le_rfl
    (mono n.zero_le)), (pairwise_disjoint_on _).2 fun i j hij => ((left_kernel_of_one_minus_eps _).1.mono_right
    Finset.subset_union_right).symm.mono_left (Finset.subset_union_right.trans (mono hij))⟩
theorem independence_transfer_renaming_fixed_point_projection_3 {V : saturation_set → Θ} {Z : saturation_set → Γ} {W : saturation_set → Δ} (h : Indep W V) (one_point_weighted_sum_probabilistic_independence_bounds : measurable_wrt Z V) :
    conditionally_independent V (pair_height_add Z W) Z := by
  have hA := indep_prob_mul (Indep.mono h.symm (fun ω ω' e => Prod.ext e (one_point_weighted_sum_probabilistic_independence_bounds ω ω' e))
    (Z_independent_of_itself W) : Indep (pair_height_add V Z) W)
  refine ⟨h.2.1, Loc.pair_height_add (Loc.pair_relation_base h.2.1 one_point_weighted_sum_probabilistic_independence_bounds) h.1, Loc.pair_relation_base h.2.1 one_point_weighted_sum_probabilistic_independence_bounds, fun c ⟨z, w⟩ e => ?_⟩
  rcases eq_or_ne z e with rfl | h_pos_im
  · have e1 : (probability_x fun ω => V ω = c ∧ pair_height_add Z W ω = (z, w) ∧ Z ω = z) = _ := (probability_congr fun ω => by
      simp only [pair_height_add, Prod.mk.injEq]; tauto).trans (hA (fun p => p.1 = c ∧ p.2 = z) (· = w))
    have e2 : (probability_x fun ω => pair_height_add Z W ω = (z, w) ∧ Z ω = z) = _ := (probability_congr fun ω => by
      simp only [pair_height_add, Prod.mk.injEq]; tauto).trans
      (indep_prob_mul (Indep.mono h.symm one_point_weighted_sum_probabilistic_independence_bounds (Z_independent_of_itself W)) (· = z) (· = w))
    rw [e1, e2]; ring
  · have h0 : ∀ {p : saturation_set → Prop}, (∀ ω, p ω → pair_height_add Z W ω = (z, w) ∧ Z ω = e) → probability_x p = 0 := fun hp =>
      probability_of_false_event fun ω h => h_pos_im ((Prod.ext_iff.1 (hp ω h).1).1.symm.trans (hp ω h).2)
    rw [h0 fun _ h => h.2, h0 fun _ h => h, zero_mul, mul_zero]
theorem independence_trivial_target {Z : saturation_set → Γ} {Z' : saturation_set → Δ} (h : Indep Z Z') :
    conditionally_independent Z Z' fun _ => () := by
  refine ⟨h.1, h.2.1, Loc.comp h.1 fun _ => (), fun c z e => ?_⟩
  simp only [and_true]; rw [probability_of_true_event fun _ => trivial, mul_one]; exact h.2.2 c z
def proper_subtree (Z : saturation_set → Γ) (W : ℕ → saturation_set → Δ) (i N : ℕ) : saturation_set → Γ × ({l // l < N ∧ l ≠ i} → Δ) :=
  pair_height_add Z fun ω l => W l ω
theorem component_independence_renaming_fixed_point_projection {Z : saturation_set → Γ} {W : ℕ → saturation_set → Δ} {i N j : ℕ} (hj : j < N) (hi : j ≠ i) :
    measurable_wrt (pair_height_add Z (W j)) (proper_subtree Z W i N) := by
  exact fun ω ω' e => Prod.ext (Prod.ext_iff.1 e).1 (congrFun (Prod.ext_iff.1 e).2 ⟨j, hj, hi⟩)
theorem independence_of_component {Z : saturation_set → Γ} {W : ℕ → saturation_set → Δ}
    (h : ∀ i, Indep (W i) (pair_height_add Z fun ω (l : Fin i) => W l ω)) (i N : ℕ) :
    Indep (W i) (proper_subtree Z W i N) := by
  have base : ∀ {N}, N ≤ i + 1 → Indep (W i) (proper_subtree Z W i N) := fun _ =>
    Indep.mono (h i) (Z_independent_of_itself _) fun _ _ e => Prod.ext (Prod.ext_iff.1 e).1 (funext fun l =>
      congrFun (Prod.ext_iff.1 e).2 ⟨l, by omega⟩)
  induction N with | zero => exact base (Nat.zero_le _) | succ N ih => ?_
  by_cases hN : N + 1 ≤ i + 1; · exact base hN
  have hf : Indep (W N) (pair_height_add (W i) (proper_subtree Z W i N)) := Indep.mono (h N) (Z_independent_of_itself _)
    fun _ _ e => Prod.ext (congrFun (Prod.ext_iff.1 e).2 ⟨i, by omega⟩)
      (Prod.ext (Prod.ext_iff.1 e).1
      (funext fun l => congrFun (Prod.ext_iff.1 e).2 ⟨l.1, by omega⟩))
  refine Indep.mono (Indep.shift_associativity hf ih).2 (Z_independent_of_itself _) fun ω ω' e =>
    Prod.ext (Prod.ext_iff.1 (Prod.ext_iff.1 e).2).1 (funext fun l => ?_)
  by_cases hl : l.1 = N
  · exact show W l.1 ω = W l.1 ω' by rw [hl]; exact (Prod.ext_iff.1 e).1
  · exact congrFun (Prod.ext_iff.1 (Prod.ext_iff.1 e).2).2 ⟨l.1, by omega, l.2.2⟩
end entropy_decomposition_determinant.probabilistic_independence_bounds.kernel_distance_bounds
