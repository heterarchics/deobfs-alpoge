module

public import Proofs.geodesic_convexity_inequality

@[expose] public section

noncomputable section
namespace entropy_decomposition_determinant
namespace katet_metric_space
variable {X : Type*} [MetricSpace X]

def boolean_pairwise_dist_sum {q : ℕ} (x : (Fin q → Bool) → X) : ℝ := ∑ s, dist (x s) (x fun i => !s i) ^ 2

def boolean_single_flip_dist_sum {q : ℕ} (x : (Fin q → Bool) → X) : ℝ :=
  ∑ s, ∑ i, dist (x s) (x (Function.update s i (!s i))) ^ 2

def prepend_bool {q : ℕ} (x : (Fin (q + 1) → Bool) → X) (b : Bool) (s : Fin q → Bool) : X :=
  x (Fin.cons b s)

variable {q : ℕ}

theorem sum_split_cons_bool (f : (Fin (q + 1) → Bool) → ℝ) :
    ∑ s, f s = ∑ s : Fin q → Bool, (f (Fin.cons true s) + f (Fin.cons false s)) := by
  rw [← (Fin.consEquiv fun _ => Bool).sum_comp, Fintype.sum_prod_type, Fintype.sum_bool,
    ← Finset.sum_add_distrib]
  rfl

theorem sum_negation_invariant_convex_geometry_busemann_3 (f : (Fin q → Bool) → ℝ) : ∑ s : Fin q → Bool, f (fun i => !s i) = ∑ s, f s :=
  Fintype.sum_equiv ⟨fun s i => !s i, fun s i => !s i, fun s => by simp, fun s => by simp⟩
    _ _ fun _ => rfl

theorem neg_cons_decompose (b : Bool) (s : Fin q → Bool) :
    (fun i => !(Fin.cons b s : Fin (q + 1) → Bool) i) = Fin.cons (!b) fun i => !s i := by
  funext i
  refine Fin.cases ?_ (fun j => ?_) i <;> simp

theorem energy_split_formula (x : (Fin (q + 1) → Bool) → X) : boolean_pairwise_dist_sum x = ∑ s : Fin q → Bool,
    (dist (prepend_bool x true s) (prepend_bool x false fun i => !s i) ^ 2 +
      dist (prepend_bool x false s) (prepend_bool x true fun i => !s i) ^ 2) := by
  rw [boolean_pairwise_dist_sum, sum_split_cons_bool]
  simp only [neg_cons_decompose, Bool.not_true, Bool.not_false, prepend_bool]

theorem diameter_split_formula (x : (Fin (q + 1) → Bool) → X) : boolean_single_flip_dist_sum x = boolean_single_flip_dist_sum (prepend_bool x true) +
    boolean_single_flip_dist_sum (prepend_bool x false) + 2 * ∑ s, dist (prepend_bool x true s) (prepend_bool x false s) ^ 2 := by
  simp only [boolean_single_flip_dist_sum, sum_split_cons_bool, Fin.sum_univ_succ, Fin.cons_zero, Fin.cons_succ,
    Fin.update_cons_zero, ← Fin.cons_update, prepend_bool, Bool.not_true, Bool.not_false]
  rw [Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun s _ => ?_
  rw [dist_comm (x (Fin.cons false s))]
  ring

variable [katet_metric_space X]

theorem energy_upper_bound_split (x : (Fin (q + 1) → Bool) → X) : boolean_pairwise_dist_sum x ≤ boolean_pairwise_dist_sum (prepend_bool x true) +
    boolean_pairwise_dist_sum (prepend_bool x false) + 2 * ∑ s, dist (prepend_bool x true s) (prepend_bool x false s) ^ 2 := by
  rw [energy_split_formula]
  have key := Finset.sum_le_sum fun s (_ : s ∈ Finset.univ) =>
    convexity_four_point_inequality (prepend_bool x true s) (prepend_bool x false s) (prepend_bool x false fun i => !s i)
      (prepend_bool x true fun i => !s i)
  simp only [Finset.sum_add_distrib] at key
  have h1 := sum_negation_invariant_convex_geometry_busemann_3 fun s => dist (prepend_bool x true s) (prepend_bool x false s) ^ 2
  have h2 : ∑ s, dist (prepend_bool x true fun i => !s i) (prepend_bool x true s) ^ 2 =
      boolean_pairwise_dist_sum (prepend_bool x true) := Finset.sum_congr rfl fun _ _ => by rw [dist_comm]
  have h3 : ∑ s : Fin q → Bool,
      dist (prepend_bool x false fun i => !s i) (prepend_bool x true fun i => !s i) ^ 2 =
      ∑ s, dist (prepend_bool x true s) (prepend_bool x false s) ^ 2 := by
    rw [← h1]; exact Finset.sum_congr rfl fun _ _ => by rw [dist_comm]
  have h4 : ∑ s : Fin q → Bool, dist (prepend_bool x false s) (prepend_bool x false fun i => !s i) ^ 2 =
      boolean_pairwise_dist_sum (prepend_bool x false) := rfl
  rw [Finset.sum_add_distrib]
  linarith

theorem energy_le_diameter (x : (Fin q → Bool) → X) : boolean_pairwise_dist_sum x ≤ boolean_single_flip_dist_sum x := by
  induction q with
  | zero =>
    have h : ∀ s : Fin 0 → Bool, (fun i => !s i) = s := fun s => funext fun i => i.elim0
    simp [boolean_pairwise_dist_sum, boolean_single_flip_dist_sum, h]
  | succ q ih =>
    have := energy_upper_bound_split x
    have := ih (prepend_bool x true)
    have := ih (prepend_bool x false)
    rw [diameter_split_formula]
    linarith

end katet_metric_space
end entropy_decomposition_determinant
