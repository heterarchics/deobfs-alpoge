module

public import Proofs.geodesic_convexity

@[expose] public section

noncomputable section
namespace entropy_decomposition_determinant
namespace katet_metric_space
variable {X : Type*} [MetricSpace X]

def boolean_pairwise_dist_sum {q : ℕ} (x : (Fin q → Bool) → X) : ℝ := ∑ s, dist (x s) (x fun i => !s i) ^ 2

def boolean_single_flip_dist_sum {q : ℕ} (x : (Fin q → Bool) → X) : ℝ :=
  ∑ s, ∑ i, dist (x s) (x (Function.update s i (!s i))) ^ 2

def cons_decomp {q : ℕ} (x : (Fin (q + 1) → Bool) → X) (b : Bool) (s : Fin q → Bool) : X := x (Fin.cons b s)

variable {q : ℕ}

theorem sum_split_cons (f : (Fin (q + 1) → Bool) → ℝ) :
    ∑ s, f s = ∑ s : Fin q → Bool, (f (Fin.cons true s) + f (Fin.cons false s)) := by
  rw [← (Fin.consEquiv fun _ => Bool).sum_comp, Fintype.sum_prod_type, Fintype.sum_bool, Finset.sum_add_distrib]
  rfl

theorem sum_negation_invariant_convex_geometry_busemann_2 (f : (Fin q → Bool) → ℝ) : ∑ s : Fin q → Bool, f (fun i => !s i) = ∑ s, f s :=
  (Equiv.piCongrRight fun _ : Fin q => Equiv.boolNot).sum_comp f

theorem negation_cons_decomp (b : Bool) (s : Fin q → Bool) :
    (fun i => !(Fin.cons b s : Fin (q + 1) → Bool) i) = Fin.cons (!b) fun i => !s i := by
  funext i
  refine Fin.cases rfl (fun _ => rfl) i

theorem pairwise_dist_sum_recursion (x : (Fin (q + 1) → Bool) → X) : boolean_pairwise_dist_sum x = ∑ s : Fin q → Bool,
    (dist (cons_decomp x true s) (cons_decomp x false fun i => !s i) ^ 2 +
      dist (cons_decomp x false s) (cons_decomp x true fun i => !s i) ^ 2) := by
  simp only [boolean_pairwise_dist_sum, sum_split_cons, negation_cons_decomp, cons_decomp, Bool.not_true, Bool.not_false]

theorem single_flip_dist_sum_recursion (x : (Fin (q + 1) → Bool) → X) : boolean_single_flip_dist_sum x = boolean_single_flip_dist_sum (cons_decomp x true) +
    boolean_single_flip_dist_sum (cons_decomp x false) + 2 * ∑ s, dist (cons_decomp x true s) (cons_decomp x false s) ^ 2 := by
  simp only [boolean_single_flip_dist_sum, sum_split_cons, Fin.sum_univ_succ, Fin.cons_zero, Fin.cons_succ, Fin.update_cons_zero,
    ← Fin.cons_update, cons_decomp, Bool.not_true, Bool.not_false, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun s _ => ?_
  rw [dist_comm (x (Fin.cons false s)) (x (Fin.cons true s)), Finset.sum_add_distrib]
  ring

variable [katet_metric_space X]

theorem pairwise_dist_sum_leq_flip_bound (x : (Fin (q + 1) → Bool) → X) : boolean_pairwise_dist_sum x ≤ boolean_pairwise_dist_sum (cons_decomp x true) +
    boolean_pairwise_dist_sum (cons_decomp x false) + 2 * ∑ s, dist (cons_decomp x true s) (cons_decomp x false s) ^ 2 := by
  have flip := sum_negation_invariant_convex_geometry_busemann_2 fun s => dist (cons_decomp x true s) (cons_decomp x false s) ^ 2
  rw [pairwise_dist_sum_recursion, two_mul]
  nth_rewrite 1 [← flip]
  simp only [boolean_pairwise_dist_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun s _ => ?_
  have four := geodesic_four_point_inequality (cons_decomp x true s) (cons_decomp x false s) (cons_decomp x false fun i => !s i)
    (cons_decomp x true fun i => !s i)
  rw [dist_comm (cons_decomp x false fun i => !s i), dist_comm (cons_decomp x true fun i => !s i) (cons_decomp x true s)]
    at four
  linarith

theorem bound_leq_upper_bound (x : (Fin q → Bool) → X) : boolean_pairwise_dist_sum x ≤ boolean_single_flip_dist_sum x := by
  induction q with
  | zero =>
    have T_r_determine_point (s : Fin 0 → Bool) : (fun i => !s i) = s := Subsingleton.elim _ _
    simp [boolean_pairwise_dist_sum, boolean_single_flip_dist_sum, T_r_determine_point]
  | succ q ih =>
    have step := pairwise_dist_sum_leq_flip_bound x
    rw [single_flip_dist_sum_recursion]
    linarith [ih (cons_decomp x true), ih (cons_decomp x false)]

end katet_metric_space
end entropy_decomposition_determinant
