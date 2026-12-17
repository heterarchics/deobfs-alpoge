module

public import Proofs.proposition_indicator_function

@[expose] public section

open Finset
noncomputable section
namespace entropy_decomposition_determinant.indexed_norm_entropy_fiber.weighted_sum_evaluation_2
variable {P H M B : Type} {X : P → Type} [Fintype P] [DecidableEq P]
  [∀ p, Fintype (X p)] [Fintype M]

omit [Fintype P] [DecidableEq P] [∀ p, Fintype (X p)] [Fintype M] in
def approx_agreement_structure (S : Finset P) (c : ∀ p, X p → M) (x : ∀ p, X p) : Prop :=
  ∀ u ∈ S, ∀ v ∈ S, c u (x u) = c v (x v)

theorem flat_val_bound_insert (F : Flat) (y : P → grid_pair) (T : (∀ p, X p) → ℚ) (c : ∀ p, X p → M) {S : Finset P}
    (hS : S.Nonempty)    (hT : ∀ x, T x ≠ 0 → approx_agreement_structure S c x) (q : P) :
    F.val (approx_of_leq_R (fun x => lift_equiv (approx_agreement_structure (insert q S) c x) * T x) y) ≤
      F.val (approx_of_leq_R T y) +
        (mean_width (y '' (insert q S : Finset P)) - mean_width (y '' S)) * Real.log (Fintype.card M) := by
  classical
  rw [← flat_measure_range F y, ← flat_measure_range F y]
  refine (F.lift_zmod_equidistribution_approximation (approximation_data_structure_inner_product_convergence.sub' (fun v a => (a, c v a)) fun x => ?_) y).trans
    (F.coloring_entropy_bound_general T y S hS c hT q)
  dsimp only
  rw [lift_equiv, ite_mul, one_mul, zero_mul]
  refine if_congr ⟨fun h u hu => h u (mem_insert_of_mem hu) q (mem_insert_self q S),
    fun h u hu v boolean_component_weight => ?_⟩ rfl rfl
  have e : ∀ w ∈ insert q S, c w (x w) = c q (x q) := fun w hw =>
    (mem_insert.1 hw).elim (fun h => h ▸ rfl) (h w)
  exact (e u hu).trans (e v boolean_component_weight).symm

theorem flat_val_bound_union (F : Flat) (y : P → grid_pair) (T : (∀ p, X p) → ℚ) (c : ∀ p, X p → M)
    {S : Finset P}
    (hS : S.Nonempty) (hT : ∀ x, T x ≠ 0 → approx_agreement_structure S c x) (R : Finset P) :
    F.val (approx_of_leq_R (fun x => lift_equiv (approx_agreement_structure (R ∪ S) c x) * T x) y) ≤
      F.val (approx_of_leq_R T y) +
        (mean_width (y '' (R ∪ S : Finset P)) - mean_width (y '' S)) * Real.log (Fintype.card M) := by
  induction R using Finset.induction_on with
  | empty =>
    have h1 : (fun x => lift_equiv (approx_agreement_structure (∅ ∪ S) c x) * T x) = T := funext fun x => by
      by_cases h0 : T x = 0
      · simp [h0]
      · rw [empty_union, positive_eq_one (hT x h0), one_mul]
    rw [h1, empty_union, sub_self, zero_mul, add_zero]
  | @insert a R ha ih =>
    have h1 := flat_val_bound_insert F y (fun x => lift_equiv (approx_agreement_structure (R ∪ S) c x) * T x) c
      (hS.mono subset_union_right)
      (fun x hx => indicator_ne_zero_implies_weighted_sum_evaluation_3 (left_ne_zero_of_mul hx)) a
    have h2 : (fun x => lift_equiv (approx_agreement_structure (insert a (R ∪ S)) c x) * (lift_equiv (approx_agreement_structure (R ∪ S) c x) * T x)) =
        fun x => lift_equiv (approx_agreement_structure (insert a R ∪ S) c x) * T x := funext fun x => by
      rw [← mul_assoc, ← truth_value_conjunction_multiplicative, insert_union, prop_to_field_indicator_iff (and_iff_left_of_imp fun h u hu v boolean_component_weight =>
        h u (mem_insert_of_mem hu) v (mem_insert_of_mem boolean_component_weight))]
    rw [h2, ← insert_union] at h1
    linarith

theorem flat_val_bound_family (F : Flat) (y : P → grid_pair) (T : (∀ p, X p) → ℚ) (c : B → ∀ p, X p → M)
    {S S' : B → Finset P} (hS : ∀ b, (S b).Nonempty) (main_implication_13 : ∀ b, S b ⊆ S' b)
    (hT : ∀ x, T x ≠ 0 → ∀ b, approx_agreement_structure (S b) (c b) x)
    (β : Finset B) :
    F.val (approx_of_leq_R (fun x => lift_equiv (∀ b ∈ β, approx_agreement_structure (S' b) (c b) x) * T x) y) ≤
      F.val (approx_of_leq_R T y) +
        (∑ b ∈ β, (mean_width (y '' S' b) - mean_width (y '' S b))) * Real.log (Fintype.card M) := by
  classical
  induction β using Finset.induction_on with
  | empty => simp
  | @insert a β ha ih =>
    have h1 := flat_val_bound_union F y (fun x => lift_equiv (∀ b ∈ β, approx_agreement_structure (S' b) (c b) x) * T x) (c a) (hS a)
      (fun x hx => hT x (right_ne_zero_of_mul hx) a) (S' a)
    have h2 : (fun x => lift_equiv (approx_agreement_structure (S' a) (c a) x) *
        (lift_equiv (∀ b ∈ β, approx_agreement_structure (S' b) (c b) x) * T x)) =
        fun x => lift_equiv (∀ b ∈ insert a β, approx_agreement_structure (S' b) (c b) x) * T x := funext fun x => by
      rw [prop_to_field_indicator_iff (forall_mem_insert _ _ _), truth_value_conjunction_multiplicative, mul_assoc]
    rw [union_eq_left.2 (main_implication_13 a), h2] at h1
    rw [sum_insert ha]
    linarith

omit [DecidableEq P] [∀ p, Fintype (X p)] [Fintype M] in
theorem sum_factorization_constant_coloring [Fintype H] (w : H → ℚ) {f : ∀ p, H → X p → ℚ} {c : B → ∀ p, X p → M}
    {S S' : B → Finset P} {ζ : B → H → M} (hS : ∀ b, (S b).Nonempty) (main_implication_13 : ∀ b, S b ⊆ S' b)
    (hf : ∀ b, ∀ u ∈ S b, ∀ h x, f u h x ≠ 0 → c b u x = ζ b h) (x : ∀ p, X p) :
    has_transition w (fun p h x => f p h x * lift_equiv (∀ b, p ∈ S' b → c b p x = ζ b h)) x =
      lift_equiv (∀ b, approx_agreement_structure (S' b) (c b) x) * has_transition w f x := by
  unfold has_transition
  dsimp only
  rw [mul_sum]
  refine sum_congr rfl fun h _ => ?_
  rw [prod_mul_distrib, indicator_prod_eq_forall]
  by_cases h0 : ∏ p, f p h (x p) = 0
  · simp [h0]
  have key : (∀ p b, p ∈ S' b → c b p (x p) = ζ b h) ↔ ∀ b, approx_agreement_structure (S' b) (c b) x :=
    ⟨fun H b u hu v boolean_component_weight => (H u b hu).trans (H v b boolean_component_weight).symm, fun H p b hp => by
      obtain ⟨u, hu⟩ := hS b
      exact (H b p hp u (main_implication_13 b hu)).trans
        (hf b u hu h (x u) (prod_ne_zero_iff.1 h0 u (mem_univ u)))⟩
  rw [prop_to_field_indicator_iff key]
  ring

theorem flat_val_bound_factorized [Fintype H] [Fintype B] (F : Flat) (y : P → grid_pair) (w : H → ℚ)
    {f : ∀ p, H → X p → ℚ} (c : B → ∀ p, X p → M) {S S' : B → Finset P} (ζ : B → H → M)
    (hS : ∀ b, (S b).Nonempty) (main_implication_13 : ∀ b, S b ⊆ S' b)
    (hf : ∀ b, ∀ u ∈ S b, ∀ h x, f u h x ≠ 0 → c b u x = ζ b h) :
    F.val (approx_of_leq_R (has_transition w fun p h x => f p h x * lift_equiv (∀ b, p ∈ S' b → c b p x = ζ b h)) y) ≤
      F.val (approx_of_leq_R (has_transition w f) y) +
        (∑ b, (mean_width (y '' S' b) - mean_width (y '' S b))) * Real.log (Fintype.card M) := by
  have h1 := flat_val_bound_family F y (has_transition w f) c hS main_implication_13 (fun x hx b u hu v boolean_component_weight => by
    obtain ⟨h, -, hh⟩ := exists_ne_zero_of_sum_ne_zero hx
    have hp := prod_ne_zero_iff.1 (right_ne_zero_of_mul hh)
    exact (hf b u hu h _ (hp u (mem_univ u))).trans (hf b v boolean_component_weight h _ (hp v (mem_univ v))).symm) univ
  have h2 : (has_transition w fun p h x => f p h x * lift_equiv (∀ b, p ∈ S' b → c b p x = ζ b h)) =
      fun x => lift_equiv (∀ b ∈ univ, approx_agreement_structure (S' b) (c b) x) * has_transition w f x := funext fun x => by
    simp only [mem_univ, true_implies]
    exact sum_factorization_constant_coloring w hS main_implication_13 hf x
  rwa [h2]

omit [DecidableEq P] [∀ p, Fintype (X p)] [Fintype M] in
theorem nonvanishing_implies_nonvanishing [Fintype H] {w : H → ℚ} {f : ∀ p, H → X p → ℚ}
    {c : B → ∀ p, X p → M} {S S' : B → Finset P} {ζ : B → H → M} (hS : ∀ b, (S b).Nonempty)
    (main_implication_13 : ∀ b, S b ⊆ S' b) (hf : ∀ b, ∀ u ∈ S b, ∀ h x, f u h x ≠ 0 → c b u x = ζ b h)
    (h0 : (has_transition w fun p h x => f p h x * lift_equiv (∀ b, p ∈ S' b → c b p x = ζ b h)) ≠ 0) :
    has_transition w f ≠ 0 := by
  intro h
  refine h0 (funext fun x => ?_)
  rw [sum_factorization_constant_coloring w hS main_implication_13 hf x, h]
  simp

end entropy_decomposition_determinant.indexed_norm_entropy_fiber.weighted_sum_evaluation_2
