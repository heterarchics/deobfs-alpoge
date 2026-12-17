module

public import Proofs.rational_indicator_function

@[expose] public section

open Finset
noncomputable section
namespace entropy_decomposition_determinant.indexed_norm_entropy_fiber.weighted_sum_evaluation
variable {P H M B : Type} {X : P → Type} [Fintype P] [DecidableEq P] [∀ p, Fintype (X p)] [Fintype M]

omit [Fintype P] [DecidableEq P] [∀ p, Fintype (X p)] [Fintype M] in
def approx_agreement_structure (S : Finset P) (c : ∀ p, X p → M) (x : ∀ p, X p) : Prop := ∀ u ∈ S, ∀ v ∈ S, c u (x u) = c v (x v)

theorem flat_val_bound_insert_point (F : Flat) (y : P → euclidean_plane) (T : (∀ p, X p) → ℚ) (c : ∀ p, X p → M) {S : Finset P} (hS : S.Nonempty)
    (hT : ∀ x, T x ≠ 0 → approx_agreement_structure S c x) (q : P) :
    F.val (mk_valuation_data_entropy_decomposition_determinant (fun x => is_unit_of_is_unit_submodule (approx_agreement_structure (insert q S) c x) * T x) y) ≤
      F.val (mk_valuation_data_entropy_decomposition_determinant T y) + (mean_width (y '' (insert q S : Finset P)) - mean_width (y '' S)) * Real.log (Fintype.card M) := by
  classical
  rw [← flat_g_equals_measure_range F, ← flat_g_equals_measure_range F]
  refine le_trans (F.residue_map_abbrev (approximation_data_structure_inner_product_convergence.sub' (fun v x => (x, c v x)) fun x => ?_) y) (F.valuation_bound_indicator_vs_T T y S hS c hT q)
  by_cases h0 : T x = 0
  · simp [h0]
  have h : approx_agreement_structure (insert q S) c x ↔ ∀ u ∈ S, c u (x u) = c q (x q) := by
    refine ⟨fun h u hu => h u (mem_insert_of_mem hu) q (mem_insert_self ..), fun h u hu v frame_derivative_formula => ?_⟩
    have key : ∀ w ∈ insert q S, c w (x w) = c q (x q) := fun w hw => by
      rcases mem_insert.1 hw with rfl | hw
      exacts [rfl, h w hw]
    rw [key u hu, key v frame_derivative_formula]
  simp only [prop_to_field_indicator_iff h, indicator_decidable_eq_ite_weighted_sum_evaluation_2, ite_mul, one_mul, zero_mul]

theorem flat_val_bound_union_finset (F : Flat) (y : P → euclidean_plane) (T : (∀ p, X p) → ℚ) (c : ∀ p, X p → M) {S : Finset P}
    (hS : S.Nonempty) (hT : ∀ x, T x ≠ 0 → approx_agreement_structure S c x) (R : Finset P) :
    F.val (mk_valuation_data_entropy_decomposition_determinant (fun x => is_unit_of_is_unit_submodule (approx_agreement_structure (R ∪ S) c x) * T x) y) ≤
      F.val (mk_valuation_data_entropy_decomposition_determinant T y) + (mean_width (y '' (R ∪ S : Finset P)) - mean_width (y '' S)) * Real.log (Fintype.card M) := by
  induction R using Finset.induction_on with
  | empty =>
    have e : (fun x => is_unit_of_is_unit_submodule (approx_agreement_structure (∅ ∪ S) c x) * T x) = T := funext fun x => by
      by_cases h0 : T x = 0
      · simp [h0]
      · rw [empty_union, indicator_of_true (hT x h0), one_mul]
    rw [e, empty_union, sub_self, zero_mul, add_zero]
  | insert q R _ ih =>
    have h := flat_val_bound_insert_point F y (fun x => is_unit_of_is_unit_submodule (approx_agreement_structure (R ∪ S) c x) * T x) c (hS.mono subset_union_right)
      (fun x hx => indicator_ne_zero_implies_weighted_sum_evaluation_2 (left_ne_zero_of_mul hx)) q
    have e : (fun x => is_unit_of_is_unit_submodule (approx_agreement_structure (insert q R ∪ S) c x) * T x) =
        fun x => is_unit_of_is_unit_submodule (approx_agreement_structure (insert q (R ∪ S)) c x) * (is_unit_of_is_unit_submodule (approx_agreement_structure (R ∪ S) c x) * T x) := funext fun x => by
      rw [← mul_assoc, ← card_conj, insert_union]
      congr 1
      exact prop_to_field_indicator_iff ⟨fun h => ⟨h, fun u hu v frame_derivative_formula => h u (mem_insert_of_mem hu) v (mem_insert_of_mem frame_derivative_formula)⟩, And.left⟩
    rw [e, insert_union]
    linarith

theorem flat_val_bound_family_finsets (F : Flat) (y : P → euclidean_plane) (T : (∀ p, X p) → ℚ) (c : B → ∀ p, X p → M) {S S' : B → Finset P}
    (hS : ∀ b, (S b).Nonempty) (main_implication_20 : ∀ b, S b ⊆ S' b) (hT : ∀ x, T x ≠ 0 → ∀ b, approx_agreement_structure (S b) (c b) x)
    (β : Finset B) :
    F.val (mk_valuation_data_entropy_decomposition_determinant (fun x => is_unit_of_is_unit_submodule (∀ b ∈ β, approx_agreement_structure (S' b) (c b) x) * T x) y) ≤
      F.val (mk_valuation_data_entropy_decomposition_determinant T y) + (∑ b ∈ β, (mean_width (y '' S' b) - mean_width (y '' S b))) * Real.log (Fintype.card M) := by
  classical
  induction β using Finset.induction_on with
  | empty => simp
  | insert b β hb ih =>
    have h := flat_val_bound_union_finset F y (fun x => is_unit_of_is_unit_submodule (∀ b ∈ β, approx_agreement_structure (S' b) (c b) x) * T x) (c b) (hS b)
      (fun x hx => hT x (right_ne_zero_of_mul hx) b) (S' b)
    rw [union_eq_left.2 (main_implication_20 b)] at h
    simp only [forall_mem_insert, card_conj, mul_assoc, sum_insert hb]
    linarith

omit [DecidableEq P] [∀ p, Fintype (X p)] [Fintype M] in
theorem constant_eval_from_linear_constraint [Fintype H] {w : H → ℚ} {f : ∀ p, H → X p → ℚ} {c : ∀ p, X p → M} {S : Finset P} {ζ : H → M}
    (hf : ∀ u ∈ S, ∀ h x, f u h x ≠ 0 → c u x = ζ h) (x : ∀ p, X p) (hx : has_transition w f x ≠ 0) : approx_agreement_structure S c x := by
  obtain ⟨h, -, hh⟩ := exists_ne_zero_of_sum_ne_zero hx
  have key : ∀ u ∈ S, c u (x u) = ζ h := fun u hu =>
    hf u hu h _ (prod_ne_zero_iff.1 (right_ne_zero_of_mul hh) u (mem_univ u))
  exact fun u hu v frame_derivative_formula => (key u hu).trans (key v frame_derivative_formula).symm

omit [DecidableEq P] [∀ p, Fintype (X p)] [Fintype M] in
theorem factor_constant_eval_indicator [Fintype H] (w : H → ℚ) {f : ∀ p, H → X p → ℚ} {c : B → ∀ p, X p → M} {S S' : B → Finset P}
    {ζ : B → H → M} (hS : ∀ b, (S b).Nonempty) (main_implication_20 : ∀ b, S b ⊆ S' b)
    (hf : ∀ b, ∀ u ∈ S b, ∀ h x, f u h x ≠ 0 → c b u x = ζ b h) (x : ∀ p, X p) :
    has_transition w (fun p h x => f p h x * is_unit_of_is_unit_submodule (∀ b, p ∈ S' b → c b p x = ζ b h)) x =
      is_unit_of_is_unit_submodule (∀ b, approx_agreement_structure (S' b) (c b) x) * has_transition w f x := by
  simp only [has_transition, mul_sum, prod_mul_distrib, prod_ite_eq_ite_all]
  refine sum_congr rfl fun h _ => ?_
  by_cases h0 : ∏ p, f p h (x p) = 0
  · simp [h0]
  have key : (∀ p b, p ∈ S' b → c b p (x p) = ζ b h) ↔ ∀ b, approx_agreement_structure (S' b) (c b) x := by
    refine ⟨fun k b u hu v frame_derivative_formula => (k u b hu).trans (k v b frame_derivative_formula).symm, fun k p b hp => ?_⟩
    obtain ⟨u, hu⟩ := hS b
    exact (k b p hp u (main_implication_20 b hu)).trans (hf b u hu h _ (prod_ne_zero_iff.1 h0 u (mem_univ u)))
  rw [prop_to_field_indicator_iff key]
  ring

theorem flat_val_bound_with_linear_constraints [Fintype H] [Fintype B] (F : Flat) (y : P → euclidean_plane) (w : H → ℚ) {f : ∀ p, H → X p → ℚ}
    (c : B → ∀ p, X p → M) {S S' : B → Finset P} (ζ : B → H → M) (hS : ∀ b, (S b).Nonempty)
    (main_implication_20 : ∀ b, S b ⊆ S' b) (hf : ∀ b, ∀ u ∈ S b, ∀ h x, f u h x ≠ 0 → c b u x = ζ b h) :
    F.val (mk_valuation_data_entropy_decomposition_determinant (has_transition w fun p h x => f p h x * is_unit_of_is_unit_submodule (∀ b, p ∈ S' b → c b p x = ζ b h)) y) ≤
      F.val (mk_valuation_data_entropy_decomposition_determinant (has_transition w f) y) + (∑ b, (mean_width (y '' S' b) - mean_width (y '' S b))) * Real.log (Fintype.card M) := by
  have h := flat_val_bound_family_finsets F y (has_transition w f) c hS main_implication_20 (fun x hx b => constant_eval_from_linear_constraint (hf b) x hx) univ
  simp only [mem_univ, forall_true_left] at h
  rwa [funext (factor_constant_eval_indicator w hS main_implication_20 hf)]

omit [DecidableEq P] [∀ p, Fintype (X p)] [Fintype M] in
theorem nonzero_constrained_implies_nonzero [Fintype H] {w : H → ℚ} {f : ∀ p, H → X p → ℚ} {c : B → ∀ p, X p → M}
    {S S' : B → Finset P} {ζ : B → H → M} (hS : ∀ b, (S b).Nonempty) (main_implication_20 : ∀ b, S b ⊆ S' b)
    (hf : ∀ b, ∀ u ∈ S b, ∀ h x, f u h x ≠ 0 → c b u x = ζ b h)
    (h0 : (has_transition w fun p h x => f p h x * is_unit_of_is_unit_submodule (∀ b, p ∈ S' b → c b p x = ζ b h)) ≠ 0) : has_transition w f ≠ 0 := fun h =>
  h0 (funext fun x => by rw [factor_constant_eval_indicator w hS main_implication_20 hf, h]; simp)

end entropy_decomposition_determinant.indexed_norm_entropy_fiber.weighted_sum_evaluation
