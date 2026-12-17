import Proofs.arithmetical_definability
set_option autoImplicit false
namespace arithmetical_definability.primitive_recursive_universal_properties
open formal_provable_type_class_framework
abbrev term_app (M : noetherian_condition) (f : ℕ → ℕ → ℕ) (x y : M.T .n) : M.T .n := M.ap (a := .n) (b := .n) (c := .n) f x y
def R (f : ℕ → ℕ → ℕ) : Prop := set_indicator_representation fun M : noetherian_condition => ∀ a b, term_app M f (valuation_subring_not_mem_iff M a) (valuation_subring_not_mem_iff M b) = valuation_subring_not_mem_iff M (f a b)
abbrev iterated_tower_bounds (t : ∀ M : noetherian_condition, good_structure_bilinear_form_shift_operator M [.n, .n] → M.T .n) : Prop := bounded_degree_condition_witness_weighted_valuation (analytic_chart_data_structure := analytic_chart_data_structure) [sort_tag.n, sort_tag.n] sort_tag.n t
theorem commutator_defect_with_ab : iterated_tower_bounds fun _ e => e.2.1 := (bounded_degree_condition_witness_weighted_valuation.drop_prefix_x sort_tag.n (bounded_degree_condition_witness_weighted_valuation.hd (analytic_chart_data_structure := analytic_chart_data_structure) [] sort_tag.n) :)
theorem index_family_pullback_morphism : iterated_tower_bounds fun _ e => e.1 := bounded_degree_condition_witness_weighted_valuation.hd [sort_tag.n] sort_tag.n
theorem poly_size_bound : iterated_tower_bounds fun M _ => valuation_subring_not_mem_iff M 0 := bounded_degree_condition_witness_weighted_valuation.bound_card_product_function_space (analytic_chart_data_structure := analytic_chart_data_structure) [sort_tag.n, sort_tag.n] sort_tag.n (0 : ℕ)
variable {t u : ∀ M : noetherian_condition, good_structure_bilinear_form_shift_operator M [.n, .n] → M.T .n} {f g h p : ℕ → ℕ → ℕ}
theorem binary_combination (f : ℕ → ℕ → ℕ) (a : iterated_tower_bounds t) (b : iterated_tower_bounds u) : iterated_tower_bounds fun M e => term_app M f (t M e) (u M e) := (bounded_degree_condition_witness_weighted_valuation.ap (analytic_chart_data_structure := analytic_chart_data_structure) (a := sort_tag.n) (b := sort_tag.n) (c := sort_tag.n) f a b :)
theorem ev (a : iterated_tower_bounds t) (b : iterated_tower_bounds u) (e : ∀ x y : ℕ, t (trivial_type_class analytic_chart_data_structure) (y, x, ()) = u (trivial_type_class analytic_chart_data_structure) (y, x, ())) : set_indicator_representation fun M : noetherian_condition => ∀ x y : M.T sort_tag.n, t M (y, x, ()) = u M (y, x, ()) :=
  ⟨_, (formula_in_context.eq a b).all.all, e, fun _ h => h⟩
theorem successor_via (M : noetherian_condition) (a : ℕ) : valuation_subring_not_mem_iff M (a + 1) = term_app M (fun a _ => a + 1) (valuation_subring_not_mem_iff M a) (valuation_subring_not_mem_iff M a) := Function.iterate_succ_apply' _ _ _
theorem computable_fst_computable_function_closure_5 : R fun a _ => a := (ev (binary_combination (fun a _ => a) commutator_defect_with_ab index_family_pullback_morphism) commutator_defect_with_ab fun _ _ => rfl).mono fun _ e _ _ => e _ _
theorem snd : R fun _ b => b := (ev (binary_combination (fun _ b => b) commutator_defect_with_ab index_family_pullback_morphism) index_family_pullback_morphism fun _ _ => rfl).mono fun _ e _ _ => e _ _
theorem R_zero_function : R fun _ _ => 0 := (ev (binary_combination (fun _ _ => 0) commutator_defect_with_ab index_family_pullback_morphism) poly_size_bound fun _ _ => rfl).mono fun _ e _ _ => e _ _
theorem succ_of_pred : R fun a _ => a + 1 := (ev (binary_combination (fun a _ => a + 1) commutator_defect_with_ab index_family_pullback_morphism) (binary_combination (fun a _ => a + 1) commutator_defect_with_ab commutator_defect_with_ab) fun _ _ => rfl).mono fun M e a _ => (e _ _).trans (successor_via M a).symm
theorem R.morphism_composition_predicate_morphism_family_closure (a : R f) (b : R g) (c : R h) : R fun x y => f (g x y) (h x y) :=
  ((ev (binary_combination (fun x y => f (g x y) (h x y)) commutator_defect_with_ab index_family_pullback_morphism) (binary_combination f (binary_combination g commutator_defect_with_ab index_family_pullback_morphism) (binary_combination h commutator_defect_with_ab index_family_pullback_morphism)) fun _ _ => rfl).holds_for_and (a.holds_for_and (b.holds_for_and c))).mono fun M e x y =>
    (e.1 _ _).trans ((congrArg₂ (term_app M f) (e.2.2.1 x y) (e.2.2.2 x y)).trans (e.2.1 _ _))
theorem R.of_le_pow_two (a : R f) (e : ∀ x y, g x y = f x y) : R g := (funext₂ e : g = f) ▸ a
theorem frobenius_power_apply (a : R f) (b : R g) (c : R p) (e0 : ∀ x, h x 0 = f x x) (e1 : ∀ x y, h x (y + 1) = g (p x y) (h x y)) : R h :=
  (((ev (binary_combination h commutator_defect_with_ab poly_size_bound) (binary_combination f commutator_defect_with_ab commutator_defect_with_ab) fun x _ => e0 x).holds_for_and (ev (binary_combination h commutator_defect_with_ab (binary_combination (fun a _ => a + 1) index_family_pullback_morphism index_family_pullback_morphism)) (binary_combination g (binary_combination p commutator_defect_with_ab index_family_pullback_morphism) (binary_combination h commutator_defect_with_ab index_family_pullback_morphism)) e1)).holds_for_and (a.holds_for_and (b.holds_for_and c))).mono
    fun M e x y => by
      induction y with
      | zero => exact (e.1.1 _ (valuation_subring_not_mem_iff M 0)).trans ((e.2.1 x x).trans (congrArg _ (e0 x).symm))
      | succ y ih =>
        rw [successor_via, e1]
        exact (e.1.2 _ _).trans ((congrArg₂ (term_app M g) (e.2.2.2 x y) ih).trans (e.2.2.1 _ _))
theorem add : R (· + ·) := frobenius_power_apply computable_fst_computable_function_closure_5 (succ_of_pred.morphism_composition_predicate_morphism_family_closure snd snd) computable_fst_computable_function_closure_5 (fun _ => rfl) fun _ _ => rfl
theorem mul : R (· * ·) := frobenius_power_apply R_zero_function (add.morphism_composition_predicate_morphism_family_closure snd computable_fst_computable_function_closure_5) computable_fst_computable_function_closure_5 (fun _ => rfl) fun _ _ => rfl
theorem sub_2 : R (· - ·) := frobenius_power_apply computable_fst_computable_function_closure_5 (frobenius_power_apply (h := fun _ b => b - 1) R_zero_function computable_fst_computable_function_closure_5 snd (fun _ => rfl) fun _ _ => rfl) computable_fst_computable_function_closure_5 (fun _ => rfl) fun _ _ => rfl
theorem computable_pair_computable_function_closure_5_2 : R Nat.pair := by
  have o := succ_of_pred.morphism_composition_predicate_morphism_family_closure R_zero_function R_zero_function
  have i := sub_2.morphism_composition_predicate_morphism_family_closure o (sub_2.morphism_composition_predicate_morphism_family_closure snd computable_fst_computable_function_closure_5)
  refine (add.morphism_composition_predicate_morphism_family_closure (mul.morphism_composition_predicate_morphism_family_closure (sub_2.morphism_composition_predicate_morphism_family_closure o i) (add.morphism_composition_predicate_morphism_family_closure (mul.morphism_composition_predicate_morphism_family_closure snd snd) computable_fst_computable_function_closure_5)) (mul.morphism_composition_predicate_morphism_family_closure i (add.morphism_composition_predicate_morphism_family_closure (add.morphism_composition_predicate_morphism_family_closure (mul.morphism_composition_predicate_morphism_family_closure computable_fst_computable_function_closure_5 computable_fst_computable_function_closure_5) computable_fst_computable_function_closure_5) snd))).of_le_pow_two fun x y => ?_
  rw [Nat.pair]
  split_ifs with l
  · simp [show 1 - (y - x) = 0 by omega]
  · simp [show y - x = 0 by omega]
theorem inv_2 {l : ℕ → ℕ} (a : R f) (e : ∀ x y, l (Nat.pair x y) = f x y) : R fun x _ => l x :=
  (((ev (binary_combination (fun x _ => l x) commutator_defect_with_ab index_family_pullback_morphism) (binary_combination (fun x _ => l x) commutator_defect_with_ab commutator_defect_with_ab) fun _ _ => rfl).holds_for_and (ev (binary_combination (fun x _ => l x) (binary_combination Nat.pair commutator_defect_with_ab index_family_pullback_morphism) (binary_combination Nat.pair commutator_defect_with_ab index_family_pullback_morphism)) (binary_combination f commutator_defect_with_ab index_family_pullback_morphism) e)).holds_for_and
    (a.holds_for_and computable_pair_computable_function_closure_5_2)).mono fun M q x y => by
      obtain ⟨⟨b, c⟩, rfl⟩ : ∃ z : ℕ × ℕ, Nat.pair z.1 z.2 = x := ⟨_, Nat.pair_unpair x⟩
      refine (q.1.1 _ _).trans ?_
      show term_app M _ (valuation_subring_not_mem_iff M (b.pair c)) (valuation_subring_not_mem_iff M (b.pair c)) = valuation_subring_not_mem_iff M (l (b.pair c))
      rw [e, ← q.2.2 b c]
      exact (q.1.2 _ _).trans (q.2.1 b c)
theorem exists_factor_nonzero_map {l : ℕ → ℕ} (a : Nat.Primrec l) : R fun x _ => l x := by
  have le : R fun x _ => x.unpair.1 := inv_2 computable_fst_computable_function_closure_5 fun x y => congrArg Prod.fst (Nat.unpair_pair x y)
  have reflection_fixes_v : R fun x _ => x.unpair.2 := inv_2 snd fun x y => congrArg Prod.snd (Nat.unpair_pair x y)
  induction a with
  | zero => exact R_zero_function
  | succ => exact succ_of_pred
  | left => exact le
  | right => exact reflection_fixes_v
  | pair _ _ a b => exact computable_pair_computable_function_closure_5_2.morphism_composition_predicate_morphism_family_closure a b
  | comp _ _ a b => exact a.morphism_composition_predicate_morphism_family_closure b b
  | @prec f g _ _ a b =>
    exact (frobenius_power_apply (h := fun z n => n.rec (f z) fun y IH => g (z.pair (y.pair IH))) a (b.morphism_composition_predicate_morphism_family_closure (computable_pair_computable_function_closure_5_2.morphism_composition_predicate_morphism_family_closure le (computable_pair_computable_function_closure_5_2.morphism_composition_predicate_morphism_family_closure reflection_fixes_v snd)) snd) computable_pair_computable_function_closure_5_2 (fun _ => rfl)
      fun x y => (congrArg (fun q : ℕ × ℕ => g (q.1.pair (q.2.pair _))) (Nat.unpair_pair x y)).symm).morphism_composition_predicate_morphism_family_closure le reflection_fixes_v

theorem rep : arithmetical_definability.primitive_recursive_and_order_axioms := by
  refine ⟨fun f a => ((exists_factor_nonzero_map (Primrec₂.unpaired'.2 a)).morphism_composition_predicate_morphism_family_closure computable_pair_computable_function_closure_5_2 computable_pair_computable_function_closure_5_2).of_le_pow_two fun x y => (congrArg (fun q : ℕ × ℕ => f q.1 q.2) (Nat.unpair_pair x y)).symm, ?_⟩
  have z := formula_in_context.range_x_subset_elim_x_y (analytic_chart_data_structure := analytic_chart_data_structure) (a := sort_tag.n) (b := sort_tag.n) (· < ·) commutator_defect_with_ab poly_size_bound
  have a := formula_in_context.range_x_subset_elim_x_y (analytic_chart_data_structure := analytic_chart_data_structure) (a := sort_tag.n) (b := sort_tag.n) (· < ·) commutator_defect_with_ab (binary_combination (fun a _ => a + 1) index_family_pullback_morphism index_family_pullback_morphism)
  have b := formula_in_context.range_x_subset_elim_x_y (analytic_chart_data_structure := analytic_chart_data_structure) (a := sort_tag.n) (b := sort_tag.n) (· < ·) commutator_defect_with_ab index_family_pullback_morphism
  have c := formula_in_context.eq commutator_defect_with_ab index_family_pullback_morphism
  refine ⟨_, (z.not.and ((a.and (b.not.and c.not)).not.and ((b.and a.not).not.and (c.and a.not).not))).all.all, fun (x y : ℕ) => ?_, fun M e x n => ?_⟩
  · show ¬ x < 0 ∧ ¬ (x < y + 1 ∧ ¬ x < y ∧ ¬ x = y) ∧ ¬ (x < y ∧ ¬ x < y + 1) ∧ ¬ (x = y ∧ ¬ x < y + 1)
    omega
  induction n with
  | zero => exact iff_of_false (e x x).1 fun ⟨_, l, _⟩ => absurd l (Nat.not_lt_zero _)
  | succ n ih =>
    obtain ⟨-, p, q, r⟩ := e x (valuation_subring_not_mem_iff M n)
    rw [successor_via, Nat.exists_lt_succ_right, ← ih]
    exact ⟨fun l => by_contra fun o => p ⟨l, not_or.1 o⟩, fun l => by_contra fun o => l.elim (fun l => q ⟨l, o⟩) fun l => r ⟨l, o⟩⟩
end arithmetical_definability.primitive_recursive_universal_properties
