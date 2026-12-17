import Proofs.arithmetical_definability
import Proofs.horner_alg_closed
set_option autoImplicit false
noncomputable section
namespace arithmetical_definability.algebraic_closure_and_term_constructs
open formal_provable_type_class_framework
section
variable {Γ : List sort_tag} {a b c d : sort_tag}
def T (Γ : List sort_tag) (s : sort_tag) := {t : ∀ M : noetherian_condition, good_structure_bilinear_form_shift_operator M Γ → M.T s // bounded_degree_condition_witness_weighted_valuation Γ s t}
def F (Γ : List sort_tag) := {φ : ∀ M : noetherian_condition, good_structure_bilinear_form_shift_operator M Γ → Prop // formula_in_context Γ φ}
def val_zero_is_zero_valuation_transfer_and_valuation_properties : T (a :: Γ) a := ⟨_, .hd Γ a⟩
def term_tail_head : T (b :: a :: Γ) a := ⟨_, .drop_prefix_x b (.hd Γ a)⟩
def term_third_head : T (c :: b :: a :: Γ) a := ⟨_, .drop_prefix_x c (.drop_prefix_x b (.hd Γ a))⟩
def bound_card_product_function_space (a : sort_tag) (x : analytic_chart_data_structure a) : T Γ a := ⟨_, .bound_card_product_function_space Γ a x⟩
def term_app (a b c : sort_tag) (f : analytic_chart_data_structure a → analytic_chart_data_structure b → analytic_chart_data_structure c) (t : T Γ a) (u : T Γ b) : T Γ c := ⟨_, .ap f t.2 u.2⟩
def eq (t u : T Γ a) : F Γ := ⟨_, .eq t.2 u.2⟩
def F.holds_for_neg (φ : F Γ) : F Γ := ⟨_, φ.2.not⟩
def F.holds_for_and (φ ψ : F Γ) : F Γ := ⟨_, φ.2.and ψ.2⟩
def all (a : sort_tag) (φ : F (a :: Γ)) : F Γ := ⟨_, φ.2.all⟩
def ad : T Γ .k → T Γ .k → T Γ .k := term_app .k .k .k (· + ·)
def term_mul : T Γ .k → T Γ .k → T Γ .k := term_app .k .k .k (· * ·)
def term_neg_x (t : T Γ .k) : T Γ .k := term_app .k .k .k (fun x _ => -x) t t
def term_inv (t : T Γ .k) : T Γ .k := term_app .k .k .k (fun x _ => x⁻¹) t t
def term_zero_x : T Γ .k := bound_card_product_function_space .k (0 : ℂ)
def term_one_x : T Γ .k := bound_card_product_function_space .k (1 : ℂ)
def term_nat_zero : T Γ .n := bound_card_product_function_space .n (0 : ℕ)
def successor_via (t : T Γ .n) : T Γ .n := term_app .n .n .n (fun a _ : ℕ => a + 1) t t
def const_nat_is_pred (t : T Γ .n) : T Γ .k := term_app .n .n .k (fun a _ : ℕ => (a : ℂ)) t t
def to_end : T Γ .e → T Γ .n → T Γ .k := term_app .e .n .k fun e i => e i
def count_ones : T Γ .k → T Γ .e → T Γ .e := term_app .k .e .e fun (x : ℂ) (e : E) (n : ℕ) => (Nat.casesOn n x e : ℂ)
def complex_scalar_action : T Γ .e → T Γ .k → T Γ .e := term_app .e .k .e fun (e : E) (x : ℂ) => horner_eval e x
end
def associativity_commutativity_identity_bundle : F [] := all .k (all .k (all .k ((eq (ad (ad term_third_head term_tail_head) val_zero_is_zero_valuation_transfer_and_valuation_properties) (ad term_third_head (ad term_tail_head val_zero_is_zero_valuation_transfer_and_valuation_properties))).holds_for_and ((eq (ad term_zero_x val_zero_is_zero_valuation_transfer_and_valuation_properties) val_zero_is_zero_valuation_transfer_and_valuation_properties).holds_for_and ((eq (ad (term_neg_x val_zero_is_zero_valuation_transfer_and_valuation_properties) val_zero_is_zero_valuation_transfer_and_valuation_properties) term_zero_x).holds_for_and
  ((eq (term_mul (term_mul term_third_head term_tail_head) val_zero_is_zero_valuation_transfer_and_valuation_properties) (term_mul term_third_head (term_mul term_tail_head val_zero_is_zero_valuation_transfer_and_valuation_properties))).holds_for_and ((eq (term_mul term_tail_head val_zero_is_zero_valuation_transfer_and_valuation_properties) (term_mul val_zero_is_zero_valuation_transfer_and_valuation_properties term_tail_head)).holds_for_and ((eq (term_mul term_one_x val_zero_is_zero_valuation_transfer_and_valuation_properties) val_zero_is_zero_valuation_transfer_and_valuation_properties).holds_for_and (((eq val_zero_is_zero_valuation_transfer_and_valuation_properties term_zero_x).holds_for_neg.holds_for_and (eq (term_mul val_zero_is_zero_valuation_transfer_and_valuation_properties (term_inv val_zero_is_zero_valuation_transfer_and_valuation_properties)) term_one_x).holds_for_neg).holds_for_neg.holds_for_and
    ((eq (term_inv term_zero_x) term_zero_x).holds_for_and ((eq (term_mul term_third_head (ad term_tail_head val_zero_is_zero_valuation_transfer_and_valuation_properties)) (ad (term_mul term_third_head term_tail_head) (term_mul term_third_head val_zero_is_zero_valuation_transfer_and_valuation_properties))).holds_for_and (eq term_zero_x term_one_x).holds_for_neg)))))))))))
def compatibility_conditions_algebraic_closure_and_term_constructs : F [] := all .k (all .e (all .n ((eq (const_nat_is_pred term_nat_zero) term_zero_x).holds_for_and (((eq (const_nat_is_pred (successor_via val_zero_is_zero_valuation_transfer_and_valuation_properties)) (ad (const_nat_is_pred val_zero_is_zero_valuation_transfer_and_valuation_properties) term_one_x)).holds_for_and (eq (const_nat_is_pred (successor_via val_zero_is_zero_valuation_transfer_and_valuation_properties)) term_zero_x).holds_for_neg).holds_for_and
  ((eq (to_end (count_ones term_third_head term_tail_head) term_nat_zero) term_third_head).holds_for_and ((eq (to_end (count_ones term_third_head term_tail_head) (successor_via val_zero_is_zero_valuation_transfer_and_valuation_properties)) (to_end term_tail_head val_zero_is_zero_valuation_transfer_and_valuation_properties)).holds_for_and ((eq (to_end (complex_scalar_action term_tail_head term_third_head) term_nat_zero) term_one_x).holds_for_and
    ((eq (to_end (complex_scalar_action term_tail_head term_third_head) (successor_via val_zero_is_zero_valuation_transfer_and_valuation_properties)) (ad (term_mul (to_end (complex_scalar_action term_tail_head term_third_head) val_zero_is_zero_valuation_transfer_and_valuation_properties) term_third_head) (to_end term_tail_head val_zero_is_zero_valuation_transfer_and_valuation_properties))).holds_for_and (all .k (eq (to_end (complex_scalar_action term_third_head val_zero_is_zero_valuation_transfer_and_valuation_properties) (successor_via term_tail_head)) term_zero_x).holds_for_neg).holds_for_neg))))))))
theorem subfield_gen : bounded_set_finiteness := by
  refine ⟨_, (associativity_commutativity_identity_bundle.holds_for_and compatibility_conditions_algebraic_closure_and_term_constructs).2, ⟨fun x y z : ℂ => ⟨add_assoc x y z, zero_add z, neg_add_cancel z, mul_assoc x y z, mul_comm y z, one_mul z,
    fun h => h.2 (mul_inv_cancel₀ (a := z) h.1), inv_zero (G₀ := ℂ), mul_add x y z, zero_ne_one (α := ℂ)⟩, fun (x : ℂ) (e : E) (n : ℕ) => ⟨Nat.cast_zero (R := ℂ),
      ⟨Nat.cast_succ (R := ℂ) n, Nat.cast_ne_zero (R := ℂ).2 n.succ_ne_zero⟩, rfl, rfl, rfl, rfl, fun h => (exists_root_extending_independent_tuple e n).elim h⟩⟩, fun M ⟨h1, h2⟩ => ?_⟩
  let o := M.bound_card_product_function_space (a := .k) (0 : ℂ)
  let e₀ := M.bound_card_product_function_space (a := .e) (0 : E)
  have coeff_map_sum : ∀ a, valuation_subring_not_mem_iff M (a + 1) = M.ap (a := .n) (b := .n) (c := .n) (fun a _ : ℕ => a + 1) (valuation_subring_not_mem_iff M a) (valuation_subring_not_mem_iff M a) := fun a => Function.iterate_succ_apply' _ a _
  have co : ∀ (m : ℕ) (v : ℕ → M.T .k), ∃ e, ∀ i < m, family_restrict_to_inl M e i = v i := fun m => by
    induction m with
    | zero => exact fun _ => ⟨e₀, fun _ h => absurd h (Nat.not_lt_zero _)⟩
    | succ m ih =>
      intro v
      obtain ⟨e, he⟩ := ih fun i => v (i + 1)
      refine ⟨M.ap (a := .k) (b := .e) (c := .e) (fun (x : ℂ) (e : E) (n : ℕ) => (Nat.casesOn n x e : ℂ)) (v 0) e, fun i l => ?_⟩
      cases i with
      | zero => exact (h2 (v 0) e (valuation_subring_not_mem_iff M 0)).2.2.1
      | succ i =>
        rw [family_restrict_to_inl, coeff_map_sum]
        exact Eq.trans (h2 (v 0) e (valuation_subring_not_mem_iff M i)).2.2.2.1 (he i (Nat.lt_of_succ_lt_succ l))
  let K : Field (M.T .k) := @Field.ofMinimalAxioms _ ⟨M.ap (a := .k) (b := .k) (c := .k) (· + ·)⟩ ⟨M.ap (a := .k) (b := .k) (c := .k) (· * ·)⟩
    ⟨fun x => M.ap (a := .k) (b := .k) (c := .k) (fun x _ => -x) x x⟩ ⟨fun x => M.ap (a := .k) (b := .k) (c := .k) (fun x _ => x⁻¹) x x⟩ ⟨o⟩ ⟨M.bound_card_product_function_space (a := .k) (1 : ℂ)⟩
    (fun x y z => (h1 x y z).1) (fun x => (h1 o o x).2.1) (fun x => (h1 o o x).2.2.1) (fun x y z => (h1 x y z).2.2.2.1) (fun x y => (h1 o x y).2.2.2.2.1)
    (fun x => (h1 o o x).2.2.2.2.2.1) (fun x n => by_contra fun q => (h1 o o x).2.2.2.2.2.2.1 ⟨n, q⟩) (h1 o o o).2.2.2.2.2.2.2.1
    (fun x y z => (h1 x y z).2.2.2.2.2.2.2.2.1) ⟨_, _, (h1 o o o).2.2.2.2.2.2.2.2.2⟩
  refine ⟨⟨K, ⟨fun _ _ => rfl, fun _ _ => rfl, rfl⟩, implies_alg_closed fun v n => ?_, char_zero_of_increasing_naturals (fun n => M.ap (a := .n) (b := .n) (c := .k) (fun a _ : ℕ => (a : ℂ)) (valuation_subring_not_mem_iff M n) (valuation_subring_not_mem_iff M n))
    (h2 o e₀ (valuation_subring_not_mem_iff M 0)).1 fun n => ?_⟩, fun v m => co m v⟩
  · obtain ⟨e, he⟩ := co (n + 1) v
    obtain ⟨x, hx⟩ := not_forall_not.1 (h2 o e (valuation_subring_not_mem_iff M n)).2.2.2.2.2.2
    have : ∀ n, horner_eval (family_restrict_to_inl M e) x n = family_restrict_to_inl M (M.ap (a := .e) (b := .k) (c := .e) (fun (e : E) (x : ℂ) => horner_eval e x) e x) n := fun n => by
      induction n with
      | zero => exact Eq.symm (h2 x e (valuation_subring_not_mem_iff M 0)).2.2.2.2.1
      | succ n ih =>
        rw [horner_eval, ih, family_restrict_to_inl.eq_1 M _ (n + 1), coeff_map_sum]
        exact Eq.symm (h2 x e (valuation_subring_not_mem_iff M n)).2.2.2.2.2.1
    refine ⟨family_restrict_to_inl M e, x, he, ?_⟩
    rw [this, family_restrict_to_inl, coeff_map_sum]
    exact hx
  · simp only [coeff_map_sum]
    exact (h2 o e₀ (valuation_subring_not_mem_iff M n)).2.1
end arithmetical_definability.algebraic_closure_and_term_constructs
