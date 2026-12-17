import Proofs.arithmetical_definability
set_option autoImplicit false

noncomputable section
namespace arithmetical_definability.primitive_recursive_representability
open formal_provable_type_class_framework
theorem poly_q_is : Primrec₂ fun a _ : ℕ => 2 * a := (Primrec.nat_double.comp Primrec.fst).to₂
theorem primrec2_double_plus_one : Primrec₂ fun a _ : ℕ => 2 * a + 1 := (Primrec.nat_double_succ.comp Primrec.fst).to₂
theorem main_composite_result_height_bounds : Primrec₂ fun a _ : ℕ => a.unpair.2 := (Primrec.snd.comp (Primrec.unpair.comp Primrec.fst)).to₂
theorem primrec2_pair_fst : Primrec₂ fun a i : ℕ => Nat.pair a.unpair.1 i := (Primrec₂.natPair.comp (Primrec.fst.comp (Primrec.unpair.comp Primrec.fst)) Primrec.snd).to₂
theorem primrec2_const_second {f : ℕ → ℕ} (h : Primrec f) : Primrec₂ fun a _ : ℕ => f a := (h.comp Primrec.fst).to₂

section
variable {σ : Type} {L : σ → Type} {Γ : List σ} {φ ψ : ∀ M : type_class L, good_structure_bilinear_form_shift_operator M Γ → Prop} {s s' s'' : σ}
theorem pred_iff_subst (h : formula_in_context Γ φ) (e : ∀ M x, φ M x ↔ ψ M x) : formula_in_context Γ ψ := (funext fun M => funext fun x => propext (e M x) : φ = ψ) ▸ h
theorem representable_imp (h : formula_in_context Γ φ) (h' : formula_in_context Γ ψ) : formula_in_context Γ fun M x => φ M x → ψ M x :=
  pred_iff_subst (h.and h'.not).not fun _ _ => ⟨fun u a => by_contra fun b => u ⟨a, b⟩, fun u a => a.2 (u a.1)⟩
theorem representable_iff (h : formula_in_context Γ φ) (h' : formula_in_context Γ ψ) : formula_in_context Γ fun M x => φ M x ↔ ψ M x := pred_iff_subst ((representable_imp h h').and (representable_imp h' h)) fun _ _ => iff_def.symm
theorem representable_exists_witness {χ : ∀ M : type_class L, good_structure_bilinear_form_shift_operator M (s :: Γ) → Prop} (h : formula_in_context (s :: Γ) χ) : formula_in_context Γ fun M e => ∃ x : M.T s, χ M (x, e) := pred_iff_subst h.not.all.not fun _ _ => not_forall_not
theorem ev {χ : ∀ M : type_class L, good_structure_bilinear_form_shift_operator M [] → Prop} (h : formula_in_context [] χ) (t : χ (trivial_type_class L) ()) : set_indicator_representation fun M => χ M () := ⟨χ, h, t, fun _ u => u⟩
theorem val_zero_is_zero_valuation_transfer_and_valuation_properties : bounded_degree_condition_witness_weighted_valuation (s :: Γ) s fun (_ : type_class L) e => e.1 := .hd Γ s
theorem term_tail_head : bounded_degree_condition_witness_weighted_valuation (s' :: s :: Γ) s fun (_ : type_class L) e => e.2.1 := bounded_degree_condition_witness_weighted_valuation.drop_prefix_x s' (val_zero_is_zero_valuation_transfer_and_valuation_properties (L := L) (Γ := Γ) (s := s))
theorem term_third_head : bounded_degree_condition_witness_weighted_valuation (s'' :: s' :: s :: Γ) s fun (_ : type_class L) e => e.2.2.1 := bounded_degree_condition_witness_weighted_valuation.drop_prefix_x s'' (term_tail_head (L := L) (Γ := Γ) (s := s) (s' := s'))
end

abbrev R (M : noetherian_condition) (φ : tangent_space_structure) : M.T .n → M.T .e → Prop := M.range_x_subset_elim_x_y (a := .n) (b := .e) (φ.truncation_cone_approximation ℂ)
abbrev A (M : noetherian_condition) : M.T .e → M.T .n → M.T .k := M.ap (a := .e) (b := .n) (c := .k) fun e i => e i
abbrev N (M : noetherian_condition) (f : ℕ → ℕ → ℕ) : M.T .n → M.T .n → M.T .n := M.ap (a := .n) (b := .n) (c := .n) f
abbrev I (M : noetherian_condition) : M.T .e → M.T .e → M.T .e := M.ap (a := .e) (b := .e) (c := .e) (interleave_sequences_arithmetical_definability (α := ℂ))
abbrev S (M : noetherian_condition) (r : ℕ → ℕ → ℕ) : M.T .n → M.T .e → M.T .e := M.ap (a := .n) (b := .e) (c := .e) fun (n : ℕ) (e : E) (i : ℕ) => e (r n i)
section
variable {Γ : List sort_tag} {t t' : ∀ M : noetherian_condition, good_structure_bilinear_form_shift_operator M Γ → M.T .n} {u u' : ∀ M : noetherian_condition, good_structure_bilinear_form_shift_operator M Γ → M.T .e}
theorem rel_n_e_definable (φ : tangent_space_structure) (h : bounded_degree_condition_witness_weighted_valuation Γ .n t) (h' : bounded_degree_condition_witness_weighted_valuation Γ .e u) : formula_in_context Γ fun M x => R M φ (t M x) (u M x) := formula_in_context.range_x_subset_elim_x_y _ h h'
theorem action_e_n_k_definable (h : bounded_degree_condition_witness_weighted_valuation Γ .e u) (h' : bounded_degree_condition_witness_weighted_valuation Γ .n t) : bounded_degree_condition_witness_weighted_valuation Γ .k fun M x => A M (u M x) (t M x) := bounded_degree_condition_witness_weighted_valuation.ap _ h h'
theorem binary_op_n_definable (f : ℕ → ℕ → ℕ) (h : bounded_degree_condition_witness_weighted_valuation Γ .n t) (h' : bounded_degree_condition_witness_weighted_valuation Γ .n t') : bounded_degree_condition_witness_weighted_valuation Γ .n fun M x => N M f (t M x) (t' M x) := bounded_degree_condition_witness_weighted_valuation.ap _ h h'
theorem binary_op_e_definable (h : bounded_degree_condition_witness_weighted_valuation Γ .e u) (h' : bounded_degree_condition_witness_weighted_valuation Γ .e u') : bounded_degree_condition_witness_weighted_valuation Γ .e fun M x => I M (u M x) (u' M x) := bounded_degree_condition_witness_weighted_valuation.ap _ h h'
theorem tsum_power_series (r : ℕ → ℕ → ℕ) (h : bounded_degree_condition_witness_weighted_valuation Γ .n t) (h' : bounded_degree_condition_witness_weighted_valuation Γ .e u) : bounded_degree_condition_witness_weighted_valuation Γ .e fun M x => S M r (t M x) (u M x) := bounded_degree_condition_witness_weighted_valuation.ap _ h h'
theorem constant_bound_in_T : bounded_degree_condition_witness_weighted_valuation Γ .n fun (M : noetherian_condition) _ => valuation_subring_not_mem_iff M 0 := bounded_degree_condition_witness_weighted_valuation.bound_card_product_function_space (analytic_chart_data_structure := analytic_chart_data_structure) Γ .n (0 : ℕ)
theorem analytic_one : bounded_degree_condition_witness_weighted_valuation Γ .n fun (M : noetherian_condition) _ => valuation_subring_not_mem_iff M 1 := (binary_op_n_definable (fun a _ => a + 1) (constant_bound_in_T (Γ := Γ)) constant_bound_in_T :)
theorem two_nat_definable : bounded_degree_condition_witness_weighted_valuation Γ .n fun (M : noetherian_condition) _ => valuation_subring_not_mem_iff M 2 := (binary_op_n_definable (fun a _ => a + 1) (analytic_one (Γ := Γ)) analytic_one :)
end
theorem rel_iff_char_equiv (φ : tangent_space_structure) {χ : ∀ M : noetherian_condition, good_structure_bilinear_form_shift_operator M [sort_tag.e, sort_tag.n] → Prop} (h : formula_in_context [sort_tag.e, sort_tag.n] χ) (t : ∀ (a : ℕ) (e : E), φ.truncation_cone_approximation ℂ a e ↔ χ (trivial_type_class analytic_chart_data_structure) (e, a, ())) :
    set_indicator_representation fun M : noetherian_condition => ∀ x e, R M φ x e ↔ χ M (e, x, ()) := (ev (representable_iff (rel_n_e_definable φ term_tail_head val_zero_is_zero_valuation_transfer_and_valuation_properties) h).all.all t).mono fun _ u => u

theorem interleave_even_index_primitive_recursive_representability {α : Type} (e e' : ℕ → α) (i : ℕ) : interleave_sequences_arithmetical_definability e e' (2 * i) = e i := by
  rw [interleave_sequences_arithmetical_definability, if_pos (Nat.mul_mod_right 2 i), Nat.mul_div_cancel_left i two_pos]
theorem interleave_odd_index_primitive_recursive_representability {α : Type} (e e' : ℕ → α) (i : ℕ) : interleave_sequences_arithmetical_definability e e' (2 * i + 1) = e' i := by
  rw [interleave_sequences_arithmetical_definability, if_neg (by omega), show (2 * i + 1) / 2 = i by omega]
theorem interleave_congr {α : Type} {e e' v v' : ℕ → α} {m : ℕ} (h : ∀ i < m, e i = v i) (h' : ∀ i < m, e' i = v' i) : ∀ i < m, interleave_sequences_arithmetical_definability e e' i = interleave_sequences_arithmetical_definability v v' i := fun i l => by
  rw [interleave_sequences_arithmetical_definability, interleave_sequences_arithmetical_definability, h _ ((Nat.div_le_self i 2).trans_lt l), h' _ ((Nat.div_le_self i 2).trans_lt l)]

theorem fin (K : Type) [Field K] (φ : tangent_space_structure) : ∀ n, ∃ m, ∀ e v : ℕ → K, (∀ i < m, e i = v i) → (φ.truncation_cone_approximation K n e ↔ φ.truncation_cone_approximation K n v) := by
  induction φ with
  | add => exact fun n => ⟨3, fun e v h => show e 0 + e 1 = e 2 ↔ v 0 + v 1 = v 2 by rw [h 0 (by omega), h 1 (by omega), h 2 (by omega)]⟩
  | mul => exact fun n => ⟨3, fun e v h => show e 0 * e 1 = e 2 ↔ v 0 * v 1 = v 2 by rw [h 0 (by omega), h 1 (by omega), h 2 (by omega)]⟩
  | one => exact fun n => ⟨1, fun e v h => show e 0 = 1 ↔ v 0 = 1 by rw [h 0 (by omega)]⟩
  | not φ ih => exact fun n => (ih n).imp fun m a e v h => not_congr (a e v h)
  | and φ ψ ih ih' =>
    intro n
    obtain ⟨m, a⟩ := ih n
    obtain ⟨m', b⟩ := ih' n
    exact ⟨m + m', fun e v h => and_congr (a e v fun i l => h i (by omega)) (b e v fun i l => h i (by omega))⟩
  | ex φ ih => exact fun n => (ih n).imp fun m a e v h => exists_congr fun e' => a _ _ (interleave_congr h fun _ _ => rfl)
  | all φ ih =>
    intro n
    choose m a using ih
    exact ⟨(Finset.range n.unpair.2).sup fun j => m (Nat.pair n.unpair.1 j), fun e v h => forall₂_congr fun j l => a _ e v fun i u =>
      h i (u.trans_le (Finset.le_sup (f := fun j => m (Nat.pair n.unpair.1 j)) (Finset.mem_range.2 l)))⟩
  | multi_poly_index_map f r hf hr φ ih =>
    intro n
    obtain ⟨m, a⟩ := ih (f n)
    exact ⟨(Finset.range m).sup (r n) + 1, fun e v h => a _ _ fun i l => h _ (Nat.lt_succ_of_le (Finset.le_sup (f := r n) (Finset.mem_range.2 l)))⟩

theorem representation_interleave_commutes (rep : primitive_recursive_and_order_axioms) : set_indicator_representation fun M : noetherian_condition => ∀ e e', family_restrict_to_inl M (I M e e') = interleave_sequences_arithmetical_definability (family_restrict_to_inl M e) (family_restrict_to_inl M e') := by
  have s : set_indicator_representation fun M : noetherian_condition => ∀ e e' x, A M (I M e e') (N M (fun a _ => 2 * a) x x) = A M e x ∧ A M (I M e e') (N M (fun a _ => 2 * a + 1) x x) = A M e' x :=
    (ev (L := analytic_chart_data_structure) ((formula_in_context.eq (Γ := [sort_tag.n, sort_tag.e, sort_tag.e]) (action_e_n_k_definable (binary_op_e_definable term_third_head term_tail_head) (binary_op_n_definable (fun a _ => 2 * a) val_zero_is_zero_valuation_transfer_and_valuation_properties val_zero_is_zero_valuation_transfer_and_valuation_properties)) (action_e_n_k_definable term_third_head val_zero_is_zero_valuation_transfer_and_valuation_properties)).and
      (formula_in_context.eq (action_e_n_k_definable (binary_op_e_definable term_third_head term_tail_head) (binary_op_n_definable (fun a _ => 2 * a + 1) val_zero_is_zero_valuation_transfer_and_valuation_properties val_zero_is_zero_valuation_transfer_and_valuation_properties)) (action_e_n_k_definable term_tail_head val_zero_is_zero_valuation_transfer_and_valuation_properties))).all.all.all fun (e e' : E) (x : ℕ) => ⟨interleave_even_index_primitive_recursive_representability e e' x, interleave_odd_index_primitive_recursive_representability e e' x⟩).mono fun _ u => u
  refine (s.holds_for_and ((rep.1 _ poly_q_is).holds_for_and (rep.1 _ primrec2_double_plus_one))).mono fun M h e e' => funext fun i => ?_
  obtain ⟨j, rfl | rfl⟩ := Nat.even_or_odd' i
  · rw [interleave_even_index_primitive_recursive_representability]
    exact (congrArg (A M (I M e e')) (h.2.1 j j)).symm.trans (h.1 e e' _).1
  · rw [interleave_odd_index_primitive_recursive_representability]
    exact (congrArg (A M (I M e e')) (h.2.2 j j)).symm.trans (h.1 e e' _).2

theorem mvPolynomial_eval_eta (rep : primitive_recursive_and_order_axioms) {r : ℕ → ℕ → ℕ} (hr : Primrec₂ r) : set_indicator_representation fun M : noetherian_condition => ∀ a e, family_restrict_to_inl M (S M r (valuation_subring_not_mem_iff M a) e) = fun i => family_restrict_to_inl M e (r a i) := by
  have s : set_indicator_representation fun M : noetherian_condition => ∀ x e y, A M (S M r x e) y = A M e (N M r x y) :=
    (ev (L := analytic_chart_data_structure) (formula_in_context.eq (Γ := [sort_tag.n, sort_tag.e, sort_tag.n]) (action_e_n_k_definable (tsum_power_series r term_third_head term_tail_head) val_zero_is_zero_valuation_transfer_and_valuation_properties) (action_e_n_k_definable term_tail_head (binary_op_n_definable r term_third_head val_zero_is_zero_valuation_transfer_and_valuation_properties))).all.all.all fun _ _ _ => rfl).mono fun _ u => u
  exact (s.holds_for_and (rep.1 r hr)).mono fun M h a e => funext fun i => (h.1 _ e _).trans (congrArg (A M e) (h.2 a i))

theorem main_implication_instance_primitive_recursive_representability : main_implication_arithmetical_definability := by
  intro rep subfield_gen φ
  induction φ with
  | add =>
    exact (rel_iff_char_equiv .add (formula_in_context.eq (bounded_degree_condition_witness_weighted_valuation.ap (c := sort_tag.k) (fun x y : ℂ => x + y) (action_e_n_k_definable val_zero_is_zero_valuation_transfer_and_valuation_properties constant_bound_in_T) (action_e_n_k_definable val_zero_is_zero_valuation_transfer_and_valuation_properties analytic_one)) (action_e_n_k_definable val_zero_is_zero_valuation_transfer_and_valuation_properties two_nat_definable)) fun _ _ => Iff.rfl).mono fun M h F f a e =>
      (h _ e).trans (Eq.congr_left (f.1 (family_restrict_to_inl M e 0) (family_restrict_to_inl M e 1)).symm)
  | mul =>
    exact (rel_iff_char_equiv .mul (formula_in_context.eq (bounded_degree_condition_witness_weighted_valuation.ap (c := sort_tag.k) (fun x y : ℂ => x * y) (action_e_n_k_definable val_zero_is_zero_valuation_transfer_and_valuation_properties constant_bound_in_T) (action_e_n_k_definable val_zero_is_zero_valuation_transfer_and_valuation_properties analytic_one)) (action_e_n_k_definable val_zero_is_zero_valuation_transfer_and_valuation_properties two_nat_definable)) fun _ _ => Iff.rfl).mono fun M h F f a e =>
      (h _ e).trans (Eq.congr_left (f.2.1 (family_restrict_to_inl M e 0) (family_restrict_to_inl M e 1)).symm)
  | one => exact (rel_iff_char_equiv .one (formula_in_context.eq (action_e_n_k_definable val_zero_is_zero_valuation_transfer_and_valuation_properties constant_bound_in_T) (bounded_degree_condition_witness_weighted_valuation.bound_card_product_function_space _ sort_tag.k (1 : ℂ))) fun _ _ => Iff.rfl).mono fun M h F f a e => (h _ e).trans (Eq.congr_right f.2.2.symm)
  | not φ ih => exact ((rel_iff_char_equiv φ.not (formula_in_context.not (rel_n_e_definable φ term_tail_head val_zero_is_zero_valuation_transfer_and_valuation_properties)) fun _ _ => Iff.rfl).holds_for_and ih).mono fun M h F f a e => (h.1 _ e).trans (not_congr (h.2 F f a e))
  | and φ ψ ih ih' =>
    exact ((rel_iff_char_equiv (φ.and ψ) (formula_in_context.and (rel_n_e_definable φ term_tail_head val_zero_is_zero_valuation_transfer_and_valuation_properties) (rel_n_e_definable ψ term_tail_head val_zero_is_zero_valuation_transfer_and_valuation_properties)) fun _ _ => Iff.rfl).holds_for_and (ih.holds_for_and ih')).mono fun M h F f a e =>
      (h.1 _ e).trans (and_congr (h.2.1 F f a e) (h.2.2 F f a e))
  | ex φ ih =>
    refine ((rel_iff_char_equiv φ.ex (representable_exists_witness (s := sort_tag.e) (rel_n_e_definable φ term_third_head (binary_op_e_definable term_tail_head val_zero_is_zero_valuation_transfer_and_valuation_properties))) fun _ _ => Iff.rfl).holds_for_and (ih.holds_for_and ((representation_interleave_commutes rep).holds_for_and subfield_gen))).mono fun M h F f a e => (h.1 _ e).trans ?_
    obtain ⟨m, hm⟩ := @fin _ F φ a
    have k : ∀ e', R M φ (valuation_subring_not_mem_iff M a) (I M e e') ↔ @tangent_space_structure.truncation_cone_approximation _ F φ a (interleave_sequences_arithmetical_definability (family_restrict_to_inl M e) (family_restrict_to_inl M e')) := fun e' => by
      rw [← h.2.2.1 e e']
      exact h.2.1 F f a _
    refine ⟨fun ⟨e', u⟩ => ⟨_, (k e').1 u⟩, fun ⟨v, u⟩ => ?_⟩
    obtain ⟨e', he⟩ := h.2.2.2.2 v m
    exact ⟨e', (k e').2 ((hm _ _ (interleave_congr (fun _ _ => rfl) he)).2 u)⟩
  | all φ ih =>
    refine ((rel_iff_char_equiv φ.all (formula_in_context.all (s := sort_tag.n) (representable_imp (formula_in_context.range_x_subset_elim_x_y (a := sort_tag.n) (b := sort_tag.n) (fun x y : ℕ => x < y) val_zero_is_zero_valuation_transfer_and_valuation_properties (binary_op_n_definable (fun a _ => a.unpair.2) term_third_head term_third_head))
      (rel_n_e_definable φ (binary_op_n_definable (fun a i => Nat.pair a.unpair.1 i) term_third_head val_zero_is_zero_valuation_transfer_and_valuation_properties) term_tail_head))) fun _ _ => Iff.rfl).holds_for_and (ih.holds_for_and (rep.2.holds_for_and ((rep.1 _ main_composite_result_height_bounds).holds_for_and (rep.1 _ primrec2_pair_fst))))).mono
        fun M h F f a e => (h.1 _ e).trans ?_
    have l : ∀ y, M.range_x_subset_elim_x_y (a := .n) (b := .n) (fun x y : ℕ => x < y) y (N M (fun a _ => a.unpair.2) (valuation_subring_not_mem_iff M a) (valuation_subring_not_mem_iff M a)) ↔ ∃ i < a.unpair.2, y = valuation_subring_not_mem_iff M i := fun y =>
      (iff_of_eq (congrArg (M.range_x_subset_elim_x_y (a := .n) (b := .n) (fun x y : ℕ => x < y) y) (h.2.2.2.1 a a))).trans (h.2.2.1 y _)
    have k : ∀ i, R M φ (N M (fun a i => Nat.pair a.unpair.1 i) (valuation_subring_not_mem_iff M a) (valuation_subring_not_mem_iff M i)) e ↔ @tangent_space_structure.truncation_cone_approximation _ F φ (Nat.pair a.unpair.1 i) (family_restrict_to_inl M e) := fun i =>
      (iff_of_eq (congrArg (fun x => R M φ x e) (h.2.2.2.2 a i))).trans (h.2.1 F f _ e)
    refine ⟨fun u i b => (k i).1 (u _ ((l _).2 ⟨i, b, rfl⟩)), fun u y b => ?_⟩
    obtain ⟨i, c, rfl⟩ := (l y).1 b
    exact (k i).2 (u i c)
  | multi_poly_index_map g r hg hr φ ih =>
    refine ((rel_iff_char_equiv (.multi_poly_index_map g r hg hr φ) (rel_n_e_definable φ (binary_op_n_definable (fun a _ => g a) term_tail_head term_tail_head) (tsum_power_series r term_tail_head val_zero_is_zero_valuation_transfer_and_valuation_properties)) fun _ _ => Iff.rfl).holds_for_and (ih.holds_for_and ((mvPolynomial_eval_eta rep hr).holds_for_and (rep.1 _ (primrec2_const_second hg))))).mono
      fun M h F f a e => (h.1 _ e).trans ?_
    exact (iff_of_eq (congrArg (fun x => R M φ x (S M r (valuation_subring_not_mem_iff M a) e)) (h.2.2.2 a a))).trans ((h.2.1 F f _ _).trans
      (iff_of_eq (congrArg (@tangent_space_structure.truncation_cone_approximation _ F φ (g a)) (h.2.2.1 a e))))
end arithmetical_definability.primitive_recursive_representability
