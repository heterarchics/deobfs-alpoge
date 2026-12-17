import Proofs.galois_stabilizer_godel

namespace number_field_discriminant_height_bounds.valuation_subring_extension_properties

abbrev function_type_abbrev (A : Type) := A → ∀ (Ω : Type) [Field Ω], (ℕ → Ω) → Ω

abbrev predicate_type_abbrev (A : Type) := A → ∀ (Ω : Type) [Field Ω], Set Ω → Set Ω → (ℕ → Ω) → Prop

variable {A B : Type} [Primcodable A] [Primcodable B]

def bounded_integer_matrix (F : function_type_abbrev A) : Prop :=
  ∃ t : A → expr_x, Computable (fun a => (t a).arith_term_encode) ∧
    ∀ (a : A) (Ω : Type) [Field Ω] (v : ℕ → Ω), F a Ω v = (t a).eval v

namespace bounded_integer_matrix

variable {F G : function_type_abbrev A}

theorem computable_rep_preserved_under_eq (h : bounded_integer_matrix F) (e : ∀ a Ω [Field Ω] v, F a Ω v = G a Ω v) : bounded_integer_matrix G := by
  obtain ⟨t, ht, h⟩ := h
  exact ⟨t, ht, fun a Ω _ v => (e a Ω v).symm.trans (h a Ω v)⟩

theorem comp (h : bounded_integer_matrix F) {g : B → A} (hg : Computable g) : bounded_integer_matrix fun b Ω _ v => F (g b) Ω v := by
  obtain ⟨t, ht, h⟩ := h
  exact ⟨fun b => t (g b), ht.comp hg, fun a Ω _ v => h _ Ω v⟩

theorem G_base_variable {i : A → ℕ} (hi : Computable i) : bounded_integer_matrix fun a _ _ v => v (i a) :=
  ⟨fun a => .var (i a), prime_ideal_containment_set.computable_pair_computable_function_closure_2 (Computable.const 0) hi, fun _ _ _ _ => rfl⟩

theorem padic_alg_cl_nat_cast {i : A → ℕ} (hi : Computable i) : bounded_integer_matrix fun a Ω _ _ => (i a : Ω) :=
  ⟨fun a => .nat (i a), prime_ideal_containment_set.computable_pair_computable_function_closure_2 (Computable.const 1) hi, fun _ _ _ _ => rfl⟩

theorem add (h : bounded_integer_matrix F) (h' : bounded_integer_matrix G) : bounded_integer_matrix fun a Ω _ v => F a Ω v + G a Ω v := by
  obtain ⟨t, ht, h⟩ := h
  obtain ⟨s, hs, h'⟩ := h'
  exact ⟨fun a => .add (t a) (s a), prime_ideal_containment_set.computable_pair_computable_function_closure_2 (Computable.const 2) (prime_ideal_containment_set.computable_pair_computable_function_closure_2 ht hs),
    fun a Ω _ v => by simp only [h, h', expr_x.eval]⟩

theorem mul (h : bounded_integer_matrix F) (h' : bounded_integer_matrix G) : bounded_integer_matrix fun a Ω _ v => F a Ω v * G a Ω v := by
  obtain ⟨t, ht, h⟩ := h
  obtain ⟨s, hs, h'⟩ := h'
  exact ⟨fun a => .mul (t a) (s a), prime_ideal_containment_set.computable_pair_computable_function_closure_2 (Computable.const 3) (prime_ideal_containment_set.computable_pair_computable_function_closure_2 ht hs),
    fun a Ω _ v => by simp only [h, h', expr_x.eval]⟩

theorem int_neg_primrec (h : bounded_integer_matrix F) : bounded_integer_matrix fun a Ω _ v => -F a Ω v := by
  obtain ⟨t, ht, h⟩ := h
  exact ⟨fun a => .neg (t a), prime_ideal_containment_set.computable_pair_computable_function_closure_2 (Computable.const 4) ht,
    fun a Ω _ v => by simp only [h, expr_x.eval]⟩

theorem inv_2 (h : bounded_integer_matrix F) : bounded_integer_matrix fun a Ω _ v => (F a Ω v)⁻¹ := by
  obtain ⟨t, ht, h⟩ := h
  exact ⟨fun a => .inv (t a), prime_ideal_containment_set.computable_pair_computable_function_closure_2 (Computable.const 5) ht,
    fun a Ω _ v => by simp only [h, expr_x.eval]⟩

theorem sub_2 (h : bounded_integer_matrix F) (h' : bounded_integer_matrix G) : bounded_integer_matrix fun a Ω _ v => F a Ω v - G a Ω v :=
  (h.add h'.int_neg_primrec).computable_rep_preserved_under_eq fun _ _ _ _ => (sub_eq_add_neg _ _).symm

theorem map_div_2 (h : bounded_integer_matrix F) (h' : bounded_integer_matrix G) : bounded_integer_matrix fun a Ω _ v => F a Ω v / G a Ω v :=
  (h.mul h'.inv_2).computable_rep_preserved_under_eq fun _ _ _ _ => (div_eq_mul_inv _ _).symm

theorem zero_2 : bounded_integer_matrix fun (_ : A) Ω _ _ => (0 : Ω) :=
  (padic_alg_cl_nat_cast (Computable.const 0)).computable_rep_preserved_under_eq fun _ _ _ _ => Nat.cast_zero

theorem one_2 : bounded_integer_matrix fun (_ : A) Ω _ _ => (1 : Ω) :=
  (padic_alg_cl_nat_cast (Computable.const 1)).computable_rep_preserved_under_eq fun _ _ _ _ => Nat.cast_one

theorem padic_alg_cl_list_sum {F : function_type_abbrev (A × B)} (h : bounded_integer_matrix F) {l : A → List B} (hl : Computable l) :
    bounded_integer_matrix fun a Ω _ v => ((l a).map fun b => F (a, b) Ω v).sum := by
  obtain ⟨t, ht, h⟩ := h
  refine ⟨fun a => (l a).foldr (fun b s => .add (t (a, b)) s) (.nat 0),
    (prime_ideal_containment_set.foldr hl (h := fun a b s => Nat.pair 2 (Nat.pair (t (a, b)).arith_term_encode s))
      (s := fun _ => (expr_x.nat 0).arith_term_encode)
      (prime_ideal_containment_set.computable_pair_computable_function_closure_2 (Computable.const 2) (prime_ideal_containment_set.computable_pair_computable_function_closure_2
        (ht.comp (Computable.fst.pair (prime_ideal_containment_set.computable_fst_computable_function_closure_5 Computable.snd))) (prime_ideal_containment_set.snd Computable.snd)))
      (Computable.const _)).of_eq fun a => ?_, fun a Ω _ v => ?_⟩
  · beta_reduce
    induction l a with
    | nil => rfl
    | cons b l ih => rw [List.foldr_cons, ih]; rfl
  · beta_reduce
    induction l a with
    | nil => simp [expr_x.eval]
    | cons b l ih => rw [List.map_cons, List.sum_cons, ih, h]; rfl

theorem list_prod_x {F : function_type_abbrev (A × B)} (h : bounded_integer_matrix F) {l : A → List B} (hl : Computable l) :
    bounded_integer_matrix fun a Ω _ v => ((l a).map fun b => F (a, b) Ω v).prod := by
  obtain ⟨t, ht, h⟩ := h
  refine ⟨fun a => (l a).foldr (fun b s => .mul (t (a, b)) s) (.nat 1),
    (prime_ideal_containment_set.foldr hl (h := fun a b s => Nat.pair 3 (Nat.pair (t (a, b)).arith_term_encode s))
      (s := fun _ => (expr_x.nat 1).arith_term_encode)
      (prime_ideal_containment_set.computable_pair_computable_function_closure_2 (Computable.const 3) (prime_ideal_containment_set.computable_pair_computable_function_closure_2
        (ht.comp (Computable.fst.pair (prime_ideal_containment_set.computable_fst_computable_function_closure_5 Computable.snd))) (prime_ideal_containment_set.snd Computable.snd)))
      (Computable.const _)).of_eq fun a => ?_, fun a Ω _ v => ?_⟩
  · beta_reduce
    induction l a with
    | nil => rfl
    | cons b l ih => rw [List.foldr_cons, ih]; rfl
  · beta_reduce
    induction l a with
    | nil => simp [expr_x.eval]
    | cons b l ih => rw [List.map_cons, List.prod_cons, ih, h]; rfl

theorem pow (h : bounded_integer_matrix F) {n : A → ℕ} (hn : Computable n) : bounded_integer_matrix fun a Ω _ v => F a Ω v ^ n a :=
  (list_prod_x (h.comp (Computable.fst (β := ℕ))) (prime_ideal_containment_set.computable_list_range_computable_function_closure_5 hn)).computable_rep_preserved_under_eq fun _ _ _ _ => by simp

theorem finsum_x {F : A → function_type_abbrev ℕ} {n : A → ℕ} (hn : Computable n)
    (h : bounded_integer_matrix fun (x : A × ℕ) Ω _ v => F x.1 x.2 Ω v) :
    bounded_integer_matrix fun a Ω _ v => ∑ i ∈ Finset.range (n a), F a i Ω v :=
  (padic_alg_cl_list_sum h (prime_ideal_containment_set.computable_list_range_computable_function_closure_5 hn)).computable_rep_preserved_under_eq fun _ _ _ _ => rfl

theorem fintype_sum {ι : Type} [Fintype ι] {F : ι → function_type_abbrev A} (h : ∀ i, bounded_integer_matrix (F i)) :
    bounded_integer_matrix fun a Ω _ v => ∑ i, F i a Ω v := by
  classical
  suffices ∀ s : Finset ι, bounded_integer_matrix fun a Ω _ v => ∑ i ∈ s, F i a Ω v from this _
  intro s
  induction s using Finset.induction_on with
  | empty => exact zero_2
  | insert i s hi ih => exact ((h i).add ih).computable_rep_preserved_under_eq fun _ _ _ _ => by rw [Finset.sum_insert hi]

end bounded_integer_matrix

def inductive_step_property_height_bounds (R : predicate_type_abbrev A) : Prop :=
  ∃ φ : A → arith_formula, Computable (fun a => (φ a).arith_term_encode) ∧
    ∀ (a : A) (Ω : Type) [Field Ω] (P O : Set Ω) (v : ℕ → Ω), R a Ω P O v ↔ (φ a).representable P O v

namespace inductive_step_property_height_bounds

variable {F G : function_type_abbrev A} {R S : predicate_type_abbrev A}

theorem primcodable_congr_number_field_discriminant_height_bounds (h : inductive_step_property_height_bounds R) (e : ∀ a Ω [Field Ω] P O v, R a Ω P O v ↔ S a Ω P O v) : inductive_step_property_height_bounds S := by
  obtain ⟨φ, hφ, h⟩ := h
  exact ⟨φ, hφ, fun a Ω _ P O v => (e ..).symm.trans (h ..)⟩

theorem eq (h : bounded_integer_matrix F) (h' : bounded_integer_matrix G) : inductive_step_property_height_bounds fun a Ω _ _ _ v => F a Ω v = G a Ω v := by
  obtain ⟨t, ht, h⟩ := h
  obtain ⟨s, hs, h'⟩ := h'
  exact ⟨fun a => .eq (t a) (s a), prime_ideal_containment_set.computable_pair_computable_function_closure_2 (Computable.const 0) (prime_ideal_containment_set.computable_pair_computable_function_closure_2 ht hs),
    fun a Ω _ P O v => by simp only [h, h', arith_formula.representable]⟩

theorem lift_to_extended_index (h : bounded_integer_matrix F) : inductive_step_property_height_bounds fun a Ω _ P _ v => F a Ω v ∈ P := by
  obtain ⟨t, ht, h⟩ := h
  exact ⟨fun a => .base (t a), prime_ideal_containment_set.computable_pair_computable_function_closure_2 (Computable.const 1) ht,
    fun a Ω _ P O v => by simp only [h, arith_formula.representable]⟩

theorem int (h : bounded_integer_matrix F) : inductive_step_property_height_bounds fun a Ω _ _ O v => F a Ω v ∈ O := by
  obtain ⟨t, ht, h⟩ := h
  exact ⟨fun a => .int (t a), prime_ideal_containment_set.computable_pair_computable_function_closure_2 (Computable.const 2) ht,
    fun a Ω _ P O v => by simp only [h, arith_formula.representable]⟩

theorem holds_for_neg (h : inductive_step_property_height_bounds R) : inductive_step_property_height_bounds fun a Ω _ P O v => ¬ R a Ω P O v := by
  obtain ⟨φ, hφ, h⟩ := h
  exact ⟨fun a => .not (φ a), prime_ideal_containment_set.computable_pair_computable_function_closure_2 (Computable.const 3) hφ,
    fun a Ω _ P O v => by simp only [h, arith_formula.representable]⟩

theorem holds_for_and (h : inductive_step_property_height_bounds R) (h' : inductive_step_property_height_bounds S) : inductive_step_property_height_bounds fun a Ω _ P O v => R a Ω P O v ∧ S a Ω P O v := by
  obtain ⟨φ, hφ, h⟩ := h
  obtain ⟨ψ, hψ, h'⟩ := h'
  exact ⟨fun a => .and (φ a) (ψ a), prime_ideal_containment_set.computable_pair_computable_function_closure_2 (Computable.const 4) (prime_ideal_containment_set.computable_pair_computable_function_closure_2 hφ hψ),
    fun a Ω _ P O v => by simp only [h, h', arith_formula.representable]⟩

theorem or_2 (h : inductive_step_property_height_bounds R) (h' : inductive_step_property_height_bounds S) : inductive_step_property_height_bounds fun a Ω _ P O v => R a Ω P O v ∨ S a Ω P O v :=
  (h.holds_for_neg.holds_for_and h'.holds_for_neg).holds_for_neg.primcodable_congr_number_field_discriminant_height_bounds fun _ _ _ _ _ _ => by tauto

theorem holds_for_imp (h : inductive_step_property_height_bounds R) (h' : inductive_step_property_height_bounds S) : inductive_step_property_height_bounds fun a Ω _ P O v => R a Ω P O v → S a Ω P O v :=
  (h.holds_for_and h'.holds_for_neg).holds_for_neg.primcodable_congr_number_field_discriminant_height_bounds fun _ _ _ _ _ _ => by tauto

theorem ex {R : A → ∀ (Ω : Type) [Field Ω], Set Ω → Set Ω → Ω → (ℕ → Ω) → Prop}
    (h : inductive_step_property_height_bounds fun a Ω _ P O v => R a Ω P O (v 0) fun i => v (i + 1)) :
    inductive_step_property_height_bounds fun a Ω _ P O v => ∃ x, R a Ω P O x v := by
  obtain ⟨φ, h1, h2⟩ := h
  exact ⟨fun a => .ex (φ a), prime_ideal_containment_set.computable_pair_computable_function_closure_2 (prime_ideal_containment_set.const 5) h1,
    fun a Ω _ P O v => exists_congr fun x => h2 a Ω P O fun i => Nat.casesOn i x v⟩

theorem computably_presentable_exists_fin {n : ℕ} {R : A → ∀ (Ω : Type) [Field Ω], Set Ω → Set Ω → (Fin n → Ω) → (ℕ → Ω) → Prop}
    (h : inductive_step_property_height_bounds fun a Ω _ P O v => R a Ω P O (fun i => v i) fun i => v (i + n)) :
    inductive_step_property_height_bounds fun a Ω _ P O v => ∃ x, R a Ω P O x v := by
  induction n with
  | zero =>
    exact h.primcodable_congr_number_field_discriminant_height_bounds fun _ _ _ _ _ _ =>
      ⟨fun k => ⟨_, k⟩, fun ⟨x, k⟩ => by rwa [Subsingleton.elim (fun _ => _) x]⟩
  | succ n ih =>
    refine (ih (R := fun a Ω _ P O y v => ∃ x, R a Ω P O (Fin.cons x y) v)
      (ex (h.primcodable_congr_number_field_discriminant_height_bounds fun a Ω _ P O v => ?_))).primcodable_congr_number_field_discriminant_height_bounds fun _ _ _ _ _ _ =>
        ⟨fun ⟨_, _, k⟩ => ⟨_, k⟩, fun ⟨x, k⟩ => ⟨Fin.tail x, x 0, by rwa [Fin.cons_self_tail]⟩⟩
    rw [← Fin.cons_self_tail fun i : Fin (n + 1) => v i]
    rfl

theorem forall_nat_bounded {R : A → predicate_type_abbrev ℕ} {n : A → ℕ} (hn : Computable n)
    (h : inductive_step_property_height_bounds fun (x : A × ℕ) Ω _ P O v => R x.1 x.2 Ω P O v) :
    inductive_step_property_height_bounds fun a Ω _ P O v => ∀ b < n a, R a b Ω P O v := by
  obtain ⟨φ, hφ, h⟩ := h
  simp only [← List.mem_range]
  refine ⟨fun a => (List.range (n a)).foldr (fun b s => .and (φ (a, b)) s) (.eq (.nat 0) (.nat 0)),
    (prime_ideal_containment_set.foldr (prime_ideal_containment_set.computable_list_range_computable_function_closure_5 hn) (h := fun a b s => Nat.pair 4 (Nat.pair (φ (a, b)).arith_term_encode s))
      (s := fun _ => (arith_formula.eq (.nat 0) (.nat 0)).arith_term_encode)
      (prime_ideal_containment_set.computable_pair_computable_function_closure_2 (Computable.const 4) (prime_ideal_containment_set.computable_pair_computable_function_closure_2
        (hφ.comp (Computable.fst.pair (prime_ideal_containment_set.computable_fst_computable_function_closure_5 Computable.snd))) (prime_ideal_containment_set.snd Computable.snd)))
      (Computable.const _)).of_eq fun a => ?_, fun a Ω _ P O v => ?_⟩
  · beta_reduce
    induction List.range (n a) with
    | nil => rfl
    | cons b l ih => rw [List.foldr_cons, ih]; rfl
  · beta_reduce
    induction List.range (n a) with
    | nil => simp [arith_formula.representable]
    | cons b l ih => rw [List.forall_mem_cons, ih]; exact and_congr_left' (h (a, b) Ω P O v)

theorem exists_nat_bounded {R : A → predicate_type_abbrev ℕ} {n : A → ℕ} (hn : Computable n)
    (h : inductive_step_property_height_bounds fun (x : A × ℕ) Ω _ P O v => R x.1 x.2 Ω P O v) :
    inductive_step_property_height_bounds fun a Ω _ P O v => ∃ b < n a, R a b Ω P O v :=
  (forall_nat_bounded (R := fun a b Ω _ P O v => ¬ R a b Ω P O v) hn h.holds_for_neg).holds_for_neg.primcodable_congr_number_field_discriminant_height_bounds (by simp)

theorem computable_forall_finite {I : Type} [Finite I] {R : I → predicate_type_abbrev A} (h : ∀ i, inductive_step_property_height_bounds (R i)) :
    inductive_step_property_height_bounds fun a Ω _ P O v => ∀ i, R i a Ω P O v := by
  classical
  have := Fintype.ofFinite I
  suffices ∀ s : Finset I, inductive_step_property_height_bounds fun a Ω _ P O v => ∀ i ∈ s, R i a Ω P O v from
    (this Finset.univ).primcodable_congr_number_field_discriminant_height_bounds (by simp)
  intro s
  induction s using Finset.induction_on with
  | empty => exact (eq bounded_integer_matrix.zero_2 bounded_integer_matrix.zero_2).primcodable_congr_number_field_discriminant_height_bounds (by simp)
  | insert i s _ ih => exact ((h i).holds_for_and ih).primcodable_congr_number_field_discriminant_height_bounds (by simp)

end inductive_step_property_height_bounds

macro "gt_implies_trivial_gt" : tactic => `(tactic| repeat' (first
  | ((with_reducible show Computable _); first | with_reducible exact Computable.const _ | fun_prop)
  | ((try dsimp only); with_reducible_and_instances first
    | refine bounded_integer_matrix.G_base_variable ?_
    | refine bounded_integer_matrix.mul ?_ ?_
    | refine bounded_integer_matrix.add ?_ ?_
    | refine bounded_integer_matrix.pow ?_ ?_
    | refine bounded_integer_matrix.map_div_2 ?_ ?_
    | refine bounded_integer_matrix.int_neg_primrec ?_
    | refine bounded_integer_matrix.inv_2 ?_
    | exact bounded_integer_matrix.zero_2
    | exact bounded_integer_matrix.one_2
    | refine bounded_integer_matrix.padic_alg_cl_nat_cast ?_
    | refine bounded_integer_matrix.finsum_x ?_ ?_
    | refine bounded_integer_matrix.fintype_sum fun _ => ?_
    | refine inductive_step_property_height_bounds.holds_for_and ?_ ?_
    | refine inductive_step_property_height_bounds.or_2 ?_ ?_
    | refine inductive_step_property_height_bounds.holds_for_neg ?_
    | refine inductive_step_property_height_bounds.eq ?_ ?_
    | refine inductive_step_property_height_bounds.lift_to_extended_index ?_
    | refine inductive_step_property_height_bounds.int ?_
    | refine inductive_step_property_height_bounds.ex ?_
    | refine inductive_step_property_height_bounds.computably_presentable_exists_fin ?_
    | refine inductive_step_property_height_bounds.holds_for_imp ?_ ?_
    | refine inductive_step_property_height_bounds.forall_nat_bounded ?_ ?_
    | refine inductive_step_property_height_bounds.exists_nat_bounded ?_ ?_
    | refine inductive_step_property_height_bounds.computable_forall_finite fun _ => ?_)))

def p_adic_field_def (a : ℕ × ℕ) (Ω : Type) [Field Ω] (P O : Set Ω) (v : ℕ → Ω) : Prop :=
  (∃ x, x ^ (a.2 + 1) + ∑ i ∈ Finset.range (a.2 + 1), v i * x ^ i = 0) ∧
  (v 0 ∈ P → v 1 ∈ P → v 0 + v 1 ∈ P ∧ v 0 * v 1 ∈ P ∧ -v 0 ∈ P ∧ (v 0)⁻¹ ∈ P ∧
    (v 0 ∈ O ∨ (v 0)⁻¹ ∈ O)) ∧
  (v 0 ∈ O → v 1 ∈ O → v 0 + v 1 ∈ O ∧ v 0 * v 1 ∈ O ∧ -v 0 ∈ O ∧ v 0 ∈ P) ∧
  (1 ∈ O ∧ ((a.2 + 1 : ℕ) : Ω) ≠ 0 ∧ (a.1 : Ω)⁻¹ ∉ O) ∧
  (v 0 ∈ O → ∃ b < a.1, ∃ y ∈ O, v 0 = (b : Ω) + a.1 * y) ∧
  (v 0 ∈ P → ∃ i < a.2 + 1, ∃ y ∈ P, ∃ u ∈ O, (u ≠ 0 ∧ u⁻¹ ∈ O) ∧
    v 0 = u * ((a.1 : Ω) ^ i * y ^ (a.2 + 1))) ∧
  ((∀ i < a.2 + 2, v i ∈ O) → ¬ (v 0 ≠ 0 ∧ (v 0)⁻¹ ∈ O) → (v 1 ≠ 0 ∧ (v 1)⁻¹ ∈ O) →
    ∃ b ∈ P, ¬ (b ≠ 0 ∧ b⁻¹ ∈ O) ∧ ∑ i ∈ Finset.range (a.2 + 2), v i * b ^ i = 0)

theorem periodicity_transfer_across_rings_applied : inductive_step_property_height_bounds p_adic_field_def := by
  unfold p_adic_field_def
  gt_implies_trivial_gt

end number_field_discriminant_height_bounds.valuation_subring_extension_properties
