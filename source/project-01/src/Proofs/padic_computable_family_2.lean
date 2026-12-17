import Proofs.galois_stabilizer_godel

namespace number_field_discriminant_height_bounds

abbrev p_adic_family_predicate (A : Type) := A → ∀ (p : ℕ) [Fact p.Prime], (ℕ → PadicAlgCl p) → Prop

abbrev valuation_class_entropy_decomposition_determinant_2 (A : Type) := A → ∀ (p : ℕ) [Fact p.Prime], (ℕ → PadicAlgCl p) → PadicAlgCl p

theorem expr_x.injective_key_galois_stabilizer_arithmetic_3 : ∀ {a b : expr_x}, a.arith_term_encode = b.arith_term_encode → a = b := by
  intro a
  induction a with
  | var i => intro b h; cases b <;> simp_all [expr_x.arith_term_encode]
  | nat i => intro b h; cases b <;> simp_all [expr_x.arith_term_encode]
  | add a a' ih ih' =>
    intro b h; cases b <;> simp [expr_x.arith_term_encode] at h
    rw [ih h.1, ih' h.2]
  | mul a a' ih ih' =>
    intro b h; cases b <;> simp [expr_x.arith_term_encode] at h
    rw [ih h.1, ih' h.2]
  | neg a ih =>
    intro b h; cases b <;> simp [expr_x.arith_term_encode] at h
    rw [ih h]
  | inv a ih =>
    intro b h; cases b <;> simp [expr_x.arith_term_encode] at h
    rw [ih h]

theorem arith_formula.injective_key_galois_stabilizer_arithmetic_3 : ∀ {a b : arith_formula}, a.arith_term_encode = b.arith_term_encode → a = b := by
  intro a
  induction a with
  | eq a a' =>
    intro b h; cases b <;> simp [arith_formula.arith_term_encode] at h
    rw [expr_x.injective_key_galois_stabilizer_arithmetic_3 h.1, expr_x.injective_key_galois_stabilizer_arithmetic_3 h.2]
  | base a =>
    intro b h; cases b <;> simp [arith_formula.arith_term_encode] at h
    rw [expr_x.injective_key_galois_stabilizer_arithmetic_3 h]
  | int a =>
    intro b h; cases b <;> simp [arith_formula.arith_term_encode] at h
    rw [expr_x.injective_key_galois_stabilizer_arithmetic_3 h]
  | not a ih =>
    intro b h; cases b <;> simp [arith_formula.arith_term_encode] at h
    rw [ih h]
  | and a a' ih ih' =>
    intro b h; cases b <;> simp [arith_formula.arith_term_encode] at h
    rw [ih h.1, ih' h.2]
  | ex a ih =>
    intro b h; cases b <;> simp [arith_formula.arith_term_encode] at h
    rw [ih h]
  | multi_poly_index_map l a ih =>
    intro b h; cases b <;> simp [arith_formula.arith_term_encode] at h
    rw [h.1, ih h.2]

variable {A B : Type} [Primcodable A] [Primcodable B]

def computably_representable (F : valuation_class_entropy_decomposition_determinant_2 A) : Prop :=
  ∃ t : A → expr_x, Computable (fun a => (t a).arith_term_encode) ∧
    ∀ (a : A) (p : ℕ) [Fact p.Prime] (v : ℕ → PadicAlgCl p), F a p v = (t a).eval v

namespace computably_representable

variable {F G : valuation_class_entropy_decomposition_determinant_2 A}

theorem computable_rep_preserved_under_eq (h : computably_representable F) (e : ∀ a p [Fact p.Prime] v, F a p v = G a p v) : computably_representable G := by
  obtain ⟨t, ht, h⟩ := h
  exact ⟨t, ht, fun a p _ v => (e a p v).symm.trans (h a p v)⟩

theorem comp (h : computably_representable F) {g : B → A} (hg : Computable g) : computably_representable fun b p _ v => F (g b) p v := by
  obtain ⟨t, ht, h⟩ := h
  exact ⟨fun b => t (g b), ht.comp hg, fun a p _ v => h _ p v⟩

theorem G_base_variable {i : A → ℕ} (hi : Computable i) : computably_representable fun a _ _ v => v (i a) :=
  ⟨fun a => .var (i a), prime_ideal_containment_set.computable_pair_computable_function_closure_2 (Computable.const 0) hi, fun _ _ _ _ => rfl⟩

theorem padic_alg_cl_nat_cast {i : A → ℕ} (hi : Computable i) : computably_representable fun a p _ _ => (i a : PadicAlgCl p) :=
  ⟨fun a => .nat (i a), prime_ideal_containment_set.computable_pair_computable_function_closure_2 (Computable.const 1) hi, fun _ _ _ _ => rfl⟩

theorem add (h : computably_representable F) (h' : computably_representable G) : computably_representable fun a p _ v => F a p v + G a p v := by
  obtain ⟨t, ht, h⟩ := h
  obtain ⟨s, hs, h'⟩ := h'
  exact ⟨fun a => .add (t a) (s a), prime_ideal_containment_set.computable_pair_computable_function_closure_2 (Computable.const 2) (prime_ideal_containment_set.computable_pair_computable_function_closure_2 ht hs),
    fun a p _ v => by simp only [h, h', expr_x.eval]⟩

theorem mul (h : computably_representable F) (h' : computably_representable G) : computably_representable fun a p _ v => F a p v * G a p v := by
  obtain ⟨t, ht, h⟩ := h
  obtain ⟨s, hs, h'⟩ := h'
  exact ⟨fun a => .mul (t a) (s a), prime_ideal_containment_set.computable_pair_computable_function_closure_2 (Computable.const 3) (prime_ideal_containment_set.computable_pair_computable_function_closure_2 ht hs),
    fun a p _ v => by simp only [h, h', expr_x.eval]⟩

theorem int_neg_primrec (h : computably_representable F) : computably_representable fun a p _ v => -F a p v := by
  obtain ⟨t, ht, h⟩ := h
  exact ⟨fun a => .neg (t a), prime_ideal_containment_set.computable_pair_computable_function_closure_2 (Computable.const 4) ht,
    fun a p _ v => by simp only [h, expr_x.eval]⟩

theorem inv_2 (h : computably_representable F) : computably_representable fun a p _ v => (F a p v)⁻¹ := by
  obtain ⟨t, ht, h⟩ := h
  exact ⟨fun a => .inv (t a), prime_ideal_containment_set.computable_pair_computable_function_closure_2 (Computable.const 5) ht,
    fun a p _ v => by simp only [h, expr_x.eval]⟩

theorem sub_2 (h : computably_representable F) (h' : computably_representable G) : computably_representable fun a p _ v => F a p v - G a p v :=
  (h.add h'.int_neg_primrec).computable_rep_preserved_under_eq fun _ _ _ _ => (sub_eq_add_neg _ _).symm

theorem map_div_2 (h : computably_representable F) (h' : computably_representable G) : computably_representable fun a p _ v => F a p v / G a p v :=
  (h.mul h'.inv_2).computable_rep_preserved_under_eq fun _ _ _ _ => (div_eq_mul_inv _ _).symm

theorem zero_2 : computably_representable fun (_ : A) p _ _ => (0 : PadicAlgCl p) :=
  (padic_alg_cl_nat_cast (Computable.const 0)).computable_rep_preserved_under_eq fun _ _ _ _ => Nat.cast_zero

theorem one_2 : computably_representable fun (_ : A) p _ _ => (1 : PadicAlgCl p) :=
  (padic_alg_cl_nat_cast (Computable.const 1)).computable_rep_preserved_under_eq fun _ _ _ _ => Nat.cast_one

theorem computable_of_nat (n : ℕ) [n.AtLeastTwo] : computably_representable fun (_ : A) p _ _ => (OfNat.ofNat n : PadicAlgCl p) :=
  padic_alg_cl_nat_cast (Computable.const n)

theorem int {i : A → ℤ} (hi : Computable i) : computably_representable fun a p _ _ => (i a : PadicAlgCl p) :=
  ((padic_alg_cl_nat_cast (prime_ideal_containment_set.primrec_int_toNat hi)).sub_2 (padic_alg_cl_nat_cast (prime_ideal_containment_set.primrec_int_toNat (prime_ideal_containment_set.computable_int_neg hi)))).computable_rep_preserved_under_eq fun a p _ _ => by
    have := congrArg (Int.cast : ℤ → PadicAlgCl p) (Int.toNat_sub_toNat_neg (i a))
    rwa [Int.cast_sub, Int.cast_natCast, Int.cast_natCast] at this

theorem computable_if_computable_function_closure_5 {q : A → Prop} [DecidablePred q] (hq : ComputablePred q) (h : computably_representable F) (h' : computably_representable G) :
    computably_representable fun a p _ v => if q a then F a p v else G a p v := by
  obtain ⟨t, ht, h⟩ := h
  obtain ⟨s, hs, h'⟩ := h'
  exact ⟨fun a => if q a then t a else s a, (prime_ideal_containment_set.computable_if_computable_function_closure_5 hq ht hs).of_eq fun a => by
    beta_reduce; split_ifs <;> rfl,
    fun a p _ v => by beta_reduce; split_ifs <;> simp only [h, h']⟩

theorem padic_alg_cl_list_sum {F : valuation_class_entropy_decomposition_determinant_2 (A × B)} (h : computably_representable F) {l : A → List B} (hl : Computable l) :
    computably_representable fun a p _ v => ((l a).map fun b => F (a, b) p v).sum := by
  obtain ⟨t, ht, h⟩ := h
  refine ⟨fun a => (l a).foldr (fun b s => .add (t (a, b)) s) (.nat 0),
    (prime_ideal_containment_set.foldr hl (h := fun a b s => Nat.pair 2 (Nat.pair (t (a, b)).arith_term_encode s))
      (s := fun _ => (expr_x.nat 0).arith_term_encode)
      (prime_ideal_containment_set.computable_pair_computable_function_closure_2 (Computable.const 2) (prime_ideal_containment_set.computable_pair_computable_function_closure_2
        (ht.comp (Computable.fst.pair (prime_ideal_containment_set.computable_fst_computable_function_closure_5 Computable.snd))) (prime_ideal_containment_set.snd Computable.snd)))
      (Computable.const _)).of_eq fun a => ?_, fun a p _ v => ?_⟩
  · beta_reduce
    induction l a with
    | nil => rfl
    | cons b l ih => rw [List.foldr_cons, ih]; rfl
  · beta_reduce
    induction l a with
    | nil => simp [expr_x.eval]
    | cons b l ih => rw [List.map_cons, List.sum_cons, ih, h]; rfl

theorem list_prod_x {F : valuation_class_entropy_decomposition_determinant_2 (A × B)} (h : computably_representable F) {l : A → List B} (hl : Computable l) :
    computably_representable fun a p _ v => ((l a).map fun b => F (a, b) p v).prod := by
  obtain ⟨t, ht, h⟩ := h
  refine ⟨fun a => (l a).foldr (fun b s => .mul (t (a, b)) s) (.nat 1),
    (prime_ideal_containment_set.foldr hl (h := fun a b s => Nat.pair 3 (Nat.pair (t (a, b)).arith_term_encode s))
      (s := fun _ => (expr_x.nat 1).arith_term_encode)
      (prime_ideal_containment_set.computable_pair_computable_function_closure_2 (Computable.const 3) (prime_ideal_containment_set.computable_pair_computable_function_closure_2
        (ht.comp (Computable.fst.pair (prime_ideal_containment_set.computable_fst_computable_function_closure_5 Computable.snd))) (prime_ideal_containment_set.snd Computable.snd)))
      (Computable.const _)).of_eq fun a => ?_, fun a p _ v => ?_⟩
  · beta_reduce
    induction l a with
    | nil => rfl
    | cons b l ih => rw [List.foldr_cons, ih]; rfl
  · beta_reduce
    induction l a with
    | nil => simp [expr_x.eval]
    | cons b l ih => rw [List.map_cons, List.prod_cons, ih, h]; rfl

theorem pow (h : computably_representable F) {n : A → ℕ} (hn : Computable n) : computably_representable fun a p _ v => F a p v ^ n a :=
  (list_prod_x (h.comp (Computable.fst (β := ℕ))) (prime_ideal_containment_set.computable_list_range_computable_function_closure_5 hn)).computable_rep_preserved_under_eq fun _ _ _ _ => by simp

theorem finsum_x {F : valuation_class_entropy_decomposition_determinant_2 (A × ℕ)} (h : computably_representable F) {n : A → ℕ} (hn : Computable n) :
    computably_representable fun a p _ v => ∑ i ∈ Finset.range (n a), F (a, i) p v :=
  (padic_alg_cl_list_sum h (prime_ideal_containment_set.computable_list_range_computable_function_closure_5 hn)).computable_rep_preserved_under_eq fun _ _ _ _ => rfl

theorem fintype_sum {ι : Type} [Fintype ι] {F : ι → valuation_class_entropy_decomposition_determinant_2 A} (h : ∀ i, computably_representable (F i)) :
    computably_representable fun a p _ v => ∑ i, F i a p v := by
  classical
  suffices ∀ s : Finset ι, computably_representable fun a p _ v => ∑ i ∈ s, F i a p v from this _
  intro s
  induction s using Finset.induction_on with
  | empty => exact zero_2
  | insert i s hi ih => exact ((h i).add ih).computable_rep_preserved_under_eq fun _ _ _ _ => (Finset.sum_insert hi).symm

theorem fintype_prod_2 {ι : Type} [Fintype ι] {F : ι → valuation_class_entropy_decomposition_determinant_2 A} (h : ∀ i, computably_representable (F i)) :
    computably_representable fun a p _ v => ∏ i, F i a p v := by
  classical
  suffices ∀ s : Finset ι, computably_representable fun a p _ v => ∏ i ∈ s, F i a p v from this _
  intro s
  induction s using Finset.induction_on with
  | empty => exact one_2
  | insert i s hi ih => exact ((h i).mul ih).computable_rep_preserved_under_eq fun _ _ _ _ => (Finset.prod_insert hi).symm

theorem eq (h : computably_representable F) (h' : computably_representable G) : arith_formula_definable fun a p _ v => F a p v = G a p v := by
  obtain ⟨t, ht, h⟩ := h
  obtain ⟨s, hs, h'⟩ := h'
  exact ⟨fun a => .eq (t a) (s a), prime_ideal_containment_set.computable_pair_computable_function_closure_2 (Computable.const 0) (prime_ideal_containment_set.computable_pair_computable_function_closure_2 ht hs),
    fun a p _ v => by simp only [h, h', arith_formula.truncation_cone_approximation]⟩

theorem lift_to_extended_index (h : computably_representable F) :
    arith_formula_definable fun a p _ v => ∃ x : ℚ_[p], algebraMap ℚ_[p] (PadicAlgCl p) x = F a p v := by
  obtain ⟨t, ht, h⟩ := h
  exact ⟨fun a => .base (t a), prime_ideal_containment_set.computable_pair_computable_function_closure_2 (Computable.const 1) ht,
    fun a p _ v => by simp only [h, arith_formula.truncation_cone_approximation]⟩

theorem padic_alg_cl_is_integral_over_z_p (h : computably_representable F) :
    arith_formula_definable fun a p _ v => ∃ x : ℤ_[p], algebraMap ℚ_[p] (PadicAlgCl p) x = F a p v := by
  obtain ⟨t, ht, h⟩ := h
  exact ⟨fun a => .int (t a), prime_ideal_containment_set.computable_pair_computable_function_closure_2 (Computable.const 2) ht,
    fun a p _ v => by simp only [h, arith_formula.truncation_cone_approximation]⟩

end computably_representable

end number_field_discriminant_height_bounds
