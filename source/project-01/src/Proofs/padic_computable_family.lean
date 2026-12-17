import Proofs.empty_module_29
import Proofs.primitive_root_unity
import Proofs.quadratic_fourier_lattice
import Proofs.twisted_pair_action
import Proofs.padic_unit_norm
import Proofs.padic_norm_integral_element
import Proofs.finite_aut_orbit_range
import Proofs.valuation_subring_surjective
import Proofs.hilbert_degree_inequality
import Proofs.lift_exponential_property
import Proofs.theta_kernel_existence
import Proofs.arith_godel_encoding
import Proofs.computable_function_closure

namespace galois_stabilizer_arithmetic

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

theorem mul (h : computably_representable F) (h' : computably_representable G) : computably_representable fun a p _ v => F a p v * G a p v := by
  obtain ⟨t, ht, h⟩ := h
  obtain ⟨s, hs, h'⟩ := h'
  exact ⟨fun a => .mul (t a) (s a), prime_ideal_containment_set.computable_pair_computable_function_closure_2 (Computable.const 3) (prime_ideal_containment_set.computable_pair_computable_function_closure_2 ht hs),
    fun a p _ v => by simp only [h, h', expr_x.eval]⟩

theorem zero_2 : computably_representable fun (_ : A) p _ _ => (0 : PadicAlgCl p) :=
  (padic_alg_cl_nat_cast (Computable.const 0)).computable_rep_preserved_under_eq fun _ _ _ _ => Nat.cast_zero

theorem one_2 : computably_representable fun (_ : A) p _ _ => (1 : PadicAlgCl p) :=
  (padic_alg_cl_nat_cast (Computable.const 1)).computable_rep_preserved_under_eq fun _ _ _ _ => Nat.cast_one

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

theorem eq (h : computably_representable F) (h' : computably_representable G) : arith_formula_definable fun a p _ v => F a p v = G a p v := by
  obtain ⟨t, ht, h⟩ := h
  obtain ⟨s, hs, h'⟩ := h'
  exact ⟨fun a => .eq (t a) (s a), prime_ideal_containment_set.computable_pair_computable_function_closure_2 (Computable.const 0) (prime_ideal_containment_set.computable_pair_computable_function_closure_2 ht hs),
    fun a p _ v => by simp only [h, h', arith_formula.truncation_cone_approximation]⟩

end computably_representable

end galois_stabilizer_arithmetic
