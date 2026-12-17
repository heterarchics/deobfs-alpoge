module
public import Proofs.sparse_poly_ops
public import Proofs.primitive_recursive_int

@[expose] public section

namespace bounded_height_framework_2.gaussian_theta_transformations

variable {α β : Type} [Primcodable α] [Primcodable β]

@[fun_prop] private theorem computable_list_take {f : α → List β} {n : α → ℕ} (hf : Computable f)
    (hn : Computable n) : Computable fun a => (f a).take (n a) :=
  Primrec.list_take.to_comp.comp hn hf

@[fun_prop] private theorem computable_beq [BEq β] [LawfulBEq β] {f g : α → β}
    (hf : Computable f) (hg : Computable g) : Computable fun a => f a == g a := by
  classical
  exact (computable_function_closure_2.computable_if_computable_function_closure_5 (computable_function_closure_2.computable_pred_eq_computable_function_closure_5 hf hg) (Computable.const true) (Computable.const false)).of_eq
    fun a => by
    by_cases h : f a = g a <;> simp [h]

@[fun_prop] private theorem computable_bool_and {f g : α → Bool} (hf : Computable f)
    (hg : Computable g) : Computable fun a => f a && g a :=
  Primrec.and.to_comp.comp hf hg

@[fun_prop] private theorem computable_bool_or {f g : α → Bool} (hf : Computable f)
    (hg : Computable g) : Computable fun a => f a || g a :=
  Primrec.or.to_comp.comp hf hg

@[fun_prop] private theorem computable_bool_not {f : α → Bool} (hf : Computable f) :
    Computable fun a => !f a :=
  Primrec.not.to_comp.comp hf

@[fun_prop] private theorem computable_list_all_gaussian_theta_transformations {f : α → List β} {h : α → β → Bool}
    (hf : Computable f) (hh : Computable fun x : α × β => h x.1 x.2) :
    Computable fun a => (f a).all (h a) :=
  (computable_function_closure_2.foldr hf (h := fun a b r => h a b && r) (s := fun _ => true) (by fun_prop)
    (by fun_prop)).of_eq fun a => by induction f a <;> simp [*]

@[fun_prop] private theorem computable_list_contains {f : α → List ℕ} {x : α → ℕ}
    (hf : Computable f) (hx : Computable x) : Computable fun a => (f a).contains (x a) :=
  (computable_function_closure_2.foldr hf (h := fun a b r => (x a == b) || r) (s := fun _ => false) (by fun_prop)
    (by fun_prop)).of_eq fun a => by
    induction f a with
    | nil => rfl
    | cons b l ih => rw [List.foldr_cons, ih]; simp [Bool.beq_eq_decide_eq]

@[fun_prop] private theorem computable_ite_on_nat_eq {i j : α → ℕ} {f g : α → β} (hi : Computable i)
    (hj : Computable j) (hf : Computable f) (hg : Computable g) :
    Computable fun a => if i a = j a then f a else g a :=
  computable_function_closure_2.computable_if_computable_function_closure_5 (computable_function_closure_2.computable_pred_eq_computable_function_closure_5 hi hj) hf hg

@[fun_prop] private theorem computable_add_gaussian_theta_transformations_4 {f g : α → sparse_poly_ops} (hf : Computable f)
    (hg : Computable g) : Computable fun a => sparse_poly_ops.add (f a) (g a) :=
  Computable.list_append.comp hf hg

@[fun_prop] private theorem computable_neg_gaussian_theta_transformations {f : α → sparse_poly_ops} (hf : Computable f) :
    Computable fun a => sparse_poly_ops.int_neg_primrec (f a) := by
  unfold sparse_poly_ops.int_neg_primrec; fun_prop

@[fun_prop] private theorem computable_add_list {f g : α → List ℕ} (hf : Computable f)
    (hg : Computable g) : Computable fun a => sparse_poly_ops.sparse_poly_add_exponents (f a) (g a) := by
  unfold sparse_poly_ops.sparse_poly_add_exponents; fun_prop

@[fun_prop] private theorem computable_mul_gaussian_theta_transformations_4 {f g : α → sparse_poly_ops} (hf : Computable f)
    (hg : Computable g) : Computable fun a => sparse_poly_ops.mul (f a) (g a) := by
  unfold sparse_poly_ops.mul; fun_prop

@[fun_prop] private theorem computable_const_gaussian_theta_transformations {f : α → ℤ} (hf : Computable f) :
    Computable fun a => sparse_poly_ops.const (f a) := by
  unfold sparse_poly_ops.const; fun_prop

private theorem pow_eq_iterate_mul (p : sparse_poly_ops) (k : ℕ) :
    sparse_poly_ops.pow p k = (sparse_poly_ops.mul p)^[k] (sparse_poly_ops.const 1) := by
  induction k with
  | zero => rfl
  | succ k ih => rw [Function.iterate_succ_apply', ← ih]; rfl

@[fun_prop] private theorem computable_pow_gaussian_theta_transformations_4 {f : α → sparse_poly_ops} {k : α → ℕ} (hf : Computable f)
    (hk : Computable k) : Computable fun a => sparse_poly_ops.pow (f a) (k a) :=
  (computable_function_closure_2.iterate (h := fun a => sparse_poly_ops.mul (f a)) (by fun_prop) hk
    (computable_const_gaussian_theta_transformations (Computable.const 1))).of_eq fun a => (pow_eq_iterate_mul _ _).symm

@[fun_prop] private theorem computable_val {f : α → ℕ} (hf : Computable f) :
    Computable fun a => sparse_poly_ops.G_base_variable (f a) := by
  unfold sparse_poly_ops.G_base_variable; fun_prop

@[fun_prop] private theorem computable_coeff {i : α → ℕ} {f : α → sparse_poly_ops} (hi : Computable i)
    (hf : Computable f) : Computable fun a => sparse_poly_ops.sparse_poly_formal_derivative (i a) (f a) := by
  unfold sparse_poly_ops.sparse_poly_formal_derivative; fun_prop

@[fun_prop] private theorem computable_trunc {n : α → ℕ} {f : α → sparse_poly_ops} (hn : Computable n)
    (hf : Computable f) : Computable fun a => sparse_poly_ops.trunc (n a) (f a) := by
  unfold sparse_poly_ops.trunc; fun_prop

@[fun_prop] private theorem computable_of_pair_list {f : α → List (sparse_poly_ops × sparse_poly_ops)}
    (hf : Computable f) : Computable fun a => sparse_poly_ops.sparse_poly_sum_products (f a) := by
  unfold sparse_poly_ops.sparse_poly_sum_products; fun_prop

@[fun_prop] private theorem computable_of_int_list {f : α → List ℤ} (hf : Computable f) :
    Computable fun a => sparse_poly_ops.unit_vector_list (f a) := by
  unfold sparse_poly_ops.unit_vector_list; fun_prop

@[fun_prop] private theorem computable_three_arg_op {n : α → ℕ} {l : α → List ℤ}
    {f : α → sparse_poly_ops} (hn : Computable n) (hl : Computable l) (hf : Computable f) :
    Computable fun a => sparse_poly_ops.expand_truncated (n a) (l a) (f a) := by
  unfold sparse_poly_ops.expand_truncated; fun_prop

@[fun_prop] private theorem computable_expansion_op {n : α → ℕ} {f : α → sparse_poly_ops} {e : α → List ℕ}
    (hn : Computable n) (hf : Computable f) (he : Computable e) :
    Computable fun a => sparse_poly_ops.evaluate_at (n a) (f a) (e a) := by
  unfold sparse_poly_ops.evaluate_at; fun_prop

@[fun_prop] private theorem computable_two_padic_op {n : α → ℕ} {f g : α → sparse_poly_ops} (hn : Computable n)
    (hf : Computable f) (hg : Computable g) :
    Computable fun a => sparse_poly_ops.equal_on_prefix (n a) (f a) (g a) := by
  unfold sparse_poly_ops.equal_on_prefix; fun_prop

@[fun_prop] private theorem computable_with_termination {n : α → ℕ} {ok : α → ℕ → Bool}
    {f : α → sparse_poly_ops} (hn : Computable n) (h_theta_param : Computable fun x : α × ℕ => ok x.1 x.2)
    (hf : Computable f) : Computable fun a => sparse_poly_ops.supported_on (n a) (ok a) (f a) := by
  unfold sparse_poly_ops.supported_on; fun_prop

@[fun_prop] private theorem computability_of_pair_functions {n : α → ℕ} {f : α → sparse_poly_ops} (hn : Computable n)
    (hf : Computable f) : Computable fun a => sparse_poly_ops.size (n a) (f a) := by
  unfold sparse_poly_ops.size; fun_prop

theorem zmodq_polynomial_computability : polynomial_computability :=
  ⟨computable_add_gaussian_theta_transformations_4 Computable.fst Computable.snd, computable_neg_gaussian_theta_transformations Computable.id,
    computable_mul_gaussian_theta_transformations_4 Computable.fst Computable.snd, computable_pow_gaussian_theta_transformations_4 Computable.fst Computable.snd,
    computable_const_gaussian_theta_transformations Computable.id, computable_val Computable.id,
    computable_coeff Computable.fst Computable.snd, computable_trunc Computable.fst Computable.snd,
    computable_of_pair_list Computable.id, by fun_prop, by fun_prop, by fun_prop,
    computability_of_pair_functions Computable.fst Computable.snd⟩

end bounded_height_framework_2.gaussian_theta_transformations

