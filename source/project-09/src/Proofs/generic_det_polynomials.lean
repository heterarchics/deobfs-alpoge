import Proofs.computable_poly_axioms
import Proofs.primrec_list_operations
import Proofs.computable_fn_closure

noncomputable section

namespace bounded_height_framework.computable_polynomial_axioms_and_schanuel.implication_to_2

open MvPolynomial V.extended_scheme_height_properties
open private neg_mul_signed_nat_list_is_primitive_recursive primrec_mul_kahler_differential_scheme_theory expand_by_count_is_primitive_recursive is_valid_partition_is_primrec from
  Proofs.primrec_list_operations

variable {α : Type} [Primcodable α]

def multiset_nil : signed_nat_list := [(false, [])]

def multiset_map (f : ℕ → ℕ) (c : signed_nat_list) : signed_nat_list := c.map fun m => (m.1, m.2.map f)

def multiset_prod_list (L : List ℕ) (d : ℕ → signed_nat_list) : signed_nat_list := L.foldr (fun i acc => signed_nat_list.mul (d i) acc) multiset_nil

def multiset_bind_mul (c : signed_nat_list) (d : ℕ → signed_nat_list) : signed_nat_list := c.flatMap fun m => signed_nat_list.mul [(m.1, [])] (multiset_prod_list m.2 d)

def nat_pair_increment (i k : ℕ) : ℕ :=
  Nat.pair ((Nat.unpair k).1 + min ((Nat.unpair k).1 + 1 - i) 1) ((Nat.unpair k).2 + 1)

def det_inductive_step (n : ℕ) (c : signed_nat_list) : signed_nat_list :=
  (List.range (n + 1)).flatMap fun i => signed_nat_list.mul [(Nat.bodd i, [Nat.pair i 0])] (multiset_map (nat_pair_increment i) c)

def det_poly_sequence : ℕ → signed_nat_list
  | 0 => multiset_nil
  | n + 1 => det_inductive_step n (det_poly_sequence n)

def generic_matrix_determinant_polynomials_and_computability (n : ℕ) : Matrix (Fin n) (Fin n) (MvPolynomial ℕ ℤ) := Matrix.of fun i j => X (Nat.pair i j)

theorem val_append {R : Type} [CommRing R] (x : ℕ → R) (p q : signed_nat_list) :
    signed_nat_list.val x (p ++ q) = signed_nat_list.val x p + signed_nat_list.val x q := by
  simp [signed_nat_list.val]

theorem val_flatMap {β R : Type} [CommRing R] (x : ℕ → R) (L : List β) (g : β → signed_nat_list) :
    signed_nat_list.val x (L.flatMap g) = (L.map fun b => signed_nat_list.val x (g b)).sum := by
  induction L with
  | nil => simp [signed_nat_list.val]
  | cons b L ih => rw [List.flatMap_cons, val_append, ih, List.map_cons, List.sum_cons]

theorem val_single_term {R : Type} [CommRing R] (x : ℕ → R) (b : Bool) (l : List ℕ) :
    signed_nat_list.val x [(b, l)] = (if b then -1 else 1) * (l.map x).prod := by
  simp [signed_nat_list.val]

theorem valuation_one_height_bound_algebraic_independence {R : Type} [CommRing R] (x : ℕ → R) : signed_nat_list.val x multiset_nil = 1 := by
  simp [multiset_nil, signed_nat_list.val]

theorem val_substitution {R : Type} [CommRing R] (x : ℕ → R) (f : ℕ → ℕ) (c : signed_nat_list) :
    signed_nat_list.val x (multiset_map f c) = signed_nat_list.val (fun i => x (f i)) c := by
  simp [signed_nat_list.val, multiset_map, Function.comp_def]

theorem list_range_sum_eq_finset_sum {M : Type} [AddCommMonoid M] (n : ℕ) (f : ℕ → M) :
    ((List.range n).map f).sum = ∑ i ∈ Finset.range n, f i := by
  induction n with
  | zero => simp
  | succ n ih => simp [List.range_succ, Finset.sum_range_succ, ih]

theorem list_range_prod_eq_finset_prod {M : Type} [CommMonoid M] (n : ℕ) (f : ℕ → M) :
    ((List.range n).map f).prod = ∏ i ∈ Finset.range n, f i := by
  induction n with
  | zero => simp
  | succ n ih => simp [List.range_succ, Finset.prod_range_succ, ih]

theorem neg_one_pow_eq_sign (i : ℕ) : ((-1 : MvPolynomial ℕ ℤ) ^ i) = if Nat.bodd i then -1 else 1 := by
  induction i with
  | zero => simp
  | succ i ih => rw [pow_succ, ih, Nat.bodd_succ]; cases Nat.bodd i <;> simp

theorem succ_above_nat_cast {n : ℕ} (i : Fin (n + 1)) (i' : Fin n) :
    (i.succAbove i' : ℕ) = (i' : ℕ) + min ((i' : ℕ) + 1 - (i : ℕ)) 1 := by
  rcases lt_or_ge (i' : ℕ) i with h | h
  · rw [Fin.succAbove_of_castSucc_lt _ _ (by simpa [Fin.lt_def] using h)]
    simp only [Fin.val_castSucc]
    omega
  · rw [Fin.succAbove_of_le_castSucc _ _ (by simpa [Fin.le_def] using h)]
    simp only [Fin.val_succ]
    omega

section Laws

variable (hC : eval_ring_homomorphism_properties)
include hC

theorem val_X_additive (p q : signed_nat_list) : signed_nat_list.val (X : ℕ → MvPolynomial ℕ ℤ) (p ++ q) = signed_nat_list.val (X : ℕ → MvPolynomial ℕ ℤ) p + signed_nat_list.val (X : ℕ → MvPolynomial ℕ ℤ) q := (hC p q).1

theorem val_X_subtractive (p q : signed_nat_list) : signed_nat_list.val (X : ℕ → MvPolynomial ℕ ℤ) (p.sub_2 q) = signed_nat_list.val (X : ℕ → MvPolynomial ℕ ℤ) p - signed_nat_list.val (X : ℕ → MvPolynomial ℕ ℤ) q := (hC p q).2.1

theorem val_X_multiplicative (p q : signed_nat_list) : signed_nat_list.val (X : ℕ → MvPolynomial ℕ ℤ) (p.mul q) = signed_nat_list.val (X : ℕ → MvPolynomial ℕ ℤ) p * signed_nat_list.val (X : ℕ → MvPolynomial ℕ ℤ) q := (hC p q).2.2.1

theorem val_X_partial_derivative (p : signed_nat_list) (l : ℕ) : signed_nat_list.val (X : ℕ → MvPolynomial ℕ ℤ) (p.expand_by_count l) = pderiv l (signed_nat_list.val (X : ℕ → MvPolynomial ℕ ℤ) p) := (hC p p).2.2.2.1 l

theorem eq_zero_iff_2 (p : signed_nat_list) : p.is_valid_partition = true ↔ signed_nat_list.val (X : ℕ → MvPolynomial ℕ ℤ) p = 0 := (hC p p).2.2.2.2.1

theorem val_eq_aeval_val_X {R : Type} [CommRing R] (x : ℕ → R) (p : signed_nat_list) : p.val x = aeval x (signed_nat_list.val (X : ℕ → MvPolynomial ℕ ℤ) p) :=
  (hC p p).2.2.2.2.2.1 R x

theorem eval_rename_eq_rename_eval (f : ℕ → ℕ) (c : signed_nat_list) : signed_nat_list.val (X : ℕ → MvPolynomial ℕ ℤ) (multiset_map f c) = rename f (signed_nat_list.val (X : ℕ → MvPolynomial ℕ ℤ) c) := by
  rw [val_substitution, val_eq_aeval_val_X hC, ← aeval_X_left_apply (rename f _), aeval_rename]
  rfl

theorem eval_prod_eq_list_prod_eval (L : List ℕ) (d : ℕ → signed_nat_list) :
    signed_nat_list.val (X : ℕ → MvPolynomial ℕ ℤ) (multiset_prod_list L d) = (L.map fun i => signed_nat_list.val (X : ℕ → MvPolynomial ℕ ℤ) (d i)).prod := by
  induction L with
  | nil => simp [multiset_prod_list, valuation_one_height_bound_algebraic_independence]
  | cons i L ih =>
    rw [multiset_prod_list, List.foldr_cons, val_X_multiplicative hC, ← multiset_prod_list, ih, List.map_cons, List.prod_cons]

theorem eval_substitute_eq_eval_of_eval (c : signed_nat_list) (d : ℕ → signed_nat_list) :
    signed_nat_list.val (X : ℕ → MvPolynomial ℕ ℤ) (multiset_bind_mul c d) = signed_nat_list.val (fun i => signed_nat_list.val (X : ℕ → MvPolynomial ℕ ℤ) (d i)) c := by
  rw [multiset_bind_mul, val_flatMap]
  change _ = (c.map fun m => (if m.1 then -1 else 1) *
    (m.2.map fun i => signed_nat_list.val (X : ℕ → MvPolynomial ℕ ℤ) (d i)).prod).sum
  congr 1
  refine List.map_congr_left fun m _ => ?_
  rw [val_X_multiplicative hC, eval_prod_eq_list_prod_eval hC, val_single_term]
  simp

theorem eval_sylvester_eq_det (n : ℕ) : signed_nat_list.val (X : ℕ → MvPolynomial ℕ ℤ) (det_poly_sequence n) = (generic_matrix_determinant_polynomials_and_computability n).det := by
  induction n with
  | zero => simp [det_poly_sequence, valuation_one_height_bound_algebraic_independence, generic_matrix_determinant_polynomials_and_computability]
  | succ n ih =>
    rw [det_poly_sequence, det_inductive_step, val_flatMap, list_range_sum_eq_finset_sum, ← Fin.sum_univ_eq_sum_range, Matrix.det_succ_column_zero]
    refine Finset.sum_congr rfl fun i _ => ?_
    have hsub : (generic_matrix_determinant_polynomials_and_computability (n + 1)).submatrix i.succAbove Fin.succ = (rename (nat_pair_increment i)).mapMatrix (generic_matrix_determinant_polynomials_and_computability n) := by
      ext i' j'
      simp [generic_matrix_determinant_polynomials_and_computability, nat_pair_increment, succ_above_nat_cast]
    rw [val_X_multiplicative hC, val_single_term, eval_rename_eq_rename_eval hC, ih, hsub, ← AlgHom.map_det, neg_one_pow_eq_sign]
    simp [generic_matrix_determinant_polynomials_and_computability]

end Laws

section Computable

variable {γ : Type} [Primcodable γ]

@[fun_prop] theorem computable_sub_determinant_polynomials_and_computability {f g : γ → signed_nat_list} (hf : Computable f) (hg : Computable g) :
    Computable fun a => signed_nat_list.sub_2 (f a) (g a) := neg_mul_signed_nat_list_is_primitive_recursive.to_comp.comp hf hg

@[fun_prop] theorem computable_mul_nat_computable_function_arithmetic {f g : γ → signed_nat_list} (hf : Computable f) (hg : Computable g) :
    Computable fun a => signed_nat_list.mul (f a) (g a) := primrec_mul_kahler_differential_scheme_theory.to_comp.comp hf hg

@[fun_prop] theorem computable_bodd_of_computable {f : γ → ℕ} (hf : Computable f) : Computable fun a => Nat.bodd (f a) :=
  Primrec.nat_bodd.to_comp.comp hf

theorem computable_isConstant : Computable signed_nat_list.is_valid_partition := is_valid_partition_is_primrec.to_comp

theorem computable_degree : Computable₂ signed_nat_list.expand_by_count := expand_by_count_is_primitive_recursive.to_comp

@[fun_prop] theorem computable_rename {f : γ → ℕ → ℕ} (hf : Computable fun x : γ × ℕ => f x.1 x.2)
    {c : γ → signed_nat_list} (hc : Computable c) : Computable fun a => multiset_map (f a) (c a) := by
  unfold multiset_map
  fun_prop

@[fun_prop] theorem computable_prod {L : γ → List ℕ} (hL : Computable L) {d : γ → ℕ → signed_nat_list}
    (hd : Computable fun x : γ × ℕ => d x.1 x.2) : Computable fun a => multiset_prod_list (L a) (d a) := by
  unfold multiset_prod_list multiset_nil
  fun_prop

@[fun_prop] theorem computable_substitute {c : γ → signed_nat_list} (hc : Computable c) {d : γ → ℕ → signed_nat_list}
    (hd : Computable fun x : γ × ℕ => d x.1 x.2) : Computable fun a => multiset_bind_mul (c a) (d a) := by
  unfold multiset_bind_mul
  fun_prop

theorem computable_binomial_determinant_polynomials_and_computability : Computable fun x : ℕ × ℕ => nat_pair_increment x.1 x.2 := by
  have hu1 : Computable fun x : ℕ × ℕ => (Nat.unpair x.2).1 :=
    Computable.fst.comp (Computable.unpair.comp Computable.snd)
  have hu2 : Computable fun x : ℕ × ℕ => (Nat.unpair x.2).2 :=
    Computable.snd.comp (Computable.unpair.comp Computable.snd)
  exact number_field_discriminant_height_bounds.computable_function_closure_3.computable_pair_computable_function_closure_5_3 (number_field_discriminant_height_bounds.computable_function_closure_3.add hu1 (number_field_discriminant_height_bounds.computable_function_closure_3.min (number_field_discriminant_height_bounds.computable_function_closure_3.sub_2 (number_field_discriminant_height_bounds.computable_function_closure_3.add hu1 (Computable.const 1))
    Computable.fst) (Computable.const 1))) (number_field_discriminant_height_bounds.computable_function_closure_3.add hu2 (Computable.const 1))

theorem computable_quotient_rem : Computable fun q : ℕ × signed_nat_list => det_inductive_step q.1 q.2 := by
  have hs := computable_binomial_determinant_polynomials_and_computability
  refine (number_field_discriminant_height_bounds.computable_function_closure_3.computable_list_flatMap (f := fun q : ℕ × signed_nat_list => List.range (q.1 + 1)) (by fun_prop)
    (h := fun q i => signed_nat_list.mul [(Nat.bodd i, [Nat.pair i 0])] (multiset_map (nat_pair_increment i) q.2)) ?_).of_eq
    fun q => rfl
  fun_prop

theorem iterate_pair_succ (n : ℕ) :
    (fun q : ℕ × signed_nat_list => (q.1 + 1, det_inductive_step q.1 q.2))^[n] (0, multiset_nil) = (n, det_poly_sequence n) := by
  induction n with
  | zero => rfl
  | succ n ih => rw [Function.iterate_succ_apply', ih, det_poly_sequence]

theorem g_is_computable : Computable det_poly_sequence := by
  have h := computable_quotient_rem
  have h2 : Computable fun n : ℕ => ((fun q : ℕ × signed_nat_list => (q.1 + 1, det_inductive_step q.1 q.2))^[n] (0, multiset_nil)).2 := by
    fun_prop
  exact h2.of_eq fun n => by rw [iterate_pair_succ]

@[fun_prop] theorem g_of_computable_is_computable {f : γ → ℕ} (hf : Computable f) : Computable fun a => det_poly_sequence (f a) :=
  g_is_computable.comp hf

end Computable

end bounded_height_framework.computable_polynomial_axioms_and_schanuel.implication_to_2
