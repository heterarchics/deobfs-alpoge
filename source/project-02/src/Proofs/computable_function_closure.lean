import Mathlib.Computability.Partrec
import Proofs.complexity_bound_defs

namespace multivariate_polynomial_homogeneous.computable_height_bounds.computable_function_closure_alt

attribute [fun_prop] Computable

variable {α β γ σ : Type} [Primcodable α] [Primcodable β] [Primcodable γ] [Primcodable σ]

@[fun_prop] theorem computable_id_computable_function_closure_alt : Computable fun a : α => a := Computable.id

@[fun_prop] theorem computable_const_computable_function_closure_alt (s : σ) : Computable fun _ : α => s := Computable.const s

@[fun_prop] theorem computable_comp_computable_function_closure_alt {f : β → σ} {g : α →
    β} (hf : Computable f) (hg : Computable g) :
    Computable fun a => f (g a) := hf.comp hg

@[fun_prop] theorem computable_fst_computable_function_closure_alt {f : α → β × γ} (hf : Computable f) :
    Computable fun a => (f a).1 :=
  Computable.fst.comp hf

@[fun_prop] theorem computable_snd_computable_function_closure_alt {f : α → β × γ} (hf : Computable f) :
    Computable fun a => (f a).2 :=
  Computable.snd.comp hf

theorem computable_primrec2_apply {f : β → γ → σ} (h : Primrec₂ f) {g : α → β} {k : α →
    γ} (hg : Computable g)
    (hk : Computable k) : Computable fun a => f (g a) (k a) := h.to_comp.comp hg hk

section Nat
variable {f g : α → ℕ} (hf : Computable f) (hg : Computable g)
include hf

@[fun_prop] theorem computable_succ_computable_function_closure_alt : Computable fun a => (f a).succ := Computable.succ.comp hf

@[fun_prop] theorem computable_list_range_computable_function_closure_alt : Computable fun a => List.range (f a) :=
  Primrec.list_range.to_comp.comp hf

@[fun_prop] theorem computable_factorial_computable_function_closure_alt : Computable fun a => (f a).factorial :=
  (Computable.nat_rec hf (Computable.const 1) (h := fun _ x => (x.1 + 1) * x.2)
    (computable_primrec2_apply Primrec.nat_mul (computable_succ_computable_function_closure_alt
      (computable_fst_computable_function_closure_alt Computable.snd)) (computable_snd_computable_function_closure_alt Computable.snd))).of_eq fun a => by
    induction f a with
    | zero => rfl
    | succ n ih => simp [Nat.factorial, ← ih]

include hg

@[fun_prop] theorem computable_add_computable_function_closure_alt : Computable fun a => f a + g a :=
  computable_primrec2_apply Primrec.nat_add hf hg

@[fun_prop] theorem computable_sub_computable_function_closure_alt : Computable fun a => f a - g a :=
  computable_primrec2_apply Primrec.nat_sub hf hg

@[fun_prop] theorem computable_mul_computable_function_closure_alt : Computable fun a => f a * g a :=
  computable_primrec2_apply Primrec.nat_mul hf hg

@[fun_prop] theorem computable_pow_computable_function_closure_alt : Computable fun a => f a ^ g a :=
  computable_primrec2_apply (Primrec₂.unpaired'.1 Nat.Primrec.pow) hf hg

end Nat

@[fun_prop] theorem computable_iterate_computable_function_closure_alt {h : α → σ → σ} {n : α → ℕ} {g : α → σ}
    (hh : Computable fun x : α × σ => h x.1 x.2) (hn : Computable n) (hg : Computable g) :
    Computable fun a => (h a)^[n a] (g a) :=
  (Computable.nat_rec hn hg (h := fun a x => h a x.2)
    (hh.comp (Computable.fst.pair (computable_snd_computable_function_closure_alt Computable.snd)))).of_eq fun a => by
    induction n a with
    | zero => rfl
    | succ n ih => simp [Function.iterate_succ_apply', ← ih]

section List
variable {f g : α → List β} (hf : Computable f)
include hf

@[fun_prop] theorem computable_cons_computable_function_closure_alt {x : α → β} (hx : Computable x) :
    Computable fun a => x a :: f a :=
  Computable.list_cons.comp hx hf

@[fun_prop] theorem computable_list_length_computable_function_closure_alt : Computable fun a => (f a).length :=
  Computable.list_length.comp hf

@[fun_prop] theorem computable_list_reverse_computable_function_closure_alt : Computable fun a => (f a).reverse :=
  Computable.list_reverse.comp hf

@[fun_prop] theorem computable_list_foldl_computable_function_closure_alt {h : α → σ → β → σ} {s : α → σ}
    (hh : Computable fun x : α × σ × β => h x.1 x.2.1 x.2.2) (hs : Computable s) :
    Computable fun a => (f a).foldl (h a) (s a) := by
  have h1 : Computable₂ fun (a : α) (x : ℕ × σ) =>
      (Option.casesOn (f a)[x.1]? x.2 (h a x.2) : σ) :=
    Computable.option_casesOn (o := fun y : α × ℕ × σ => (f y.1)[y.2.1]?)
      (Computable.list_getElem?.comp (hf.comp Computable.fst) (computable_fst_computable_function_closure_alt Computable.snd))
      (computable_snd_computable_function_closure_alt Computable.snd)
      (hh.comp ((computable_fst_computable_function_closure_alt Computable.fst).pair
        ((computable_snd_computable_function_closure_alt (computable_snd_computable_function_closure_alt Computable.fst)).pair Computable.snd)))
  refine (Computable.nat_rec (computable_list_length_computable_function_closure_alt hf) hs h1).of_eq fun a => ?_
  suffices ∀ n, Nat.rec (motive := fun _ => σ) (s a)
      (fun y IH => (Option.casesOn (f a)[y]? IH (h a IH) : σ)) n =
      ((f a).take n).foldl (h a) (s a) by simpa using this (f a).length
  intro n
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [List.take_add_one, List.foldl_append, ← ih]
    cases h2 : (f a)[n]? <;> simp [h2]

@[fun_prop] theorem computable_list_foldr_computable_function_closure_alt {h : α → β → σ → σ} {s : α → σ}
    (hh : Computable fun x : α × β × σ => h x.1 x.2.1 x.2.2) (hs : Computable s) :
    Computable fun a => (f a).foldr (h a) (s a) :=
  (computable_list_foldl_computable_function_closure_alt (computable_list_reverse_computable_function_closure_alt hf) (h := fun a x y => h a y x)
    (hh.comp (Computable.fst.pair ((computable_snd_computable_function_closure_alt Computable.snd).pair
      (computable_fst_computable_function_closure_alt Computable.snd)))) hs).of_eq
    fun a => by simp [List.foldl_reverse]

@[fun_prop] theorem computable_list_map_computable_function_closure_alt {h : α → β → σ} (hh : Computable fun x : α × β =>
    h x.1 x.2) :
    Computable fun a => (f a).map (h a) :=
  (computable_list_foldr_computable_function_closure_alt hf (h := fun a b l => h a b :: l) (s := fun _ => [])
    (computable_cons_computable_function_closure_alt (computable_snd_computable_function_closure_alt Computable.snd)
      (hh.comp (Computable.fst.pair (computable_fst_computable_function_closure_alt Computable.snd))))
    (Computable.const _)).of_eq fun a => by induction f a <;> simp [*]

end List

@[fun_prop] theorem computable_list_sum_computable_function_closure_alt {f : α → List ℕ} (hf : Computable f) :
    Computable fun a => (f a).sum :=
  (computable_list_foldr_computable_function_closure_alt hf (h := fun _ b s => b + s) (s := fun _ => 0) (by fun_prop) (by
    fun_prop)).of_eq
    fun a => by induction f a <;> simp [*]

end multivariate_polynomial_homogeneous.computable_height_bounds.computable_function_closure_alt

section

namespace multivariate_polynomial_homogeneous.computable_height_bounds.integer_primitive_recursive

open Encodable
variable {α : Type*} [Primcodable α]

theorem encode_nat_coe_int (n : ℕ) : encode (n : ℤ) = 2 * n := by
  change Equiv.intEquivNat (Int.ofNat n) = _
  simp only [Equiv.intEquivNat, Equiv.intEquivNatSumNat, Equiv.trans_apply,
    Equiv.natSumNatEquivNat_apply, Equiv.coe_fn_mk, Sum.elim_inl]

theorem encode_neg_succ_integer_primitive_recursive_2 (n : ℕ) : encode (Int.negSucc n) = 2 * n + 1 := by
  change Equiv.intEquivNat (Int.negSucc n) = _
  simp [Equiv.intEquivNat, Equiv.intEquivNatSumNat]

theorem primrec_nat_coe_int : Primrec (fun n : ℕ => (n : ℤ)) :=
  Primrec.encode_iff.1 (Primrec.nat_double.of_eq fun n => (encode_nat_coe_int n).symm)

theorem primrec_int_neg_succ : Primrec Int.negSucc :=
  Primrec.encode_iff.1 (Primrec.nat_double_succ.of_eq fun n => (encode_neg_succ_integer_primitive_recursive_2 n).symm)

theorem primrec_int_sub_of_nat {f g : α → ℕ} (hf : Primrec f) (hg : Primrec g) :
    Primrec (fun a => (f a : ℤ) - (g a : ℤ)) := by
  have h : Primrec (fun a => if g a ≤ f a then ((f a - g a : ℕ) : ℤ)
      else Int.negSucc (g a - f a - 1)) :=
    Primrec.ite (Primrec.nat_le.comp hg hf) (primrec_nat_coe_int.comp (Primrec.nat_sub.comp hf hg))
      (primrec_int_neg_succ.comp (Primrec.nat_sub.comp (Primrec.nat_sub.comp hg hf)
        (Primrec.const 1)))
  refine h.of_eq fun a => ?_
  split_ifs <;> omega

theorem symmetric_integer_interval_primitive_recursive : Primrec symmetric_integer_interval :=
  Primrec.list_map (Primrec.list_range.comp Primrec.nat_double_succ)
    (Primrec₂.mk (primrec_int_sub_of_nat Primrec.snd Primrec.fst))

end multivariate_polynomial_homogeneous.computable_height_bounds.integer_primitive_recursive

namespace multivariate_polynomial_homogeneous.computable_height_bounds.computable_function_closure

attribute [fun_prop] Computable
variable {α β γ σ : Type} [Primcodable α] [Primcodable β] [Primcodable γ] [Primcodable σ]

@[fun_prop] theorem computable_id_computable_function_closure_3 : Computable fun a : α => a := Computable.id

@[fun_prop] theorem computable_const_computable_function_closure_3 (s : σ) : Computable fun _ : α => s := Computable.const s

@[fun_prop] theorem computable_comp_computable_function_closure_3 {f : β → σ} {g : α →
    β} (hf : Computable f) (hg : Computable g) :
    Computable fun a => f (g a) := hf.comp hg

@[fun_prop] theorem computable_fst_computable_function_closure_3 {f : α → β × γ} (hf : Computable f) :
    Computable fun a => (f a).1 :=
  Computable.fst.comp hf

@[fun_prop] theorem computable_snd_computable_function_closure_3 {f : α → β × γ} (hf : Computable f) :
    Computable fun a => (f a).2 :=
  Computable.snd.comp hf

theorem computable_binary_apply {f : β → γ → σ} (h : Primrec₂ f) {g : α → β} {k : α →
    γ} (hg : Computable g)
    (hk : Computable k) : Computable fun a => f (g a) (k a) := h.to_comp.comp hg hk

section Nat
variable {f g : α → ℕ} (hf : Computable f) (hg : Computable g)
include hf

@[fun_prop] theorem computable_succ_computable_function_closure_3 : Computable fun a => (f a).succ := Computable.succ.comp hf

@[fun_prop] theorem computable_list_range_computable_function_closure_3 : Computable fun a => List.range (f a) :=
  Primrec.list_range.to_comp.comp hf

@[fun_prop] theorem computable_encode_computable_function_closure_3 : Computable fun a => integer_primitive_recursive.symmetric_integer_interval (f a) :=
  integer_primitive_recursive.symmetric_integer_interval_primitive_recursive.to_comp.comp hf

@[fun_prop] theorem computable_factorial_computable_function_closure_3 : Computable fun a => (f a).factorial :=
  (Computable.nat_rec hf (Computable.const 1) (h := fun _ x => (x.1 + 1) * x.2)
    (computable_binary_apply Primrec.nat_mul (computable_succ_computable_function_closure_3 (computable_fst_computable_function_closure_3 Computable.snd))
      (computable_snd_computable_function_closure_3 Computable.snd))).of_eq fun a => by
    induction f a with
    | zero => rfl
    | succ n ih => simp [Nat.factorial, ← ih]

include hg

@[fun_prop] theorem computable_add_of_computable : Computable fun a => f a + g a :=
  computable_binary_apply Primrec.nat_add hf hg

@[fun_prop] theorem computable_mul_determinant_polynomials_and_computability : Computable fun a => f a * g a :=
  computable_binary_apply Primrec.nat_mul hf hg

@[fun_prop] theorem computable_pow_of_computable_computable_function_closure_3 : Computable fun a => f a ^ g a :=
  computable_binary_apply (Primrec₂.unpaired'.1 Nat.Primrec.pow) hf hg

end Nat

@[fun_prop] theorem computable_iterate_of_computable_computable_function_closure_3 {h : α → σ → σ} {n : α → ℕ} {g : α → σ}
    (hh : Computable fun x : α × σ => h x.1 x.2) (hn : Computable n) (hg : Computable g) :
    Computable fun a => (h a)^[n a] (g a) :=
  (Computable.nat_rec hn hg (h := fun a x => h a x.2)
    (hh.comp (Computable.fst.pair (computable_snd_computable_function_closure_3 Computable.snd)))).of_eq fun a => by
    induction n a with
    | zero => rfl
    | succ n ih => simp [Function.iterate_succ_apply', ← ih]

section List
variable {f g : α → List β} (hf : Computable f)
include hf

@[fun_prop] theorem computable_cons_of_computable {x : α → β} (hx : Computable x) :
    Computable fun a => x a :: f a :=
  Computable.list_cons.comp hx hf

@[fun_prop] theorem computable_append_of_computable (hg : Computable g) : Computable fun a => f a ++ g a :=
  Computable.list_append.comp hf hg

@[fun_prop] theorem computable_length_of_computable : Computable fun a => (f a).length :=
  Computable.list_length.comp hf

@[fun_prop] theorem computable_reverse_of_computable : Computable fun a => (f a).reverse :=
  Computable.list_reverse.comp hf

@[fun_prop] theorem computable_foldl_of_computable {h : α → σ → β → σ} {s : α → σ}
    (hh : Computable fun x : α × σ × β => h x.1 x.2.1 x.2.2) (hs : Computable s) :
    Computable fun a => (f a).foldl (h a) (s a) := by
  have h1 : Computable₂ fun (a : α) (x : ℕ × σ) =>
      (Option.casesOn (f a)[x.1]? x.2 (h a x.2) : σ) :=
    Computable.option_casesOn (o := fun y : α × ℕ × σ => (f y.1)[y.2.1]?)
      (Computable.list_getElem?.comp (hf.comp Computable.fst) (computable_fst_computable_function_closure_3 Computable.snd))
      (computable_snd_computable_function_closure_3 Computable.snd)
      (hh.comp ((computable_fst_computable_function_closure_3 Computable.fst).pair
        ((computable_snd_computable_function_closure_3 (computable_snd_computable_function_closure_3 Computable.fst)).pair Computable.snd)))
  refine (Computable.nat_rec (computable_length_of_computable hf) hs h1).of_eq fun a => ?_
  suffices ∀ n, Nat.rec (motive := fun _ => σ) (s a)
      (fun y IH => (Option.casesOn (f a)[y]? IH (h a IH) : σ)) n =
      ((f a).take n).foldl (h a) (s a) by simpa using this (f a).length
  intro n
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [List.take_add_one, List.foldl_append, ← ih]
    cases h2 : (f a)[n]? <;> simp [h2]

@[fun_prop] theorem computable_foldr_of_computable {h : α → β → σ → σ} {s : α → σ}
    (hh : Computable fun x : α × β × σ => h x.1 x.2.1 x.2.2) (hs : Computable s) :
    Computable fun a => (f a).foldr (h a) (s a) :=
  (computable_foldl_of_computable (computable_reverse_of_computable hf) (h := fun a x y => h a y x)
    (hh.comp (Computable.fst.pair ((computable_snd_computable_function_closure_3 Computable.snd).pair
      (computable_fst_computable_function_closure_3 Computable.snd)))) hs).of_eq
    fun a => by simp [List.foldl_reverse]

@[fun_prop] theorem computable_map_of_computable {h : α → β → σ} (hh : Computable fun x : α × β => h x.1 x.2) :
    Computable fun a => (f a).map (h a) :=
  (computable_foldr_of_computable hf (h := fun a b l => h a b :: l) (s := fun _ => [])
    (computable_cons_of_computable (computable_snd_computable_function_closure_3 Computable.snd)
      (hh.comp (Computable.fst.pair (computable_fst_computable_function_closure_3 Computable.snd))))
    (Computable.const _)).of_eq fun a => by induction f a <;> simp [*]

@[fun_prop] theorem computable_flat_map_of_computable {h : α → β → List σ} (hh : Computable fun x : α × β =>
    h x.1 x.2) :
    Computable fun a => (f a).flatMap (h a) :=
  (computable_foldr_of_computable hf (h := fun a b l => h a b ++ l) (s := fun _ => [])
    (computable_append_of_computable (hh.comp (Computable.fst.pair (computable_fst_computable_function_closure_3 Computable.snd)))
      (computable_snd_computable_function_closure_3 Computable.snd))
    (Computable.const _)).of_eq fun a => by induction f a <;> simp [*]

end List

@[fun_prop] theorem computable_sum_of_computable_nat_list {f : α → List ℕ} (hf : Computable f) :
    Computable fun a => (f a).sum :=
  (computable_foldr_of_computable hf (h := fun _ b s => b + s) (s := fun _ => 0) (by fun_prop) (by
    fun_prop)).of_eq
    fun a => by induction f a <;> simp [*]

end multivariate_polynomial_homogeneous.computable_height_bounds.computable_function_closure

namespace multivariate_polynomial_homogeneous.computable_height_bounds.integer_primitive_recursive

open WithZero Module

theorem primrec2_nat_pow_integer_primitive_recursive_2 : Primrec₂ ((· ^ ·) : ℕ → ℕ → ℕ) := Primrec₂.unpaired'.1 Nat.Primrec.pow

end multivariate_polynomial_homogeneous.computable_height_bounds.integer_primitive_recursive

end
