import Proofs.int_primitive_recursive

namespace number_field_discriminant_height_bounds.prime_ideal_containment_set

attribute [fun_prop] Computable

variable {α β γ σ : Type} [Primcodable α] [Primcodable β] [Primcodable γ] [Primcodable σ]

@[fun_prop] theorem id' : Computable fun a : α => a := Computable.id

@[fun_prop] theorem const (s : σ) : Computable fun _ : α => s := Computable.const s

@[fun_prop] theorem comp {f : β → σ} {g : α → β} (hf : Computable f) (hg : Computable g) :
    Computable fun a => f (g a) := hf.comp hg

@[fun_prop] theorem computable_pair_computable_function_closure_5_2 {f : α → β} {g : α → γ} (hf : Computable f) (hg : Computable g) :
    Computable fun a => (f a, g a) := hf.pair hg

@[fun_prop] theorem computable_fst_computable_function_closure_5 {f : α → β × γ} (hf : Computable f) : Computable fun a => (f a).1 :=
  Computable.fst.comp hf

@[fun_prop] theorem snd {f : α → β × γ} (hf : Computable f) : Computable fun a => (f a).2 :=
  Computable.snd.comp hf

@[fun_prop] theorem computable_fin_index {n : ℕ} (i : Fin n) : Computable fun f : Fin n → σ => f i :=
  (homogeneous_prime_annihilator.primrec_fst_of_tuple Primrec.id i).to_comp

theorem computable_binary_composition_computable_function_closure_5 {f : β → γ → σ} (h : Primrec₂ f) {g : α → β} {k : α → γ} (hg : Computable g)
    (hk : Computable k) : Computable fun a => f (g a) (k a) := h.to_comp.comp hg hk

@[fun_prop] theorem computable_curry_fin {n : ℕ} {f : α → Fin n → σ} (hf : ∀ i, Computable fun a => f a i) :
    Computable fun a i => f a i := by
  induction n with
  | zero => exact (Computable.const default).of_eq fun _ => Subsingleton.elim _ _
  | succ n ih =>
    have h := (homogeneous_prime_annihilator.primrec_fin_cons (α := σ × (Fin n → σ)) Primrec.fst Primrec.snd).to_comp.comp
      ((hf 0).pair (ih fun i => hf i.succ))
    exact h.of_eq fun a => Fin.cons_self_tail (f a)

section Nat
variable {f g : α → ℕ} (hf : Computable f) (hg : Computable g)
include hf

@[fun_prop] theorem computable_succ_computable_function_closure_5 : Computable fun a => (f a).succ := Computable.succ.comp hf
@[fun_prop] theorem computable_list_range_computable_function_closure_5 : Computable fun a => List.range (f a) :=
  Primrec.list_range.to_comp.comp hf
@[fun_prop] theorem natCast : Computable fun a => (f a : ℤ) := homogeneous_prime_annihilator.natCast.to_comp.comp hf
@[fun_prop] theorem int_interval_list : Computable fun a => homogeneous_prime_annihilator.int_interval_list (f a) := homogeneous_prime_annihilator.int_interval_list_primrec.to_comp.comp hf
@[fun_prop] theorem computable_unpair : Computable fun a => (f a).unpair := Computable.unpair.comp hf

@[fun_prop] theorem computable_factorial_computable_function_closure_5 : Computable fun a => (f a).factorial :=
  (Computable.nat_rec hf (Computable.const 1) (h := fun _ x => (x.1 + 1) * x.2)
    (computable_binary_composition_computable_function_closure_5 Primrec.nat_mul (computable_succ_computable_function_closure_5 (computable_fst_computable_function_closure_5 Computable.snd)) (snd Computable.snd))).of_eq fun a => by
    induction f a with
    | zero => rfl
    | succ n ih => simp [Nat.factorial, ← ih]

include hg
@[fun_prop] theorem add : Computable fun a => f a + g a := computable_binary_composition_computable_function_closure_5 Primrec.nat_add hf hg
@[fun_prop] theorem sub_2 : Computable fun a => f a - g a := computable_binary_composition_computable_function_closure_5 Primrec.nat_sub hf hg
@[fun_prop] theorem mul : Computable fun a => f a * g a := computable_binary_composition_computable_function_closure_5 Primrec.nat_mul hf hg
@[fun_prop] theorem map_div_2 : Computable fun a => f a / g a := computable_binary_composition_computable_function_closure_5 Primrec.nat_div hf hg
@[fun_prop] theorem computable_int_mod : Computable fun a => f a % g a := computable_binary_composition_computable_function_closure_5 Primrec.nat_mod hf hg
@[fun_prop] theorem max : Computable fun a => max (f a) (g a) := computable_binary_composition_computable_function_closure_5 Primrec.nat_max hf hg
@[fun_prop] theorem min : Computable fun a => min (f a) (g a) := computable_binary_composition_computable_function_closure_5 Primrec.nat_min hf hg
@[fun_prop] theorem computable_pair_computable_function_closure_2 : Computable fun a => Nat.pair (f a) (g a) :=
  computable_binary_composition_computable_function_closure_5 Primrec₂.natPair hf hg
@[fun_prop] theorem pow : Computable fun a => f a ^ g a :=
  computable_binary_composition_computable_function_closure_5 (Primrec₂.unpaired'.1 Nat.Primrec.pow) hf hg
@[fun_prop] theorem computable_gcd : Computable fun a => Nat.gcd (f a) (g a) :=
  (homogeneous_prime_annihilator.nat_gcd_primrec Primrec.fst Primrec.snd).to_comp.comp (hf.pair hg)

end Nat

section Int
variable {f g : α → ℤ} (hf : Computable f) (hg : Computable g)
include hf

@[fun_prop] theorem computable_int_neg : Computable fun a => -f a := (homogeneous_prime_annihilator.int_neg_primrec Primrec.id).to_comp.comp hf
@[fun_prop] theorem nat_abs_primrec : Computable fun a => (f a).natAbs :=
  (homogeneous_prime_annihilator.nat_abs_primrec Primrec.id).to_comp.comp hf
@[fun_prop] theorem primrec_int_toNat : Computable fun a => (f a).toNat := homogeneous_prime_annihilator.to_nat_primrec.to_comp.comp hf
@[fun_prop] theorem computable_pow_nat_exponent {n : α → ℕ} (hn : Computable n) : Computable fun a => f a ^ n a :=
  (homogeneous_prime_annihilator.pow Primrec.fst Primrec.snd).to_comp.comp (hf.pair hn)

include hg
@[fun_prop] theorem computable_add_int : Computable fun a => f a + g a :=
  (homogeneous_prime_annihilator.add Primrec.fst Primrec.snd).to_comp.comp (hf.pair hg)
@[fun_prop] theorem nonzero_divisors_image : Computable fun a => f a - g a :=
  (homogeneous_prime_annihilator.sub_2 Primrec.fst Primrec.snd).to_comp.comp (hf.pair hg)
@[fun_prop] theorem computable_mul_computable_function_closure_5_3 : Computable fun a => f a * g a :=
  (homogeneous_prime_annihilator.mul Primrec.fst Primrec.snd).to_comp.comp (hf.pair hg)

end Int

@[fun_prop] theorem computable_encode_computable_function_closure_5 {f : α → β} (hf : Computable f) :
    Computable fun a => Encodable.encode (f a) := Computable.encode.comp hf

@[fun_prop] theorem computable_cond {c : α → Bool} {f g : α → σ} (hc : Computable c) (hf : Computable f)
    (hg : Computable g) : Computable fun a => cond (c a) (f a) (g a) := hc.cond hf hg

theorem computable_if_computable_function_closure_5 {c : α → Prop} [DecidablePred c] {f g : α → σ} (hc : ComputablePred c)
    (hf : Computable f) (hg : Computable g) : Computable fun a => if c a then f a else g a := by
  simpa [Bool.cond_decide] using hc.decide.cond hf hg

@[fun_prop] theorem iterate {h : α → σ → σ} {n : α → ℕ} {g : α → σ}
    (hh : Computable fun x : α × σ => h x.1 x.2) (hn : Computable n) (hg : Computable g) :
    Computable fun a => (h a)^[n a] (g a) :=
  (Computable.nat_rec hn hg (h := fun a x => h a x.2)
    (hh.comp (Computable.fst.pair (snd Computable.snd)))).of_eq fun a => by
    induction n a with
    | zero => rfl
    | succ n ih => simp [Function.iterate_succ_apply', ← ih]

section List
variable {f g : α → List β} (hf : Computable f)
include hf

@[fun_prop] theorem primrec_fin_cons {x : α → β} (hx : Computable x) : Computable fun a => x a :: f a :=
  Computable.list_cons.comp hx hf
@[fun_prop] theorem computable_append_computable_function_closure_5 (hg : Computable g) : Computable fun a => f a ++ g a :=
  Computable.list_append.comp hf hg
@[fun_prop] theorem computable_list_length_computable_function_closure_5 : Computable fun a => (f a).length := Computable.list_length.comp hf
@[fun_prop] theorem inverse_symm : Computable fun a => (f a).reverse := Computable.list_reverse.comp hf
@[fun_prop] theorem computable_list_tail : Computable fun a => (f a).tail := Primrec.list_tail.to_comp.comp hf

@[fun_prop] theorem computable_list_getD_computable_function_closure_5 {n : α → ℕ} {d : α → β} (hn : Computable n) (hd : Computable d) :
    Computable fun a => (f a).getD (n a) (d a) :=
  (Computable.option_getD (Computable.list_getElem?.comp hf hn) hd).of_eq fun a => by simp

@[fun_prop] theorem computable_list_idxOf [DecidableEq β] {x : α → β} (hx : Computable x) :
    Computable fun a => (f a).idxOf (x a) := computable_binary_composition_computable_function_closure_5 Primrec.list_idxOf hx hf

@[fun_prop] theorem foldl {h : α → σ → β → σ} {s : α → σ}
    (hh : Computable fun x : α × σ × β => h x.1 x.2.1 x.2.2) (hs : Computable s) :
    Computable fun a => (f a).foldl (h a) (s a) := by
  have h1 : Computable₂ fun (a : α) (x : ℕ × σ) =>
      (Option.casesOn (f a)[x.1]? x.2 (h a x.2) : σ) :=
    Computable.option_casesOn (o := fun y : α × ℕ × σ => (f y.1)[y.2.1]?)
      (Computable.list_getElem?.comp (hf.comp Computable.fst) (computable_fst_computable_function_closure_5 Computable.snd))
      (snd Computable.snd)
      (hh.comp ((computable_fst_computable_function_closure_5 Computable.fst).pair ((snd (snd Computable.fst)).pair Computable.snd)))
  refine (Computable.nat_rec (computable_list_length_computable_function_closure_5 hf) hs h1).of_eq fun a => ?_
  suffices ∀ n, Nat.rec (motive := fun _ => σ) (s a)
      (fun y IH => (Option.casesOn (f a)[y]? IH (h a IH) : σ)) n =
      ((f a).take n).foldl (h a) (s a) by simpa using this (f a).length
  intro n
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [List.take_add_one, List.foldl_append, ← ih]
    cases h2 : (f a)[n]? <;> simp [h2]

@[fun_prop] theorem foldr {h : α → β → σ → σ} {s : α → σ}
    (hh : Computable fun x : α × β × σ => h x.1 x.2.1 x.2.2) (hs : Computable s) :
    Computable fun a => (f a).foldr (h a) (s a) :=
  (foldl (inverse_symm hf) (h := fun a x y => h a y x)
    (hh.comp (Computable.fst.pair ((snd Computable.snd).pair (computable_fst_computable_function_closure_5 Computable.snd)))) hs).of_eq
    fun a => by simp [List.foldl_reverse]

@[fun_prop] theorem map {h : α → β → σ} (hh : Computable fun x : α × β => h x.1 x.2) :
    Computable fun a => (f a).map (h a) :=
  (foldr hf (h := fun a b l => h a b :: l) (s := fun _ => [])
    (primrec_fin_cons (snd Computable.snd) (hh.comp (Computable.fst.pair (computable_fst_computable_function_closure_5 Computable.snd))))
    (Computable.const _)).of_eq fun a => by induction f a <;> simp [*]

@[fun_prop] theorem computable_list_flatMap {h : α → β → List σ} (hh : Computable fun x : α × β => h x.1 x.2) :
    Computable fun a => (f a).flatMap (h a) :=
  (foldr hf (h := fun a b l => h a b ++ l) (s := fun _ => [])
    (computable_append_computable_function_closure_5 (hh.comp (Computable.fst.pair (computable_fst_computable_function_closure_5 Computable.snd))) (snd Computable.snd))
    (Computable.const _)).of_eq fun a => by induction f a <;> simp [*]

@[fun_prop] theorem computable_list_filter {h : α → β → Bool} (hh : Computable fun x : α × β => h x.1 x.2) :
    Computable fun a => (f a).filter (h a) :=
  (foldr hf (h := fun a b l => bif h a b then b :: l else l) (s := fun _ => [])
    (computable_cond (hh.comp (Computable.fst.pair (computable_fst_computable_function_closure_5 Computable.snd)))
      (primrec_fin_cons (snd Computable.snd) (computable_fst_computable_function_closure_5 Computable.snd)) (snd Computable.snd))
    (Computable.const _)).of_eq fun a => by
    induction f a with
    | nil => rfl
    | cons b l ih => cases h2 : h a b <;> simp [h2, ← ih]

@[fun_prop] theorem computable_list_sublists : Computable fun a => (f a).sublists' :=
  (foldr hf (h := fun _ b (l : List (List β)) => l ++ l.map fun x => b :: x) (s := fun _ => [[]])
    (by fun_prop) (Computable.const _)).of_eq fun a => by
    induction f a with
    | nil => rfl
    | cons b l ih => simp [List.sublists'_cons, ← ih]

end List

@[fun_prop] theorem computable_nat_list_sum {f : α → List ℕ} (hf : Computable f) : Computable fun a => (f a).sum :=
  (foldr hf (h := fun _ b s => b + s) (s := fun _ => 0) (by fun_prop) (by fun_prop)).of_eq
    fun a => by induction f a <;> simp [*]

@[fun_prop] theorem computable_int_list_sum {f : α → List ℤ} (hf : Computable f) : Computable fun a => (f a).sum :=
  (foldr hf (h := fun _ b s => b + s) (s := fun _ => 0) (by fun_prop) (by fun_prop)).of_eq
    fun a => by induction f a <;> simp [*]

@[fun_prop] theorem computable_list_replicate {n : α → ℕ} {x : α → β} (hn : Computable n) (hx : Computable x) :
    Computable fun a => List.replicate (n a) (x a) :=
  (map (computable_list_range_computable_function_closure_5 hn) (h := fun a _ => x a) (by fun_prop)).of_eq fun a => by simp

section Pred
variable {p q : α → Prop}

theorem computable_pred_comp_computable_function_closure_5 {p : β → Prop} (hp : ComputablePred p) {g : α → β} (hg : Computable g) :
    ComputablePred fun a => p (g a) := by
  classical
  exact (hp.decide.comp hg).computablePred

theorem computable_pred_and_computable_function_closure_5 (hp : ComputablePred p) (hq : ComputablePred q) : ComputablePred fun a => p a ∧ q a := by
  classical
  exact Computable.computablePred ((computable_binary_composition_computable_function_closure_5 Primrec.and hp.decide hq.decide).of_eq fun a => by simp)

theorem computable_pred_or_computable_function_closure_5 (hp : ComputablePred p) (hq : ComputablePred q) : ComputablePred fun a => p a ∨ q a :=
  (computable_pred_and_computable_function_closure_5 hp.not hq.not).not.of_eq fun _ => by tauto

theorem computable_pred_imp_computable_function_closure_5 (hp : ComputablePred p) (hq : ComputablePred q) : ComputablePred fun a => p a → q a :=
  (computable_pred_and_computable_function_closure_5 hp hq.not).not.of_eq fun _ => by tauto

theorem computable_pred_iff_computable_function_closure_5 (hp : ComputablePred p) (hq : ComputablePred q) : ComputablePred fun a => p a ↔ q a :=
  (computable_pred_and_computable_function_closure_5 (computable_pred_imp_computable_function_closure_5 hp hq) (computable_pred_imp_computable_function_closure_5 hq hp)).of_eq fun _ => by tauto

theorem computable_pred_eq_computable_function_closure_5 {f g : α → β} (hf : Computable f) (hg : Computable g) :
    ComputablePred fun a => f a = g a :=
  computable_pred_comp_computable_function_closure_5 (PrimrecPred.computablePred (Primrec.eq (α := β))) (hf.pair hg)

theorem computable_pred_nat_le_computable_function_closure_5 {f g : α → ℕ} (hf : Computable f) (hg : Computable g) :
    ComputablePred fun a => f a ≤ g a :=
  computable_pred_comp_computable_function_closure_5 (PrimrecPred.computablePred Primrec.nat_le) (hf.pair hg)

theorem computable_pred_nat_lt_computable_function_closure_5 {f g : α → ℕ} (hf : Computable f) (hg : Computable g) :
    ComputablePred fun a => f a < g a := computable_pred_nat_le_computable_function_closure_5 (computable_succ_computable_function_closure_5 hf) hg

theorem computable_pred_nat_dvd {f g : α → ℕ} (hf : Computable f) (hg : Computable g) :
    ComputablePred fun a => f a ∣ g a :=
  (computable_pred_eq_computable_function_closure_5 (computable_int_mod hg hf) (const 0)).of_eq fun _ => (Nat.dvd_iff_mod_eq_zero ..).symm

theorem computable_pred_int_dvd {f g : α → ℤ} (hf : Computable f) (hg : Computable g) :
    ComputablePred fun a => f a ∣ g a :=
  (computable_pred_nat_dvd (nat_abs_primrec hf) (nat_abs_primrec hg)).of_eq fun _ => Int.natAbs_dvd_natAbs

theorem computable_pred_forall_mem_list_computable_function_closure_5 {r : α → β → Prop} (hr : ComputablePred fun x : α × β => r x.1 x.2) {l : α → List β}
    (hl : Computable l) : ComputablePred fun a => ∀ b ∈ l a, r a b := by
  classical
  exact (computable_pred_eq_computable_function_closure_5 (computable_list_filter hl (h := fun a b => decide (r a b)) hr.decide) hl).of_eq fun a => by simp

theorem computable_pred_exists_mem_list_computable_function_closure_5 {r : α → β → Prop} (hr : ComputablePred fun x : α × β => r x.1 x.2) {l : α → List β}
    (hl : Computable l) : ComputablePred fun a => ∃ b ∈ l a, r a b :=
  (computable_pred_forall_mem_list_computable_function_closure_5 (r := fun a b => ¬ r a b) hr.not hl).not.of_eq fun _ => by simp

theorem computable_pred_mem_list {x : α → β} {l : α → List β} (hx : Computable x) (hl : Computable l) :
    ComputablePred fun a => x a ∈ l a :=
  (computable_pred_exists_mem_list_computable_function_closure_5 (r := fun a b => b = x a) (computable_pred_eq_computable_function_closure_5 (by fun_prop) (by fun_prop)) hl).of_eq fun _ => by simp

theorem computable_pred_finite_forall_computable_function_closure_5 {ι : Type} [Finite ι] {r : ι → α → Prop} (hr : ∀ i, ComputablePred (r i)) :
    ComputablePred fun a => ∀ i, r i a := by
  classical
  have := Fintype.ofFinite ι
  suffices ∀ s : Finset ι, ComputablePred fun a => ∀ i ∈ s, r i a from
    (this Finset.univ).of_eq fun _ => by simp
  intro s
  induction s using Finset.induction_on with
  | empty => exact (computable_pred_eq_computable_function_closure_5 (const 0) (const 0)).of_eq fun _ => by simp
  | insert i s _ ih => exact (computable_pred_and_computable_function_closure_5 (hr i) ih).of_eq fun _ => by simp

theorem computable_pred_prime {f : α → ℕ} (hf : Computable f) : ComputablePred fun a => (f a).Prime :=
  (computable_pred_and_computable_function_closure_5 (computable_pred_nat_le_computable_function_closure_5 (const 2) hf) (computable_pred_forall_mem_list_computable_function_closure_5 (r := fun a m => m ∣ f a → m = 1)
    (computable_pred_imp_computable_function_closure_5 (computable_pred_nat_dvd (by fun_prop) (by fun_prop)) (computable_pred_eq_computable_function_closure_5 (by fun_prop) (by fun_prop))) (computable_list_range_computable_function_closure_5 hf))).of_eq
    fun _ => by simp [Nat.prime_def_lt]

end Pred

example (R : ℕ → List β) (hR : Computable R) (d : β) :
    Computable fun x : (ℕ × ℕ) × List β × (Fin 2 → Fin 2 → ℤ × ℤ) =>
      ((R (x.1.1 + 2)).map fun z => (z, x.2.1.getD x.1.2 d, (x.2.2 0 1).1 * 2),
        fun i j : Fin 2 => x.2.2 j i, [x.1.1, x.1.2.factorial]) := by
  fun_prop

end number_field_discriminant_height_bounds.prime_ideal_containment_set
