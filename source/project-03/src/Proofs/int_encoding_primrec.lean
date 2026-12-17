module
public import Proofs.iterated_sequence_decidability
import Mathlib.Computability.Partrec
import Mathlib.Computability.Primrec.List

@[expose] public section

namespace bounded_height_framework.diophantine_approximation_bounds_2.height_and_lattice_definitions

open Encodable

section Integers

variable {α : Type} [Primcodable α]

private theorem encode_ofNat_x (m : ℕ) : encode (Int.ofNat m) = 2 * m := rfl

private theorem encode_negSucc (m : ℕ) : encode (Int.negSucc m) = 2 * m + 1 := rfl

private theorem toNat_from_encode (z : ℤ) :
    z.toNat = if encode z % 2 = 0 then encode z / 2 else 0 := by
  rcases z with m | m
  · change m = if 2 * m % 2 = 0 then 2 * m / 2 else 0
    split_ifs <;> omega
  · change 0 = if (2 * m + 1) % 2 = 0 then (2 * m + 1) / 2 else 0
    split_ifs <;> omega

private theorem natAbs_from_encode (z : ℤ) : z.natAbs = (encode z + 1) / 2 := by
  rcases z with m | m
  · change m = (2 * m + 1) / 2
    omega
  · change m + 1 = (2 * m + 1 + 1) / 2
    omega

private theorem encode_sub (a b : ℕ) :
    encode ((a : ℤ) - b) = if b ≤ a then 2 * (a - b) else 2 * (b - a) - 1 := by
  split_ifs with h
  · have e : (a : ℤ) - b = Int.ofNat (a - b) := by rw [Int.ofNat_eq_natCast]; omega
    rw [e, encode_ofNat_x]
  · have e : (a : ℤ) - b = Int.negSucc (b - a - 1) := by rw [Int.negSucc_eq]; omega
    rw [e, encode_negSucc]
    omega

private theorem primrec_toNat {f : α → ℤ} (hf : Primrec f) : Primrec fun a => (f a).toNat :=
  ((Primrec.ite (Primrec.eq.comp (Primrec.nat_mod.comp Primrec.id (Primrec.const 2))
      (Primrec.const 0)) (Primrec.nat_div.comp Primrec.id (Primrec.const 2))
      (Primrec.const 0)).comp (Primrec.encode.comp hf)).of_eq fun a =>
    (toNat_from_encode (f a)).symm

private theorem primrec_natAbs {f : α → ℤ} (hf : Primrec f) : Primrec fun a => (f a).natAbs :=
  ((Primrec.nat_div.comp (Primrec.succ.comp Primrec.id) (Primrec.const 2)).comp
      (Primrec.encode.comp hf)).of_eq fun a => (natAbs_from_encode (f a)).symm

private theorem primrec_int_subtraction {f g : α → ℕ} (hf : Primrec f) (hg : Primrec g) :
    Primrec fun a => (f a : ℤ) - g a :=
  Primrec.encode_iff.1 ((Primrec.ite (Primrec.nat_le.comp hg hf)
    (Primrec.nat_mul.comp (Primrec.const 2) (Primrec.nat_sub.comp hf hg))
    (Primrec.nat_sub.comp (Primrec.nat_mul.comp (Primrec.const 2) (Primrec.nat_sub.comp hg hf))
      (Primrec.const 1))).of_eq fun _ => (encode_sub _ _).symm)

private theorem int_decomposition_toNat_natAbs (z : ℤ) : z = (z.toNat : ℤ) - ((z.natAbs - z.toNat : ℕ) : ℤ) := by
  omega

private theorem primrec_int_addition_exponential_and_computability_lemmas {f g : α → ℤ} (hf : Primrec f) (hg : Primrec g) :
    Primrec fun a => f a + g a := by
  refine (primrec_int_subtraction
    (Primrec.nat_add.comp (primrec_toNat hf) (primrec_toNat hg))
    (Primrec.nat_add.comp (Primrec.nat_sub.comp (primrec_natAbs hf) (primrec_toNat hf))
      (Primrec.nat_sub.comp (primrec_natAbs hg) (primrec_toNat hg)))).of_eq fun a => ?_
  conv_rhs => rw [int_decomposition_toNat_natAbs (f a), int_decomposition_toNat_natAbs (g a)]
  push_cast
  ring

private theorem primrec_int_multiplication_exponential_and_computability_lemmas {f g : α → ℤ} (hf : Primrec f) (hg : Primrec g) :
    Primrec fun a => f a * g a := by
  have hpf := primrec_toNat hf
  have hpg := primrec_toNat hg
  have bounded_integer_matrix_span := Primrec.nat_sub.comp (primrec_natAbs hf) hpf
  have hng := Primrec.nat_sub.comp (primrec_natAbs hg) hpg
  refine (primrec_int_subtraction
    (Primrec.nat_add.comp (Primrec.nat_mul.comp hpf hpg) (Primrec.nat_mul.comp bounded_integer_matrix_span hng))
    (Primrec.nat_add.comp (Primrec.nat_mul.comp hpf hng) (Primrec.nat_mul.comp bounded_integer_matrix_span hpg))).of_eq
    fun a => ?_
  conv_rhs => rw [int_decomposition_toNat_natAbs (f a), int_decomposition_toNat_natAbs (g a)]
  push_cast
  ring

private theorem primrec_int_nonneg_decide {f : α → ℤ} (hf : Primrec f) :
    Primrec fun a => decide (0 ≤ f a) :=
  (Primrec.eq.decide.comp (primrec_natAbs hf) (primrec_toNat hf)).of_eq fun a =>
    decide_eq_decide.mpr (by constructor <;> intro h <;> omega)

end Integers

section Lists

private theorem primrec_list_sum_int_exponential_and_computability_lemmas : Primrec (List.sum : List ℤ → ℤ) :=
  (Primrec.list_foldr Primrec.id (Primrec.const 0)
    (primrec_int_addition_exponential_and_computability_lemmas (Primrec.fst.comp Primrec.snd) (Primrec.snd.comp Primrec.snd)).to₂).of_eq
    fun l => by induction l <;> simp_all

private theorem zipWith_mul_sum_eq_range_map (a w : List ℤ) : (List.zipWith (· * ·) a w).sum =
    ((List.range a.length).map fun i => a.getI i * w.getI i).sum := by
  induction a generalizing w with
  | nil => simp
  | cons x a ih =>
    cases w with
    | nil => simp [List.range_succ_eq_map, Function.comp_def]
    | cons y w => simp [List.range_succ_eq_map, ih w, Function.comp_def]

private theorem primrec_zipWith_mul_sum :
    Primrec fun y : List ℤ × List ℤ => (List.zipWith (· * ·) y.1 y.2).sum :=
  (primrec_list_sum_int_exponential_and_computability_lemmas.comp (Primrec.list_map
    (Primrec.list_range.comp (Primrec.list_length.comp Primrec.fst))
    (primrec_int_multiplication_exponential_and_computability_lemmas (Primrec.list_getI.comp (Primrec.fst.comp Primrec.fst) Primrec.snd)
      (Primrec.list_getI.comp (Primrec.snd.comp Primrec.fst) Primrec.snd)).to₂)).of_eq
    fun y => (zipWith_mul_sum_eq_range_map y.1 y.2).symm

private theorem primrec_exponential_and_computability_lemmas_2 :
    Primrec fun y : List ℤ × List ℤ => iterate_step_height_and_lattice_definitions y.1 y.2 :=
  (Primrec.list_append.comp (Primrec.list_tail.comp Primrec.snd)
    (Primrec.list_cons.comp primrec_zipWith_mul_sum (Primrec.const []))).of_eq fun _ => rfl

private theorem headI_eq_headD_zero (l : List ℤ) : l.headI = l.headD 0 := by
  cases l <;> rfl

private theorem primrec_of_sequence_fn :
    Primrec fun x : (List ℤ × List ℤ) × ℕ => iterate_head_value x.1.1 x.1.2 x.2 :=
  (Primrec.list_headI.comp (Primrec.nat_iterate Primrec.snd (Primrec.snd.comp Primrec.fst)
    (primrec_exponential_and_computability_lemmas_2.comp
      ((Primrec.fst.comp (Primrec.fst.comp Primrec.fst)).pair Primrec.snd)).to₂)).of_eq
    fun _ => headI_eq_headD_zero _

private theorem primrec_of_pair_fn :
    Primrec fun p : List ℤ × List ℤ => max_nat_abs_bound p.1 p.2 :=
  (Primrec.list_foldr (Primrec.list_map (Primrec.list_append.comp Primrec.fst Primrec.snd)
    (primrec_natAbs Primrec.snd).to₂) (Primrec.const 0)
    (Primrec.nat_max.comp (Primrec.fst.comp Primrec.snd) (Primrec.snd.comp Primrec.snd)).to₂).of_eq
    fun _ => rfl

private def all_nonneg_up_to (p : List ℤ × List ℤ) (n : ℕ) : Bool :=
  (List.range (n + 1)).foldr (fun m b => decide (0 ≤ iterate_head_value p.1 p.2 m) && b) true

private theorem primrec_all_nonneg_up_to :
    Primrec fun x : (List ℤ × List ℤ) × ℕ => all_nonneg_up_to x.1 x.2 :=
  (Primrec.list_foldr (Primrec.list_range.comp (Primrec.succ.comp Primrec.snd)) (Primrec.const true)
    (Primrec.and.comp (primrec_int_nonneg_decide (primrec_of_sequence_fn.comp
      ((Primrec.fst.comp Primrec.fst).pair (Primrec.fst.comp Primrec.snd))))
      (Primrec.snd.comp Primrec.snd)).to₂).of_eq fun _ => rfl

private theorem all_nonneg_up_to_correct (p : List ℤ × List ℤ) (n : ℕ) :
    all_nonneg_up_to p n = true ↔ ∀ m ≤ n, 0 ≤ iterate_head_value p.1 p.2 m := by
  have key : ∀ l : List ℕ, l.foldr (fun m b => decide (0 ≤ iterate_head_value p.1 p.2 m) && b) true =
      true ↔ ∀ m ∈ l, 0 ≤ iterate_head_value p.1 p.2 m := by
    intro l
    induction l <;> simp_all
  rw [all_nonneg_up_to, key]
  simp [List.mem_range]

end Lists

section Window

variable (a init : List ℤ)

private theorem iterate_preserves_length (hk : 0 < init.length) (m : ℕ) :
    ((iterate_step_height_and_lattice_definitions a)^[m] init).length = init.length := by
  induction m with
  | zero => rfl
  | succ m ih =>
    rw [Function.iterate_succ_apply', iterate_step_height_and_lattice_definitions, List.length_append, List.length_tail, ih,
      List.length_singleton]
    omega

private theorem iterate_getI_eq_shifted_eval (hk : 0 < init.length) :
    ∀ i m, i < init.length →
      ((iterate_step_height_and_lattice_definitions a)^[m] init).getI i = iterate_head_value a init (m + i) := by
  intro i
  induction i with
  | zero =>
    intro m _
    rw [add_zero, iterate_head_value, ← headI_eq_headD_zero]
    cases (iterate_step_height_and_lattice_definitions a)^[m] init <;> rfl
  | succ i ih =>
    intro m hi
    have hlen := iterate_preserves_length a init hk m
    rw [show m + (i + 1) = m + 1 + i by omega, ← ih (m + 1) (by omega),
      Function.iterate_succ_apply', iterate_step_height_and_lattice_definitions]
    generalize (iterate_step_height_and_lattice_definitions a)^[m] init = w at hlen ⊢
    cases w with
    | nil => simp at hlen; omega
    | cons x w =>
      simp only [List.length_cons] at hlen
      rw [List.tail_cons, List.getI_cons_succ, List.getI_append _ _ _ (by omega)]

private theorem append_singleton_getI_last (d : ℤ) :
    ∀ l : List ℤ, (l ++ [d]).getI l.length = d := by
  intro l
  induction l <;> simp_all

private theorem range_map_sum_eq_finset_sum (g : ℕ → ℤ) (n : ℕ) :
    ((List.range n).map g).sum = ∑ i ∈ Finset.range n, g i := by
  induction n with
  | zero => simp
  | succ n ih => simp [List.range_succ, Finset.sum_range_succ, ih]

private theorem eval_satisfies_bound_when_lengths_match (hlen : init.length = a.length) (hk : 0 < a.length) :
    satisfies_linear_recurrence (fun i : Fin a.length => a.get i) (iterate_head_value a init) := by
  intro m
  have hk' : 0 < init.length := hlen ▸ hk
  have hw := iterate_preserves_length a init hk' m
  rw [show m + a.length = m + 1 + (init.length - 1) by omega,
    ← iterate_getI_eq_shifted_eval a init hk' _ _ (by omega), Function.iterate_succ_apply',
    iterate_step_height_and_lattice_definitions]
  have ht : ((iterate_step_height_and_lattice_definitions a)^[m] init).tail.length = init.length - 1 := by
    rw [List.length_tail, hw]
  rw [← ht, append_singleton_getI_last, zipWith_mul_sum_eq_range_map, range_map_sum_eq_finset_sum, ← Fin.sum_univ_eq_sum_range]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [List.getI_eq_getElem _ i.2, iterate_getI_eq_shifted_eval a init hk' _ _ (by omega)]
  rfl

private theorem eval_empty_lists_is_zero (m : ℕ) : iterate_head_value [] [] m = 0 := by
  have key : ∀ m, (iterate_step_height_and_lattice_definitions [])^[m] [] = [] ∨ (iterate_step_height_and_lattice_definitions [])^[m] [] = [0] := by
    intro m
    induction m with
    | zero => exact Or.inl rfl
    | succ m ih =>
      rw [Function.iterate_succ_apply']
      rcases ih with h | h <;> simp [h, iterate_step_height_and_lattice_definitions]
  rcases key m with h | h <;> simp [iterate_head_value, h]

private theorem abs_bound_by_max_on_concat {z : ℤ} (hz : z ∈ a ++ init) :
    |z| ≤ (max_nat_abs_bound a init : ℤ) := by
  have key : ∀ l : List ℕ, ∀ x ∈ l, x ≤ l.foldr max 0 := by
    intro l
    induction l with
    | nil => simp
    | cons y l ih =>
      intro x hx
      rw [List.foldr_cons]
      rcases List.mem_cons.1 hx with rfl | hx
      · exact le_max_left _ _
      · exact le_max_of_le_right (ih x hx)
  rw [Int.abs_eq_natAbs]
  exact_mod_cast key _ _ (List.mem_map_of_mem hz)

private theorem sequence_properties_under_init (hs : valid_polynomial_input a init) :
    bounded_recurrence_conditions a.length (max_nat_abs_bound a init) (fun i : Fin a.length => a.get i)
      (iterate_head_value a init) := by
  refine ⟨?_, hs.2.1, hs.2.2, fun i => ?_, fun i hi => ?_⟩
  · rcases Nat.eq_zero_or_pos a.length with h | h
    · have ha : a = [] := List.length_eq_zero_iff.1 h
      have hi : init = [] := List.length_eq_zero_iff.1 (hs.1.trans h)
      subst ha hi
      intro m
      simp [eval_empty_lists_is_zero]
    · exact eval_satisfies_bound_when_lengths_match a init hs.1 h
  · exact abs_bound_by_max_on_concat a init (List.mem_append_left _ (List.get_mem a i))
  · have hk : 0 < init.length := by have := hs.1; omega
    have hi' : i < init.length := by have := hs.1; omega
    have e := iterate_getI_eq_shifted_eval                a init hk i 0 hi'
    rw [Function.iterate_zero_apply, zero_add, List.getI_eq_getElem _ hi'] at e
    rw [← e]
    exact abs_bound_by_max_on_concat a init             (List.mem_append_right _ (List.getElem_mem hi'))

end Window

theorem decidability_with_computable_pair_height_and_lattice_definitions_3 : decidability_with_computable_pair_height_and_lattice_definitions_2 := by
  intro N hN hfin
  refine ⟨fun p => all_nonneg_up_to p (N p.1.length (max_nat_abs_bound p.1 p.2)), ?_, ?_⟩
  · have hP : Computable₂ all_nonneg_up_to := primrec_all_nonneg_up_to.to_comp
    have hc : Computable fun p : List ℤ × List ℤ => N p.1.length (max_nat_abs_bound p.1 p.2) :=
      hN.comp (Computable.list_length.comp Computable.fst) primrec_of_pair_fn.to_comp
    exact hP.comp Computable.id hc
  · intro a init hs
    rw [all_nonneg_up_to_correct]
    exact ⟨fun h => hfin _ _ _ _ (sequence_properties_under_init a init hs) h,
      fun h m _ => h m⟩

end bounded_height_framework.diophantine_approximation_bounds_2.height_and_lattice_definitions
