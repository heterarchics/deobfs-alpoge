module
public import Proofs.bounded_height_diophantine
import Mathlib.Computability.RE
import Mathlib.Algebra.BigOperators.Fin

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
  · show m = if 2 * m % 2 = 0 then 2 * m / 2 else 0
    split_ifs <;> omega
  · show 0 = if (2 * m + 1) % 2 = 0 then (2 * m + 1) / 2 else 0
    split_ifs <;> omega

private theorem natAbs_from_encode (z : ℤ) : z.natAbs = (encode z + 1) / 2 := by
  rcases z with m | m
  · show m = (2 * m + 1) / 2
    omega
  · show m + 1 = (2 * m + 1 + 1) / 2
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

private theorem nat_to_int_primrec {f : α → ℕ} (hf : Primrec f) : Primrec fun a => (f a : ℤ) :=
  (primrec_int_subtraction hf (Primrec.const 0)).of_eq fun a => by simp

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

end Integers

section Search

variable {α : Type} [Primcodable α]

private theorem fin_sum_primrec {M : Type} [AddCommMonoid M] [Primcodable M]
    (bound_add_diophantine_approximation_bounds_7 : Primrec fun p : M × M => p.1 + p.2) :
    ∀ {n : ℕ} {f : α → Fin n → M}, (∀ i, Primrec fun a => f a i) → Primrec fun a => ∑ i, f a i
  | 0, f, _ => by simpa using (Primrec.const (0 : M) : Primrec fun _ : α => (0 : M))
  | n + 1, f, hf => by
    simp only [Fin.sum_univ_succ]
    exact bound_add_diophantine_approximation_bounds_7.comp ((hf 0).pair (fin_sum_primrec bound_add_diophantine_approximation_bounds_7 fun i => hf i.succ))

private theorem fin_forall_primrec_pred :
    ∀ {n : ℕ} {P : α → Fin n → Prop}, (∀ i, PrimrecPred fun a => P a i) →
      PrimrecPred fun a => ∀ i, P a i
  | 0, P, _ => (Primrec.primrecPred (p := fun _ : α => True) (by simpa using
      (Primrec.const true : Primrec fun _ : α => true))).of_eq fun a => by simp
  | n + 1, P, hP => ((hP 0).and (fin_forall_primrec_pred fun i => hP i.succ)).of_eq fun _ =>
      Fin.forall_fin_succ.symm

private theorem primrec_fst_component {σ : Type} [Primcodable σ] {n : ℕ} {f : α → Fin n → σ}
    (hf : Primrec f) (i : Fin n) : Primrec fun a => f a i :=
  Primrec.fin_app.comp hf (Primrec.const i)

private theorem primrecNat_prime : PrimrecPred Nat.Prime := by
  have h : PrimrecRel fun m p : ℕ => ¬ p % m = 0 ∨ m = 1 :=
    ((Primrec.eq.comp (Primrec.nat_mod.comp Primrec.snd Primrec.fst) (Primrec.const 0)).not).or
      (Primrec.eq.comp Primrec.fst (Primrec.const 1))
  refine ((Primrec.nat_le.comp (Primrec.const 2) Primrec.id).and
    (h.forall_lt.comp Primrec.id Primrec.id)).of_eq fun p => ?_
  rw [Nat.prime_def_lt]
  exact and_congr_right fun _ => forall₂_congr fun m _ => by
    rw [Nat.dvd_iff_mod_eq_zero, imp_iff_not_or]
    exact Iff.rfl

private abbrev diophantine_tuple_type (s L D : ℕ) :=
  (Fin s → ℕ) × (Fin L → Fin s → ℤ) × (Fin L → Fin D → ℤ) × (Fin L → ℤ)

variable {s L D : ℕ}

private def tuple_component_sum (x : diophantine_tuple_type s L D) : ℕ :=
  ∑ i, x.1 i + ∑ r, ∑ i, (x.2.1 r i).natAbs + ∑ r, ∑ d, (x.2.2.1 r d).natAbs +
    ∑ r, (x.2.2.2 r).natAbs

private def base_n_digits (N k : ℕ) : Fin s → ℕ := fun i => k / (N + 1) ^ (i : ℕ) % (N + 1)

private def balanced_base_digits (N k : ℕ) : Fin D → ℤ :=
  fun d => ((k / (2 * N + 1) ^ (d : ℕ) % (2 * N + 1) : ℕ) : ℤ) - N

private def prime_tuple_satisfiability (y : diophantine_tuple_type s L D × ℕ) : Prop :=
  (∀ i, (y.1.1 i).Prime) ∧ ∃ k ∈ List.range ((y.2 + 1) ^ s),
    ∃ k' ∈ List.range ((2 * y.2 + 1) ^ D),
      polynomial_exponential_diophantine y.1.1 y.1.2.1 y.1.2.2.1 y.1.2.2.2 (base_n_digits y.2 k) (balanced_base_digits y.2 k')

private theorem tuple_sum_is_primitive_recursive : Primrec (tuple_component_sum (s := s) (L := L) (D := D)) := by
  have hn : Primrec fun p : ℕ × ℕ => p.1 + p.2 := Primrec.nat_add
  have h1 : Primrec fun x : diophantine_tuple_type s L D => x.1 := Primrec.fst
  have h2 : Primrec fun x : diophantine_tuple_type s L D => x.2.1 := Primrec.fst.comp Primrec.snd
  have h3 : Primrec fun x : diophantine_tuple_type s L D => x.2.2.1 :=
    Primrec.fst.comp (Primrec.snd.comp Primrec.snd)
  have h4 : Primrec fun x : diophantine_tuple_type s L D => x.2.2.2 :=
    Primrec.snd.comp (Primrec.snd.comp Primrec.snd)
  exact Primrec.nat_add.comp (Primrec.nat_add.comp (Primrec.nat_add.comp
    (fin_sum_primrec hn fun i => primrec_fst_component h1 i)
    (fin_sum_primrec hn fun r => fin_sum_primrec hn fun i =>
      primrec_natAbs (primrec_fst_component (primrec_fst_component h2 r) i)))
    (fin_sum_primrec hn fun r => fin_sum_primrec hn fun d =>
      primrec_natAbs (primrec_fst_component (primrec_fst_component h3 r) d)))
    (fin_sum_primrec hn fun r => primrec_natAbs (primrec_fst_component h4 r))

private theorem digit_predicate_primitive_recursive :
    PrimrecRel fun (k' : ℕ) (y : (diophantine_tuple_type s L D × ℕ) × ℕ) =>
      polynomial_exponential_diophantine y.1.1.1 y.1.1.2.1 y.1.1.2.2.1 y.1.1.2.2.2 (base_n_digits y.1.2 y.2)
        (balanced_base_digits y.1.2 k') := by
  have hz : Primrec fun p : ℤ × ℤ => p.1 + p.2 := primrec_int_addition_exponential_and_computability_lemmas Primrec.fst Primrec.snd
  have hx : Primrec fun p : ℕ × ((diophantine_tuple_type s L D × ℕ) × ℕ) => p.2.1.1 :=
    Primrec.fst.comp (Primrec.fst.comp Primrec.snd)
  have hN : Primrec fun p : ℕ × ((diophantine_tuple_type s L D × ℕ) × ℕ) => p.2.1.2 :=
    Primrec.snd.comp (Primrec.fst.comp Primrec.snd)
  have hk : Primrec fun p : ℕ × ((diophantine_tuple_type s L D × ℕ) × ℕ) => p.2.2 :=
    Primrec.snd.comp Primrec.snd
  have hq : Primrec fun p : ℕ × ((diophantine_tuple_type s L D × ℕ) × ℕ) => p.2.1.1.1 :=
    Primrec.fst.comp hx
  have hC : Primrec fun p : ℕ × ((diophantine_tuple_type s L D × ℕ) × ℕ) => p.2.1.1.2.1 :=
    Primrec.fst.comp (Primrec.snd.comp hx)
  have hC' : Primrec fun p : ℕ × ((diophantine_tuple_type s L D × ℕ) × ℕ) => p.2.1.1.2.2.1 :=
    Primrec.fst.comp (Primrec.snd.comp (Primrec.snd.comp hx))
  have hb : Primrec fun p : ℕ × ((diophantine_tuple_type s L D × ℕ) × ℕ) => p.2.1.1.2.2.2 :=
    Primrec.snd.comp (Primrec.snd.comp (Primrec.snd.comp hx))
  have house_pow_le_pow_house : Primrec₂ ((· ^ ·) : ℕ → ℕ → ℕ) := Primrec₂.unpaired'.1 Nat.Primrec.pow
  have hbase : Primrec fun p : ℕ × ((diophantine_tuple_type s L D × ℕ) × ℕ) => p.2.1.2 + 1 :=
    Primrec.nat_add.comp hN (Primrec.const 1)
  have submodule_morphism_sum : Primrec fun p : ℕ × ((diophantine_tuple_type s L D × ℕ) × ℕ) => 2 * p.2.1.2 + 1 :=
    Primrec.nat_add.comp (Primrec.nat_mul.comp (Primrec.const 2) hN) (Primrec.const 1)
  have he : ∀ i : Fin s, Primrec fun p : ℕ × ((diophantine_tuple_type s L D × ℕ) × ℕ) =>
      base_n_digits (s := s) p.2.1.2 p.2.2 i := fun i =>
    Primrec.nat_mod.comp (Primrec.nat_div.comp hk (house_pow_le_pow_house.comp hbase (Primrec.const (i : ℕ))))
      hbase
  have hw : ∀ d : Fin D, Primrec fun p : ℕ × ((diophantine_tuple_type s L D × ℕ) × ℕ) =>
      balanced_base_digits (D := D) p.2.1.2 p.1 d := fun d =>
    primrec_int_subtraction (Primrec.nat_mod.comp (Primrec.nat_div.comp Primrec.fst
      (house_pow_le_pow_house.comp submodule_morphism_sum (Primrec.const (d : ℕ)))) submodule_morphism_sum) hN
  have ht : ∀ (r : Fin L) (i : Fin s), Primrec fun p : ℕ × ((diophantine_tuple_type s L D × ℕ) × ℕ) =>
      p.2.1.1.2.1 r i * (p.2.1.1.1 i : ℤ) ^ base_n_digits (s := s) p.2.1.2 p.2.2 i := fun r i =>
    (primrec_int_multiplication_exponential_and_computability_lemmas (primrec_fst_component (primrec_fst_component hC r) i)
      (nat_to_int_primrec (house_pow_le_pow_house.comp (primrec_fst_component hq i) (he i)))).of_eq fun _ => by
        rw [Nat.cast_pow]
  have ht' : ∀ (r : Fin L) (d : Fin D), Primrec fun p : ℕ × ((diophantine_tuple_type s L D × ℕ) × ℕ) =>
      p.2.1.1.2.2.1 r d * balanced_base_digits (D := D) p.2.1.2 p.1 d := fun r d =>
    primrec_int_multiplication_exponential_and_computability_lemmas (primrec_fst_component (primrec_fst_component hC' r) d) (hw d)
  have height_bound_bilinear : ∀ r : Fin L, PrimrecPred fun p : ℕ × ((diophantine_tuple_type s L D × ℕ) × ℕ) =>
      ∑ i, p.2.1.1.2.1 r i * (p.2.1.1.1 i : ℤ) ^ base_n_digits (s := s) p.2.1.2 p.2.2 i +
        ∑ d, p.2.1.1.2.2.1 r d * balanced_base_digits (D := D) p.2.1.2 p.1 d = p.2.1.1.2.2.2 r := fun r =>
    Primrec.eq.comp (primrec_int_addition_exponential_and_computability_lemmas (fin_sum_primrec hz (ht r)) (fin_sum_primrec hz (ht' r)))
      (primrec_fst_component hb r)
  exact (fin_forall_primrec_pred height_bound_bilinear).of_eq fun _ => Iff.rfl

private theorem prime_tuple_satisfiability_is_primitive_recursive :
    PrimrecPred (prime_tuple_satisfiability (s := s) (L := L) (D := D)) := by
  have house_pow_le_pow_house : Primrec₂ ((· ^ ·) : ℕ → ℕ → ℕ) := Primrec₂.unpaired'.1 Nat.Primrec.pow
  have h1 : PrimrecPred fun y : (diophantine_tuple_type s L D × ℕ) × ℕ =>
      ∃ k' ∈ List.range ((2 * y.1.2 + 1) ^ D),
        polynomial_exponential_diophantine y.1.1.1 y.1.1.2.1 y.1.1.2.2.1 y.1.1.2.2.2 (base_n_digits y.1.2 y.2)
          (balanced_base_digits y.1.2 k') :=
    digit_predicate_primitive_recursive.exists_mem_list.comp (Primrec.list_range.comp (house_pow_le_pow_house.comp
      (Primrec.nat_add.comp (Primrec.nat_mul.comp (Primrec.const 2)
        (Primrec.snd.comp Primrec.fst)) (Primrec.const 1)) (Primrec.const D))) Primrec.id
  have h2 : PrimrecRel fun (k : ℕ) (y : diophantine_tuple_type s L D × ℕ) =>
      ∃ k' ∈ List.range ((2 * y.2 + 1) ^ D),
        polynomial_exponential_diophantine y.1.1 y.1.2.1 y.1.2.2.1 y.1.2.2.2 (base_n_digits y.2 k) (balanced_base_digits y.2 k') :=
    h1.comp (Primrec.snd.pair Primrec.fst)
  have h3 := h2.exists_mem_list.comp (Primrec.list_range.comp (house_pow_le_pow_house.comp
    (Primrec.nat_add.comp Primrec.snd (Primrec.const 1)) (Primrec.const s))) Primrec.id
  have h4 : PrimrecPred fun y : diophantine_tuple_type s L D × ℕ => ∀ i, (y.1.1 i).Prime :=
    fin_forall_primrec_pred fun i =>
      primrecNat_prime.comp (primrec_fst_component (Primrec.fst.comp Primrec.fst) i)
  exact (h4.and h3).of_eq fun _ => Iff.rfl


private theorem components_bounded_by_sum (x : diophantine_tuple_type s L D) :
    (∀ i, x.1 i ≤ tuple_component_sum x) ∧ (∀ r i, |x.2.1 r i| ≤ tuple_component_sum x) ∧
      (∀ r d, |x.2.2.1 r d| ≤ tuple_component_sum x) ∧ ∀ r, |x.2.2.2 r| ≤ tuple_component_sum x := by
  have h1 : ∀ i, x.1 i ≤ ∑ i, x.1 i := fun i =>
    Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)
  have h2 : ∀ r i, (x.2.1 r i).natAbs ≤ ∑ r, ∑ i, (x.2.1 r i).natAbs := fun r i =>
    (Finset.single_le_sum (f := fun i => (x.2.1 r i).natAbs) (fun _ _ => Nat.zero_le _)
      (Finset.mem_univ i)).trans (Finset.single_le_sum (f := fun r => ∑ i, (x.2.1 r i).natAbs)
        (fun _ _ => Nat.zero_le _) (Finset.mem_univ r))
  have h3 : ∀ r d, (x.2.2.1 r d).natAbs ≤ ∑ r, ∑ d, (x.2.2.1 r d).natAbs := fun r d =>
    (Finset.single_le_sum (f := fun d => (x.2.2.1 r d).natAbs) (fun _ _ => Nat.zero_le _)
      (Finset.mem_univ d)).trans (Finset.single_le_sum (f := fun r => ∑ d, (x.2.2.1 r d).natAbs)
        (fun _ _ => Nat.zero_le _) (Finset.mem_univ r))
  have h4 : ∀ r, (x.2.2.2 r).natAbs ≤ ∑ r, (x.2.2.2 r).natAbs := fun r =>
    Finset.single_le_sum (f := fun r => (x.2.2.2 r).natAbs) (fun _ _ => Nat.zero_le _)
      (Finset.mem_univ r)
  unfold tuple_component_sum
  refine ⟨fun i => ?_, fun r i => ?_, fun r d => ?_, fun r => ?_⟩
  · have := h1 i
    omega
  · rw [Int.abs_eq_natAbs]
    exact_mod_cast (h2 r i).trans (by omega)
  · rw [Int.abs_eq_natAbs]
    exact_mod_cast (h3 r d).trans (by omega)
  · rw [Int.abs_eq_natAbs]
    exact_mod_cast (h4 r).trans (by omega)

private theorem satisfiability_iff_witness_exists {B : ℕ → ℕ → ℕ → ℕ → ℕ} (hB : bounded_solution_property_height_and_lattice_definitions B)
    (x : diophantine_tuple_type s L D) :
    prime_tuple_satisfiability (x, B s L D (tuple_component_sum x)) ↔ (∀ i, (x.1 i).Prime) ∧
      ∃ (n : Fin s → ℕ) (z : Fin D → ℤ), polynomial_exponential_diophantine x.1 x.2.1 x.2.2.1 x.2.2.2 n z := by
  refine and_congr_right fun hq => ⟨?_, ?_⟩
  · rintro ⟨k, -, k', -, h⟩
    exact ⟨_, _, h⟩
  · rintro ⟨n, z, h⟩
    obtain ⟨hs1, pfaffian_as_determinant_of_submatrix, h_unit_valuation_2, h_matroid_closure⟩ := components_bounded_by_sum x
    obtain ⟨n', z', h', hn', hz'⟩ := hB s L D (tuple_component_sum x) x.1 x.2.1 x.2.2.1 x.2.2.2 hq hs1 pfaffian_as_determinant_of_submatrix
      h_unit_valuation_2 h_matroid_closure n z h
    set N := B s L D (tuple_component_sum x)
    let f : Fin s → Fin (N + 1) := fun i => ⟨n' i, Nat.lt_succ_of_le (hn' i)⟩
    let g : Fin D → Fin (2 * N + 1) := fun d => ⟨(z' d + N).toNat, by
      have := abs_le.1 (hz' d)
      omega⟩
    refine ⟨finFunctionFinEquiv f, List.mem_range.2 (finFunctionFinEquiv f).isLt,
      finFunctionFinEquiv g, List.mem_range.2 (finFunctionFinEquiv g).isLt, ?_⟩
    have e1 : base_n_digits N (finFunctionFinEquiv f) = n' := funext fun i => by
      rw [base_n_digits, ← finFunctionFinEquiv_symm_apply_val, Equiv.symm_apply_apply]
    have e2 : balanced_base_digits N (finFunctionFinEquiv g) = z' := funext fun d => by
      rw [balanced_base_digits, ← finFunctionFinEquiv_symm_apply_val, Equiv.symm_apply_apply]
      have := abs_le.1 (hz' d)
      show (((z' d + N).toNat : ℕ) : ℤ) - N = z' d
      omega
    rw [e1, e2]
    exact h'

theorem main_result_51 : computable_implies := by
  intro B hB h_j_bound_2 s L D
  have hN : Computable fun x : diophantine_tuple_type s L D => B (s, L, D, tuple_component_sum x) :=
    hB.comp ((Computable.const s).pair ((Computable.const L).pair
      ((Computable.const D).pair tuple_sum_is_primitive_recursive.to_comp)))
  have hcomp : ComputablePred fun x : diophantine_tuple_type s L D =>
      prime_tuple_satisfiability (x, B (s, L, D, tuple_component_sum x)) := by
    obtain ⟨inst, h_frobenius_defect_eq⟩ := prime_tuple_satisfiability_is_primitive_recursive (s := s) (L := L) (D := D)
    exact ⟨fun x => inst _, h_frobenius_defect_eq.to_comp.comp (Computable.id.pair hN)⟩
  exact hcomp.of_eq fun x => satisfiability_iff_witness_exists (B := fun s L D H => B (s, L, D, H)) h_j_bound_2 x

end Search

end bounded_height_framework.diophantine_approximation_bounds_2.height_and_lattice_definitions
