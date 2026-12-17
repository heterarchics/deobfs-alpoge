module
public import Proofs.bounded_solution_recurrence_bounds

@[expose] public section

namespace bounded_height_framework.diophantine_approximation_bounds_2.height_and_lattice_definitions

open Encodable

private lemma encode_int_equiv_nat_sum_nat (z : ℤ) :
    encode (Equiv.intEquivNatSumNat z) = encode z := by
  cases z <;> rfl

private lemma int_equiv_nat_sum_nat_primrec : Primrec (Equiv.intEquivNatSumNat : ℤ → ℕ ⊕ ℕ) :=
  Primrec.encode_iff.1 (Primrec.encode.of_eq fun z => (encode_int_equiv_nat_sum_nat z).symm)

private lemma nat_sum_nat_equiv_int_primrec :
    Primrec (Equiv.intEquivNatSumNat.symm : ℕ ⊕ ℕ → ℤ) :=
  Primrec.encode_iff.1 (Primrec.encode.of_eq fun s => by
    rw [← encode_int_equiv_nat_sum_nat, Equiv.apply_symm_apply])

private def int_to_nat_pair (z : ℤ) : ℕ × ℕ := (z.toNat, (-z).toNat)

private def nat_pair_to_int (p : ℕ × ℕ) : ℤ := (p.1 : ℤ) - p.2

private lemma primrec_int_negation : Primrec int_to_nat_pair := by
  refine (Primrec.sumCasesOn int_equiv_nat_sum_nat_primrec
    (Primrec.pair Primrec.snd (Primrec.const 0)).to₂
    (Primrec.pair (Primrec.const 0) (Primrec.succ.comp Primrec.snd)).to₂).of_eq fun z => ?_
  cases z with
  | ofNat n => change (n, 0) = (n, (-(n : ℤ)).toNat); simp
  | negSucc n => rfl

private lemma primrec_int_pred : Primrec nat_pair_to_int := by
  have hle : PrimrecPred fun p : ℕ × ℕ => p.2 ≤ p.1 :=
    Primrec.nat_le.comp Primrec.snd Primrec.fst
  refine (Primrec.ite hle
    (nat_sum_nat_equiv_int_primrec.comp
      (Primrec.sumInl.comp (Primrec.nat_sub.comp Primrec.fst Primrec.snd)))
    (nat_sum_nat_equiv_int_primrec.comp
      (Primrec.sumInr.comp (Primrec.nat_sub.comp
        (Primrec.nat_sub.comp Primrec.snd Primrec.fst) (Primrec.const 1))))).of_eq ?_
  rintro ⟨a, b⟩
  simp only [nat_pair_to_int]
  split_ifs with h
  · change ((a - b : ℕ) : ℤ) = _
    push_cast [h]
    ring
  · change Int.negSucc (b - a - 1) = _
    rw [Int.negSucc_eq]
    push_cast [show 1 ≤ b - a by omega, show a ≤ b by omega]
    ring

private lemma primrec_int_addition_height_and_lattice_definitions : Primrec₂ ((· + ·) : ℤ → ℤ → ℤ) := by
  have h1 := primrec_int_negation.comp (Primrec.fst : Primrec fun p : ℤ × ℤ => p.1)
  have h2 := primrec_int_negation.comp (Primrec.snd : Primrec fun p : ℤ × ℤ => p.2)
  refine (primrec_int_pred.comp (Primrec.pair
    (Primrec.nat_add.comp (Primrec.fst.comp h1) (Primrec.fst.comp h2))
    (Primrec.nat_add.comp (Primrec.snd.comp h1) (Primrec.snd.comp h2)))).of_eq ?_
  rintro ⟨z, w⟩
  have hz := Int.toNat_sub_toNat_neg z
  have hw := Int.toNat_sub_toNat_neg w
  simp only [nat_pair_to_int, int_to_nat_pair]
  push_cast
  linear_combination hz + hw

private lemma primrec_int_multiplication_height_and_lattice_definitions : Primrec₂ ((· * ·) : ℤ → ℤ → ℤ) := by
  have h1 := primrec_int_negation.comp (Primrec.fst : Primrec fun p : ℤ × ℤ => p.1)
  have h2 := primrec_int_negation.comp (Primrec.snd : Primrec fun p : ℤ × ℤ => p.2)
  refine (primrec_int_pred.comp (Primrec.pair
    (Primrec.nat_add.comp (Primrec.nat_mul.comp (Primrec.fst.comp h1) (Primrec.fst.comp h2))
      (Primrec.nat_mul.comp (Primrec.snd.comp h1) (Primrec.snd.comp h2)))
    (Primrec.nat_add.comp (Primrec.nat_mul.comp (Primrec.fst.comp h1) (Primrec.snd.comp h2))
      (Primrec.nat_mul.comp (Primrec.snd.comp h1) (Primrec.fst.comp h2))))).of_eq ?_
  rintro ⟨z, w⟩
  have hz := Int.toNat_sub_toNat_neg z
  have hw := Int.toNat_sub_toNat_neg w
  simp only [nat_pair_to_int, int_to_nat_pair]
  push_cast
  linear_combination ((w.toNat : ℤ) - ((-w).toNat : ℤ)) * hz + z * hw

private lemma primrec_list_sum_int_height_and_lattice_definitions : Primrec (List.sum : List ℤ → ℤ) :=
  (Primrec.list_foldr Primrec.id (Primrec.const 0)
    (primrec_int_addition_height_and_lattice_definitions.comp (Primrec.fst.comp Primrec.snd) (Primrec.snd.comp Primrec.snd)).to₂).of_eq
    fun l => by induction l <;> simp_all

private def convolution_coefficient (c w : List ℤ) : ℤ :=
  ((List.range c.length).map fun j => c.getD j 0 * w.getD (c.length - 1 - j) 0).sum

private def linear_recurrence_step_height_and_lattice_definitions_3 (c w : List ℤ) : List ℤ := w.tail ++ [convolution_coefficient c w]

private def initial_state_from_u0 (c u0 : List ℤ) : List ℤ :=
  (List.range c.length).map fun i => u0.getD i 0

private def linear_recurrence_iterate (c u0 : List ℤ) (k : ℕ) : ℤ :=
  ((linear_recurrence_step_height_and_lattice_definitions_3 c)^[k] (initial_state_from_u0 c u0)).getD 0 0

private lemma convolution_coefficient_eq_sum (c : List ℤ) (s : Fin c.length → ℤ) :
    convolution_coefficient c (List.ofFn s) = ∑ i : Fin c.length, c.get i * s (Fin.rev i) := by
  rw [← List.sum_ofFn, convolution_coefficient]
  congr 1
  apply List.ext_getElem (by simp)
  intro j h1 h2
  simp only [List.length_map, List.length_range] at h1
  simp [List.getD_eq_getElem?_getD, List.getElem?_ofFn, Fin.rev, h1,
    show c.length - 1 - j < c.length by omega, show c.length - (j + 1) = c.length - 1 - j by omega]

private lemma step_eq_ofFn (c : List ℤ) (hN : 0 < c.length) (s : Fin c.length → ℤ) :
    List.ofFn (linear_recurrence_step_height_and_lattice_definitions_2 c.length (fun i => c.get i) s) = linear_recurrence_step_height_and_lattice_definitions_3 c (List.ofFn s) := by
  simp only [linear_recurrence_step_height_and_lattice_definitions_3]
  apply List.ext_getElem (by simp; omega)
  intro j h1 h2
  simp only [List.length_ofFn] at h1
  rw [List.getElem_ofFn, linear_recurrence_step_height_and_lattice_definitions_2]
  split_ifs with h <;> dsimp only at h
  · rw [List.getElem_append_left (by simp; omega)]
    simp
  · rw [List.getElem_append_right (by simp; omega)]
    simp [convolution_coefficient_eq_sum]

private lemma iterate_eq_ofFn (c : List ℤ) (hN : 0 < c.length) (k : ℕ)
    (s : Fin c.length → ℤ) :
    (linear_recurrence_step_height_and_lattice_definitions_3 c)^[k] (List.ofFn s) =
      List.ofFn ((linear_recurrence_step_height_and_lattice_definitions_2 c.length (fun i => c.get i))^[k] s) := by
  induction k with
  | zero => rfl
  | succ k ih => rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ih,
      step_eq_ofFn c hN]

private lemma empty_coefficient_iterate (k : ℕ) :
    (linear_recurrence_step_height_and_lattice_definitions_3 [])^[k] [] = [] ∨ (linear_recurrence_step_height_and_lattice_definitions_3 [])^[k] [] = [0] := by
  induction k with
  | zero => exact Or.inl rfl
  | succ k ih =>
    right
    rw [Function.iterate_succ_apply']
    rcases ih with h | h <;> rw [h] <;> rfl

private lemma iterate_eq_alt_definition (c u0 : List ℤ) (k : ℕ) :
    linear_recurrence_iterate c u0 k = list_recurrence_height_and_lattice_definitions c u0 k := by
  rcases Nat.eq_zero_or_pos c.length with h | hN
  · obtain rfl := List.length_eq_zero_iff.1 h
    have : initial_state_from_u0 [] u0 = [] := rfl
    rw [linear_recurrence_iterate, this, list_recurrence_height_and_lattice_definitions, iterate_recurrence]
    simp only [List.length_nil, Nat.lt_irrefl, ↓reduceDIte]
    rcases empty_coefficient_iterate k with h' | h' <;> rw [h'] <;> rfl
  · have h_analytic : initial_state_from_u0 c u0 = List.ofFn fun i : Fin c.length => u0.getD i 0 := by
      apply List.ext_getElem (by simp [initial_state_from_u0])
      intro j h1 h2
      simp [initial_state_from_u0]
    rw [linear_recurrence_iterate, h_analytic, iterate_eq_ofFn c hN, list_recurrence_height_and_lattice_definitions, iterate_recurrence]
    simp [List.getD_eq_getElem?_getD, hN]

private lemma primrec_convolution_coefficient : Primrec₂ convolution_coefficient := by
  have hN : Primrec fun p : List ℤ × List ℤ => p.1.length := Primrec.list_length.comp Primrec.fst
  have log_height_bound_2 : Primrec₂ fun (p : List ℤ × List ℤ) (j : ℕ) =>
      p.1.getD j 0 * p.2.getD (p.1.length - 1 - j) 0 :=
    primrec_int_multiplication_height_and_lattice_definitions.comp ((Primrec.list_getD 0).comp (Primrec.fst.comp Primrec.fst) Primrec.snd)
      ((Primrec.list_getD 0).comp (Primrec.snd.comp Primrec.fst)
        (Primrec.nat_sub.comp (Primrec.nat_sub.comp (hN.comp Primrec.fst) (Primrec.const 1))
          Primrec.snd))
  exact primrec_list_sum_int_height_and_lattice_definitions.comp (Primrec.list_map (Primrec.list_range.comp hN) log_height_bound_2)

private lemma primrec_linear_recurrence_step : Primrec₂ linear_recurrence_step_height_and_lattice_definitions_3 :=
  Primrec.list_concat.comp (Primrec.list_tail.comp Primrec.snd) primrec_convolution_coefficient

private lemma initial_state_from_u0_is_primitive_recursive : Primrec₂ initial_state_from_u0 :=
  Primrec.list_map (Primrec.list_range.comp (Primrec.list_length.comp Primrec.fst))
    ((Primrec.list_getD 0).comp (Primrec.snd.comp Primrec.fst) Primrec.snd)

private lemma linear_recurrence_iterate_is_primitive_recursive :
    Primrec fun q : (List ℤ × List ℤ) × ℕ => linear_recurrence_iterate q.1.1 q.1.2 q.2 :=
  (Primrec.list_getD 0).comp
    (Primrec.nat_iterate Primrec.snd
      (initial_state_from_u0_is_primitive_recursive.comp (Primrec.fst.comp Primrec.fst) (Primrec.snd.comp Primrec.fst))
      (primrec_linear_recurrence_step.comp (Primrec.fst.comp (Primrec.fst.comp Primrec.fst)) Primrec.snd))
    (Primrec.const 0)

theorem computability_of_recurrence_solver_height_and_lattice_definitions_2 : computability_of_recurrence_solver_height_and_lattice_definitions_3 :=
  (linear_recurrence_iterate_is_primitive_recursive.of_eq fun q => iterate_eq_alt_definition q.1.1 q.1.2 q.2).to_comp

end bounded_height_framework.diophantine_approximation_bounds_2.height_and_lattice_definitions
