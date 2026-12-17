import Proofs.digit_extraction_convolution
import Proofs.enumerable_injection
import Proofs.computable_galois_enumeration

namespace matrix_quadratic_forms_2

open galois_stabilizer_spec Polynomial number_field_discriminant_height_bounds.prime_ideal_containment_set

attribute [local irreducible] Computable

variable [Primcodable algebraic_closure_Q_galois_stabilizer_arithmetic] [computable_ring]

theorem computable_pred_composite : ComputablePred fun x : ((((ℕ × ℕ × ℕ) × List (List algebraic_closure_Q_galois_stabilizer_arithmetic)) × algebraic_closure_Q_galois_stabilizer_arithmetic) × ℕ) × ℕ =>
    twisted_convolution_condition x.1.1.1.1.1 x.1.1.1.1.2.1 x.1.1.1.1.2.2 x.1.1.2 (fun L B => (x.1.1.1.2.getD L []).getD B 0) x.1.2 x.2 := by
  unfold twisted_convolution_condition combine_digit_vectors digit_extraction_high digit_extraction_low
  exact computable_pred_eq_computable_function_closure_5 (by fun_prop) (by fun_prop)

theorem computable_pred_divisibility_and_bilinear : ComputablePred fun x : (ℕ × ℕ × ℕ) × List (List algebraic_closure_Q_galois_stabilizer_arithmetic) => x.1.2.2 ≠ 0 ∧ 8 ∣ x.1.2.1 ∧
    x.1.2.1 ∣ x.1.2.2 ∧ has_complex_multiplication_realization (g := x.1.1) (N := x.1.2.1) (M := x.1.2.2) (s := x.1.2.1 * x.1.2.2) fun l b =>
      (x.2.getD (pair_to_fin_equiv l) []).getD (pair_to_fin_equiv b) 0 := by
  obtain ⟨D, T, hD, hT, h⟩ := main_equivalence_with_computable_bounds
  obtain ⟨e, he⟩ := galois_stabilizer_arithmetic.exists_enumerable_injection computable_ring.add computable_ring.mul
  obtain ⟨R, hR, mem⟩ := number_field_discriminant_height_bounds.galois_stable_sets_ring_automorphisms.computable_enumeration_of_set_galois_stable_sets_ring_automorphisms
  let y (x : (ℕ × ℕ × ℕ) × List (List algebraic_closure_Q_galois_stabilizer_arithmetic)) : List algebraic_closure_Q_galois_stabilizer_arithmetic := (List.range (x.1.2.2 ^ x.1.1 * x.1.2.2 ^ x.1.1)).map fun j =>
    (x.2.getD (combine_digit_vectors (x.1.2.1 * x.1.2.2) x.1.1 (digit_extraction_high x.1.2.2 x.1.1 j) (digit_extraction_low x.1.2.2 x.1.1 j)) []).getD 0 0
  have hy : Computable y := by
    unfold y combine_digit_vectors digit_extraction_high digit_extraction_low
    fun_prop
  have root : ComputablePred fun z : ((ℕ × ℕ × ℕ) × List (List algebraic_closure_Q_galois_stabilizer_arithmetic)) × algebraic_closure_Q_galois_stabilizer_arithmetic => z.2 ^ (2 * z.1.1.2.2 ^ 2) = 1 ∧
      ∀ d ∈ List.range (2 * z.1.1.2.2 ^ 2), z.2 ^ d = 1 → d = 0 :=
    computable_pred_and_computable_function_closure_5 (computable_pred_eq_computable_function_closure_5 (by fun_prop) (.const 1)) (computable_pred_forall_mem_list_computable_function_closure_5 (computable_pred_imp_computable_function_closure_5 (computable_pred_eq_computable_function_closure_5 (by fun_prop) (.const 1)) (computable_pred_eq_computable_function_closure_5 .snd (.const 0))) (by fun_prop))
  have null := computable_pred_comp_computable_function_closure_5 (computable_predicate_equivalences.computable_pred_conjunction he) (g := fun z : ((ℕ × ℕ × ℕ) × List (List algebraic_closure_Q_galois_stabilizer_arithmetic)) × algebraic_closure_Q_galois_stabilizer_arithmetic =>
    (((z.2, z.1.1.1, z.1.1.2.2), D (z.1.1.1 + z.1.1.2.2), T (z.1.1.1 + z.1.1.2.2)), y z.1)) (by fun_prop)
  have rule : ComputablePred fun x : ((ℕ × ℕ × ℕ) × List (List algebraic_closure_Q_galois_stabilizer_arithmetic)) × algebraic_closure_Q_galois_stabilizer_arithmetic =>
      ∀ L ∈ List.range ((x.1.1.2.1 * x.1.1.2.2) ^ x.1.1.1 * (x.1.1.2.1 * x.1.1.2.2) ^ x.1.1.1),
        ∀ B ∈ List.range (x.1.1.2.1 ^ x.1.1.1 * x.1.1.2.1 ^ x.1.1.1),
          twisted_convolution_condition x.1.1.1 x.1.1.2.1 x.1.1.2.2 x.2 (fun L B => (x.1.2.getD L []).getD B 0) L B := by
    refine computable_pred_forall_mem_list_computable_function_closure_5 ?_ (by fun_prop)
    refine computable_pred_forall_mem_list_computable_function_closure_5 ?_ (by fun_prop)
    exact computable_pred_composite
  have some {P : ((ℕ × ℕ × ℕ) × List (List algebraic_closure_Q_galois_stabilizer_arithmetic)) × algebraic_closure_Q_galois_stabilizer_arithmetic → Prop} (k : ComputablePred P) := computable_pred_exists_mem_list_computable_function_closure_5 (r := fun x ζ => P (x, ζ)) k
    (l := fun x : (ℕ × ℕ × ℕ) × List (List algebraic_closure_Q_galois_stabilizer_arithmetic) => R (2 * x.1.2.2 ^ 2)) (by fun_prop)
  have c₁ : Computable fun x : (ℕ × ℕ × ℕ) × List (List algebraic_closure_Q_galois_stabilizer_arithmetic) => x.1.2.1 := by fun_prop
  have c₂ : Computable fun x : (ℕ × ℕ × ℕ) × List (List algebraic_closure_Q_galois_stabilizer_arithmetic) => x.1.2.2 := by fun_prop
  refine (computable_pred_and_computable_function_closure_5 (computable_pred_eq_computable_function_closure_5 c₂ (.const 0)).not (computable_pred_and_computable_function_closure_5 (computable_pred_nat_dvd (.const 8) c₁) (computable_pred_and_computable_function_closure_5 (computable_pred_nat_dvd c₁ c₂)
    (some (computable_pred_and_computable_function_closure_5 root (computable_pred_and_computable_function_closure_5 null rule)))))).of_eq
    fun ⟨⟨g, N, M⟩, w⟩ => and_congr_right fun M₀ => and_congr_right fun z_sub_x_ne_zero =>
        and_congr_right fun hM => ?_
  have pos : 0 < 2 * M ^ 2 := Nat.mul_pos two_pos (pow_pos (Nat.pos_of_ne_zero M₀) 2)
  refine .trans (exists_congr fun ζ => ?_) (h g N M (fun L B => (w.getD L []).getD B 0)
    (fun j => (y ((g, N, M), w)).getD j 0) M₀ z_sub_x_ne_zero hM fun j l => by simp [y, l]).symm
  simp only [List.mem_range, ← and_assoc]
  refine and_congr_left' (and_congr_left' (and_congr_left' ⟨fun k => .mk_of_lt _ pos k.1.2 fun d a b c =>
    a.ne' (k.2 d b c), fun k => ⟨⟨(mem _ _).2 ⟨X ^ (2 * M ^ 2) - C 1, X_pow_sub_C_ne_zero pos 1,
      natDegree_X_pow_sub_C.le, fun i => ?_, by simp [k.pow_eq_one]⟩, k.pow_eq_one⟩, fun d a b =>
        Nat.eq_zero_of_dvd_of_lt (k.dvd_of_pow_eq_one d b) a⟩⟩))
  rw [coeff_sub, coeff_X_pow, coeff_C]
  split_ifs <;> simp <;> omega

end matrix_quadratic_forms_2
