import Proofs.modular_form_computability
import Proofs.computable_divisibility_predicates
import Proofs.span_orthogonality_finvec
import Proofs.computable_lift_predicates

namespace matrix_quadratic_forms_2

open ring_automorphism_lifting.K Matrix galois_stabilizer_spec number_field_discriminant_height_bounds.prime_ideal_containment_set IntermediateField computable_fin_encoding

variable [Primcodable algebraic_closure_Q_galois_stabilizer_arithmetic] [computable_ring] {α : Type} [Primcodable α] {g k m q d : α → ℕ} {β : α → algebraic_closure_Q_galois_stabilizer_arithmetic}
  {C : α → List ℕ} {W V F : α → List (List algebraic_closure_Q_galois_stabilizer_arithmetic)} {ν O : α → List algebraic_closure_Q_galois_stabilizer_arithmetic}

attribute [local irreducible] Computable in
private theorem computable_pred_divisibility_condition : ComputablePred fun z : ((ℕ × ℕ × ℕ) × List (List algebraic_closure_Q_galois_stabilizer_arithmetic)) × algebraic_closure_Q_galois_stabilizer_arithmetic =>
    z.1.1.2.2 ≠ 0 ∧ 8 ∣ z.1.1.2.1 ∧ z.1.1.2.1 ∣ z.1.1.2.2 ∧
      cm_field_embedding_condition z.2 (g := z.1.1.1) (N := z.1.1.2.1) (M := z.1.1.2.2) (s := z.1.1.2.1 * z.1.1.2.2) fun l b =>
        (z.1.2.getD (pair_to_fin_equiv l) []).getD (pair_to_fin_equiv b) 0 := by
  obtain ⟨D, T, hD, hT, h⟩ := computable_equivalence_modular_forms
  obtain ⟨e, he⟩ := galois_stabilizer_arithmetic.exists_enumerable_injection computable_ring.add computable_ring.mul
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
  have c₁ : Computable fun x : ((ℕ × ℕ × ℕ) × List (List algebraic_closure_Q_galois_stabilizer_arithmetic)) × algebraic_closure_Q_galois_stabilizer_arithmetic => x.1.1.2.1 := by fun_prop
  have c₂ : Computable fun x : ((ℕ × ℕ × ℕ) × List (List algebraic_closure_Q_galois_stabilizer_arithmetic)) × algebraic_closure_Q_galois_stabilizer_arithmetic => x.1.1.2.2 := by fun_prop
  refine (computable_pred_and_computable_function_closure_5 (computable_pred_eq_computable_function_closure_5 c₂ (.const 0)).not (computable_pred_and_computable_function_closure_5 (computable_pred_nat_dvd (.const 8) c₁) (computable_pred_and_computable_function_closure_5 (computable_pred_nat_dvd c₁ c₂) (computable_pred_and_computable_function_closure_5 root (computable_pred_and_computable_function_closure_5 null rule))))).of_eq
    fun ⟨⟨⟨g, N, M⟩, w⟩, ζ⟩ => and_congr_right fun M₀ => and_congr_right fun z_sub_x_ne_zero => and_congr_right fun hM => ?_
  have := NeZero.mk M₀
  have pos : 0 < 2 * M ^ 2 := Nat.mul_pos two_pos (pow_pos (Nat.pos_of_ne_zero M₀) 2)
  have key := fun e z => h g N M (fun L B => (w.getD L []).getD B 0) (fun j => (y ((g, N, M), w)).getD j 0) ζ e M₀ z_sub_x_ne_zero hM z
    fun j l => by simp [y, l]
  simp only [List.mem_range]
  refine ⟨fun ⟨k, p⟩ => ?_, fun ⟨e, Ω, κ, z, p⟩ => ⟨?_, (key e z).1 ⟨Ω, κ, p⟩⟩⟩
  · obtain ⟨e, z⟩ := primitive_root_characterization_matrix_quadratic_forms.1 (.mk_of_lt ζ pos k.1 fun d a b c => a.ne' (k.2 d b c))
    obtain ⟨Ω, κ, p⟩ := (key e z).2 p
    exact ⟨e, Ω, κ, z, p⟩
  · have k := primitive_root_characterization_matrix_quadratic_forms.2 ⟨e, z⟩
    exact ⟨k.pow_eq_one, fun d a b => Nat.eq_zero_of_dvd_of_lt (k.dvd_of_pow_eq_one d b) a⟩

theorem computable_pred_composition (hg : Computable g) (hk : Computable k) (hq : Computable q) (hd : Computable d)
    (hβ : Computable β) (hC : Computable C) (hW : Computable W) : ComputablePred fun a => k a ≠ 0 ∧
      (computable_structure_def (g a) (k a) (m a) (C a) (W a) (ν a) (V a) (O a) (F a)).approximation_conditions_one_point_action_gl_transform (β a) (q a) (d a) := by
  have x := computablePred_forall_mem (computable_pred_imp_computable_function_closure_5 (computable_exists_lift_scalar (hg.comp .fst) (hk.comp .fst) .snd (hq.comp .fst))
    (computable_pred_mem_list .snd (hC.comp .fst))) (computable_range_of_pow_expr hg hk)
  refine (computable_pred_and_computable_function_closure_5 (computable_pred_nat_dvd (mul (mul hq hq) (computable_factorial_computable_function_closure_5 hd)) hk) (computable_pred_and_computable_function_closure_5 x (computable_pred_comp_computable_function_closure_5 computable_pred_divisibility_condition
    (computable_pair_computable_function_closure_5_2 (computable_pair_computable_function_closure_5_2 (computable_pair_computable_function_closure_5_2 hg (computable_pair_computable_function_closure_5_2 (mul (const 16) hk) (computable_pair_function_computable_fin_encoding hg hk))) hW) hβ)))).of_eq fun a => ?_
  simp only [← forall_iff_range (fin_function_fin_equiv_sq _ _), ← main_implication_chain_1_placeholder]
  exact ⟨fun ⟨p₁, p₂, p₃, _, _, p₄⟩ => ⟨fun e => p₃ (by simp [scaled_tower_exponent_bound, e]), p₁, p₂, p₄⟩, fun ⟨k₀, h⟩ =>
    ⟨h.dvd, h.exponent, by simp [scaled_tower_exponent_bound, tower_exponent_bound_matrix_quadratic_forms, k₀], by omega, dvd_mul_right _ _, h.table⟩⟩

end matrix_quadratic_forms_2
