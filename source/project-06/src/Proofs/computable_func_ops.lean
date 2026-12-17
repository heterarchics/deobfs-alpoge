import Proofs.degree_bound_computation

namespace bounded_height_framework.algebraic_number_theory_minkowski
open NumberField Polynomial entropy_decomposition_determinant bounded_height_framework.D height_bound_monomial_system

section
variable {α : Type} [Primcodable α] {f g : α → ℕ}

private theorem computable_add_bounded_height_framework (hf : Computable f) (hg : Computable g) : Computable fun a => f a + g a :=
  Primrec.nat_add.to_comp.comp hf hg

private theorem computable_sub_root_height_bounds_3 (hf : Computable f) (hg : Computable g) : Computable fun a => f a - g a :=
  Primrec.nat_sub.to_comp.comp hf hg

private theorem computable_mul_bounded_height_framework (hf : Computable f) (hg : Computable g) : Computable fun a => f a * g a :=
  Primrec.nat_mul.to_comp.comp hf hg

private theorem computable_nat_pow_const (hf : Computable f) (c : ℕ) : Computable fun a => f a ^ c :=
  (Primrec₂.unpaired'.1 Nat.Primrec.pow).to_comp.comp hf (Computable.const c)

private theorem computable_const_bound_expression_positivity (c : ℕ) : Computable fun _ : α => c := Computable.const c
end

private theorem primrec_factorial_nat_computability : Primrec Nat.factorial := by
  have h : Primrec fun n : ℕ => Nat.rec (motive := fun _ => ℕ) 1 (fun y IH => (y + 1) * IH) n :=
    Primrec.nat_rec' Primrec.id (Primrec.const 1)
      (Primrec.nat_mul.comp (Primrec.succ.comp (Primrec.fst.comp Primrec.snd))
        (Primrec.snd.comp Primrec.snd)).to₂
  refine h.of_eq fun n => ?_
  induction n with
  | zero => rfl
  | succ k ih => rw [Nat.factorial_succ, ← ih]

private theorem computable_fst_triple : Computable fun p : ℕ × ℕ => p.1 := Computable.fst
private theorem exponential_factor : Computable fun p : ℕ × ℕ => p.2 := Computable.snd

private theorem computable_pair_pow {f g : ℕ × ℕ → ℕ} (hf : Computable f) (hg : Computable g) :
    Computable fun p => f p ^ g p :=
  (Primrec₂.unpaired'.1 Nat.Primrec.pow).to_comp.comp hf hg

private theorem computable_sum_plus_two : Computable fun p : ℕ × ℕ => p.1 + p.2 + 2 :=
  computable_add_bounded_height_framework (computable_add_bounded_height_framework computable_fst_triple exponential_factor) (computable_const_bound_expression_positivity 2)

private theorem bound_upper_computable : Computable fun p : ℕ × ℕ => coarse_degree_bound p.1 p.2 := by
  unfold coarse_degree_bound bound_intermediate bounded_height_framework.D.spectral_decomposition_core
  exact computable_add_bounded_height_framework (computable_add_bounded_height_framework (computable_add_bounded_height_framework (computable_mul_bounded_height_framework (computable_mul_bounded_height_framework (computable_mul_bounded_height_framework (computable_const_bound_expression_positivity 8) computable_fst_triple) (computable_nat_pow_const exponential_factor 2)) (computable_add_bounded_height_framework (computable_mul_bounded_height_framework computable_fst_triple exponential_factor) (computable_const_bound_expression_positivity 2)))
    (computable_mul_bounded_height_framework (computable_mul_bounded_height_framework (computable_const_bound_expression_positivity 2) computable_fst_triple) (computable_sub_root_height_bounds_3 exponential_factor (computable_const_bound_expression_positivity 1)))) (computable_mul_bounded_height_framework (computable_mul_bounded_height_framework (computable_const_bound_expression_positivity 100) (computable_nat_pow_const computable_fst_triple 2)) (computable_nat_pow_const exponential_factor 4))) (computable_const_bound_expression_positivity 5)

private theorem computable_degree_bound_formula_at_zero :
    Computable fun p : ℕ × ℕ => degree_bound_formula_root_height_bounds_3_3 p.1 p.2 0 := by
  have hN1 : Computable fun p : ℕ × ℕ => p.2 * (p.2 + 1) := computable_mul_bounded_height_framework exponential_factor (computable_add_bounded_height_framework exponential_factor (computable_const_bound_expression_positivity 1))
  have hbase : Computable fun p : ℕ × ℕ => (p.2 + 1) * (p.2 + 2) * (p.1 * p.2 + 1) ^ 2 :=
    computable_mul_bounded_height_framework (computable_mul_bounded_height_framework (computable_add_bounded_height_framework exponential_factor (computable_const_bound_expression_positivity 1)) (computable_add_bounded_height_framework exponential_factor (computable_const_bound_expression_positivity 2))) (computable_nat_pow_const (computable_add_bounded_height_framework (computable_mul_bounded_height_framework computable_fst_triple exponential_factor) (computable_const_bound_expression_positivity 1)) 2)
  unfold degree_bound_formula_root_height_bounds_3_3
  exact computable_add_bounded_height_framework (computable_mul_bounded_height_framework (primrec_factorial_nat_computability.to_comp.comp exponential_factor) (computable_pair_pow hbase hN1)) hN1

private theorem computable_combined_bound_a_N : Computable fun p : ℕ × ℕ => combined_bound_a_N p.1 p.2 := by
  unfold combined_bound_a_N
  exact computable_mul_bounded_height_framework (computable_add_bounded_height_framework computable_degree_bound_formula_at_zero (computable_const_bound_expression_positivity 1)) (computable_mul_bounded_height_framework (computable_const_bound_expression_positivity 64) (computable_nat_pow_const computable_sum_plus_two 8))

private theorem computable_degree_bound_formula_algebraic_number_theory_minkowski : Computable fun p : ℕ × ℕ => poly_bound_64_times_pow8 p.1 p.2 := by
  unfold poly_bound_64_times_pow8
  exact computable_mul_bounded_height_framework (computable_const_bound_expression_positivity 64) (computable_nat_pow_const computable_sum_plus_two 8)

private theorem computable_discriminant_composite : Computable fun p : ℕ × ℕ => poly_bound_pow24_a p.1 p.2 := by
  unfold poly_bound_pow24_a
  exact computable_nat_pow_const computable_sum_plus_two 24

private theorem computable_auxiliary_expression_1 : Computable fun p : ℕ × ℕ => poly_bound_pow24_b p.1 p.2 := by
  unfold poly_bound_pow24_b
  exact computable_nat_pow_const computable_sum_plus_two 24

private theorem computable_combined_counting_function : Computable fun p : ℕ × ℕ => sum_of_two_pow24_bounds p.1 p.2 := by
  unfold sum_of_two_pow24_bounds
  exact computable_add_bounded_height_framework computable_discriminant_composite computable_auxiliary_expression_1

private theorem computable_auxiliary_expression_2 : Computable fun p : ℕ × ℕ => poly_bound_pow16 p.1 p.2 := by
  unfold poly_bound_pow16
  exact computable_nat_pow_const computable_sum_plus_two 16

private theorem computable_opaque_fn_9 {cm int_to_rat_coe cd cp : ℕ → ℕ → ℕ} {B : ℕ → ℕ}
    (hm : Computable fun p : ℕ × ℕ => cm p.1 p.2) (hq : Computable fun p : ℕ × ℕ => int_to_rat_coe p.1 p.2)
    (hd : Computable fun p : ℕ × ℕ => cd p.1 p.2) (hp : Computable fun p : ℕ × ℕ => cp p.1 p.2)
    (hB : Computable B) : Computable fun p : ℕ × ℕ => combined_degree_parameter cm int_to_rat_coe cd cp B p.1 p.2 := by
  have hk := bound_upper_computable
  unfold combined_degree_parameter
  exact computable_mul_bounded_height_framework (computable_mul_bounded_height_framework (computable_mul_bounded_height_framework (computable_mul_bounded_height_framework (computable_mul_bounded_height_framework (computable_const_bound_expression_positivity 8) hk) (computable_add_bounded_height_framework hm (computable_const_bound_expression_positivity 1))) (computable_add_bounded_height_framework hq (computable_const_bound_expression_positivity 1)))
    (computable_add_bounded_height_framework (computable_add_bounded_height_framework hd hp) (computable_const_bound_expression_positivity 1))) (computable_add_bounded_height_framework (hB.comp hk) (computable_const_bound_expression_positivity 1))

theorem computable_pair_function_algebraic_number_theory_minkowski {B : ℕ → ℕ} (hB : Computable B) :
    Computable fun p : ℕ × ℕ => main_bound_function B p.1 p.2 := by
  unfold main_bound_function
  exact computable_opaque_fn_9 computable_combined_bound_a_N computable_degree_bound_formula_algebraic_number_theory_minkowski computable_combined_counting_function
    computable_auxiliary_expression_2 hB

theorem computable_scaled_pair_function {B : ℕ → ℕ} (hB : Computable B) :
    Computable fun p : ℕ × ℕ => 9 * main_bound_function B p.1 p.2 * (main_bound_function B p.1 p.2).factorial := by
  have hc := computable_pair_function_algebraic_number_theory_minkowski hB
  exact computable_mul_bounded_height_framework (computable_mul_bounded_height_framework (computable_const_bound_expression_positivity 9) hc) (primrec_factorial_nat_computability.to_comp.comp hc)

private theorem computable_partial_sum_computable_sum_iterate {g : ℕ → ℕ → ℕ} (hg : Computable₂ g) :
    Computable fun δ : ℕ => ∑ N ∈ Finset.range (δ + 1), g δ N := by
  have h : Computable fun δ : ℕ =>
      Nat.rec (motive := fun _ => ℕ) 0 (fun y IH => IH + g δ y) (δ + 1) :=
    Computable.nat_rec (computable_add_bounded_height_framework Computable.id (computable_const_bound_expression_positivity 1)) (computable_const_bound_expression_positivity 0)
      (computable_add_bounded_height_framework (Computable.snd.comp Computable.snd) (hg.comp Computable.fst (Computable.fst.comp Computable.snd))).to₂
  refine h.of_eq fun δ => ?_
  induction δ + 1 with
  | zero => rfl
  | succ k ih => rw [Finset.sum_range_succ, ← ih]

theorem computable_composition_of_transform {B : ℕ → ℕ} (hB : Computable B) :
    Computable (global_degree_parameter (main_bound_function B)) := by
  have hc := computable_pair_function_algebraic_number_theory_minkowski hB
  have hg : Computable₂ fun δ N : ℕ => main_bound_function B (28 * δ ^ 9) N :=
    (hc.comp (Computable.pair (computable_mul_bounded_height_framework (computable_const_bound_expression_positivity 28) (computable_nat_pow_const Computable.fst 9)) Computable.snd)).to₂
  unfold global_degree_parameter
  exact computable_mul_bounded_height_framework (computable_mul_bounded_height_framework (computable_const_bound_expression_positivity 4) (computable_nat_pow_const (computable_add_bounded_height_framework Computable.id (computable_const_bound_expression_positivity 2)) 216)) (computable_add_bounded_height_framework (computable_partial_sum_computable_sum_iterate hg) (computable_const_bound_expression_positivity 1))

end bounded_height_framework.algebraic_number_theory_minkowski
