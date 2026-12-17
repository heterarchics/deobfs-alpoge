module
public import Proofs.computable_curried_functions
public import Proofs.computable_nat_ops

@[expose] public section

noncomputable section
namespace bounded_height_framework.diophantine_approximation_bounds_2.height_and_lattice_definitions

theorem finset_sup_as_nat_rec (F : ℕ → ℕ) (m : ℕ) :
    (Finset.range m).sup F = Nat.rec (motive := fun _ => ℕ) 0 (fun k x => max (F k) x) m := by
  induction m with
  | zero => simp
  | succ m ih => rw [Finset.range_add_one, Finset.sup_insert, ih]

theorem computable_curry_three_to_two {A : ℕ × ℕ × ℕ → ℕ} (hA : Computable A) :
    Computable fun p : ℕ × ℕ => sup_A_k_d (fun n d t => A (n, d, t)) p.1 p.2 := by
  have reduce_polynomial_identity_to_S : Computable fun x : (ℕ × ℕ) × ℕ × ℕ => max (A (x.2.1, x.1.2, 0)) x.2.2 :=
    Primrec.nat_max.to_comp.comp
      (hA.comp ((Computable.fst.comp Computable.snd).pair
        ((Computable.snd.comp Computable.fst).pair (computable_const_bound_expression_positivity 0))))
      (Computable.snd.comp Computable.snd)
  exact (Computable.nat_rec (σ := ℕ) Computable.fst (computable_const_bound_expression_positivity 0) reduce_polynomial_identity_to_S.to₂).of_eq fun p =>
    (finset_sup_as_nat_rec (fun n => A (n, p.2, 0)) p.1).symm

theorem witt_vector_computability_instance : computable_3ary_with_weighted_combination := by
  intro A supported_by_K_only hA supported_by_k
  have hn : Computable fun p : ℕ × ℕ × ℕ => p.1 := Computable.fst
  have he : Computable fun p : ℕ × ℕ × ℕ => p.2.1 := Computable.fst.comp Computable.snd
  have hd : Computable fun p : ℕ × ℕ × ℕ => p.2.2 := Computable.snd.comp Computable.snd
  have hc : Computable fun p : ℕ × ℕ × ℕ => supported_by_K_only p.2.2 := supported_by_k.comp hd
  have hM : Computable fun p : ℕ × ℕ × ℕ => sup_A_k_d (fun n d t => A (n, d, t)) p.1 p.2.2 :=
    ((computable_curry_three_to_two hA).comp (hn.pair hd)).of_eq fun _ => rfl
  have hq : Computable fun p : ℕ × ℕ × ℕ => 2 * (p.1 ^ 2 + 2) :=
    computable_mul_bounded_height_framework (computable_const_bound_expression_positivity 2) (computable_add_bounded_height_framework (computable_pow_bounded_height_framework hn (computable_const_bound_expression_positivity 2)) (computable_const_bound_expression_positivity 2))
  have hE : Computable fun p : ℕ × ℕ × ℕ =>
      2 * supported_by_K_only p.2.2 * (2 * (p.1 ^ 2 + 2) * (p.1 + 1 + p.1 * p.2.1) + sup_A_k_d (fun n d t => A (n, d, t)) p.1 p.2.2) +
        (supported_by_K_only p.2.2 * (2 * (p.1 ^ 2 + 2) * p.1 * p.2.1)) ^ 2 :=
    computable_add_bounded_height_framework (computable_mul_bounded_height_framework (computable_mul_bounded_height_framework (computable_const_bound_expression_positivity 2) hc) (computable_add_bounded_height_framework (computable_mul_bounded_height_framework hq (computable_add_bounded_height_framework (computable_add_bounded_height_framework hn (computable_const_bound_expression_positivity 1)) (computable_mul_bounded_height_framework hn he))) hM))
      (computable_pow_bounded_height_framework (computable_mul_bounded_height_framework hc (computable_mul_bounded_height_framework (computable_mul_bounded_height_framework hq hn) he)) (computable_const_bound_expression_positivity 2))
  exact hE.of_eq fun p => by rw [explicit_constant_formula_height_and_lattice_definitions]

end bounded_height_framework.diophantine_approximation_bounds_2.height_and_lattice_definitions
