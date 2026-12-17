module
public import Proofs.computable_curried_functions
public import Proofs.computable_nat_ops

@[expose] public section

noncomputable section
namespace bounded_height_framework.diophantine_approximation_bounds_2.height_and_lattice_definitions

theorem recurrence_height_and_lattice_definitions_4 (A : ℕ → ℕ → ℕ → ℕ → ℕ) (d t m : ℕ) : recursive_degree_bound_height_and_lattice_definitions_2 A (m + 1) d t =
    Nat.rec (motive := fun _ => ℕ) d
      (fun k x => max (d * (k + 3 + A (k + 2) (k + 3) d t)) (x * (2 + A (k + 2) (k + 3) d t))) m := by
  induction m with
  | zero => exact (by rw [recursive_degree_bound_height_and_lattice_definitions_2] : recursive_degree_bound_height_and_lattice_definitions_2 A 1 d t = d)
  | succ m ih => rw [recursive_degree_bound_height_and_lattice_definitions_2, ih]

theorem partial_application_preserves_computability : computability_prop := by
  intro A hA
  have hm : Computable fun p : ℕ × ℕ × ℕ => p.1 := Computable.fst
  have hd : Computable fun p : ℕ × ℕ × ℕ => p.2.1 := Computable.fst.comp Computable.snd
  have ht : Computable fun p : ℕ × ℕ × ℕ => p.2.2 := Computable.snd.comp Computable.snd
  have reduce_polynomial_identity_to_S : Computable fun x : ((ℕ × ℕ × ℕ) × ℕ) × ℕ × ℕ =>
      max (x.1.1.2.1 * (x.2.1 + 3 + A (x.2.1 + 2, x.2.1 + 3, x.1.1.2.1, x.1.1.2.2)))
        (x.2.2 * (2 + A (x.2.1 + 2, x.2.1 + 3, x.1.1.2.1, x.1.1.2.2))) := by
    have f1 : Computable fun x : ((ℕ × ℕ × ℕ) × ℕ) × ℕ × ℕ => x.1.1 := Computable.fst.comp Computable.fst
    have k : Computable fun x : ((ℕ × ℕ × ℕ) × ℕ) × ℕ × ℕ => x.2.1 := Computable.fst.comp Computable.snd
    have e : Computable fun x : ((ℕ × ℕ × ℕ) × ℕ) × ℕ × ℕ => x.2.2 := Computable.snd.comp Computable.snd
    have boolean_component_weight : Computable fun x : ((ℕ × ℕ × ℕ) × ℕ) × ℕ × ℕ =>
        A (x.2.1 + 2, x.2.1 + 3, x.1.1.2.1, x.1.1.2.2) :=
      hA.comp ((computable_add_bounded_height_framework k (computable_const_bound_expression_positivity 2)).pair ((computable_add_bounded_height_framework k (computable_const_bound_expression_positivity 3)).pair ((hd.comp f1).pair (ht.comp f1))))
    exact Primrec.nat_max.to_comp.comp (computable_mul_bounded_height_framework (hd.comp f1) (computable_add_bounded_height_framework (computable_add_bounded_height_framework k (computable_const_bound_expression_positivity 3)) boolean_component_weight))
      (computable_mul_bounded_height_framework e (computable_add_bounded_height_framework (computable_const_bound_expression_positivity 2) boolean_component_weight))
  have hrec := Computable.nat_rec (σ := ℕ) Computable.snd (hd.comp Computable.fst) reduce_polynomial_identity_to_S.to₂
  refine (Computable.nat_casesOn hm (computable_const_bound_expression_positivity 0) hrec.to₂).of_eq fun p => ?_
  obtain ⟨n, d, t⟩ := p
  cases n with
  | zero => exact (by rw [recursive_degree_bound_height_and_lattice_definitions_2] : recursive_degree_bound_height_and_lattice_definitions_2 (fun n R d t => A (n, R, d, t)) 0 d t = 0).symm
  | succ m => exact (recurrence_height_and_lattice_definitions_4 (fun n R d t => A (n, R, d, t)) d t m).symm

end bounded_height_framework.diophantine_approximation_bounds_2.height_and_lattice_definitions
