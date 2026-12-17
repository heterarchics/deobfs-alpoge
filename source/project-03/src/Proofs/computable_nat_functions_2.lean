module

public import Proofs.bounded_solution_recurrence_bounds

@[expose] public section

namespace bounded_height_framework.diophantine_approximation_bounds_2.height_and_lattice_definitions

variable {α : Type*} [Primcodable α]

private theorem primrec_two_nat_pow_exponential_and_computability_lemmas : Primrec₂ ((· ^ ·) : ℕ → ℕ → ℕ) := by
  refine (Primrec.nat_rec (f := fun _ : ℕ => 1) (g := fun a p => p.2 * a) (Primrec.const 1)
    (Primrec.nat_mul.comp (Primrec.snd.comp Primrec.snd) Primrec.fst)).of_eq fun a b => ?_
  induction b with
  | zero => rfl
  | succ b ih => simp only [ih, pow_succ]

private theorem primrec_nat_factorial_exponential_and_computability_lemmas : Primrec Nat.factorial := by
  refine (Primrec.nat_rec' (f := id) (g := fun _ : ℕ => 1) (h := fun _ p => (p.1 + 1) * p.2)
    Primrec.id (Primrec.const 1)
    (Primrec.nat_mul.comp (Primrec.nat_add.comp (Primrec.fst.comp Primrec.snd) (Primrec.const 1))
      (Primrec.snd.comp Primrec.snd))).of_eq fun n => ?_
  induction n with
  | zero => rfl
  | succ n ih => simp only [id, Nat.factorial_succ] at ih ⊢; rw [ih]

private theorem computable_add_height_and_lattice_definitions {f g : α → ℕ} (hf : Computable f) (hg : Computable g) :
    Computable fun a => f a + g a :=
  Primrec.nat_add.to_comp.comp hf hg

private theorem computable_mul_height_and_lattice_definitions {f g : α → ℕ} (hf : Computable f) (hg : Computable g) :
    Computable fun a => f a * g a :=
  Primrec.nat_mul.to_comp.comp hf hg

private theorem computable_nat_pow_of_computable {f g : α → ℕ} (hf : Computable f) (hg : Computable g) :
    Computable fun a => f a ^ g a :=
  primrec_two_nat_pow_exponential_and_computability_lemmas.to_comp.comp hf hg

private theorem computable_factorial_height_and_lattice_definitions_3 {f : α → ℕ} (hf : Computable f) :
    Computable fun a => (f a).factorial :=
  primrec_nat_factorial_exponential_and_computability_lemmas.to_comp.comp hf

private theorem computable_finite_sum_height_and_lattice_definitions {N : α → ℕ} {F : α → ℕ → ℕ} (hN : Computable N)
    (hF : Computable fun p : α × ℕ => F p.1 p.2) :
    Computable fun a => ∑ i ∈ Finset.range (N a), F a i := by
  refine (Computable.nat_rec (h := fun a p => F a p.1 + p.2) hN (.const 0)
    (Primrec.nat_add.to_comp.comp
      (hF.comp (Computable.pair .fst (Computable.fst.comp .snd)))
      (Computable.snd.comp .snd))).of_eq fun a => ?_
  generalize N a = m
  induction m with
  | zero => simp
  | succ m ih => rw [Finset.sum_range_succ, ← ih]; exact Nat.add_comm _ _

private theorem computable_composition_single_arg {d : α → ℕ} (hd : Computable d) :
    Computable fun a => power_2d_d_plus_1 (d a) := by
  unfold power_2d_d_plus_1
  exact computable_nat_pow_of_computable (computable_mul_height_and_lattice_definitions (.const 2) hd) (computable_add_height_and_lattice_definitions hd (.const 1))

private theorem computable_double_factorial_bound {N : α → ℕ} (hN : Computable N) :
    Computable fun a => double_factorial_bound_height_and_lattice_definitions (N a) := by
  unfold double_factorial_bound_height_and_lattice_definitions
  exact computable_factorial_height_and_lattice_definitions_3 (computable_composition_single_arg (computable_factorial_height_and_lattice_definitions_3 hN))

private theorem computable_factorial_power_bound {N M : α → ℕ} (hN : Computable N)
    (hM : Computable M) : Computable fun a => factorial_power_bound_height_and_lattice_definitions_3 (N a) (M a) := by
  unfold factorial_power_bound_height_and_lattice_definitions_3
  exact computable_mul_height_and_lattice_definitions (computable_factorial_height_and_lattice_definitions_3 hN) (computable_nat_pow_of_computable (computable_mul_height_and_lattice_definitions
    (computable_nat_pow_of_computable hN hN) (computable_nat_pow_of_computable (computable_add_height_and_lattice_definitions hM (.const 1)) hN)) hN)

private theorem computable_mixed_polynomial_bound {N M L R : α → ℕ} (hN : Computable N)
    (hM : Computable M) (hL : Computable L) (hR : Computable R) :
    Computable fun a => mixed_polynomial_bound (N a) (M a) (L a) (R a) := by
  unfold mixed_polynomial_bound
  exact computable_mul_height_and_lattice_definitions (computable_mul_height_and_lattice_definitions (computable_mul_height_and_lattice_definitions (computable_nat_pow_of_computable hN (.const 2))
    (computable_nat_pow_of_computable (computable_add_height_and_lattice_definitions hM (.const 1)) hL))
    (computable_nat_pow_of_computable (computable_mul_height_and_lattice_definitions (.const 2) hL) hN)) hR

private theorem computable_binary_op_on_two_computable_functions {N M : α → ℕ} (hN : Computable N)
    (hM : Computable M) : Computable fun a => composed_bound_nm (N a) (M a) := by
  unfold composed_bound_nm
  exact computable_mixed_polynomial_bound hN hM (computable_double_factorial_bound hN)
    (computable_factorial_power_bound hN hM)

private theorem computable_triple_indexed_sum_with_computable_bound {A : ℕ → ℕ → ℕ → ℕ}
    (hA : Computable fun q : ℕ × ℕ × ℕ => A q.1 q.2.1 q.2.2) {N : α → ℕ}
    (hN : Computable N) : Computable fun a => double_sum_over_range A (N a) := by
  have hN' : Computable fun p : α × ℕ => N p.1 := hN.comp .fst
  have inner : Computable fun p : α × ℕ =>
      ∑ d ∈ Finset.range ((N p.1).factorial + 1), A p.2 (N p.1) d :=
    computable_finite_sum_height_and_lattice_definitions (computable_add_height_and_lattice_definitions (computable_factorial_height_and_lattice_definitions_3 hN') (.const 1))
      (hA.comp (Computable.pair (Computable.snd.comp .fst)
        (Computable.pair (hN'.comp .fst) .snd)))
  unfold double_sum_over_range
  exact computable_finite_sum_height_and_lattice_definitions (computable_add_height_and_lattice_definitions hN (.const 1)) inner

private theorem computable_double_indexed_sum_with_computable_bound {C : ℕ → ℕ → ℕ}
    (hC : Computable fun q : ℕ × ℕ => C q.1 q.2) {N : α → ℕ}
    (hN : Computable N) : Computable fun a => double_sum_two_index C (N a) := by
  have hN' : Computable fun p : α × ℕ => N p.1 := hN.comp .fst
  have inner : Computable fun p : α × ℕ =>
      ∑ d ∈ Finset.range ((N p.1).factorial + 1), C p.2 d :=
    computable_finite_sum_height_and_lattice_definitions (computable_add_height_and_lattice_definitions (computable_factorial_height_and_lattice_definitions_3 hN') (.const 1))
      (hC.comp (Computable.pair (Computable.snd.comp .fst) .snd))
  unfold double_sum_two_index
  exact computable_finite_sum_height_and_lattice_definitions (computable_add_height_and_lattice_definitions hN (.const 1)) inner

private theorem computable_mixed_sum_of_two_families_with_two_bounds {A : ℕ → ℕ → ℕ → ℕ} {C : ℕ → ℕ → ℕ}
    (hA : Computable fun q : ℕ × ℕ × ℕ => A q.1 q.2.1 q.2.2)
    (hC : Computable fun q : ℕ × ℕ => C q.1 q.2) {N M : α → ℕ} (hN : Computable N)
    (hM : Computable M) : Computable fun a => composite_bound_abc A C (N a) (M a) := by
  have hR := computable_binary_op_on_two_computable_functions hN hM
  unfold composite_bound_abc
  exact computable_add_height_and_lattice_definitions (computable_add_height_and_lattice_definitions (computable_mul_height_and_lattice_definitions (computable_triple_indexed_sum_with_computable_bound hA hN)
    (computable_add_height_and_lattice_definitions (computable_add_height_and_lattice_definitions (computable_add_height_and_lattice_definitions (.const 1)
      (computable_mul_height_and_lattice_definitions (computable_double_factorial_bound hN) (computable_add_height_and_lattice_definitions hM (.const 1))))
      (computable_mul_height_and_lattice_definitions hN hR))
      (computable_mul_height_and_lattice_definitions (computable_double_indexed_sum_with_computable_bound hC hN) (computable_add_height_and_lattice_definitions hM (.const 2))))) hR)
    (.const 1)

private theorem computable_cumulative_bound_sum_variant {A : ℕ → ℕ → ℕ → ℕ} {C : ℕ → ℕ → ℕ}
    (hA : Computable fun q : ℕ × ℕ × ℕ => A q.1 q.2.1 q.2.2)
    (hC : Computable fun q : ℕ × ℕ => C q.1 q.2) {N M : α → ℕ} (hN : Computable N)
    (hM : Computable M) : Computable fun a => cumulative_bound_sum A C (N a) (M a) := by
  have term : Computable fun p : α × ℕ =>
      double_factorial_bound_height_and_lattice_definitions p.2 * (composite_bound_abc A C p.2 (M p.1) + 1) :=
    computable_mul_height_and_lattice_definitions (computable_double_factorial_bound .snd)
      (computable_add_height_and_lattice_definitions (computable_mixed_sum_of_two_families_with_two_bounds hA hC .snd (hM.comp .fst)) (.const 1))
  unfold cumulative_bound_sum
  exact computable_add_height_and_lattice_definitions (computable_finite_sum_height_and_lattice_definitions (computable_add_height_and_lattice_definitions hN (.const 1)) term) hN

private theorem computable_final_bound_with_factorial_addition {A : ℕ → ℕ → ℕ → ℕ} {C : ℕ → ℕ → ℕ}
    (hA : Computable fun q : ℕ × ℕ × ℕ => A q.1 q.2.1 q.2.2)
    (hC : Computable fun q : ℕ × ℕ => C q.1 q.2) {N M : α → ℕ} (hN : Computable N)
    (hM : Computable M) : Computable fun a => final_bound_acn A C (N a) (M a) := by
  unfold final_bound_acn
  exact computable_add_height_and_lattice_definitions (computable_cumulative_bound_sum_variant hA hC hN hM) (computable_double_factorial_bound hN)

theorem computability_of_key_bound_functions : computability_of_key_functions := by
  intro A C hA hC
  exact ⟨computable_double_factorial_bound Computable.id,
    computable_cumulative_bound_sum_variant hA hC .fst .snd,
    computable_final_bound_with_factorial_addition hA hC .fst .snd⟩

end bounded_height_framework.diophantine_approximation_bounds_2.height_and_lattice_definitions
