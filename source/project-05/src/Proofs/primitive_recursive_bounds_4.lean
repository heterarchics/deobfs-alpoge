module
public import Proofs.squarefree_gap_sums

@[expose] public section

namespace bounded_height_framework.squarefree_gap_density.equal_sums_powers_main

private theorem primrec_exponentiation : Primrec₂ fun a n : ℕ => a ^ n := by
  have h : Primrec fun p : ℕ × ℕ => (fun x => p.1 * x)^[p.2] 1 :=
    Primrec.nat_iterate Primrec.snd (Primrec.const 1)
      (Primrec.nat_mul.comp (Primrec.fst.comp Primrec.fst) Primrec.snd).to₂
  refine h.of_eq fun p => ?_
  obtain ⟨a, n⟩ := p
  show (fun x => a * x)^[n] 1 = a ^ n
  induction n with
  | zero => rfl
  | succ n ih => rw [Function.iterate_succ_apply', ih, pow_succ, mul_comm]

private theorem nat_factorial_primrec : Primrec Nat.factorial := by
  have h : Primrec (Nat.rec (motive := fun _ => ℕ) 1 fun k acc => (k + 1) * acc) :=
    Primrec.nat_rec₁ 1 (Primrec.nat_mul.comp (Primrec.succ.comp Primrec.fst) Primrec.snd).to₂
  refine h.of_eq fun n => ?_
  induction n with
  | zero => rfl
  | succ n ih => rw [Nat.factorial_succ, ← ih]

private theorem primrec_sum_range_equal_sums_powers_main {α : Type*} [Primcodable α] {f : α → ℕ → ℕ} (hf : Primrec₂ f) :
    Primrec₂ fun x n => ∑ i ∈ Finset.range n, f x i := by
  have h := Primrec.nat_rec (f := fun _ : α => 0) (g := fun x p => p.2 + f x p.1) (Primrec.const 0)
    (Primrec.nat_add.comp (Primrec.snd.comp Primrec.snd)
      (hf.comp Primrec.fst (Primrec.fst.comp Primrec.snd))).to₂
  refine h.of_eq fun x n => ?_
  induction n with
  | zero => simp
  | succ n ih => rw [Finset.sum_range_succ, ← ih]

private theorem exponential_bound_is_primitive_recursive : Primrec exponential_bound_k_equal_sums_powers_main := by
  have h_defect_zero : Primrec quadratic_bound_k :=
    Primrec.nat_add.comp (primrec_exponentiation.comp (Primrec.nat_mul.comp (Primrec.const 60) Primrec.id)
      (Primrec.const 2)) (Primrec.const 100)
  exact Primrec.nat_add.comp (Primrec.nat_mul.comp (Primrec.const 2) (primrec_exponentiation.comp h_defect_zero Primrec.id))
    (Primrec.nat_mul.comp (Primrec.const 5)
      (primrec_exponentiation.comp (Primrec.nat_mul.comp (Primrec.const 1200) Primrec.id) Primrec.id))

private theorem summation_upper_bound_is_primitive_recursive : Primrec₂ summation_upper_bound := by
  have main_implication_one_holds_number_theoretic_transfer : Primrec fun p : ℕ × ℕ => p.1 + 2 := Primrec.nat_add.comp Primrec.fst (Primrec.const 2)
  exact Primrec.nat_add.comp
    (Primrec.nat_mul.comp
      (Primrec.nat_mul.comp
        (Primrec.nat_mul.comp (Primrec.const 8)
          (primrec_exponentiation.comp (Primrec.const 2) (Primrec.nat_add.comp Primrec.fst (Primrec.const 3))))
        (Primrec.nat_mul.comp (Primrec.const 2) (exponential_bound_is_primitive_recursive.comp main_implication_one_holds_number_theoretic_transfer)))
      (Primrec.nat_add.comp Primrec.snd (Primrec.const 1)))
    (Primrec.const 1)

private theorem factorial_weighted_expression_is_primitive_recursive : Primrec₂ factorial_weighted_expression := by
  have hg : Primrec fun p : ℕ × ℕ => p.1 + 1 := Primrec.nat_add.comp Primrec.fst (Primrec.const 1)
  have hj : Primrec fun p : ℕ × ℕ => p.2 + 1 := Primrec.nat_add.comp Primrec.snd (Primrec.const 1)
  have hsq : ∀ {f : ℕ × ℕ → ℕ}, Primrec f → Primrec fun p => f p ^ 2 :=
    fun hf => primrec_exponentiation.comp hf (Primrec.const 2)
  exact Primrec.nat_add.comp
    (Primrec.nat_add.comp
      (Primrec.nat_add.comp
        (Primrec.nat_mul.comp (Primrec.nat_mul.comp (Primrec.const 128) (hsq hg)) (hsq hj))
        (Primrec.const 1))
      Primrec.fst)
    (Primrec.nat_mul.comp (Primrec.nat_mul.comp (Primrec.const 8) hj)
      (hsq (nat_factorial_primrec.comp (Primrec.nat_add.comp
        (Primrec.nat_mul.comp (Primrec.nat_mul.comp (Primrec.const 8) hg) hj) (Primrec.const 1)))))

private theorem primrec_sum : Primrec₂ fun a j : ℕ =>
    ∑ g ∈ Finset.range (summation_upper_bound a j + 1),
      factorial_weighted_expression g (2 * (j + 1) * summation_upper_bound a j ^ (a + 1)) := by
  have h_k_g_snd : Primrec fun q : (ℕ × ℕ) × ℕ => summation_upper_bound q.1.1 q.1.2 :=
    summation_upper_bound_is_primitive_recursive.comp (Primrec.fst.comp Primrec.fst) (Primrec.snd.comp Primrec.fst)
  have hf : Primrec₂ fun (p : ℕ × ℕ) (g : ℕ) =>
      factorial_weighted_expression g (2 * (p.2 + 1) * summation_upper_bound p.1 p.2 ^ (p.1 + 1)) :=
    factorial_weighted_expression_is_primitive_recursive.comp Primrec.snd
      (Primrec.nat_mul.comp
        (Primrec.nat_mul.comp (Primrec.const 2)
          (Primrec.nat_add.comp (Primrec.snd.comp Primrec.fst) (Primrec.const 1)))
        (primrec_exponentiation.comp h_k_g_snd (Primrec.nat_add.comp (Primrec.fst.comp Primrec.fst) (Primrec.const 1))))
  exact (primrec_sum_range_equal_sums_powers_main hf).comp Primrec.id
    (Primrec.nat_add.comp (summation_upper_bound_is_primitive_recursive.comp Primrec.fst Primrec.snd) (Primrec.const 1))

private theorem computable_of_computable_binary {c : ℕ → ℕ → ℕ} (hc : Computable₂ c) :
    Computable (cubic_form_sq_plus_one c) := by
  have hk : Computable fun k : ℕ => 60 * k := (Primrec.nat_mul.comp (Primrec.const 60) Primrec.id).to_comp
  exact Primrec.nat_add.to_comp.comp
    (primrec_exponentiation.to_comp.comp
      (Primrec.nat_mul.to_comp.comp (primrec_exponentiation.to_comp.comp (Computable.const 4) hk)
        (hc.comp hk (Computable.const 1)))
      (Computable.const 2))
    (Computable.const 1)

theorem computable_curry_preserves_computability_equal_sums_powers_main_3 : computable_curry_preserves_computability_equal_sums_powers_main_2 := by
  intro c hc
  have first_map_eq : Computable fun p : ℕ × ℕ => 8 * (p.2 + 1) * cubic_form_sq_plus_one c (p.1 + 2) ^ (p.1 + 1) :=
    Primrec.nat_mul.to_comp.comp
      (Primrec.nat_mul.comp (Primrec.const 8) (Primrec.nat_add.comp Primrec.snd (Primrec.const 1))).to_comp
      (primrec_exponentiation.to_comp.comp
        ((computable_of_computable_binary hc).comp (Primrec.nat_add.comp Primrec.fst (Primrec.const 2)).to_comp)
        (Primrec.nat_add.comp Primrec.fst (Primrec.const 1)).to_comp)
  exact (Primrec.nat_add.to_comp.comp first_map_eq primrec_sum.to_comp).to₂

end bounded_height_framework.squarefree_gap_density.equal_sums_powers_main
