import Proofs.tower_growth_monotonicity

namespace bounded_height_framework.diophantine_approximation_bounds_2.height_and_lattice_definitions

namespace computable_bound_functions

variable {α : Type} [Primcodable α]

theorem primrec_two_nat_pow_exponential_and_computability_lemmas : Primrec₂ ((· ^ ·) : ℕ → ℕ → ℕ) := by
  refine (Primrec.nat_rec (f := fun _ : ℕ => 1) (g := fun a p => p.2 * a) (Primrec.const 1)
    (Primrec.nat_mul.comp (Primrec.snd.comp Primrec.snd) Primrec.fst)).of_eq fun a b => ?_
  induction b with
  | zero => rfl
  | succ b ih => simp only [ih, pow_succ]

theorem primrec_nat_factorial_exponential_and_computability_lemmas : Primrec Nat.factorial := by
  refine (Primrec.nat_rec' (f := id) (g := fun _ : ℕ => 1) (h := fun _ p => (p.1 + 1) * p.2)
    Primrec.id (Primrec.const 1)
    (Primrec.nat_mul.comp (Primrec.nat_add.comp (Primrec.fst.comp Primrec.snd) (Primrec.const 1))
      (Primrec.snd.comp Primrec.snd))).of_eq fun n => ?_
  induction n with
  | zero => rfl
  | succ n ih => simp only [id, Nat.factorial_succ] at ih ⊢; rw [ih]

theorem add {f g : α → ℕ} (hf : Primrec f) (hg : Primrec g) : Primrec fun a => f a + g a :=
  Primrec.nat_add.comp hf hg

theorem mul {f g : α → ℕ} (hf : Primrec f) (hg : Primrec g) : Primrec fun a => f a * g a :=
  Primrec.nat_mul.comp hf hg

theorem pow {f g : α → ℕ} (hf : Primrec f) (hg : Primrec g) : Primrec fun a => f a ^ g a :=
  primrec_two_nat_pow_exponential_and_computability_lemmas.comp hf hg

theorem primrec_factorial_comp {f : α → ℕ} (hf : Primrec f) : Primrec fun a => (f a).factorial :=
  primrec_nat_factorial_exponential_and_computability_lemmas.comp hf

theorem sub_fin_succ (h : ℕ) {f : α → ℕ} (hf : Primrec f) : Primrec fun a => diophantine_approximation_height_bounds.sub_fin_succ h (f a) := by
  induction h with
  | zero => exact hf.of_eq fun a => by rw [diophantine_approximation_height_bounds.sub_fin_succ]
  | succ h ih => exact (pow (Primrec.const 2) ih).of_eq fun a => by rw [diophantine_approximation_height_bounds.sub_fin_succ]

end computable_bound_functions

open computable_bound_functions in
theorem primrec_sub : Primrec₂ auxiliary_parameter_T := by
  have c : ∀ n : ℕ, Primrec fun _ : ℕ × ℕ => n := fun n => Primrec.const n
  have N : Primrec fun p : ℕ × ℕ => p.1 := Primrec.fst
  have M : Primrec fun p : ℕ × ℕ => p.2 := Primrec.snd
  have height_bound_implications := add N (c 1)
  have gram_determinant_properties := add M (c 1)
  have F := primrec_factorial_comp N
  have weighted_summable_submodule := add F (c 1)
  have P := primrec_factorial_comp (pow (mul (c 2) F) weighted_summable_submodule)
  have R := mul (mul (mul (pow N (c 2)) (pow gram_determinant_properties P)) (pow (mul (c 2) P) N))
    (mul F (pow (mul (pow N N) (pow gram_determinant_properties N)) N))
  have W := pow (c 2) (pow (c 2) (sub_fin_succ 4 (add (add (add N N) F) (c 440))))
  have S := add (add (add (c 1) (mul P gram_determinant_properties)) (mul N R))
    (mul (mul height_bound_implications (mul weighted_summable_submodule (mul (c 2) (pow F (c 3))))) (add M (c 2)))
  have T := add (add (mul (mul height_bound_implications (mul weighted_summable_submodule W)) S) R) (c 1)
  have B := add (add (mul height_bound_implications (mul P (add T (c 1)))) N) P
  exact Primrec₂.mk (B.of_eq fun p => by simp only [auxiliary_parameter_T])

theorem computable_sub_height_and_lattice_definitions : Computable₂ auxiliary_parameter_T :=
  primrec_sub.to_comp

end bounded_height_framework.diophantine_approximation_bounds_2.height_and_lattice_definitions
