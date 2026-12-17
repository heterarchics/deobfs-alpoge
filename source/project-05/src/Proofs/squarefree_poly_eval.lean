module
public import Proofs.squarefree_counting_conjecture

@[expose] public section

noncomputable section
namespace bounded_height_framework.squarefree_value_density_3
open Polynomial

namespace squarefree_basic_lemmas

theorem eval_const_poly {f : ℤ[X]} (hf : f.natDegree = 0) (a : ℤ) : f.eval a = f.coeff 0 := by
  rw [eq_C_of_natDegree_eq_zero hf, eval_C, coeff_C_zero]

theorem squarefree_of_no_prime_square_divisor {c : ℤ} (h : ∀ l : ℕ, l.Prime → ¬ ((l : ℤ) ^ 2 ∣ c)) : Squarefree c := by
  rw [← Int.squarefree_natAbs, Nat.squarefree_iff_prime_squarefree]
  intro l hl hdvd
  apply h l hl
  have : ((l * l : ℕ) : ℤ) ∣ c := Int.natCast_dvd.2 hdvd
  simpa [sq] using this

end squarefree_basic_lemmas

open squarefree_basic_lemmas in
theorem squarefree_bundle : squarefree_basic_lemmas := by
  intro f _ total_coeff_degree hloc
  have hc : Squarefree (f.coeff 0) := by
    refine squarefree_of_no_prime_square_divisor fun l hl => ?_
    obtain ⟨a, -, ha⟩ := hloc l hl
    rwa [eval_const_poly total_coeff_degree] at ha
  have h_set_eq_singleton : {p : ℕ | p.Prime ∧ Squarefree (f.eval (p : ℤ))} = {p : ℕ | p.Prime} := by
    ext p
    simp only [Set.mem_ofPred_eq, eval_const_poly total_coeff_degree, hc, and_true]
  rw [h_set_eq_singleton]
  exact Nat.infinite_setOfPred_prime

end bounded_height_framework.squarefree_value_density_3
