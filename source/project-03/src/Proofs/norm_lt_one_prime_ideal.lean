import Proofs.galois_stabilizer_p_adic
import Proofs.padic_norm_bounds_2

namespace galois_stabilizer_arithmetic.norm_lt_one_prime_ideal

open NumberField IntermediateField padic_norm_roots_of_unity
variable {p : ℕ} [hp : Fact p.Prime] {e : algebraic_closure_Q_galois_stabilizer_arithmetic →+* PadicAlgCl p}

variable (e) in
def sigma_tendsto_at_top : Ideal (𝓞 algebraic_closure_Q_galois_stabilizer_arithmetic) where
  carrier := {x | ‖e x‖ < 1}
  add_mem' := fun {a b} ha hb => by
    change ‖e ((a + b : 𝓞 algebraic_closure_Q_galois_stabilizer_arithmetic) : algebraic_closure_Q_galois_stabilizer_arithmetic)‖ < 1
    push_cast
    rw [map_add]
    exact norm_add_lt_of_lt_padic_norm_bounds_and_embeddings ha hb
  zero_mem' := by simp
  smul_mem' := fun a b hb => by
    change ‖e ((a * b : 𝓞 algebraic_closure_Q_galois_stabilizer_arithmetic) : algebraic_closure_Q_galois_stabilizer_arithmetic)‖ < 1
    push_cast
    rw [map_mul, norm_mul]
    exact mul_lt_one_of_nonneg_of_lt_one_right (norm_embedding_le_one e a) (norm_nonneg _) hb

instance : (sigma_tendsto_at_top e).IsPrime := by
  refine ⟨(Ideal.ne_top_iff_one _).2 fun h => ?_, fun {a b} h => ?_⟩
  · have : ‖e ((1 : 𝓞 algebraic_closure_Q_galois_stabilizer_arithmetic) : algebraic_closure_Q_galois_stabilizer_arithmetic)‖ < 1 := h
    simp at this
  · have h1 : ‖e ((a * b : 𝓞 algebraic_closure_Q_galois_stabilizer_arithmetic) : algebraic_closure_Q_galois_stabilizer_arithmetic)‖ < 1 := h
    push_cast at h1
    rw [map_mul, norm_mul] at h1
    by_contra h2
    have ⟨h3, h4⟩ := not_or.1 h2
    exact absurd h1 (not_lt.2 (one_le_mul_of_one_le_of_one_le (not_lt.1 h3) (not_lt.1 h4)))

end galois_stabilizer_arithmetic.norm_lt_one_prime_ideal
