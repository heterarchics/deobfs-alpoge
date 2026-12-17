import Mathlib
import Proofs.cyclotomic_quotient_cardinality
import Proofs.kernel_complex_exact_sequence
import Proofs.exact_sequence_cardinality

namespace invariant_function_structure

namespace artin_l_frobenius

namespace shift_operator_exact_sequences

variable {A : Type*} [AddCommGroup A]

private lemma exact_sequence_multiplicativity {B C : Type*} [AddCommGroup B] [AddCommGroup C]
    (σA : AddMonoid.End A) (alg_equiv_3 : AddMonoid.End B) (local_branch_valid : AddMonoid.End C) (n : ℕ)
    (hA : finite_kernel_image_at_n σA n) (hB : finite_kernel_image_at_n alg_equiv_3 n) (hC : finite_kernel_image_at_n local_branch_valid n)
    (f₀ : quotient_ker_one_minus_sigma_mod_range σA n →+ quotient_ker_one_minus_sigma_mod_range alg_equiv_3 n) (f₁ : quotient_ker_one_minus_sigma_mod_range alg_equiv_3 n →+ quotient_ker_one_minus_sigma_mod_range local_branch_valid n) (f₂ : quotient_ker_one_minus_sigma_mod_range local_branch_valid n →+ quotient_ker_sum_mod_range_one_minus_sigma σA n)
    (f₃ : quotient_ker_sum_mod_range_one_minus_sigma σA n →+ quotient_ker_sum_mod_range_one_minus_sigma alg_equiv_3 n) (f₄ : quotient_ker_sum_mod_range_one_minus_sigma alg_equiv_3 n →+ quotient_ker_sum_mod_range_one_minus_sigma local_branch_valid n) (f₅ : quotient_ker_sum_mod_range_one_minus_sigma local_branch_valid n →+ quotient_ker_one_minus_sigma_mod_range σA n)
    (e₀ : Function.Exact f₀ f₁) (e₁ : Function.Exact f₁ f₂) (e₂ : Function.Exact f₂ f₃)
    (e₃ : Function.Exact f₃ f₄) (e₄ : Function.Exact f₄ f₅) (e₅ : Function.Exact f₅ f₀) :
    rational_cardinality_ratio alg_equiv_3 n = rational_cardinality_ratio σA n * rational_cardinality_ratio local_branch_valid n := by
  have := hA.1; have := hA.2; have := hB.1; have := hB.2; have := hC.1; have := hC.2
  have key := exact_cycle_cardinality_identity f₀ f₁ f₂ f₃ f₄ f₅ e₀ e₁ e₂ e₃ e₄ e₅
  have p1 : (0 : ℚ) < Nat.card (quotient_ker_sum_mod_range_one_minus_sigma σA n) := by exact_mod_cast Nat.card_pos
  have p2 : (0 : ℚ) < Nat.card (quotient_ker_sum_mod_range_one_minus_sigma alg_equiv_3 n) := by exact_mod_cast Nat.card_pos
  have two_pow_le_ack_three : (0 : ℚ) < Nat.card (quotient_ker_sum_mod_range_one_minus_sigma local_branch_valid n) := by exact_mod_cast Nat.card_pos
  have card_product_eq : (Nat.card (quotient_ker_one_minus_sigma_mod_range σA n) : ℚ) * Nat.card (quotient_ker_one_minus_sigma_mod_range local_branch_valid n) * Nat.card (quotient_ker_sum_mod_range_one_minus_sigma alg_equiv_3 n) =
      (Nat.card (quotient_ker_one_minus_sigma_mod_range alg_equiv_3 n) : ℚ) * Nat.card (quotient_ker_sum_mod_range_one_minus_sigma σA n) * Nat.card (quotient_ker_sum_mod_range_one_minus_sigma local_branch_valid n) := by
    exact_mod_cast key
  unfold rational_cardinality_ratio
  rw [div_mul_div_comm, div_eq_div_iff p2.ne' (mul_pos p1 two_pow_le_ack_three).ne']
  linear_combination -card_product_eq

theorem short_exact_sequence_invariant_product {B C : Type*} [AddCommGroup B] [AddCommGroup C]
    (σA : AddMonoid.End A) (alg_equiv_3 : AddMonoid.End B) (local_branch_valid : AddMonoid.End C) (n : ℕ)
    (f : A →+ B) (g : B →+ C) (hf : Function.Injective f) (hg : Function.Surjective g)
    (hfg : Function.Exact f g) (hfσ : ∀ a, f (σA a) = alg_equiv_3 (f a)) (h_succ_embedding : ∀ b, g (alg_equiv_3 b) = local_branch_valid (g b))
    (hA : σA ^ n = 1) (hB : alg_equiv_3 ^ n = 1) (hC : local_branch_valid ^ n = 1) :
    (finite_kernel_image_at_n σA n → finite_kernel_image_at_n local_branch_valid n → finite_kernel_image_at_n alg_equiv_3 n ∧ rational_cardinality_ratio alg_equiv_3 n = rational_cardinality_ratio σA n * rational_cardinality_ratio local_branch_valid n) ∧
    (finite_kernel_image_at_n σA n → finite_kernel_image_at_n alg_equiv_3 n → finite_kernel_image_at_n local_branch_valid n ∧ rational_cardinality_ratio alg_equiv_3 n = rational_cardinality_ratio σA n * rational_cardinality_ratio local_branch_valid n) ∧
    (finite_kernel_image_at_n alg_equiv_3 n → finite_kernel_image_at_n local_branch_valid n → finite_kernel_image_at_n σA n ∧ rational_cardinality_ratio alg_equiv_3 n = rational_cardinality_ratio σA n * rational_cardinality_ratio local_branch_valid n) := by
  obtain ⟨f₀, f₁, f₂, f₃, f₄, f₅, e₀, e₁, e₂, e₃, e₄, e₅⟩ :=
    snake_lemma_periodic_exact σA alg_equiv_3 local_branch_valid n f g hf hg hfg hfσ h_succ_embedding hA hB hC
  refine ⟨fun a c => ?_, fun a b => ?_, fun b c => ?_⟩
  · have := a.1; have := a.2; have := c.1; have := c.2
    have hb : finite_kernel_image_at_n alg_equiv_3 n := ⟨exact_middle_finite f₀ f₁ e₀, exact_middle_finite f₃ f₄ e₃⟩
    exact ⟨hb, exact_sequence_multiplicativity σA alg_equiv_3 local_branch_valid n a hb c f₀ f₁ f₂ f₃ f₄ f₅ e₀ e₁ e₂ e₃ e₄ e₅⟩
  · have := a.1; have := a.2; have := b.1; have := b.2
    have hc : finite_kernel_image_at_n local_branch_valid n := ⟨exact_middle_finite f₁ f₂ e₁, exact_middle_finite f₄ f₅ e₄⟩
    exact ⟨hc, exact_sequence_multiplicativity σA alg_equiv_3 local_branch_valid n a b hc f₀ f₁ f₂ f₃ f₄ f₅ e₀ e₁ e₂ e₃ e₄ e₅⟩
  · have := b.1; have := b.2; have := c.1; have := c.2
    have ha : finite_kernel_image_at_n σA n := ⟨exact_middle_finite f₅ f₀ e₅, exact_middle_finite f₂ f₃ e₂⟩
    exact ⟨ha, exact_sequence_multiplicativity σA alg_equiv_3 local_branch_valid n ha b c f₀ f₁ f₂ f₃ f₄ f₅ e₀ e₁ e₂ e₃ e₄ e₅⟩

end shift_operator_exact_sequences

end artin_l_frobenius

end invariant_function_structure
