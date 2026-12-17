import Proofs.integer_valued_lattice_forms
import Proofs.galois_stabilizer_arithmetic_2
import Proofs.computable_function_closure

namespace sigma_decomposition_and_lattice

open galois_stabilizer_arithmetic vanishing_ideal_cone_geometry ring_automorphism_lifting.K Matrix
variable {n : Type} [Fintype n] [DecidableEq n] {M : intermediate_field_Q_galois_stabilizer_arithmetic} [NumberField M] {E : ℚ → algebraic_closure_Q_galois_stabilizer_arithmetic} {θ : pair_of_rational_vectors n → algebraic_closure_Q_galois_stabilizer_arithmetic}
  {Φ : stabilizer_of_intermediate_field M →* AddMonoid.End (pair_of_rational_vectors n ⧸ integer_lattice_vanishing_ideal_cone_geometry n)} {e : algebraic_closure_Q_galois_stabilizer_arithmetic →+* ℂ} {Ω : Matrix n n ℂ} {c : ℂ} {l : ℕ}
  {L : AddSubgroup (pair_of_rational_vectors n)} {R : Finset (pair_of_rational_vectors n)} {F : V n → ℂ}

theorem ex_two_t_eq_one_iff_integer (t : ℚ) : ex (2 * t : ℚ) = 1 ↔ ∃ z : ℤ, t = z := by
  rw [ex, Complex.exp_eq_one_iff]
  refine exists_congr fun z => ?_
  have : (2 * Real.pi * Complex.I : ℂ) ≠ 0 := Complex.two_pi_I_ne_zero
  rw [← Rat.cast_inj (α := ℂ)]
  push_cast
  exact ⟨fun h => mul_right_cancel₀ this (by linear_combination h),
    fun h => by linear_combination (2 * Real.pi * Complex.I : ℂ) * h⟩

noncomputable def bilinear_form_on_finite_type (n : Type) [Fintype n] : pair_of_rational_vectors n →ₗ[ℚ] pair_of_rational_vectors n →ₗ[ℚ] ℚ :=
  LinearMap.mk₂ ℚ alternating_dot_product (fun _ _ _ => by simp [alternating_dot_product]; ring) (fun _ _ _ => by simp [alternating_dot_product]; ring)
    (fun _ _ _ => by simp [alternating_dot_product]; ring) (fun _ _ _ => by simp [alternating_dot_product]; ring)

omit [DecidableEq n] in
theorem bilinear_form_agreement_sigma_decomposition_and_lattice (a b : pair_of_rational_vectors n) : alternating_dot_product a b = bilinear_form_on_finite_type n a b := rfl

theorem integrality_criterion_sigma_decomposition_and_lattice {a : pair_of_rational_vectors n} (h : ∀ b ∈ integer_lattice_vanishing_ideal_cone_geometry n, ∃ z : ℤ, alternating_dot_product a b = z) : a ∈ integer_lattice_vanishing_ideal_cone_geometry n := by
  have o : ∀ i j : n, ∃ z : ℤ, (Pi.single i 1 : n → ℚ) j = z := fun i j =>
    ⟨if j = i then 1 else 0, by simp [Pi.single_apply]⟩
  refine integer_valued_sequences.mem_2.2 ⟨fun i => ?_, fun i => ?_⟩
  · simpa [alternating_dot_product] using h (0, Pi.single i 1) (integer_valued_sequences.mem_2.2 ⟨fun _ => ⟨0, by simp⟩, o i⟩)
  · obtain ⟨z, hz⟩ := h (Pi.single i 1, 0) (integer_valued_sequences.mem_2.2 ⟨o i, fun _ => ⟨0, by simp⟩⟩)
    exact ⟨-z, by simpa [alternating_dot_product, neg_eq_iff_eq_neg] using hz⟩

end sigma_decomposition_and_lattice
