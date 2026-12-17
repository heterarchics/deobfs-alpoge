import Proofs.integral_lattice_valuation
import Proofs.antisymmetric_bilinear_lattice
import Proofs.gauss_sum_quadratic_forms
import Proofs.computable_function_closure
import Proofs.standard_etale_chart

namespace sigma_decomposition_and_lattice

open galois_stabilizer_arithmetic vanishing_ideal_cone_geometry ring_automorphism_lifting.K Matrix antisymmetric_bilinear_lattice
set_option linter.unusedSectionVars false
section
variable {n : Type} [Fintype n] [DecidableEq n] {k : Type} [Field k] {r l : ℕ} {E : ℚ → k} {θ : pair_of_rational_vectors n → k}
  {L : AddSubgroup (pair_of_rational_vectors n)} {R : Finset (pair_of_rational_vectors n)}

theorem exponential_at_zero_sigma_decomposition_and_lattice (h : theta_function_axiomatization r E θ) : E 0 = 1 := by simpa [h.add, h.one] using (h.add 1 0).symm

theorem exponential_multiplicative_power (h : theta_function_axiomatization r E θ) (m : ℕ) (t : ℚ) : E (m * t) = E t ^ m := by
  induction m with
  | zero => simpa using exponential_at_zero_sigma_decomposition_and_lattice h
  | succ m ih => rw [Nat.cast_succ, add_one_mul, h.add, ih, pow_succ]

theorem exponential_even_integer_one (h : theta_function_axiomatization r E θ) (z : ℤ) : E (2 * z) = 1 := by
  have e : ∀ m : ℕ, E (2 * m) = 1 := fun m => by
    have := exponential_multiplicative_power h (2 * m) 1
    rw [h.one, pow_mul] at this
    simpa using this
  obtain ⟨m, rfl | rfl⟩ := z.eq_nat_or_neg
  · exact e m
  · have := h.add (2 * (-m : ℤ)) (2 * m)
    rw [e, mul_one] at this
    rw [← this, ← exponential_at_zero_sigma_decomposition_and_lattice h]
    congr 1
    push_cast
    ring

theorem exponential_ring_homomorphism_preservation (h : theta_function_axiomatization r E θ) {k' : Type} [Field k'] (g : k →+* k') :
    theta_function_axiomatization r (fun t => g (E t)) fun a => g (θ a) :=
  theta_function_axiomatization.map_of_injective_2 (f := RingHom.id k) (fun _ _ e => e) g one_ne_zero (by simpa using h)

theorem scalar_mult_dot_product (m : ℕ) (x : pair_of_rational_vectors n) : (m • x).1 ⬝ᵥ (m • x).2 = m ^ 2 * (x.1 ⬝ᵥ x.2) := by
  simp only [Prod.smul_fst, Prod.smul_snd, smul_dotProduct, dotProduct_smul]
  simp only [nsmul_eq_mul]
  ring

theorem divisibility_existence {m : ℕ} (hm : m ≠ 0) (a : pair_of_rational_vectors n) : ∃ b, a = m • b := ⟨(m : ℚ)⁻¹ • a, by
  rw [← Nat.cast_smul_eq_nsmul ℚ, smul_inv_smul₀ (Nat.cast_ne_zero.2 hm)]⟩

theorem linear_map_decomposition_sigma_decomposition_and_lattice (h : theta_function_axiomatization r E θ) {U : pair_of_rational_vectors n →ₗ[ℚ] pair_of_rational_vectors n} {m : ℕ} (hm : m ≠ 0)
    (hU : ∀ a, (2 * m ^ 2) • a ∈ integer_lattice_vanishing_ideal_cone_geometry n → U a - a ∈ integer_lattice_vanishing_ideal_cone_geometry n) {a : pair_of_rational_vectors n} (ha : m • a ∈ integer_lattice_vanishing_ideal_cone_geometry n) :
    ∃ y ∈ integer_lattice_vanishing_ideal_cone_geometry n, U a = a + y ∧ E (y.1 ⬝ᵥ y.2 + alternating_dot_product a y) = 1 := by
  obtain ⟨b, rfl⟩ := divisibility_existence (m := 2 * m) (by positivity) a
  have hμ := hU b (by rwa [smul_smul, show m * (2 * m) = 2 * m ^ 2 by ring] at ha)
  obtain ⟨s, t, e1, e2⟩ := integral_lattice_valuation.integral_pair_integer_invariant ha hμ
  refine ⟨_, nsmul_mem hμ (2 * m), by rw [smul_sub, add_sub_cancel, map_nsmul], ?_⟩
  generalize (2 * m) • b = a at e1
  rw [← exponential_even_integer_one h (2 * m ^ 2 * t + s), scalar_mult_dot_product, e2]
  congr 1
  simp only [bilinear_form_equals_definition, map_nsmul, LinearMap.smul_apply] at e1 ⊢
  simp only [nsmul_eq_mul] at e1 ⊢
  push_cast
  linear_combination 2 * e1

end

theorem padic_norm_of_coprime {p D : ℕ} [Fact p.Prime] (h : ¬ p ∣ D) : ‖(D : PadicAlgCl p)‖ = 1 :=
  le_antisymm (IsUltrametricDist.norm_natCast_le_one _ D) (not_lt.1 fun l => h (padic_norm_roots_of_unity.norm_nat_lt_one_iff_dvd.1 l))

end sigma_decomposition_and_lattice
