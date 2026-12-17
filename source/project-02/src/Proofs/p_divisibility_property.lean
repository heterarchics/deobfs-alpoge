module
public import Proofs.effective_bounding_property
public import Proofs.monic_weierstrass_division
public import Proofs.growth_bound_recurrence
import all Proofs.growth_bound_recurrence

@[expose] public section

noncomputable section

open entropy_decomposition_determinant NumberField Module diophantine_approximation_height_bounds bounded_height_framework.V.algebraic_independence_bounding
open bounded_height_framework.height_bound_monomial_system (discr_log_bound_height_bound_monomial_system)

namespace bounded_height_framework.linear_recurrence_and_polynomial_bounds

section differential_operator_structure
variable {A φ : Type} [CommRing A]

def has_p_divisibility_property (k : ℕ) (Z : φ → Set A) (β : φ → A) : Prop :=
  ∀ (p : ℕ) [Fact p.Prime], k < p → ∀ x₀ : witt_vector_ring_hom p A, ∃ Φ : witt_vector_product_type p A, Φ x₀ ≠ 0 ∧
    ∀ f, ∃ r ∈ witt_filter_submodule p (Z f) (k * p), Φ = lift_to_power_ring p (β f) ^ p * r

theorem has_p_divisibility_property.mono {k k' : ℕ} {Z : φ → Set A} {β : φ → A} (h : has_p_divisibility_property k Z β) (hk : k ≤ k') :
    has_p_divisibility_property k' Z β := by
  intro p _ hp x₀
  obtain ⟨Φ, phi_zero, hΦ⟩ := h p (hk.trans_lt hp) x₀
  refine ⟨Φ, phi_zero, fun f => ?_⟩
  obtain ⟨r, hr, h_phi_eq_4⟩ := hΦ f
  exact ⟨r, monotone_in_subset_and_degree le_rfl (Nat.mul_le_mul_right p hk) hr, h_phi_eq_4⟩

private def lift_aeval_to_quotient {ι : Type} {p : ℕ} [Fact p.Prime] {I : Ideal (MvPolynomial ι ℤ)}
    (x : ι → WittVector p (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p)) (hx : ideal_vanishes_at_linear_recurrence_and_polynomial_bounds I x) : witt_vector_ring_hom p (MvPolynomial ι ℤ ⧸ I) :=
  Ideal.Quotient.lift I (MvPolynomial.aeval x).toRingHom hx

private theorem lift_aeval_sends_X {ι : Type} {p : ℕ} [Fact p.Prime] {I : Ideal (MvPolynomial ι ℤ)}
    (x : ι → WittVector p (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p)) (hx : ideal_vanishes_at_linear_recurrence_and_polynomial_bounds I x) (l : ι) :
    lift_aeval_to_quotient x hx (Ideal.Quotient.mk I (MvPolynomial.X l)) = x l := by
  simp [lift_aeval_to_quotient]

theorem has_p_divisibility_property.divisibility_implies_zeta_condition {ι ζ : Type} [Fintype ζ] {I : Ideal (MvPolynomial ι ℤ)} {k : ℕ}
    {Z : φ → Set (MvPolynomial ι ℤ ⧸ I)} {z : φ → ζ → ι} {β : φ → ι}
    (h : has_p_divisibility_property k Z fun f => Ideal.Quotient.mk I (MvPolynomial.X (β f)))
    (morphism_evaluation_at_points : ∀ f, Z f ⊆ Set.range fun a => Ideal.Quotient.mk I (MvPolynomial.X (z f a))) :
    p_adic_independence_condition_linear_recurrence_and_polynomial_bounds I z β k := by
  intro p _ hp x₀ hx₀ _
  obtain ⟨Φ, phi_zero, hΦ⟩ := h p hp (lift_aeval_to_quotient x₀ hx₀)
  choose r hr h_phi_eq_4 using hΦ
  have hrep : ∀ f, has_growth_bound_linear_recurrence_and_polynomial_bounds p (fun a => Ideal.Quotient.mk I (MvPolynomial.X (z f a))) (k : ℝ) (r f) := fun f => by
    have h := element_growth_bound_n_over_p (morphism_evaluation_at_points f) (hr f)
    have hp0 : (p : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (Fact.out : p.Prime).ne_zero
    rwa [Nat.cast_mul, mul_div_assoc, div_self hp0, mul_one] at h
  choose R hR h_size_bound_9 using hrep
  have key : ∀ x (hx : ideal_vanishes_at_linear_recurrence_and_polynomial_bounds I x) f, witt_vector_coefficient_evaluation p z β R x f = Φ (lift_aeval_to_quotient x hx) := by
    intro x hx f
    rw [h_phi_eq_4 f]
    simp only [witt_vector_coefficient_evaluation, Pi.mul_apply, Pi.pow_apply, witt_coeff_zero_simp_lemma, h_size_bound_9 f, lift_aeval_sends_X]
  refine ⟨R, hR, fun f => ?_, fun x hx _ f f' => by rw [key x hx f, key x hx f']⟩
  rw [key x₀ hx₀ f]
  exact phi_zero

end differential_operator_structure

end bounded_height_framework.linear_recurrence_and_polynomial_bounds
