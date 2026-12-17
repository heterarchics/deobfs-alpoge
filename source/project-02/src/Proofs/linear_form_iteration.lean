module
public import Proofs.valuation_poly_annihilation

@[expose] public section

noncomputable section
namespace valuation_height_bounds_3.derivation_height_main
namespace polynomial_encoding_degree
open MvPolynomial

variable {E ι : Type} [Field E] [Fintype ι] {r : ℕ}

def submodule_2 (ℓ : Fin r → ι → E) (k : Fin r) : MvPolynomial ι E := ∑ i, C (ℓ k i) * X i

def scaled_linear_polynomial (t : ι → ℕ) : MvPolynomial ι E := ∑ i, (t i : MvPolynomial ι E) * X i

def constraint_vector (ℓ : Fin r → ι → E) (P : Polynomial (MvPolynomial (Fin r) E)) (t : ι → ℕ) : MvPolynomial ι E :=
  P.eval₂ (aeval (submodule_2 ℓ)).toRingHom (scaled_linear_polynomial t)

theorem aeval_vanishing_or_group_law {A : Type} [CommRing A] [Algebra E A] (ℓ : Fin r → ι → E)
    (P : Polynomial (MvPolynomial (Fin r) E)) (t : ι → ℕ) (z : ι → A) :
    aeval z (constraint_vector ℓ P t) =
      P.eval₂ (aeval fun k => ∑ i, algebraMap E A (ℓ k i) * z i).toRingHom (∑ i, (t i : A) * z i) := by
  rw [constraint_vector, ← AlgHom.coe_toRingHom, Polynomial.hom_eval₂]
  congr 1
  · have key : (aeval z).comp (aeval (submodule_2 ℓ)) = aeval fun k => ∑ i, algebraMap E A (ℓ k i) * z i := by
      rw [comp_aeval]
      congr 1
      funext k
      simp [submodule_2]
    rw [← key]
    rfl
  · simp [scaled_linear_polynomial]

def aux_t_expression (G : ℕ → ℕ) (m : ℕ) : ℕ := G (G (2 * (2 * m + 1) ^ (m + 1) + 2) + (2 * m + 1) ^ (m + 1))

def bound_s_l_m (G : ℕ → ℕ) (g : ℕ) : ℕ := G (G (G g))

def iterated_power (G : ℕ → ℕ) (g : ℕ) : ℕ := bound_s_l_m G g ^ g

def auxiliary_index_computation (G : ℕ → ℕ) (g : ℕ) : ℕ := G (iterated_power G g * g + bound_s_l_m G g)

def iterated_g_twice (G : ℕ → ℕ) (g : ℕ) : ℕ := G (auxiliary_index_computation G g)

def iterated_g_via_another (G : ℕ → ℕ) (g : ℕ) : ℕ := aux_t_expression G (iterated_g_twice G g)

def iterated_g_power_expression (G : ℕ → ℕ) (g : ℕ) : ℕ := G ((iterated_g_via_another G g + 2) ^ (iterated_g_via_another G g + 4))

end polynomial_encoding_degree
end valuation_height_bounds_3.derivation_height_main
