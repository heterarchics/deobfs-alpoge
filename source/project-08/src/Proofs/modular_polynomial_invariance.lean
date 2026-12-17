module

public import Proofs.class_polynomial_j_invariant
public import Proofs.factorization_triple_complex
public import Proofs.equivariant_map_sl2
public import Proofs.modular_form_sl2_invariance

@[expose] public section

open UpperHalfPlane Polynomial ModularForm

open scoped MatrixGroups

noncomputable section

namespace modular_forms_q_expansion

theorem modular_polynomial_is_monic (m : ℕ) (τ : ℍ) : (class_polynomial m τ).Monic := by
  exact monic_prod_of_monic _ _ fun x _ ↦ monic_X_sub_C _

theorem modular_polynomial_degree (m : ℕ) (τ : ℍ) :
    (class_polynomial m τ).natDegree = (divisors_antidiagonal_triple_set m).card := by
  rw [class_polynomial, natDegree_prod_of_monic _ _ fun x _ ↦ monic_X_sub_C _]
  simp

theorem modular_polynomial_sl2_invariance (m : ℕ) (γ : SL(2, ℤ)) (τ : ℍ) :
    class_polynomial m (γ • τ) = class_polynomial m τ := by
  obtain ⟨e, he⟩ := sl2_action_permutation_on_triples m γ
  rw [class_polynomial, class_polynomial, ← Finset.prod_coe_sort (divisors_antidiagonal_triple_set m),
    ← Finset.prod_coe_sort (divisors_antidiagonal_triple_set m)]
  refine Fintype.prod_equiv e _ _ fun x ↦ ?_
  obtain ⟨δ, hδ⟩ := he x
  rw [hδ τ, modular_form_sl2_invariance]

end modular_forms_q_expansion
