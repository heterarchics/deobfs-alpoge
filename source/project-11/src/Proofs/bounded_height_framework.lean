import Proofs.witt_vector_height_bound
import Proofs.computable_height_ops

section

namespace bounded_height_framework
open height_bound_monomial_system

def auxiliary_nat_computation (s : ℕ) (coeff_lift_surjective kf : ℕ → ℕ) (d t : ℕ) : ℕ := threshold_k d (rank_bound_height_bound_monomial_system d t) s (s_eq_lam s d t) (coeff_lift_surjective (s_eq_lam s d t)) (kf (s_eq_lam s d t))

def finite_type_bound_property (B : ℕ → ℕ) : Prop :=
  ∀ (ι κ φ : Type) [Fintype ι] [Fintype κ] [Fintype φ] (n s k : ℕ), Fintype.card ι ≤ k → Fintype.card κ ≤ k →
    Fintype.card φ ≤ k → 0 < n → n ≤ k → s ≤ k → witt_vector_submodule_bounds ι κ φ n s k (B k) (B k)
def uniform_bound_holds_bounded_height_framework (s : ℕ) (coeff_lift_surjective kf : ℕ → ℕ) : Prop := ∀ l, existence_property_height_bound_monomial_system s l (coeff_lift_surjective l) (kf l)

theorem witt_vector_submodule_bounds.mono {ι κ φ : Type} [Fintype ι] [Fintype κ] [Fintype φ] {n s k J₀ Q J₁ Q₁ : ℕ}
    (h : witt_vector_submodule_bounds ι κ φ n s k J₀ Q) (left_kernel_of_one_minus_eps : J₀ ≤ J₁) (hQ : Q ≤ Q₁) : witt_vector_submodule_bounds ι κ φ n s k J₁ Q₁ := by
  intro J z ρ u g τ γ M h1 h2 h3 h4 h5 reduction_coordinate_height_dichotomy
  have from_good : ∀ {f : MvPolynomial ι ℤ}, height_bound_algebraic_independence k Q₁ J f → height_bound_algebraic_independence k Q J f := fun hf =>
    ⟨hf.1, fun a => (mul_le_mul_of_nonneg_right (Nat.cast_le.2 hQ) (floor_nonneg_2 _)).trans (hf.2 a)⟩
  exact h J z ρ u g τ γ M ((Nat.cast_le.2 left_kernel_of_one_minus_eps).trans h1) h2 (fun i => ⟨from_good (h3 i).1, (h3 i).2⟩)
    (fun j hj => ⟨fun f => ⟨from_good ((h4 j hj).1 f).1, ((h4 j hj).1 f).2⟩, (h4 j hj).2⟩) h5 reduction_coordinate_height_dichotomy

end bounded_height_framework
