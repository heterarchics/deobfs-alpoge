import Mathlib
set_option autoImplicit false

namespace transcendence_bounded_freeness.Y
open MvPolynomial
noncomputable section
structure cell_lifting_data (K : Type) [Field K] (M δ β r : ℕ) where
  G : Fin r → MvPolynomial (Fin (M + 1)) K
  F : Fin (M + 1) → MvPolynomial (Fin (M + 1)) K
  is_homogeneous_9 : ∀ i, (G i).IsHomogeneous β
  map_field_element : ∀ j, (F j).IsHomogeneous δ
namespace cell_lifting_data
variable {K : Type} [Field K] {M δ β r r' : ℕ} (f : cell_lifting_data K M δ β r)
def is_pull_family {L : Type} [Field L] [Algebra K L] (x : Fin (M + 1) → L) : Prop := ∀ i, aeval x (f.G i) = 0
def H_det_one {L : Type} [Field L] [Algebra K L] (x : Fin (M + 1) → L) : Fin (M + 1) → L := fun j => aeval x (f.F j)
def divisibility_at_point (P : MvPolynomial (Fin (M + 1)) (AlgebraicClosure K)) : Prop := ∀ x, f.is_pull_family x → eval x P = 0
structure hermitian_complex_structure : Prop where
  join_adjoin_refinement : ∀ P Q, f.divisibility_at_point (P * Q) → f.divisibility_at_point P ∨ f.divisibility_at_point Q
  lin : ∀ P, f.divisibility_at_point P → P.IsHomogeneous 1 → P = 0
  nilpotent_ideal_membership : ∀ P Q n (c : Fin n → MvPolynomial (Fin (M + 1)) (AlgebraicClosure K)), ¬ f.divisibility_at_point Q → (∀ i, (c i).IsHomogeneous (n - i)) →
    f.divisibility_at_point (P ^ n + ∑ i, c i * P ^ i.1 * Q ^ (n - i)) → ∃ L, L.IsHomogeneous 1 ∧ f.divisibility_at_point (P - L * Q)
  maps : ∀ x : Fin (M + 1) → AlgebraicClosure K, f.is_pull_family x → f.is_pull_family (f.H_det_one x) ∧ (f.H_det_one x = 0 → x = 0)
def frobenius_data_unitary_approximation_setup (u : GL (Fin (M + 1)) K) (g : cell_lifting_data K M δ β r') : Prop := ∃ c : AlgebraicClosure K, c ≠ 0 ∧ ∀ x : Fin (M + 1) → AlgebraicClosure K,
  (g.is_pull_family ((u.1.map (algebraMap K _)).mulVec x) ↔ f.is_pull_family x) ∧
    (f.is_pull_family x → g.H_det_one ((u.1.map (algebraMap K _)).mulVec x) = c • (u.1.map (algebraMap K _)).mulVec (f.H_det_one x))
variable [NumberField K]
def callahan_height (x : Fin (M + 1) → K) : ℝ := Filter.atTop.limUnder fun n => Height.logHeight (f.H_det_one^[n] x) / (δ : ℝ) ^ n
def size : ℝ := Height.logHeight fun o : Option ((Fin r ⊕ Fin (M + 1)) × (Fin (M + 1) → Fin (β + δ + 1))) =>
  o.elim 1 fun p => (Sum.elim f.G f.F p.1).coeff (Finsupp.equivFunOnFinite.symm fun j => p.2 j)
end cell_lifting_data
def callahan_height_conjecture : Prop := ∀ M δ β r d, 1 ≤ M → 2 ≤ δ → ∃ (c : ℝ) (e : ℕ), 0 < c ∧ ∀ (K : Type) [Field K] [NumberField K] (f : cell_lifting_data K M δ β r),
  f.hermitian_complex_structure → Module.finrank ℚ K ≤ d → ∃ (r' : ℕ) (u : GL (Fin (M + 1)) K) (g : cell_lifting_data K M δ β r') (H : MvPolynomial (Fin (M + 1)) K), f.frobenius_data_unitary_approximation_setup u g ∧
    H.IsHomogeneous e ∧ ¬ f.divisibility_at_point (map (algebraMap K _) H) ∧
      ∀ x : Fin (M + 1) → K, x ≠ 0 → f.is_pull_family x → eval x H ≠ 0 → c * (1 + g.size) ≤ f.callahan_height x

end
end transcendence_bounded_freeness.Y
