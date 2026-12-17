import Proofs.homogeneous_system_height
import Proofs.height_separation_bounds
set_option autoImplicit false

namespace height_bound_dynamical_systems
open MvPolynomial transcendence_bounded_freeness.Y

def callahan_height_conjecture : Prop := ∀ M δ β r, 1 ≤ M → 2 ≤ δ → ∀ (K : Type) [Field K] [NumberField K] (f : cell_lifting_data K M δ β r), f.hermitian_complex_structure →
  ∃ (r' : ℕ) (u : GL (Fin (M + 1)) K) (g : cell_lifting_data K M δ β r') (H : MvPolynomial (Fin (M + 1)) K), f.frobenius_data_unitary_approximation_setup u g ∧
    (∃ e ≤ ack 7 (M + δ + β + Module.finrank ℚ K), H.IsHomogeneous e) ∧ ¬ f.divisibility_at_point (map (algebraMap K _) H) ∧ ∀ x : Fin (M + 1) → K, x ≠ 0 →
      f.is_pull_family x → eval x H ≠ 0 → 1 + g.size ≤ (ack 7 (M + δ + β + Module.finrank ℚ K) : ℕ) * f.callahan_height x
def orbit_height_bound : Prop := ∀ N δ, 1 ≤ N → 2 ≤ δ → ∀ (K : Type) [Field K] [NumberField K] (f : canonical_height_and_annihilator_conjectures.rigid_polynomial_system K N δ) (x : Fin (N + 1) → K),
  (∀ (G : MvPolynomial (Fin (N + 1)) K) e, G ≠ 0 → G.IsHomogeneous e → ∃ n, eval (f.H_det_one^[n] x) G ≠ 0) →
    ∃ (u : GL (Fin (N + 1)) K) (g : canonical_height_and_annihilator_conjectures.rigid_polynomial_system K N δ), (∀ y, g.H_det_one (u.1.mulVec y) = u.1.mulVec (f.H_det_one y)) ∧
      1 + transcendence_bounded_freeness.size g ≤ (ack 8 (N + δ + Module.finrank ℚ K) : ℕ) * f.callahan_height x

end height_bound_dynamical_systems
