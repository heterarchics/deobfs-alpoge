import Proofs.transcendence_witness
import Proofs.derivation_det_valuation

set_option autoImplicit false
namespace transcendence_main_conjectures.main_existence_and_tower_bounds
theorem unique_derivation_implies_homogeneous_irreducibility (main_result_6_2 : derivation_approximation_framework.dense_implies_nonempty_extension) : transcendence_main_conjectures.homogeneous_polynomial_irreducibility_transcendence_main_conjectures := by
  intro k _ _ _ N σ δ F h3 hσ l h s
  obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le' h3
  obtain ⟨L, _, _, ξ, e, g, ind⟩ := gen (by omega) h s
  obtain ⟨a, a1, a2, a3⟩ := finite_set_enumerable (k := k) hσ ξ
  obtain ⟨q, u, D, f, G_composition, pair_zero_eq_eq, r⟩ := affine_set h s main_result_6_2 l ((e F).2 fun _ x => x) g ind _ rfl
  exact ⟨L, inferInstance, inferInstance, ξ, a, _, _, e, a1, a2, congrArg _ a3.symm, q, _, u, D, 1, f, G_composition.tb,
    Matrix.ext fun i j => (G_composition.dual i j).trans Matrix.one_apply.symm, Nat.one_pos, by omega, pair_zero_eq_eq, r⟩
end transcendence_main_conjectures.main_existence_and_tower_bounds
