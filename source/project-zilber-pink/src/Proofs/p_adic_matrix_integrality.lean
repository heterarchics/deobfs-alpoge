import Proofs.matrix_integrality_subring
import Proofs.bounded_field_degree_2
import Proofs.algebraic_lattice_property
import Proofs.factorial_unit_divisibility
import Proofs.tower_positive_condition_2
set_option synthInstance.maxSize 9999
set_option exponentiation.threshold 999
set_option linter.all false
variable [fast_growing_bounds_algebraic.bounded_field_degree_framework.sc_extended_class]
set_option autoImplicit false
noncomputable section
namespace almost_complex_lattice_automorphic.pade_approximation_main.is_pull_family
open Matrix almost_complex_lattice_automorphic.L almost_complex_lattice_automorphic.algebraic_group_decomposition
open frobenius_lift_framework (graded_structure)
open differential_order (graded_hopf_algebra_structure)
variable {F : Type} [Field F] (O : ValuationSubring F) {a b c : Type} {n l : ℕ}
variable {O} {E E' E'' : Matrix (Fin n) b F}
variable {A A' g g' : sq_matrix n F}
variable {H : graded_structure n l} {μ : Fin l → ℤ}
def main_prop_statement_matrix_integrality_p_adic : Prop := filtration_structure_module_map_teichmuller_2.prime_bounded_dot_product_condition (term_lkhxgh := (fast_growing_bounds_algebraic.Y.tower_10_pow_100 2)) (Sₜ := fast_growing_bounds_algebraic.Y.bound_predicate.top) fun p n _ H μ _ _ => ∀ (F : Type) [Field F] (O : ValuationSubring F),
  (∀ d : ℕ, d.Coprime p → IsUnit (d : O.toSubring)) → hypothesis_structure_nonzero_weights H O.toSubring ∧ ∀ A A' : sq_matrix n F, parabolic_automorphism_structure H.L A → A * A' = 1 →
    monotone_predicate_le O (A * good_pair_structure_good_pair_approximation F H μ 1 * A') → monotone_predicate_le O (A * good_pair_structure_good_pair_approximation F H (-μ) 1 * A') →
    ∃ m m', parabolic_automorphism_structure H.L m' ∧ m' * m = 1 ∧ m' ∈ approx_condition_A H F (weight_ker_subgroup ⊤ μ) ∧ monotone_predicate_le O (A * m) ∧ monotone_predicate_le O (m' * A')
theorem main_prop_holds_for_std_structure : main_prop_statement_matrix_integrality_p_adic := fun n l H σ => by
  obtain ⟨c, c0, h⟩ := is_algebraic_group_decomposition n l H σ
  obtain ⟨c', h'⟩ := differential_order.factorial_unit_divisibility σ
  obtain ⟨𝒟, -, h⟩ := h ⊤
  refine ⟨c + c', by omega, fun _ p μ hp k w F _ O u => ?_⟩
  have v : ∀ c < p, IsUnit (c.factorial : O.toSubring) := fun c k => u _ (hp.coprime_factorial_of_lt k).symm
  have γ := h' c' le_rfl _ (v c' (by omega))
  obtain ⟨r, m, q⟩ := differential_order.unit_has_inverse_in_subring (v c (by omega))
  replace q : r * c.factorial = 1 := by simpa [mul_comm] using q
  refine ⟨γ.tohypothesis_structure_nonzero_weights, fun A A' a e => ?_⟩
  obtain ⟨δ, ⟨-, k, hk, s⟩, -⟩ := (h F ⟨r, trivial, q⟩ A).1 ⟨⟨⟨A, A', e, mul_eq_one_comm.1 e⟩, rfl⟩, a⟩
  exact diag_weight_shift γ w a e (K_equals_G_when_two_is_unit (γ.map O.toSubring.subtype).two ▸ hk) (monotone_predicate_le.smul (g := δ.map Int.cast) (fun _ _ => intCast_mem O _) m)
    (by rw [Matrix.smul_mul, ← s, smul_smul, q, one_smul])
end almost_complex_lattice_automorphic.pade_approximation_main.is_pull_family
