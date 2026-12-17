import Proofs.norm_degree_flat_bound
import Proofs.tower_exponent_bound_2

namespace bounded_height_framework.Flat
open bounded_height_framework.algebraic_number_theory_minkowski bounded_height_framework.algebraic_number_theory_minkowski.paired_orthogonality

def flat_bound_function (n a : ℕ) : ℕ → ℕ := aux_bound_F n (auxiliary_bound_n_a_k n) a

def flatness_condition_prop : Prop := ∀ n a : ℕ, 0 < n → n ≤ a → flat_bound_property (tower_exponent_bound_main_estimates_and_descent n) n a (flat_bound_function n a)

theorem flat_implies_flatness_condition (flat : divisibility_ideal_closure_properties) (slope : regularity_condition) : flatness_condition_prop := fun _ _ hn hna =>
  hilbert_nullstellensatz_core.transcendence_size_parameter.Over.flat_bound_application flat hn hna (tower_exponent_bound_result slope
    (hna.trans ((Nat.le_self_pow two_ne_zero _).trans (Nat.le_mul_of_pos_left _ (by norm_num)))))

end bounded_height_framework.Flat
