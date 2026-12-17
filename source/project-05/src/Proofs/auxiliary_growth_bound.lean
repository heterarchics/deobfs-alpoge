module
public import Proofs.height_bound_framework
public import Proofs.bounded_height_computation

@[expose] public section

noncomputable section
namespace bounded_height_framework.height_bound_framework
open bounded_height_framework.height_bound_monomial_system

def bound_composed_g (s : ℕ) (coeff_lift_surjective kf : ℕ → ℕ) (d q t : ℕ) : ℕ :=
  composite_bound_height_bound_framework_4 s (coeff_lift_surjective (s_q_t_bound s q t)) (kf (s_q_t_bound s q t)) d q t

def nested_nat_function_composition (cF : ℕ → ℕ → ℕ → ℕ) (B block_size_eq : ℕ → ℕ) (s : ℕ) (coeff_lift_surjective kf : ℕ → ℕ) (d q t : ℕ) : ℕ :=
  param_M_m_formula cF s (coeff_lift_surjective (s_q_t_bound s q t)) d q t (B (block_size_eq (bound_composed_g s coeff_lift_surjective kf d q t)))
    ((B (block_size_eq (bound_composed_g s coeff_lift_surjective kf d q t)) + 1) * block_size_eq (bound_composed_g s coeff_lift_surjective kf d q t))

theorem base_case_height_bound_framework_4 (q : ℕ) (δ A : ℝ) : height_lower_bound_property_height_bound_framework_4 0 q δ A :=
  fun _ _ _ h => absurd h Module.finrank_pos.ne'

theorem main_growth_bound_height_bound_framework_4 {cF : ℕ → ℕ → ℕ → ℕ} {B block_size_eq coeff_lift_surjective kf : ℕ → ℕ} {s q : ℕ} (hG : field_structure_main_convergence) (hF : number_field_generator_property cF)
    (hA : main_theorem_statement_height_bound_monomial_system_2) (hR : dehomogenize_homogeneous_coefficients) (hS : power_sum_coefficient_bounds) (hB : finite_type_bound_property B) (hO : oracle_property block_size_eq) (hc : uniform_existence_property q s coeff_lift_surjective kf)
    (hq : 3 ≤ q) (d t : ℕ) : height_lower_bound_property_height_bound_framework_4 d q (1 / (t + 1)) (nested_nat_function_composition cF B block_size_eq s coeff_lift_surjective kf d q t) := by
  rcases Nat.eq_zero_or_pos d with rfl | hd
  · exact base_case_height_bound_framework_4 _ _ _
  obtain ⟨h1, h2, h3, h4, h5, -, -, -, -⟩ := hS s (coeff_lift_surjective (s_q_t_bound s q t)) (kf (s_q_t_bound s q t)) d q t hd hq
  refine hG cF hF hA hR s _ _ d q t _ _ hd hq (hc _) ?_
  unfold bound_composed_g
  generalize composite_bound_height_bound_framework_4 s (coeff_lift_surjective (s_q_t_bound s q t)) (kf (s_q_t_bound s q t)) d q t = k at h1 h2 h3 h4 h5 ⊢
  have hs := hO.1 k
  have degree_le_x : k ≤ block_size_eq k := le_trans (by nlinarith) hs
  exact hO.2 d _ _ _ _ k _ _ h2 (by rw [Fintype.card_fin]; omega) (by omega) (Nat.succ_pos _) h5 h4
    (hB _ _ _ _ _ _
      (by rw [Fintype.card_prod, Fintype.card_fin]; nlinarith [Nat.mul_le_mul h2 (show d ≤ k by omega)])
      (by rw [Fintype.card_prod, Fintype.card_fin, Fintype.card_fin]; nlinarith [show d ≤ k by omega])
      (by rw [Fintype.card_unit]; omega) (Nat.succ_pos _) (h5.trans degree_le_x) (h4.trans degree_le_x))

end bounded_height_framework.height_bound_framework
