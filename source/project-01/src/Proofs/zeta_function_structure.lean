module
public import Proofs.l2_weight_inner_product
public import Proofs.tail_sum_decomposition
import Proofs.gauge_approximation_limit

@[expose] public section
open scoped NNReal
noncomputable section
namespace entropy_decomposition_determinant.module_map_teichmuller
open normed_smul_metric_space probabilistic_independence_bounds
variable {p : ℕ} [Fact p.Prime] {W : alg_closure_zmod_p_probabilistic_independence_bounds p}

structure graded_system (D : dense_data_structure W) where
  Z : (ℝ → ℝ≥0) → ∀ j, reduction_structure_residue_map_module_structure W j
  prime_bound : 7 ≤ p
  zero : ∀ γ E, approximation_transfer_3 p γ → proper_analytic_action_data E → Z γ 0 E = 0
  Z_equiv : ∀ γ j, approximation_transfer_3 p γ → eqv_and_measurable_structure (Z γ j)
  unit : ∀ γ j (β : (ZMod (p ^ j))ˣ) E, approximation_transfer_3 p γ → proper_analytic_action_data E → Z γ j (fun ω => β * E ω) = Z γ j E
  sh : ∀ γ (n j j' : ℕ) (i : Fin 2), approximation_transfer_3 p γ → j ≤ n → j' ≤ n → j ≤ j' + i →
    cone_pairing_decomposition.approx_condition_A ((p : ZMod (p ^ n)) ^ (i : ℕ)) ((Z γ j).up n) ((Z γ j').up n)
  of_target : ∀ γ j E, approximation_transfer_3 p γ → proper_analytic_action_data E → witt_congruence_pair (taylor_expand_map W j E) (Z γ j E) (digit_weighted_sum D j (fun _ => γ) E)
  gram : ∀ γ γ' (n j j' : ℕ) E, approximation_transfer_3 p γ → approximation_transfer_3 p γ' → j ≤ n → j' ≤ n → proper_analytic_action_data E →
    inner_product_def ((Z γ j).up n E) ((Z γ' j').up n E) = (min j j' : ℕ) * inner_product_module_map_teichmuller p γ γ'
  mass : ∀ γ j E, approximation_transfer_3 p γ → proper_analytic_action_data E → inner_product_def (algebraic_zeros_property W E) (Z γ j E) = j * integral_single p γ
  link : ∀ η l, probabilistic_independence_bounds.sieve_parameter_conditions p η l → shift_join η l ⊆ support_interval p → ∀ (L : step_finite_decomposition D η l) j E, proper_analytic_action_data E → Z (interval_indicator_probabilistic_independence_bounds_2 η l) j E = L.G j E

abbrev graded_system.G {D : dense_data_structure W} (S : graded_system D) (γ : ℝ → ℝ≥0) (n j : ℕ) : reduction_structure_residue_map_module_structure W n := (S.Z γ j).up n

variable [W.IsDense] {D : dense_data_structure W}

theorem zeta_function_exists (D : dense_data_structure W) (hp : 7 ≤ p) : Nonempty (graded_system D) := by
  classical
  let A := fun γ (h : approximation_transfer_3 p γ) => (cone_approximation_limits.approximation_data_exists_truncated_gauge_approximation D hp h).some
  let Z : (ℝ → ℝ≥0) → ∀ j, reduction_structure_residue_map_module_structure W j := fun γ => if h : approximation_transfer_3 p γ then (A γ h).Z else fun _ _ => 0
  have eq : ∀ {γ} (h : approximation_transfer_3 p γ), Z γ = (A γ h).Z := fun h => dite_eq_left h
  exact ⟨{
    Z := Z
    prime_bound := hp
    zero γ E h hE := eq h ▸ (A γ h).zero_2 hE
    Z_equiv γ j h := eq h ▸ (A γ h).Z_equiv j
    unit γ j β E h hE := eq h ▸ (A γ h).mem_and_inv_mem_implies_reduction_nonzero β hE
    sh γ n j j' i h := eq h ▸ (A γ h).poly_aeval i
    of_target γ j E h hE := eq h ▸ (A γ h).of_target hE
    gram γ γ' n j j' E h h' hj hj' hE := by
      rw [eq h, eq h']
      exact (A γ h).quadratic_form_entry (A γ' h') hj hj' hE
    mass γ j E h hE := eq h ▸ (A γ h).top_val hE
    link η l h hI L j E hE := eq (integrable_charfunc hI) ▸ (A _ (integrable_charfunc hI)).z_function_agrees_with_X (cone_approximation_limits.construct_valid_from_interval h hI L) hE }⟩

end entropy_decomposition_determinant.module_map_teichmuller
