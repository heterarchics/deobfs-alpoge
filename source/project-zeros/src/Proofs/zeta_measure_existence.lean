module
public import Proofs.teichmuller_inner_product
public import Proofs.tail_sum_support_decomp
import Proofs.cone_approximation_limit

@[expose] public section
open scoped NNReal
noncomputable section
namespace entropy_decomposition_determinant.module_map_teichmuller
open normed_smul_metric_space probabilistic_independence_bounds
variable {p : ℕ} [Fact p.Prime] {W : alg_closure_zmod_p_probabilistic_independence_bounds p}

structure zeta_measure_structure (D : dense_data_structure W) where
  Z : (ℝ → ℝ≥0) → ∀ j, modular_function_space W j
  prime_bound_2 : 7 ≤ p
  zero : ∀ γ E, approximation_transfer_3 p γ → uniform_random_variable E → Z γ 0 E = 0
  output_satisfies : ∀ γ j, approximation_transfer_3 p γ → eqv_and_measurable_structure (Z γ j)
  unit : ∀ γ j (β : (ZMod (p ^ j))ˣ) E, approximation_transfer_3 p γ → uniform_random_variable E → Z γ j (fun ω => β * E ω) = Z γ j E
  sh : ∀ γ (n j j' : ℕ) (i : Fin 2), approximation_transfer_3 p γ → j ≤ n → j' ≤ n → j ≤ j' + i →
    cone_pairing_decomposition.approx_condition_A ((p : ZMod (p ^ n)) ^ (i : ℕ)) ((Z γ j).up n) ((Z γ j').up n)
  Z_satisfies_relation : ∀ γ j E, approximation_transfer_3 p γ → uniform_random_variable E → corner_distance_structure (weighted_sum_construction_probabilistic_independence_bounds W j E) (Z γ j E) (digit_weighted_sum D j (fun _ => γ) E)
  gram : ∀ γ γ' (n j j' : ℕ) E, approximation_transfer_3 p γ → approximation_transfer_3 p γ' → j ≤ n → j' ≤ n → uniform_random_variable E →
    inner_product_form ((Z γ j).up n E) ((Z γ' j').up n E) = (min j j' : ℕ) * inner_product_module_map_teichmuller p γ γ'
  mass : ∀ γ j E, approximation_transfer_3 p γ → uniform_random_variable E → inner_product_form (kernel_quotient_path_construction W E) (Z γ j E) = j * integral_single p γ
  link : ∀ η l, probabilistic_independence_bounds.valid_params_probabilistic_independence_bounds p η l → shift_join η l ⊆ open_interval_one_to_p p → ∀ (L : step_finite_decomposition D η l) j E, uniform_random_variable E →
    Z (interval_indicator_probabilistic_independence_bounds_3 η l) j E = L.G j E

abbrev zeta_measure_structure.G {D : dense_data_structure W} (S : zeta_measure_structure D) (γ : ℝ → ℝ≥0) (n j : ℕ) : modular_function_space W n := (S.Z γ j).up n

variable [W.IsDense] {D : dense_data_structure W}

theorem zeta_measure_existence (D : dense_data_structure W) (hp : 7 ≤ p) : Nonempty (zeta_measure_structure D) := by
  classical
  let A : ∀ γ, approximation_transfer_3 p γ → cone_approximation_limits.cone_approximation_data D γ := fun γ h => (cone_approximation_limits.nonempty_approx_sequence_for_prime_ge_7 D hp h).some
  exact ⟨{
    Z := fun γ j => if h : approximation_transfer_3 p γ then (A γ h).Z j else fun _ => 0
    prime_bound_2 := hp
    zero := fun γ E h hE => by simp only [h, ↓reduceDIte]; exact (A γ h).zero_2 hE
    output_satisfies := fun γ j h => by simp only [h, ↓reduceDIte]; exact (A γ h).output_satisfies j
    unit := fun γ j β E h hE => by simp only [h, ↓reduceDIte]; exact (A γ h).stdBasis_x β hE
    sh := fun γ n j j' i h hj hj' hi => by
      simp only [h, ↓reduceDIte]; exact (A γ h).shift_label i hj hj' hi
    Z_satisfies_relation := fun γ j E h hE => by simp only [h, ↓reduceDIte]; exact (A γ h).Z_satisfies_relation hE
    gram := fun γ γ' n j j' E h h' hj hj' hE => by
      simp only [h, h', ↓reduceDIte]; exact (A γ h).cross_sum_p_adic (A γ' h') hj hj' hE
    mass := fun γ j E h hE => by simp only [h, ↓reduceDIte]; exact (A γ h).top_val hE
    link := fun η l hP hI L j E hE => by
      simp only [property_of_transformed_function hI, ↓reduceDIte]
      exact (A _ (property_of_transformed_function hI)).Z_equals_X_unique (cone_approximation_limits.construct_from_eta_l hP hI L) hE }⟩

end entropy_decomposition_determinant.module_map_teichmuller
