module
public import Proofs.filtered_submodule_degree_2
public import Proofs.gaussian_theta_valuation_2
public import Proofs.gaussian_theta_good_pair

@[expose] public section

noncomputable section

namespace bounded_height_framework_2.gaussian_theta_transformations

open Matrix Complex

variable {g : ℕ}

open bounded_height_framework_2.base_hypotheses_spectral_sl2_analytic_3

theorem lower_bound_implies_upper_bound {g M : ℕ} {c : ℝ} (hL : good_pair_condition_gaussian_theta_transformations_3 g c M) : all_properties_at_M g M :=
  ⟨condition_implies_property_gaussian_theta_transformations hL, transcendence_result hL, existence_of_degree_bound_gaussian_theta_transformations g M,
    condition_implies_main_property hL, positive_M_implies_property hL.to_nat_primrec⟩

theorem trivial_implication_gaussian_theta_transformations (h : global_uniform_bound_gaussian_theta_transformations) : all_properties_hold_eventually := by
  intro g
  obtain ⟨c, M₀, h_continuous_bound⟩ := prop_holds_for_divisible_M h g
  exact ⟨M₀, fun M hM hle h4 => lower_bound_implies_upper_bound (h_continuous_bound M hle hM h4)⟩

end bounded_height_framework_2.gaussian_theta_transformations
