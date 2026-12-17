module

public import Proofs.entropy_step_convolution
public import Proofs.degree_truncation_shift
public import Proofs.elliptic_mass_height
public import Proofs.height_additive_join
public import Proofs.ultrafilter_limit_growth
import Proofs.energy_approximation_bounds
import Proofs.eventually_node_condition
import Proofs.height_prime_bounds_2
import Proofs.height_prime_eventual_bound
import Proofs.height_prime_bound_eventually

@[expose] public section

open Filter
namespace entropy_decomposition_determinant.entropy_structure
variable {A : adelic_structure} (d : entropy_structure A)

theorem exists_bound_property : ∃ C, d.good_curve_structure C := by
  have h : ∀ᶠ C in atTop, d.good_curve_structure C := by
    filter_upwards [eventually_ge_atTop 0, d.eventually_height_and_prime_bounds_2, d.eventually_height_and_prime_bounds_3, d.eventually_satisfies_property_d, d.eventually_second_property, d.eventually_third_property, d.eventually_property_height_and_prime_bounds_3, d.eventually_satisfies_property_at_top,
      d.eventually_property_d_height_and_prime_bounds_2, d.eventually_satisfies_height_and_prime_bounds] with C h₀ h₁ h₂ h₃ h₄ h₅ h₆ h₇ h₈ h₉
    exact ⟨h₀, h₁, h₂, h₃, h₄, h₅, h₆, h₇, h₈, h₉⟩
  exact h.exists

end entropy_decomposition_determinant.entropy_structure
