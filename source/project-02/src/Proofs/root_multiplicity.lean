import Proofs.integral_extension_finiteness

noncomputable section

open Set Filter Topology Metric Polynomial
open scoped LaurentSeries

namespace bounded_height_framework.height_bound_conjectures_2.discriminant_fiber_algebra
open integral_covering_and_lifting

variable {k d g : ℕ}

theorem degree_uniqueness {u : integral_data k d} {β : ℂ} {n n' : ℕ} (h : u.local_component_count β n) (h' : u.local_component_count β n') :
    n = n' :=
  let ⟨_, h₁, h₂⟩ := (h.and h').exists
  h₁.symm.trans h₂

theorem evaluation_vanishes_under_inclusion {A B : Subalgebra ℂ ℂ⸨X⸩} (i : A ≤ B) {c : configuration_type_transcendence_size_parameter_2 k → ℂ} {φ f : A} (h : denominator_2 c φ f = 0) :
    denominator_2 c (Subalgebra.inclusion i φ) (Subalgebra.inclusion i f) = 0 := by
  have := congrArg (Subalgebra.inclusion i) h
  simpa only [denominator_2, map_add, map_sub, map_pow, map_sum, map_smul, map_mul, map_zero] using this

theorem root_multiplicity_bound_and_divisibility (product_gaussian_measure : subalgebra_genus_properties) (dl : monic_discriminant_and_inclusion) (single_element : special_element_transfer) {A B : Subalgebra ℂ ℂ⸨X⸩}
    (hA : order_gap_property A g) (hB : proper_flat_cover_structure A B) (hk : 0 < k) (hd : d + 1 = 2 * g + k) {φ f : A} {u : integral_data k d}
    (hu : quadratic_extension_data φ f u) {β : ℂ} {n : ℕ} (h₂ : u.local_component_count β n)
    (h₃ : (pad_with_N u.2).rootMultiplicity β + n = d + 1) :
    order_gap_property B 0 ∧ ∀ y ∈ B, ((φ - algebraMap ℂ A β) ^ g : A).1 * y ∈ A := by
  obtain ⟨i, hn, γ', hγ⟩ := hB.f_is_additive product_gaussian_measure hA
  obtain ⟨hφ, hf, he, hD⟩ := hu
  obtain ⟨D', η, hD', hd', hη, hmul, total_coeff_degree, hmem⟩ := dl.monic_factorization_in_integral_extension hA hγ i hk hφ hf (coeff_vec_monic _) hD
  obtain ⟨hb, hm, -⟩ := single_element B γ' k d _ _ u D' β hγ hk hφ hf (evaluation_vanishes_under_inclusion i he) hn hd'
  have kernel_nonzero : D' * (η * η) ≠ 0 := (hD'.mul (hη.mul hη)).ne_zero
  rw [hmul, pow_two, rootMultiplicity_mul kernel_nonzero, rootMultiplicity_mul (right_ne_zero_of_mul kernel_nonzero),
    degree_uniqueness h₂ hb] at h₃
  have hdvd : (X - C β) ^ g ∣ η := by
    rw [show g = η.rootMultiplicity β by omega]
    exact pow_rootMultiplicity_dvd η β
  have hg : ((X - C β) ^ g).natDegree = g := by rw [natDegree_pow, natDegree_X_sub_C, mul_one]
  have hle := natDegree_le_of_dvd hdvd hη.ne_zero
  obtain rfl : γ' = 0 := by omega
  obtain rfl := eq_of_monic_of_dvd_of_natDegree_le ((monic_X_sub_C β).pow g) hη hdvd (by omega)
  refine ⟨hγ, fun y hy => ?_⟩
  simpa using hmem y hy

end bounded_height_framework.height_bound_conjectures_2.discriminant_fiber_algebra
