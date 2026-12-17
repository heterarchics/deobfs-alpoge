import Proofs.multivar_poly_endomorphism

noncomputable section
namespace bounded_height_framework.A
open entropy_decomposition_determinant.module_map_teichmuller.graded_ideal_witt_constructions MvPolynomial bounded_height_framework.height_bound_monomial_system

theorem weight_function_additivity_weight_bound_inductive_estimates {p : ℕ} {ι : Type} {dep : ι → ℕ} (ω₁ ω₂ : ι → ℝ) (a : spanning_communicator_condition dep) :
    degree_2 p (fun l => ω₁ l + ω₂ l) a = degree_2 p ω₁ a + degree_2 p ω₂ a := by
  simp only [degree_2, Finsupp.weight_apply, Finsupp.sum, nsmul_eq_mul, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun v _ => by ring

theorem weight_nonnegativity_weight_bound_inductive_estimates {ι : Type} [DecidableEq ι] (T : Finset ι) (l : ι) : 0 ≤ coefficients_small_mod_p T l := by
  unfold coefficients_small_mod_p; split_ifs <;> norm_num

theorem support_weight_bound_weight_bound_inductive_estimates {p : ℕ} {ι : Type} {dep : ι → ℕ} {K : Type} [CommRing K] {Q : main_hypotheses_bundle_automorphic_transfer_framework_2 K dep} {ω : ι → ℝ} {γ : ℝ}
    (h : Q ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p dep K ω γ) {a : spanning_communicator_condition dep} (ha : a ∈ Q.support) : degree_2 p ω a ≤ γ := h ha

theorem arithmetic_inequality_r_s_l_T (r s l T : ℕ) (hr : 2 ≤ r) (hl : 2 * s + 1 ≤ l) :
    T * (l + s) + T * (l + s) + T * (l + 2 * s * r) + T * (l + 2 * s * r) ≤ (r + 1) * (2 * T * (l + s)) := by
  obtain ⟨r', rfl⟩ := Nat.exists_eq_add_of_le hr
  obtain ⟨l', rfl⟩ := Nat.exists_eq_add_of_le hl
  have key : (2 * s + 1 + l') + 2 * s * (2 + r') ≤ (2 + r') * (2 * s + 1 + l') + (2 + r') * s := by
    ring_nf; nlinarith [Nat.zero_le (r' * s), Nat.zero_le (r' * l'), Nat.zero_le r', Nat.zero_le l']
  nlinarith [Nat.zero_le T, Nat.mul_le_mul_left (2 * T) key]

theorem valuation_intersection_property : valuation_intersection_prop := by
  intro p _ r s l m triplet_structure hr hl h1 h2 h3 h4 h5
  constructor
  · rw [mem_closed_sublevel_iff]
    intro a ha
    have e1 := support_weight_bound_weight_bound_inductive_estimates h1 ha
    have e2 := support_weight_bound_weight_bound_inductive_estimates h2 ha
    have g_inverse_lipschitz := support_weight_bound_weight_bound_inductive_estimates h3 ha
    have eventually_property_c_at_top := support_weight_bound_weight_bound_inductive_estimates h4 ha
    have bounded_height_and_index_main_implication := support_weight_bound_weight_bound_inductive_estimates h5 ha
    have hw : ∀ y : lie_algebra_basis_structure r, (1 : lie_algebra_basis_structure r → ℝ) y ≤
        coefficients_small_mod_p {lie_algebra_basis_structure.coefficient_zero_on_inr} y + coefficients_small_mod_p {lie_algebra_basis_structure.index_three} y + coefficients_small_mod_p {lie_algebra_basis_structure.property_z_monotone_in_R} y + coefficients_small_mod_p {lie_algebra_basis_structure.restrict_last_coords} y +
          coefficients_small_mod_p ({lie_algebra_basis_structure.coefficient_zero_on_inr, lie_algebra_basis_structure.index_three, lie_algebra_basis_structure.property_z_monotone_in_R, lie_algebra_basis_structure.restrict_last_coords}ᶜ) y := by
      intro y
      have n1 := weight_nonnegativity_weight_bound_inductive_estimates ({lie_algebra_basis_structure.coefficient_zero_on_inr} : Finset (lie_algebra_basis_structure r)) y
      have shift_two := weight_nonnegativity_weight_bound_inductive_estimates ({lie_algebra_basis_structure.index_three} : Finset (lie_algebra_basis_structure r)) y
      have degree_triple := weight_nonnegativity_weight_bound_inductive_estimates ({lie_algebra_basis_structure.property_z_monotone_in_R} : Finset (lie_algebra_basis_structure r)) y
      have square_cubic_bound := weight_nonnegativity_weight_bound_inductive_estimates ({lie_algebra_basis_structure.restrict_last_coords} : Finset (lie_algebra_basis_structure r)) y
      have triple_product_cubic_bound := weight_nonnegativity_weight_bound_inductive_estimates ({lie_algebra_basis_structure.coefficient_zero_on_inr, lie_algebra_basis_structure.index_three, lie_algebra_basis_structure.property_z_monotone_in_R, lie_algebra_basis_structure.restrict_last_coords}ᶜ : Finset (lie_algebra_basis_structure r)) y
      simp only [Pi.one_apply]
      by_cases hy : y ∈ ({lie_algebra_basis_structure.coefficient_zero_on_inr, lie_algebra_basis_structure.index_three, lie_algebra_basis_structure.property_z_monotone_in_R, lie_algebra_basis_structure.restrict_last_coords} : Finset (lie_algebra_basis_structure r))
      · simp only [Finset.mem_insert, Finset.mem_singleton] at hy
        rcases hy with rfl | rfl | rfl | rfl
        · have : coefficients_small_mod_p ({lie_algebra_basis_structure.coefficient_zero_on_inr} : Finset (lie_algebra_basis_structure r)) lie_algebra_basis_structure.coefficient_zero_on_inr = 1 := by simp [coefficients_small_mod_p]
          linarith
        · have : coefficients_small_mod_p ({lie_algebra_basis_structure.index_three} : Finset (lie_algebra_basis_structure r)) lie_algebra_basis_structure.index_three = 1 := by simp [coefficients_small_mod_p]
          linarith
        · have : coefficients_small_mod_p ({lie_algebra_basis_structure.property_z_monotone_in_R} : Finset (lie_algebra_basis_structure r)) lie_algebra_basis_structure.property_z_monotone_in_R = 1 := by simp [coefficients_small_mod_p]
          linarith
        · have : coefficients_small_mod_p ({lie_algebra_basis_structure.restrict_last_coords} : Finset (lie_algebra_basis_structure r)) lie_algebra_basis_structure.restrict_last_coords = 1 := by simp [coefficients_small_mod_p]
          linarith
      · have : coefficients_small_mod_p ({lie_algebra_basis_structure.coefficient_zero_on_inr, lie_algebra_basis_structure.index_three, lie_algebra_basis_structure.property_z_monotone_in_R, lie_algebra_basis_structure.restrict_last_coords}ᶜ : Finset (lie_algebra_basis_structure r)) y = 1 := by
          unfold coefficients_small_mod_p; rw [if_pos (Finset.mem_compl.2 hy)]
        linarith
    have hm := valuation_ring_monotone_in_bound (p := p) hw a
    rw [weight_function_additivity_weight_bound_inductive_estimates, weight_function_additivity_weight_bound_inductive_estimates, weight_function_additivity_weight_bound_inductive_estimates, weight_function_additivity_weight_bound_inductive_estimates] at hm
    have hA := arithmetic_inequality_r_s_l_T r s l (spectral_decomposition_core m) hr hl
    have hA' : ((spectral_decomposition_core m * (l + s) : ℕ) : ℝ) + ((spectral_decomposition_core m * (l + s) : ℕ) : ℝ) + ((spectral_decomposition_core m * (l + 2 * s * r) : ℕ) : ℝ) +
        ((spectral_decomposition_core m * (l + 2 * s * r) : ℕ) : ℝ) ≤ (((r + 1) * (2 * spectral_decomposition_core m * (l + s)) : ℕ) : ℝ) := by
      exact_mod_cast hA
    linarith
  · rw [mem_closed_sublevel_iff]
    intro a ha
    have e1 := support_weight_bound_weight_bound_inductive_estimates h1 ha
    have e2 := support_weight_bound_weight_bound_inductive_estimates h2 ha
    have hw : ∀ y : lie_algebra_basis_structure r, coefficients_small_mod_p ({lie_algebra_basis_structure.coefficient_zero_on_inr, lie_algebra_basis_structure.index_three} : Finset (lie_algebra_basis_structure r)) y ≤ coefficients_small_mod_p {lie_algebra_basis_structure.coefficient_zero_on_inr} y + coefficients_small_mod_p {lie_algebra_basis_structure.index_three} y := by
      intro y
      have n1 := weight_nonnegativity_weight_bound_inductive_estimates ({lie_algebra_basis_structure.coefficient_zero_on_inr} : Finset (lie_algebra_basis_structure r)) y
      have shift_two := weight_nonnegativity_weight_bound_inductive_estimates ({lie_algebra_basis_structure.index_three} : Finset (lie_algebra_basis_structure r)) y
      by_cases hy : y ∈ ({lie_algebra_basis_structure.coefficient_zero_on_inr, lie_algebra_basis_structure.index_three} : Finset (lie_algebra_basis_structure r))
      · simp only [Finset.mem_insert, Finset.mem_singleton] at hy
        rcases hy with rfl | rfl
        · have : coefficients_small_mod_p ({lie_algebra_basis_structure.coefficient_zero_on_inr} : Finset (lie_algebra_basis_structure r)) lie_algebra_basis_structure.coefficient_zero_on_inr = 1 := by simp [coefficients_small_mod_p]
          have : coefficients_small_mod_p ({lie_algebra_basis_structure.coefficient_zero_on_inr, lie_algebra_basis_structure.index_three} : Finset (lie_algebra_basis_structure r)) lie_algebra_basis_structure.coefficient_zero_on_inr = 1 := by simp [coefficients_small_mod_p]
          linarith
        · have : coefficients_small_mod_p ({lie_algebra_basis_structure.index_three} : Finset (lie_algebra_basis_structure r)) lie_algebra_basis_structure.index_three = 1 := by simp [coefficients_small_mod_p]
          have : coefficients_small_mod_p ({lie_algebra_basis_structure.coefficient_zero_on_inr, lie_algebra_basis_structure.index_three} : Finset (lie_algebra_basis_structure r)) lie_algebra_basis_structure.index_three = 1 := by simp [coefficients_small_mod_p]
          linarith
      · have : coefficients_small_mod_p ({lie_algebra_basis_structure.coefficient_zero_on_inr, lie_algebra_basis_structure.index_three} : Finset (lie_algebra_basis_structure r)) y = 0 := by
          unfold coefficients_small_mod_p; rw [if_neg hy]
        linarith
    have hm := valuation_ring_monotone_in_bound (p := p) hw a
    rw [weight_function_additivity_weight_bound_inductive_estimates] at hm
    have hA' : ((spectral_decomposition_core m * (l + s) : ℕ) : ℝ) + ((spectral_decomposition_core m * (l + s) : ℕ) : ℝ) = ((2 * spectral_decomposition_core m * (l + s) : ℕ) : ℝ) := by
      push_cast; ring
    linarith

end bounded_height_framework.A
