import Proofs.multivar_poly_endomorphism

noncomputable section
namespace bounded_height_framework.A
open entropy_decomposition_determinant.module_map_teichmuller.graded_ideal_witt_constructions MvPolynomial bounded_height_framework.number_field_data

theorem weight_function_additivity_weight_bound_inductive_estimates {p : ℕ} {ι : Type} {dep : ι → ℕ} (ω₁ ω₂ : ι → ℝ) (a : grid_index_type dep) :
    max_fiber_cardinality p (fun l => ω₁ l + ω₂ l) a = max_fiber_cardinality p ω₁ a + max_fiber_cardinality p ω₂ a := by
  simp only [max_fiber_cardinality, Finsupp.weight_apply, Finsupp.sum, nsmul_eq_mul, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun v _ => by ring

theorem weight_nonnegativity_weight_bound_inductive_estimates {ι : Type} [DecidableEq ι] (T : Finset ι) (l : ι) : 0 ≤ indicator_function_graded_ideal_witt_constructions T l := by
  unfold indicator_function_graded_ideal_witt_constructions; split_ifs <;> norm_num

theorem support_weight_bound_weight_bound_inductive_estimates {p : ℕ} {ι : Type} {dep : ι → ℕ} {K : Type} [CommRing K] {Q : computable_with_exp_bound K dep} {ω : ι → ℝ} {γ : ℝ}
    (h : Q ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p dep K ω γ) {a : grid_index_type dep} (ha : a ∈ Q.support) : max_fiber_cardinality p ω a ≤ γ := h ha

theorem arithmetic_inequality_r_s_l_T (r s l T : ℕ) (hr : 2 ≤ r) (hl : 2 * s + 1 ≤ l) :
    T * (l + s) + T * (l + s) + T * (l + 2 * s * r) + T * (l + 2 * s * r) ≤ (r + 1) * (2 * T * (l + s)) := by
  obtain ⟨r', rfl⟩ := Nat.exists_eq_add_of_le hr
  obtain ⟨l', rfl⟩ := Nat.exists_eq_add_of_le hl
  have key : (2 * s + 1 + l') + 2 * s * (2 + r') ≤ (2 + r') * (2 * s + 1 + l') + (2 + r') * s := by
    ring_nf; nlinarith [Nat.zero_le (r' * s), Nat.zero_le (r' * l'), Nat.zero_le r', Nat.zero_le l']
  nlinarith [Nat.zero_le T, Nat.mul_le_mul_left (2 * T) key]

theorem valuation_intersection_property : valuation_intersection_prop := by
  intro p _ r s l m valuation_ring_structure hr hl h1 h2 h3 h4 h5
  constructor
  · rw [mem_closed_sublevel_iff]
    intro a ha
    have e1 := support_weight_bound_weight_bound_inductive_estimates h1 ha
    have e2 := support_weight_bound_weight_bound_inductive_estimates h2 ha
    have eval_rename_sum_inr_eq_aeval_map := support_weight_bound_weight_bound_inductive_estimates h3 ha
    have bounded_rational_projection_with_lifting_main_implication_chains := support_weight_bound_weight_bound_inductive_estimates h4 ha
    have main_implication_chain_main_implication_chains_2 := support_weight_bound_weight_bound_inductive_estimates h5 ha
    have hw : ∀ y : join_of_ring_hom_ranges r, (1 : join_of_ring_hom_ranges r → ℝ) y ≤
        indicator_function_graded_ideal_witt_constructions {join_of_ring_hom_ranges.opaque_zero_le_t_minus_invR_times_J} y + indicator_function_graded_ideal_witt_constructions {join_of_ring_hom_ranges.index_three} y + indicator_function_graded_ideal_witt_constructions {join_of_ring_hom_ranges.index_zero_index_type_convenience} y + indicator_function_graded_ideal_witt_constructions {join_of_ring_hom_ranges.weight_of_pair} y +
          indicator_function_graded_ideal_witt_constructions ({join_of_ring_hom_ranges.opaque_zero_le_t_minus_invR_times_J, join_of_ring_hom_ranges.index_three, join_of_ring_hom_ranges.index_zero_index_type_convenience, join_of_ring_hom_ranges.weight_of_pair}ᶜ) y := by
      intro y
      have n1 := weight_nonnegativity_weight_bound_inductive_estimates ({join_of_ring_hom_ranges.opaque_zero_le_t_minus_invR_times_J} : Finset (join_of_ring_hom_ranges r)) y
      have shift_two := weight_nonnegativity_weight_bound_inductive_estimates ({join_of_ring_hom_ranges.index_three} : Finset (join_of_ring_hom_ranges r)) y
      have degree_triple := weight_nonnegativity_weight_bound_inductive_estimates ({join_of_ring_hom_ranges.index_zero_index_type_convenience} : Finset (join_of_ring_hom_ranges r)) y
      have square_cubic_bound := weight_nonnegativity_weight_bound_inductive_estimates ({join_of_ring_hom_ranges.weight_of_pair} : Finset (join_of_ring_hom_ranges r)) y
      have triple_product_cubic_bound := weight_nonnegativity_weight_bound_inductive_estimates ({join_of_ring_hom_ranges.opaque_zero_le_t_minus_invR_times_J, join_of_ring_hom_ranges.index_three, join_of_ring_hom_ranges.index_zero_index_type_convenience, join_of_ring_hom_ranges.weight_of_pair}ᶜ : Finset (join_of_ring_hom_ranges r)) y
      simp only [Pi.one_apply]
      by_cases hy : y ∈ ({join_of_ring_hom_ranges.opaque_zero_le_t_minus_invR_times_J, join_of_ring_hom_ranges.index_three, join_of_ring_hom_ranges.index_zero_index_type_convenience, join_of_ring_hom_ranges.weight_of_pair} : Finset (join_of_ring_hom_ranges r))
      · simp only [Finset.mem_insert, Finset.mem_singleton] at hy
        rcases hy with rfl | rfl | rfl | rfl
        · have : indicator_function_graded_ideal_witt_constructions ({join_of_ring_hom_ranges.opaque_zero_le_t_minus_invR_times_J} : Finset (join_of_ring_hom_ranges r)) join_of_ring_hom_ranges.opaque_zero_le_t_minus_invR_times_J = 1 := by simp [indicator_function_graded_ideal_witt_constructions]
          linarith
        · have : indicator_function_graded_ideal_witt_constructions ({join_of_ring_hom_ranges.index_three} : Finset (join_of_ring_hom_ranges r)) join_of_ring_hom_ranges.index_three = 1 := by simp [indicator_function_graded_ideal_witt_constructions]
          linarith
        · have : indicator_function_graded_ideal_witt_constructions ({join_of_ring_hom_ranges.index_zero_index_type_convenience} : Finset (join_of_ring_hom_ranges r)) join_of_ring_hom_ranges.index_zero_index_type_convenience = 1 := by simp [indicator_function_graded_ideal_witt_constructions]
          linarith
        · have : indicator_function_graded_ideal_witt_constructions ({join_of_ring_hom_ranges.weight_of_pair} : Finset (join_of_ring_hom_ranges r)) join_of_ring_hom_ranges.weight_of_pair = 1 := by simp [indicator_function_graded_ideal_witt_constructions]
          linarith
      · have : indicator_function_graded_ideal_witt_constructions ({join_of_ring_hom_ranges.opaque_zero_le_t_minus_invR_times_J, join_of_ring_hom_ranges.index_three, join_of_ring_hom_ranges.index_zero_index_type_convenience, join_of_ring_hom_ranges.weight_of_pair}ᶜ : Finset (join_of_ring_hom_ranges r)) y = 1 := by
          unfold indicator_function_graded_ideal_witt_constructions; rw [if_pos (Finset.mem_compl.2 hy)]
        linarith
    have hm := weighted_sum_monotone_in_weights (p := p) hw a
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
    have hw : ∀ y : join_of_ring_hom_ranges r, indicator_function_graded_ideal_witt_constructions ({join_of_ring_hom_ranges.opaque_zero_le_t_minus_invR_times_J, join_of_ring_hom_ranges.index_three} : Finset (join_of_ring_hom_ranges r)) y ≤ indicator_function_graded_ideal_witt_constructions {join_of_ring_hom_ranges.opaque_zero_le_t_minus_invR_times_J} y + indicator_function_graded_ideal_witt_constructions {join_of_ring_hom_ranges.index_three} y := by
      intro y
      have n1 := weight_nonnegativity_weight_bound_inductive_estimates ({join_of_ring_hom_ranges.opaque_zero_le_t_minus_invR_times_J} : Finset (join_of_ring_hom_ranges r)) y
      have shift_two := weight_nonnegativity_weight_bound_inductive_estimates ({join_of_ring_hom_ranges.index_three} : Finset (join_of_ring_hom_ranges r)) y
      by_cases hy : y ∈ ({join_of_ring_hom_ranges.opaque_zero_le_t_minus_invR_times_J, join_of_ring_hom_ranges.index_three} : Finset (join_of_ring_hom_ranges r))
      · simp only [Finset.mem_insert, Finset.mem_singleton] at hy
        rcases hy with rfl | rfl
        · have : indicator_function_graded_ideal_witt_constructions ({join_of_ring_hom_ranges.opaque_zero_le_t_minus_invR_times_J} : Finset (join_of_ring_hom_ranges r)) join_of_ring_hom_ranges.opaque_zero_le_t_minus_invR_times_J = 1 := by simp [indicator_function_graded_ideal_witt_constructions]
          have : indicator_function_graded_ideal_witt_constructions ({join_of_ring_hom_ranges.opaque_zero_le_t_minus_invR_times_J, join_of_ring_hom_ranges.index_three} : Finset (join_of_ring_hom_ranges r)) join_of_ring_hom_ranges.opaque_zero_le_t_minus_invR_times_J = 1 := by simp [indicator_function_graded_ideal_witt_constructions]
          linarith
        · have : indicator_function_graded_ideal_witt_constructions ({join_of_ring_hom_ranges.index_three} : Finset (join_of_ring_hom_ranges r)) join_of_ring_hom_ranges.index_three = 1 := by simp [indicator_function_graded_ideal_witt_constructions]
          have : indicator_function_graded_ideal_witt_constructions ({join_of_ring_hom_ranges.opaque_zero_le_t_minus_invR_times_J, join_of_ring_hom_ranges.index_three} : Finset (join_of_ring_hom_ranges r)) join_of_ring_hom_ranges.index_three = 1 := by simp [indicator_function_graded_ideal_witt_constructions]
          linarith
      · have : indicator_function_graded_ideal_witt_constructions ({join_of_ring_hom_ranges.opaque_zero_le_t_minus_invR_times_J, join_of_ring_hom_ranges.index_three} : Finset (join_of_ring_hom_ranges r)) y = 0 := by
          unfold indicator_function_graded_ideal_witt_constructions; rw [if_neg hy]
        linarith
    have hm := weighted_sum_monotone_in_weights (p := p) hw a
    rw [weight_function_additivity_weight_bound_inductive_estimates] at hm
    have hA' : ((spectral_decomposition_core m * (l + s) : ℕ) : ℝ) + ((spectral_decomposition_core m * (l + s) : ℕ) : ℝ) = ((2 * spectral_decomposition_core m * (l + s) : ℕ) : ℝ) := by
      push_cast; ring
    linarith

end bounded_height_framework.A
