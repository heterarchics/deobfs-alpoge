import Proofs.valuation_ring_quotient

noncomputable section
namespace bounded_height_framework.filter_structure_shift_lift_convexity.transcendental_approximation
open valuation_derivation_degree.V Module

open scoped Classical

variable {k F : Type} [Field k] [Field F] [Algebra k F] [IsAlgClosed k] [CharZero k] [transcendence_cone_data k F]

def step_indicator_diff_orthogonal_pair_lattice_steps (E : valuation_finsupp_type k F) (S : Finset (place_type_measure_minkowski_constructions k F)) : valuation_finsupp_type k F := E - 2 • ∑ P ∈ S, scaled_y0 P

omit [IsAlgClosed k] [CharZero k] [transcendence_cone_data k F] in
theorem double_mul_linear_map_apply (E : valuation_finsupp_type k F) (S : Finset (place_type_measure_minkowski_constructions k F)) (P : place_type_measure_minkowski_constructions k F) :
    step_indicator_diff_orthogonal_pair_lattice_steps E S P = if P ∈ S then E P - 2 else E P := by
  simp only [step_indicator_diff_orthogonal_pair_lattice_steps, Finsupp.sub_apply, Finsupp.smul_apply, Finsupp.finsetSum_apply, Finsupp.single_apply,
    Finset.sum_ite_eq']
  split_ifs <;> simp

omit [IsAlgClosed k] [CharZero k] [transcendence_cone_data k F] in
theorem le_each_member (E : valuation_finsupp_type k F) (S : Finset (place_type_measure_minkowski_constructions k F)) : step_indicator_diff_orthogonal_pair_lattice_steps E S ≤ E := fun P => by
  rw [double_mul_linear_map_apply]; split_ifs <;> omega

omit [IsAlgClosed k] [CharZero k] [transcendence_cone_data k F] in
theorem subtract_multiples_degree (E : valuation_finsupp_type k F) (S : Finset (place_type_measure_minkowski_constructions k F)) : (step_indicator_diff_orthogonal_pair_lattice_steps E S).degree = E.degree - 2 * S.card := by
  simp [step_indicator_diff_orthogonal_pair_lattice_steps, map_sub, map_nsmul, map_sum, Finsupp.degree_single]

theorem not_le_after_single_subtraction (left_kernel_of_one_minus_eps : filter_structure_shift_lift_convexity.combinatorial_structure_probabilistic_independence_bounds_2) {E E' : valuation_finsupp_type k F} {P : place_type_measure_minkowski_constructions k F} (hE : E' P = E P)
    (hd : 2 * (genus_2 k F : ℤ) ≤ E'.degree) : ¬ bounded_element_submodule E' ≤ bounded_element_submodule (E - scaled_y0 P) := fun h => by
  have e : bounded_element_submodule (E' - scaled_y0 P) = bounded_element_submodule E' := le_antisymm (frame_rank_monotone (sub_le_self _ (by simp))) fun x hx => by
    refine mem_bounded_iff_valuation_bound.2 fun Q => ?_
    rcases eq_or_ne Q P with rfl | q
    · simpa [Finsupp.sub_apply, hE] using mem_bounded_iff_valuation_bound.1 (h hx) Q
    · simpa [Finsupp.sub_apply, Finsupp.single_eq_of_ne q] using mem_bounded_iff_valuation_bound.1 hx Q
  have r1 := (left_kernel_of_one_minus_eps k F).1 E' (by omega)
  have r2 := (left_kernel_of_one_minus_eps k F).1 (E' - scaled_y0 P) (by rw [map_sub, Finsupp.degree_single]; omega)
  have e' : bounded_dimension (E' - scaled_y0 P) = bounded_dimension E' := congrArg (fun V : Submodule k F => finrank k V) e
  rw [e', map_sub, Finsupp.degree_single] at r2
  omega

theorem approximation_with_error_bound_transcendental_approximation {E : valuation_finsupp_type k F} {S T : Finset (place_type_measure_minkowski_constructions k F)} {x : F} (hx : x ∈ bounded_element_submodule E)
    (hS : ∀ P ∈ S, P.1 x = WithZero.exp (E P)) (hT : ∀ P ∈ T, P ∉ S → ¬ bounded_element_submodule (step_indicator_diff_orthogonal_pair_lattice_steps E S) ≤ bounded_element_submodule (E - scaled_y0 P)) :
    ∃ y ∈ bounded_element_submodule E, (∀ P ∈ S ∪ T, P.1 y = WithZero.exp (E P)) ∧
      ∀ P ∈ S, P.1 (y - x) ≤ WithZero.exp (E P - 2) := by
  classical
  set W := (k ∙ x) ⊔ bounded_element_submodule (step_indicator_diff_orthogonal_pair_lattice_steps E S)
  have hW : W ≤ bounded_element_submodule E := sup_le ((Submodule.span_singleton_le_iff_mem _ _).2 hx) (frame_rank_monotone (le_each_member E S))
  have lie_algebra_extension_with_centralizing_element : ∀ P ∈ S, bounded_element_submodule (step_indicator_diff_orthogonal_pair_lattice_steps E S) ≤ bounded_element_submodule (E - scaled_y0 P) := fun P hP => frame_rank_monotone fun Q => by
    rw [double_mul_linear_map_apply, Finsupp.sub_apply, Finsupp.single_apply]
    by_cases h : P = Q
    · subst h; simp only [hP, if_true]; omega
    · simp only [h, if_false, sub_zero]; split_ifs <;> omega
  obtain ⟨f, hf, hfe⟩ := exists_element_matching_finite_valuations hW (S ∪ T) fun P hP c => by
    by_cases h : P ∈ S
    · exact (valuation_membership_characterization hx).2 (hS P h) (c (Submodule.mem_sup_left (Submodule.mem_span_singleton_self x)))
    · exact hT P ((Finset.mem_union.1 hP).resolve_left h) h (le_sup_right.trans c)
  obtain ⟨y, hy, z, hz, rfl⟩ := Submodule.mem_sup.1 hf
  obtain ⟨s, rfl⟩ := Submodule.mem_span_singleton.1 hy
  by_cases s0 : s = 0
  · subst s0
    refine ⟨_, hW hf, hfe, fun P hP => absurd (lie_algebra_extension_with_centralizing_element P hP hz) ?_⟩
    have := (valuation_membership_characterization (hW hf)).2 (hfe P (Finset.mem_union_left _ hP))
    simpa using this
  refine ⟨s⁻¹ • (s • x + z), Submodule.smul_mem _ _ (hW hf), fun P hP => ?_, fun P hP => ?_⟩
  · rw [Algebra.smul_def, map_mul, P.2.2 _ (inv_ne_zero s0), one_mul]
    exact hfe P hP
  · rw [smul_add, smul_smul, inv_mul_cancel₀ s0, one_smul, add_sub_cancel_left, Algebra.smul_def, map_mul,
      P.2.2 _ (inv_ne_zero s0), one_mul]
    have := mem_bounded_iff_valuation_bound.1 hz P
    rwa [double_mul_linear_map_apply, ite_eq_left_iff.mpr (fun h => absurd hP h)] at this

theorem indicator_one (left_kernel_of_one_minus_eps : filter_structure_shift_lift_convexity.combinatorial_structure_probabilistic_independence_bounds_2) {E : valuation_finsupp_type k F} {S : Finset (place_type_measure_minkowski_constructions k F)} {τ : place_type_measure_minkowski_constructions k F → F}
    (hτ : ∀ P ∈ S, P.1 (τ P) = WithZero.exp (E P)) (hE : 2 * (genus_2 k F : ℤ) + 2 * S.card + 1 ≤ E.degree) :
    ∃ y₀ ∈ bounded_element_submodule E, ∃ y₁ ∈ bounded_element_submodule E, y₀ ≠ 0 ∧ (∀ P, P.1 y₀ = WithZero.exp (E P) ∨ P.1 y₁ = WithZero.exp (E P)) ∧
      ∀ P ∈ S, P.1 (y₀ - τ P) ≤ WithZero.exp (E P - 2) ∧
        P.1 (y₁ - τ P * (1 + P.u)) ≤ WithZero.exp (E P - 2) := by
  have hd : 2 * (genus_2 k F : ℤ) ≤ (step_indicator_diff_orthogonal_pair_lattice_steps E S).degree := by rw [subtract_multiples_degree]; omega
  have h_no_commutation : ∀ P, P ∉ S → ¬ bounded_element_submodule (step_indicator_diff_orthogonal_pair_lattice_steps E S) ≤ bounded_element_submodule (E - scaled_y0 P) := fun P hP =>
    not_le_after_single_subtraction left_kernel_of_one_minus_eps (by rw [double_mul_linear_map_apply, if_neg hP]) hd
  have lt : ∀ P : place_type_measure_minkowski_constructions k F, WithZero.exp (E P - 2) < WithZero.exp (E P) := fun P => WithZero.exp_lt_exp.2 (by omega)
  have truncation_submodule : ∀ a : place_type_measure_minkowski_constructions k F → F, (∀ P ∈ S, P.1 (a P) ≤ WithZero.exp (E P)) →
      ∃ x ∈ bounded_element_submodule E, ∀ P ∈ S, P.1 (x - a P) ≤ WithZero.exp (E P - 2) := by
    intro a ha
    have hα : (fun P => if P ∈ S then a P else 0) ∈ bounded_functional_submodule E := fun P => by
      by_cases h : P ∈ S
      · simpa [h] using ha P h
      · simp [h]
    obtain ⟨x, hx, h⟩ := (left_kernel_of_one_minus_eps k F).2 E (step_indicator_diff_orthogonal_pair_lattice_steps E S) (le_each_member E S) (by omega) _ hα
    refine ⟨x, hx, fun P hP => ?_⟩
    have h' : P.1 ((fun P => if P ∈ S then a P else 0) P - x) ≤ WithZero.exp (step_indicator_diff_orthogonal_pair_lattice_steps E S P) := h P
    rw [Valuation.map_sub_swap]
    simpa [hP, double_mul_linear_map_apply] using h'
  have u1 : ∀ P : place_type_measure_minkowski_constructions k F, P.1 (1 + P.u) = 1 := fun P =>
    Valuation.map_one_add_of_lt _ (by rw [P.valuation_uniformizer_properties.1, ← WithZero.exp_zero]; exact WithZero.exp_lt_exp.2 (by omega))
  obtain ⟨x₀, hx₀, j₀⟩ := truncation_submodule τ fun P hP => (hτ P hP).le
  obtain ⟨x₁, hx₁, j₁⟩ := truncation_submodule (fun P => τ P * (1 + P.u)) fun P hP => by rw [map_mul, u1, mul_one, hτ P hP]
  have e₀ : ∀ P ∈ S, P.1 x₀ = WithZero.exp (E P) := fun P hP => by
    rw [← hτ P hP]; exact Valuation.map_eq_of_sub_lt _ ((j₀ P hP).trans_lt (by rw [hτ P hP]; exact lt P))
  have e₁ : ∀ P ∈ S, P.1 x₁ = WithZero.exp (E P) := fun P hP => by
    have : P.1 (τ P * (1 + P.u)) = WithZero.exp (E P) := by rw [map_mul, u1, mul_one, hτ P hP]
    rw [← this]; exact Valuation.map_eq_of_sub_lt _ ((j₁ P hP).trans_lt (by rw [this]; exact lt P))
  obtain ⟨P₀, hP₀⟩ := Infinite.exists_notMem_finset S
  obtain ⟨y₀, hy₀, f₀, g₀⟩ := approximation_with_error_bound_transcendental_approximation (T := {P₀}) hx₀ e₀ fun P hP h => by
    rw [Finset.mem_singleton] at hP; subst hP; exact h_no_commutation _ h
  have residual_vector : y₀ ≠ 0 := valuation_exp_implies_nonzero (f₀ P₀ (by simp))
  have h_measurable_3 : {P : place_type_measure_minkowski_constructions k F | P.1 y₀ ≠ WithZero.exp (E P)}.Finite := ((polys_coeff_ne_one_finite residual_vector).union E.support.finite_toSet).subset
    fun P h => by
      by_contra c
      simp only [Set.mem_union, Set.mem_setOf_eq, not_or, not_not, Finset.mem_coe, Finsupp.mem_support_iff] at c
      exact h (by rw [c.1, c.2, WithZero.exp_zero])
  obtain ⟨y₁, hy₁, f₁, g₁⟩ := approximation_with_error_bound_transcendental_approximation (T := h_measurable_3.toFinset) hx₁ e₁ fun P _ h => h_no_commutation P h
  refine ⟨y₀, hy₀, y₁, hy₁, residual_vector, fun P => ?_, fun P hP => ⟨?_, ?_⟩⟩
  · by_cases h : P.1 y₀ = WithZero.exp (E P)
    · exact .inl h
    · exact .inr (f₁ P (Finset.mem_union_right _ (by simpa using h)))
  · rw [show y₀ - τ P = (y₀ - x₀) + (x₀ - τ P) by ring]
    exact Valuation.map_add_le _ (g₀ P hP) (j₀ P hP)
  · rw [show y₁ - τ P * (1 + P.u) = (y₁ - x₁) + (x₁ - τ P * (1 + P.u)) by ring]
    exact Valuation.map_add_le _ (g₁ P hP) (j₁ P hP)

end bounded_height_framework.filter_structure_shift_lift_convexity.transcendental_approximation
