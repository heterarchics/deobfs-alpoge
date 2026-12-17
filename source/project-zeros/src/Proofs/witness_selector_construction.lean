module

public import Proofs.energy_set_equivalence
public import Proofs.weighted_objective_case_split
import Proofs.scaling_tag_identities
import Proofs.adherence_kernel_valuation
import Proofs.simulation_morphism

@[expose] public section

open Finset
noncomputable section
namespace entropy_decomposition_determinant.indexed_norm_entropy_fiber.height_data_witness_construction

variable {ρ κ : Type} [Fintype ρ] [Fintype κ] (s : zeta_measure_structure Nat_index_type ρ κ) (I : Finset Nat_index_type) (E : Finset ℝ)
  (j : ℕ) (L : ℝ)

def construct_height_data : flat_instance_indexed_norm_entropy_fiber where
  V := bool_or_finset_sum E
  X _ := pair_type_definition ρ κ I j
  T := pairing_map s I E j
  y := test_vector E j L
  wt := extract_beta_minus_correction s I E j
  kronecker_delta_index := -(L * fiber_weighted_sum I j)

def construct_witness_structure (E : κ → Finset ℝ) : flat_instance_indexed_norm_entropy_fiber :=
  onepoint_action L (fun _ : ρ => weighted_family.pair_bounded (evaluation_continuity_factorization I j)) (fun i => (extended_state_with_energy_construction I j (s.x i) (E i)).up (s.β i))
    (s.v.map (↑))

private theorem witness_valuation_property : is_t_function_of_n (construct_height_data s I E j L) (fun p : ρ × κ × evaluation_continuity_factorization I j =>
    step_case_split_with_update s I E j p.1 p.2.1 p.2.2) fun p => (s.v p.1 p.2.1 : ℚ) := by
  intro z
  simp only [construct_height_data, pairing_map, Fintype.sum_prod_type, indicator_mul_rational]

private theorem witness_value_computation (r i ω) : (construct_height_data s I E j L).step_integral (step_case_split_with_update s I E j r i ω) =
    s.β i - weighted_integral (s.x i) I j - L * fiber_weighted_sum I j := by
  refine congrArg (· + -(L * fiber_weighted_sum I j)) (Fintype.sum_eq_single (Sum.inl false : bool_or_finset_sum E) ?_)
  rintro ((_ | _) | _) boolean_component_weight <;> first | exact absurd rfl boolean_component_weight | rfl

private def define_selector_function (p : ρ × κ × evaluation_continuity_factorization I j) : ∀ v, (construct_witness_structure s I j L fun _ => E).X v :=
  Sum.rec (weighted_family.pair_shift (fun _ : ρ => weighted_family.pair_bounded (evaluation_continuity_factorization I j)) p.1 fun _ => p.2.2)
    (weighted_family.pair_shift (fun i => (extended_state_with_energy_construction I j (s.x i) E).up (s.β i)) p.2.1
      (Option.rec p.2.2 fun e => p.2.2.approximation_step_frobenius_approximation_convergence (s.x p.2.1 e)))

variable {s I E j L} in
private theorem selector_inl_some_returns_omega (r i ω) :
    define_selector_function s I E j L (r, i, ω) (.inl (some ⟨r, ()⟩)) = some ω := by
  exact weighted_family.update_at_index_gives_value (a := fun _ : ρ => weighted_family.pair_bounded (evaluation_continuity_factorization I j)) (fun _ => ω) ()

variable {s I E j L} in
private theorem selector_inr_none_returns_omega (r i ω) :
    define_selector_function s I E j L (r, i, ω) (.inr (some ⟨i, none⟩)) = some ω := by
  exact weighted_family.update_at_index_gives_value (a := fun i => (extended_state_with_energy_construction I j (s.x i) E).up (s.β i)) _ none

variable {s I E j L} in
private theorem selector_inr_some_e_applies_update (r i ω) (e : E) :
    define_selector_function s I E j L (r, i, ω) (.inr (some ⟨i, some e⟩)) = some (ω.approximation_step_frobenius_approximation_convergence (s.x i e)) := by
  exact weighted_family.update_at_index_gives_value (a := fun i => (extended_state_with_energy_construction I j (s.x i) E).up (s.β i)) _ (some e)

variable {s I E j L} in
private theorem selector_wrong_index_returns_none (r ω) {i c} (h : c ≠ i) (l) :
    define_selector_function s I E j L (r, i, ω) (.inr (some ⟨c, l⟩)) = none := by
  exact weighted_family.update_off_index_is_none (a := fun i => (extended_state_with_energy_construction I j (s.x i) E).up (s.β i)) _ h l

private theorem evaluation_at_point_is_equality_test {A : Type} {e : weighted_family A} {ψ} (h : delta_kernel_encoding.delta_function_structure e ψ) (ω x) :
    e.T ω x = Z_F_family (x = ψ ω) := by
  by_cases hx : x = ψ ω
  · subst hx
    rw [h.one, indicator_true_eq_one_indexed_norm_entropy_fiber rfl]
  · rw [h.zero ω x hx, indicator_false_eq_zero_indexed_norm_entropy_fiber hx]

private theorem witness_valuation_property_full :
    is_t_function_of_n (construct_witness_structure s I j L fun _ => E) (define_selector_function s I E j L) fun p => (s.v p.1 p.2.1 : ℚ) := by
  exact matrix_combination_simulation (A := evaluation_continuity_factorization I j) L (fun _ => evaluation_at_point_is_equality_test (delta_kernel_encoding.delta_function_structure.pair_bounded _))
    (fun i => evaluation_at_point_is_equality_test ((delta_kernel_encoding.option_rec I j (s.x i) E).up (s.β i))) _

private theorem eval_v_function_at_point (p) : (construct_witness_structure s I j L fun _ => E).step_integral (define_selector_function s I E j L p) =
    s.β p.2.1 - weighted_integral (s.x p.2.1) I j - L * fiber_weighted_sum I j := by
  refine (product_construction_valuation_formula ..).trans ?_
  change _ - L * fiber_weighted_sum I j = _
  congr 1
  refine (congrArg₂ (· + ·) (weighted_family.section_projection_matches_fiber _) (weighted_family.section_projection_matches_fiber _)).trans ?_
  simp [weighted_family.step_integral, weighted_family.pair_bounded, weighted_family.up, extended_state_with_energy_construction, sub_eq_neg_add]

private theorem constructed_function_satisfies_property : (construct_witness_structure s I j L fun _ => E).structure_dominance_transitive_closure (construct_height_data s I E j L) := by
  refine (witness_valuation_property_full s I E j L).g_S_bound (witness_valuation_property s I E j L) ?_ fun p =>
    ((eval_v_function_at_point ..).trans (witness_value_computation ..).symm).le
  rintro (l | l) ⟨r, i, ω⟩ ⟨r', i', ω'⟩ h
  · obtain ⟨h1, h2⟩ := Prod.mk.inj (h (.inl true) (by cases l <;> exact (zero_add _).symm))
    cases Sum.inr.inj h1
    cases evaluation_continuity_factorization.map_bot_injective h2
    rfl
  have hsrc (hl : (construct_witness_structure s I j L fun _ => E).y (.inr l) = 0) :
      define_selector_function s I E j L (r, i, ω) (.inr l) = define_selector_function s I E j L (r', i', ω') (.inr l) := by
    obtain ⟨h1, h2⟩ := Prod.mk.inj (h (.inl false) hl.symm)
    cases Sum.inl.inj h1
    cases evaluation_continuity_factorization.map_bot_injective h2
    rfl
  rcases l with _ | ⟨c, _ | e⟩
  · exact hsrc rfl
  · exact hsrc rfl
  obtain ⟨h1, h2⟩ := Prod.mk.inj (h (.inr e) rfl)
  cases Sum.inl.inj h1
  by_cases hc : c = i
  · subst hc
    rw [selector_inr_some_e_applies_update, selector_inr_some_e_applies_update, h2]
  · exact (selector_wrong_index_returns_none r ω hc _).trans (selector_wrong_index_returns_none r' ω' hc _).symm

private theorem constructed_object_satisfies_property_height_data_witness_construction : (construct_height_data s I E j L).structure_dominance_transitive_closure ((construct_witness_structure s I j L fun _ => E).tensor_X_extension (M := κ)
    (.inr none) id fun e : E => !₂[e * log_ratio_expr j, 0]) := by
  refine (witness_valuation_property s I E j L).g_S_bound ((witness_valuation_property_full s I E j L).tensor_X_extension _ _ _) ?_ fun p =>
    ((witness_value_computation ..).trans ((flat_instance_indexed_norm_entropy_fiber.extend_of ..).trans (eval_v_function_at_point ..)).symm).le
  rintro ((_ | _) | e) ⟨r, i, ω⟩ ⟨r', i', ω'⟩ h
  · cases (h (.inl (.inr none)) rfl : i = i')
    cases Option.some.inj <| (selector_inr_none_returns_omega r i ω).symm.trans <|
      (h (.inl (.inr (some ⟨i, none⟩))) rfl).trans (selector_inr_none_returns_omega r' i ω')
    rfl
  · cases (h (.inl (.inl none)) (zero_add _) : r = r')
    cases Option.some.inj <| (selector_inl_some_returns_omega r i ω).symm.trans <|
      (h (.inl (.inl (some ⟨r, ()⟩))) (zero_add _)).trans (selector_inl_some_returns_omega r i' ω')
    rfl
  · cases (h (.inr e) rfl : i = i')
    exact Prod.ext rfl <| Option.some.inj <| (selector_inr_some_e_applies_update r i ω e).symm.trans <|
      (h (.inl (.inr (some ⟨i, some e⟩))) rfl).trans (selector_inr_some_e_applies_update r' i ω' e)

variable {s E L} (F : Flat) (hL : 0 < L)
include hL

theorem ext_measure_inequality_lower (hE : ∀ i, eventually_constant_on_set (s.x i) E) :
    (construct_witness_structure s I j L fun i => common_energy_set_of_element (s.x i)).ex F L ≤ (construct_height_data s I E j L).ex F L := by
  have hp : (construct_witness_structure s I j L fun i => common_energy_set_of_element (s.x i)).structure_dominance_transitive_closure (construct_witness_structure s I j L fun _ => E) :=
    matrix_form_congr (fun _ => weighted_family.structure_dominance_transitive_closure.norm_self_le _) (fun i => (approx_construction_monotone_in_set (min_set_subset (hE i))).up le_rfl) _
  exact (hp.trans (constructed_function_satisfies_property s I E j L)).dominates_ex_le F hL

theorem ext_measure_inequality_upper (hx : ∀ i, (s.x i).is_admissible_path_admissible_path_inner_product) (hE : ∀ e ∈ E, 0 < e) {R : ℝ} (h0 : 0 ≤ R)
    (hR : ∀ e ∈ E, e * log_ratio_expr j ≤ R) :
    (construct_height_data s I E j L).ex F L ≤ (construct_witness_structure s I j L fun i => common_energy_set_of_element (s.x i)).ex F L *
      Real.exp (R * (7 * (Real.log (Fintype.card κ) + Real.log (Fintype.card ρ)) +
        Real.pi * Real.log (Fintype.card κ)) / L) := by
  choose e h_prop_6 h_refinement_prop using fun i => exists_approximation_with_bound_indexed_norm_entropy_fiber (I := I) (hx i) (x_has_min_set (hx i)) hE hR
  have h₁ := flat_instance_indexed_norm_entropy_fiber.entropy_bound_with_perturbation F (M := κ) (construct_witness_structure s I j L fun _ => E) (.inr none) id
    (fun e : E => !₂[e * log_ratio_expr j, 0]) h0 (fun e => (dist_zero_right _).trans_le <| by
      rw [delta_kernel_encoding.norm_of_two_element_vector, abs_of_pos (mul_pos (hE e e.2) (delta_kernel_encoding.positivity_entropy_determinant_bounds j))]
      exact hR e e.2) hL
  have h₂ := matrix_entropy_approximation_bound F (s := L) hL h0
    (fun _ : ρ => (weighted_family.structure_dominance_transitive_closure.norm_self_le (weighted_family.pair_bounded (evaluation_continuity_factorization I j))).implies_bounded_refinement R)
    (fun i => (h_prop_6 i).up (s.β i)) (s.v.map (↑))
  have h₃ := matrix_entropy_monotone_indexed_norm_entropy_fiber_3 F (s := L) hL
    (fun _ : ρ => (weighted_family.structure_dominance_transitive_closure.norm_self_le (weighted_family.pair_bounded (evaluation_continuity_factorization I j))).implies_indexed_norm_entropy_fiber_4)
    (fun i => (h_refinement_prop i).up (s.β i)) (s.v.map (↑))
  calc _ ≤ _ := (constructed_object_satisfies_property_height_data_witness_construction s I E j L).dominates_ex_le F hL
    _ ≤ _ := h₁
    _ ≤ _ := mul_le_mul_of_nonneg_right
      (h₂.trans (mul_le_mul_of_nonneg_right h₃ (Real.exp_pos _).le)) (Real.exp_pos _).le
    _ = _ := by
      rw [mul_assoc, ← Real.exp_add]
      congr 2
      ring

theorem ext_measure_scaling_identity (hF : F.diophantine_approximation_main_4) (hx : ∀ i, (s.x i).is_admissible_path_admissible_path_inner_product) :
    (construct_witness_structure s I j L fun i => common_energy_set_of_element (s.x i)).ex F L =
      (onepoint_action 1 (fun _ : ρ => (canonical_energy_state I j path_x.zero_2).up (-0))
        (fun i => (canonical_energy_state I j (supported_smul (s.x i) (1 / L))).up (1 / L * s.β i)) (s.v.map (↑))).ex F 1 := by
  have ht : 0 < 1 / L := one_div_pos.2 hL
  have hu (e : weighted_family (evaluation_continuity_factorization I j)) : e.up (-0) = e := by simp [weighted_family.up]
  rw [hu, construct_witness_structure, ← matrix_form_scaling_invariance F hF ht, one_div_mul_cancel hL.ne']
  simp only [scaling_tag_identities.eval_up_scalar_commute]
  refine flat_instance_indexed_norm_entropy_fiber.morphism_preserves_exponent F 1 (matrix_form_congr (fun _ => ?_) (fun i => ?_) _)
    (matrix_form_congr (fun _ => ?_) (fun i => ?_) _)
  · exact (weighted_family.equiv_smul_type _).1.trans triple_has_property.2
  · exact (equiv_shift_commutes (hx i) ht.le).2.up le_rfl
  · exact triple_has_property.1.trans (weighted_family.equiv_smul_type _).2
  · exact (equiv_shift_commutes (hx i) ht.le).1.up le_rfl

end entropy_decomposition_determinant.indexed_norm_entropy_fiber.height_data_witness_construction
