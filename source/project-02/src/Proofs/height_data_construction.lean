module

public import Proofs.canonical_energy_state
public import Proofs.entropy_weight_construction
import Proofs.tag_scaling_identities
import Proofs.approximation_minimal_set
import Proofs.t_function_morphism

@[expose] public section

open Finset
noncomputable section
namespace entropy_decomposition_determinant.indexed_norm_entropy_fiber.height_data_witness_construction

variable {ρ κ : Type} [Fintype ρ] [Fintype κ] (s : zeta_function_structure Nat_index_type ρ κ) (I : Finset Nat_index_type) (E : Finset ℝ) (j : ℕ) (L : ℝ)

def construct_height_data : flat_instance_indexed_norm_entropy_fiber where
  V := bool_or_finset_sum E
  X _ := pair_type_definition ρ κ I j
  T := pairing_map s I E j
  y := test_vector E j L
  wt := beta_minus_scaled_x_function s I E j
  kronecker_delta_index := -(L * fiber_weighted_sum I j)

def construct_height_data_variant (E : κ → Finset ℝ) : flat_instance_indexed_norm_entropy_fiber :=
  onepoint_action L (fun _ : ρ => weighted_family.delta_family (hypothesis_bundle_cocycle_weight_difference I j)) (fun i => (extended_state_with_energy_construction I j (s.x i) (E i)).up (s.β i)) (s.v.map (↑))

private theorem height_data_satisfies_relation : is_t_function_of_n (construct_height_data s I E j L) (fun p : ρ × κ × hypothesis_bundle_cocycle_weight_difference I j =>
    encode_triple s I E j p.1 p.2.1 p.2.2) fun p => (s.v p.1 p.2.1 : ℚ) := fun z => by
  simp only [construct_height_data, pairing_map, Fintype.sum_prod_type, prop_indicator_mul_c]

private theorem height_formula_for_height_data_witness_construction_2 (r i ω) :
    (construct_height_data s I E j L).step_integral (encode_triple s I E j r i ω) = s.β i - scaled_entropy_integral (s.x i) I j - L * fiber_weighted_sum I j := by
  refine congrArg (· + -(L * fiber_weighted_sum I j)) (Fintype.sum_eq_single (α := bool_or_finset_sum E) (.inl false) ?_)
  rintro ((_ | _) | e) h
  exacts [absurd rfl h, rfl, rfl]

private def define_X_map_for_variant (p : ρ × κ × hypothesis_bundle_cocycle_weight_difference I j) : ∀ v, (construct_height_data_variant s I j L fun _ => E).X v :=
  Sum.rec (weighted_family.pair_shift (fun _ : ρ => weighted_family.delta_family (hypothesis_bundle_cocycle_weight_difference I j)) p.1 fun _ => p.2.2)
    (weighted_family.pair_shift (fun i => (extended_state_with_energy_construction I j (s.x i) E).up (s.β i)) p.2.1 (Option.rec p.2.2 fun e => p.2.2.approximation_step_frobenius_approximation_convergence (s.x p.2.1 e)))

variable {s I E j L} in
private theorem X_map_inl_some_returns_omega (r i ω) : define_X_map_for_variant s I E j L (r, i, ω) (.inl (some ⟨r, ()⟩)) = some ω :=
  weighted_family.update_family_at_index_tensor_product_filtration (a := fun _ : ρ => weighted_family.delta_family (hypothesis_bundle_cocycle_weight_difference I j)) (fun _ => ω) ()

variable {s I E j L} in
private theorem X_map_inr_none_returns_omega (r i ω) : define_X_map_for_variant s I E j L (r, i, ω) (.inr (some ⟨i, none⟩)) = some ω :=
  weighted_family.update_family_at_index_tensor_product_filtration (a := fun i => (extended_state_with_energy_construction I j (s.x i) E).up (s.β i)) _ none

variable {s I E j L} in
private theorem X_map_inr_some_edge_applies_morphism (r i ω) (e : E) :
    define_X_map_for_variant s I E j L (r, i, ω) (.inr (some ⟨i, some e⟩)) = some (ω.approximation_step_frobenius_approximation_convergence (s.x i e)) :=
  weighted_family.update_family_at_index_tensor_product_filtration (a := fun i => (extended_state_with_energy_construction I j (s.x i) E).up (s.β i)) _ (some e)

variable {s I E j L} in
private theorem X_map_wrong_index_returns_none (r ω) {i c} (h : c ≠ i) (l) :
    define_X_map_for_variant s I E j L (r, i, ω) (.inr (some ⟨c, l⟩)) = none :=
  weighted_family.update_family_off_index (a := fun i => (extended_state_with_energy_construction I j (s.x i) E).up (s.β i)) _ h l

private theorem T_field_is_indicator {A : Type} {e : weighted_family A} {ψ} (h : delta_kernel_encoding.delta_function_structure e ψ) (ω x) : e.T ω x = finset_sum_zf (x = ψ ω) := by
  by_cases hx : x = ψ ω
  · rw [prop_indicator_true hx, hx, h.one]
  · rw [prop_indicator_false hx, h.zero ω x hx]

private theorem variant_height_satisfies_relation :
    is_t_function_of_n (construct_height_data_variant s I j L fun _ => E) (define_X_map_for_variant s I E j L) fun p => (s.v p.1 p.2.1 : ℚ) :=
  matrix_sum_decomposition L (fun _ => T_field_is_indicator (delta_kernel_encoding.delta_function_structure.delta_family _))
    (fun i => T_field_is_indicator ((delta_kernel_encoding.has_property_one I j (s.x i) E).up (s.β i))) _

private theorem height_formula_for_height_data_witness_construction_3 (p) : (construct_height_data_variant s I j L fun _ => E).step_integral (define_X_map_for_variant s I E j L p) =
    s.β p.2.1 - scaled_entropy_integral (s.x p.2.1) I j - L * fiber_weighted_sum I j := by
  refine (double_sum_selection_value ..).trans (congrArg (· - L * fiber_weighted_sum I j) ?_)
  refine (congrArg₂ (· + ·) (weighted_family.sigma_map_val_preserved _) (weighted_family.sigma_map_val_preserved _)).trans ?_
  simp [weighted_family.step_integral, weighted_family.delta_family, weighted_family.up, extended_state_with_energy_construction, sub_eq_neg_add]

private theorem extends_height_data_witness_construction_2 : (construct_height_data_variant s I j L fun _ => E).structure_dominance_transitive_closure (construct_height_data s I E j L) := by
  refine (variant_height_satisfies_relation s I E j L).mapped_sub (height_data_satisfies_relation s I E j L) ?_ fun p =>
    ((height_formula_for_height_data_witness_construction_3 ..).trans (height_formula_for_height_data_witness_construction_2 ..).symm).le
  rintro v ⟨r, i, ω⟩ ⟨r', i', ω'⟩ h
  rcases v with l | l
  · have ht := Prod.mk.inj (h (.inl true) (by rcases l with _ | l <;> exact (zero_add _).symm))
    obtain rfl := Sum.inr.inj ht.1
    obtain rfl := hypothesis_bundle_cocycle_weight_difference.eval_bot_injective ht.2
    rfl
  have source (hl : (construct_height_data_variant s I j L fun _ => E).y (.inr l) = 0) :
      define_X_map_for_variant s I E j L (r, i, ω) (.inr l) = define_X_map_for_variant s I E j L (r', i', ω') (.inr l) := by
    have ho := Prod.mk.inj (h (.inl false) hl.symm)
    obtain rfl := Sum.inl.inj ho.1
    obtain rfl := hypothesis_bundle_cocycle_weight_difference.eval_bot_injective ho.2
    rfl
  rcases l with _ | ⟨c, _ | e⟩
  · exact source rfl
  · exact source rfl
  · have he := Prod.mk.inj (h (.inr e) rfl)
    obtain rfl : i = i' := Sum.inl.inj he.1
    by_cases hc : c = i
    · subst hc
      exact (X_map_inr_some_edge_applies_morphism ..).trans ((congrArg some he.2).trans (X_map_inr_some_edge_applies_morphism ..).symm)
    · exact (X_map_wrong_index_returns_none _ _ hc _).trans (X_map_wrong_index_returns_none _ _ hc _).symm

private theorem extends_height_data_witness_construction_3 : (construct_height_data s I E j L).structure_dominance_transitive_closure ((construct_height_data_variant s I j L fun _ => E).flat_glue_vertex (M := κ) (.inr none) id
    fun e : E => !₂[e * kernel_weight j, 0]) := by
  refine (height_data_satisfies_relation s I E j L).mapped_sub ((variant_height_satisfies_relation s I E j L).flat_glue_vertex _ _ _) ?_ fun p =>
    ((height_formula_for_height_data_witness_construction_2 ..).trans ((flat_instance_indexed_norm_entropy_fiber.extend_eval ..).trans (height_formula_for_height_data_witness_construction_3 ..)).symm).le
  rintro ((_ | _) | e) ⟨r, i, ω⟩ ⟨r', i', ω'⟩ h
  · obtain rfl : i = i' := h (.inl (.inr none)) rfl
    obtain rfl : ω = ω' := Option.some.inj
      ((X_map_inr_none_returns_omega ..).symm.trans ((h (.inl (.inr (some ⟨i, none⟩))) rfl).trans (X_map_inr_none_returns_omega ..)))
    rfl
  · obtain rfl : r = r' := h (.inl (.inl none)) (zero_add _)
    obtain rfl : ω = ω' := Option.some.inj
      ((X_map_inl_some_returns_omega ..).symm.trans ((h (.inl (.inl (some ⟨r, ()⟩))) (zero_add _)).trans (X_map_inl_some_returns_omega ..)))
    rfl
  · obtain rfl : i = i' := h (.inr e) rfl
    exact congrArg (Prod.mk (Sum.inl i)) (Option.some.inj
      ((X_map_inr_some_edge_applies_morphism ..).symm.trans ((h (.inl (.inr (some ⟨i, some e⟩))) rfl).trans (X_map_inr_some_edge_applies_morphism ..))))

variable {s E L} (F : Flat) (hL : 0 < L)
include hL

theorem ex_bound_with_cover (hE : ∀ i, eventually_constant_on_set (s.x i) E) :
    (construct_height_data_variant s I j L fun i => common_energy_set_of_element (s.x i)).ex F L ≤ (construct_height_data s I E j L).ex F L :=
  ((entailment_congruence_indexed_norm_entropy_fiber_3 (fun _ => weighted_family.structure_dominance_transitive_closure.id_2 _) (fun i => (construction_monotone_in_finset (minimal_set_subset (hE i))).up le_rfl) _).trans
    (extends_height_data_witness_construction_2 s I E j L)).ex_upper_bound_probabilistic_independence_bounds_2 F hL

theorem exponential_bound_for_counting_function (hx : ∀ i, (s.x i).exact_normal_structure) (hE : ∀ e ∈ E, 0 < e) {R : ℝ} (h0 : 0 ≤ R) (hR : ∀ e ∈ E, e * kernel_weight j ≤ R) :
    (construct_height_data s I E j L).ex F L ≤ (construct_height_data_variant s I j L fun i => common_energy_set_of_element (s.x i)).ex F L *
      Real.exp (R * (7 * (Real.log (Fintype.card κ) + Real.log (Fintype.card ρ)) +
        Real.pi * Real.log (Fintype.card κ)) / L) := by
  choose e h_prop_17 h_refinement_prop using fun i => existence_of_approximate_refinement (I := I) (hx i) (opaque_theorem_2 (hx i)) hE hR
  have h₁ := flat_instance_indexed_norm_entropy_fiber.extension_entropy_bound F (M := κ) (construct_height_data_variant s I j L fun _ => E) (.inr none) id (fun e : E => !₂[e * kernel_weight j, 0])
    h0 (fun e => (dist_zero_right _).trans_le ((delta_kernel_encoding.norm_of_two_element_vector _).trans_le
      ((abs_of_pos (mul_pos (hE e e.2) (delta_kernel_encoding.positivity_entropy_determinant_bounds j))).trans_le (hR e e.2)))) hL
  have h₂ := matrix_entropy_approximate_bound F (s := L) hL h0 (fun _ : ρ => (weighted_family.structure_dominance_transitive_closure.id_2 (weighted_family.delta_family (hypothesis_bundle_cocycle_weight_difference I j))).implies_indexed_norm_entropy_fiber_3 R)
    (fun i => (h_prop_17 i).up (s.β i)) (s.v.map (↑))
  have h₃ := matrix_entropy_monotone_indexed_norm_entropy_fiber_2 F (s := L) hL (fun _ : ρ => (weighted_family.structure_dominance_transitive_closure.id_2 (weighted_family.delta_family (hypothesis_bundle_cocycle_weight_difference I j))).implies_indexed_norm_entropy_fiber_2)
    (fun i => (h_refinement_prop i).up (s.β i)) (s.v.map (↑))
  refine ((extends_height_data_witness_construction_3 s I E j L).ex_upper_bound_probabilistic_independence_bounds_2 F hL).trans (h₁.trans ((mul_le_mul_of_nonneg_right
    (h₂.trans (mul_le_mul_of_nonneg_right h₃ (Real.exp_pos _).le)) (Real.exp_pos _).le).trans_eq ?_))
  rw [mul_assoc, ← Real.exp_add]
  congr 2
  ring

theorem expectation_scaling_identity (hF : F.diophantine_approximation_main_4) (hx : ∀ i, (s.x i).exact_normal_structure) :
    (construct_height_data_variant s I j L fun i => common_energy_set_of_element (s.x i)).ex F L =
      (onepoint_action 1 (fun _ : ρ => (canonical_energy_state I j path_2.zero_2).up (-0))
        (fun i => (canonical_energy_state I j (truncated_shift (s.x i) (1 / L))).up (1 / L * s.β i)) (s.v.map (↑))).ex F 1 := by
  have ht : 0 < 1 / L := one_div_pos.2 hL
  rw [construct_height_data_variant, ← ex_scaling_invariance F hF ht, one_div_mul_cancel hL.ne']
  simp only [scaling_tag_identities.up_interaction]
  have T_lower_bound_via_x (e : weighted_family (hypothesis_bundle_cocycle_weight_difference I j)) : e.up (-0) = e := by simp [weighted_family.up]
  rw [T_lower_bound_via_x]
  exact flat_instance_indexed_norm_entropy_fiber.morphism_ex_invariant F 1
    (entailment_congruence_indexed_norm_entropy_fiber_3 (fun _ => (weighted_family.canonical_scale_well_behaved _).1.trans zero_element_is_zero.2) (fun i => (opaque_theorem_15 (hx i) ht.le).2.up le_rfl) _)
    (entailment_congruence_indexed_norm_entropy_fiber_3 (fun _ => zero_element_is_zero.1.trans (weighted_family.canonical_scale_well_behaved _).2) (fun i => (opaque_theorem_15 (hx i) ht.le).1.up le_rfl) _)

end entropy_decomposition_determinant.indexed_norm_entropy_fiber.height_data_witness_construction
