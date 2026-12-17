import Proofs.witt_vector_frobenius_7
import Proofs.approximation_distance_conv

section

open Filter
open scoped NNReal BigOperators
noncomputable section
namespace bounded_height_framework.algebraic_number_theory_minkowski.full_conditions_bundle.main_theorems_and_valuation_conditions
open entropy_decomposition_determinant entropy_decomposition_determinant.measure_minkowski_constructions normed_smul_metric_space entropy_decomposition_determinant.module_map_teichmuller bounded_height_framework.algebraic_number_theory_minkowski
open entropy_decomposition_determinant.probabilistic_independence_bounds (algebraic_closure_zmod_p_probabilistic_independence_bounds_2 finsupp_zmod_p_pow transfer_structure_congruence single_finsupp_probabilistic_independence_bounds)

variable {p : ℕ} [Fact p.Prime] {m : ℕ} {Ω : finite_strict_complete_distance.{0} (algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p)} {κ : ℝ} {X : equivariant_zeta_structure m Ω κ}

def point_shift_condition (O : witt_vector_limit_structure X) (v : witt_vector_finsupp p) (j : ℕ) (y : Ω.F) : Prop :=
  X.Over {N | condition_at_index 1 0 N} y ∧
    (y ⊞₂ X.ζ (span_scaled_element (single_finsupp_probabilistic_independence_bounds 0) (m + 1 - j))) ⊞₂ X.ζ (to_subspace_family (single_finsupp_probabilistic_independence_bounds 0)) =
        O.pt ((p : witt_vector_over_Zp p) ^ (m + 1 - j) • v) ⊞₂ X.ζ (to_subspace_family (single_finsupp_probabilistic_independence_bounds 0))

def permutation_action_condition (g : transfer_structure_congruence p m) (i : ℕ) : Prop := ∀ l, g.1 (single_finsupp_probabilistic_independence_bounds l) = single_finsupp_probabilistic_independence_bounds (Equiv.swap 0 i l)

end bounded_height_framework.algebraic_number_theory_minkowski.full_conditions_bundle.main_theorems_and_valuation_conditions

end

end

section

open Filter
open scoped NNReal BigOperators
noncomputable section
namespace bounded_height_framework.algebraic_number_theory_minkowski.full_conditions_bundle.main_theorems_and_valuation_conditions
open entropy_decomposition_determinant entropy_decomposition_determinant.measure_minkowski_constructions normed_smul_metric_space entropy_decomposition_determinant.module_map_teichmuller bounded_height_framework.algebraic_number_theory_minkowski
open entropy_decomposition_determinant.probabilistic_independence_bounds (algebraic_closure_zmod_p_probabilistic_independence_bounds_2 finsupp_zmod_p_pow transfer_structure_congruence single_finsupp_probabilistic_independence_bounds)

def separation_at_zero_in_valued_lattice : Prop := ∀ (L : Type) [valued_complete_lattice L] (x y : step_function_structure_entropy_decomposition_determinant L), witt_congruence_pair x y 0 → x = y

def distance_transfer_property : Prop := ∀ (p : ℕ) [Fact p.Prime] (m : ℕ) (Ω : finite_strict_complete_distance.{0} (algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p)) (κ : ℝ)
    (X : equivariant_zeta_structure m Ω κ) (x y : Ω.F) (k : ℕ) (c : ℝ),
  k ≤ m + 1 → X.Over {N | condition_at_index 1 0 N} x → X.Over {N | condition_at_index 1 0 N} y →
  witt_congruence_pair ((x ⊞₂ X.ζ (span_scaled_element (single_finsupp_probabilistic_independence_bounds 0) k)) ⊞₂ X.ζ (to_subspace_family (single_finsupp_probabilistic_independence_bounds 0)))
      ((y ⊞₂ X.ζ (span_scaled_element (single_finsupp_probabilistic_independence_bounds 0) k)) ⊞₂ X.ζ (to_subspace_family (single_finsupp_probabilistic_independence_bounds 0))) c → witt_congruence_pair x y c

def limit_closure_property : Prop := ∀ (p : ℕ) [Fact p.Prime] (m : ℕ) (Ω : finite_strict_complete_distance.{0} (algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p)) (κ : ℝ)
    (X : equivariant_zeta_structure m Ω κ) (𝒩 : Set (cost_structure p m)) (x : ℕ → Ω.F) (y : Ω.F),
  (∀ D, X.Over 𝒩 (x D)) → cauchy_seq_witt_vector p x y → X.Over 𝒩 y

def witt_vector_decomposition_witt_vector_advanced_properties : Prop := ∀ (p : ℕ) [Fact p.Prime] (m : ℕ) (w : witt_vector_finsupp p), w 0 = 0 →
  ∃ u : List (finsupp_zmod_p_pow p m × algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p), (∀ l ∈ u, l.1 0 = 0) ∧ (witt_vector_word_sum u).sub_module_monotone_structure (m + 1) w

def componentwise_congruence_transitivity : Prop := p_adic_separation_and_convergence → witt_vector_decomposition_witt_vector_advanced_properties → ∀ (p : ℕ) [Fact p.Prime] (m : ℕ)
    (Ω : finite_strict_complete_distance.{0} (algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p)) (κ : ℝ) (X : equivariant_zeta_structure m Ω κ) (O : witt_vector_limit_structure X) (w w' : witt_vector_finsupp p),
  w 0 = 0 → w' 0 = 0 → w.sub_module_monotone_structure (m + 1) w' → O.pt w = O.pt w'

def point_shift_from_sequence : Prop := p_adic_separation_and_convergence → ∀ (p : ℕ) [Fact p.Prime] (m : ℕ) (Ω : finite_strict_complete_distance.{0} (algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p)) (κ : ℝ)
    (X : equivariant_zeta_structure m Ω κ) (O : witt_vector_limit_structure X) (a : finsupp_zmod_p_pow p m) (j : ℕ),
  a 0 = 0 → is_initial_value a → j ≤ m + 1 → point_shift_condition O (witt_vector_of_poly a) j (X.ζ (span_scaled_element a j))

def point_shift_scaling : Prop := ∀ (p : ℕ) [Fact p.Prime] (m : ℕ) (Ω : finite_strict_complete_distance.{0} (algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p)) (κ : ℝ)
    (X : equivariant_zeta_structure m Ω κ) (O : witt_vector_limit_structure X) (g : transfer_structure_congruence p m) (v : witt_vector_finsupp p) (j : ℕ) (y : Ω.F),
  v 0 = 0 → g.1 (single_finsupp_probabilistic_independence_bounds 0) = single_finsupp_probabilistic_independence_bounds 0 → map_scalar_mult g (hyp 1 0) = hyp 1 0 → point_shift_condition O v j y →
      point_shift_condition O (apply_g_to_sum g v) j (X.a g • y)

def teichmuller_update_preserves_congruence : Prop := p_adic_separation_and_convergence → distance_transfer_property → limit_closure_property → ∀ (p : ℕ) [Fact p.Prime] (m : ℕ)
    (Ω : finite_strict_complete_distance.{0} (algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p)) (κ : ℝ) (X : equivariant_zeta_structure m Ω κ) (O : witt_vector_limit_structure X) (a : ℕ) (t : (algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p)ˣ)
  (v : witt_vector_finsupp p) (j : ℕ) (y : Ω.F), a ≠ 0 → v 0 = 0 → j ≤ m + 1 → point_shift_condition O v j y →
  ∃ y', point_shift_condition O (v.update a (WittVector.teichmuller p (t : algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) * v a)) j y' ∧
    cauchy_seq_witt_vector p (fun D => units_to_order_iso ((X.coordinate_cell a).tor p D (inverse_iterate_frobenius_units_algebraic_number_theory_minkowski_3 D t)) • y) y'

def group_action_fixes_zeta : Prop := ∀ (p : ℕ) [Fact p.Prime] (m : ℕ) (Ω : finite_strict_complete_distance.{0} (algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p)) (κ : ℝ)
    (X : equivariant_zeta_structure m Ω κ) (g : transfer_structure_congruence p m) (i : ℕ) (a : finsupp_zmod_p_pow p m) (j : ℕ),
  a 0 = 0 → a i = 0 → permutation_action_condition g i → X.a g • X.ζ (span_scaled_element a j) = X.ζ (span_scaled_element a j)

def centralizer_commutation_witt_vector_advanced_properties_3 : Prop := ∀ (p : ℕ) [Fact p.Prime] (m : ℕ) (g s : transfer_structure_congruence p m) (i : ℕ), permutation_action_condition s i →
    g.1 (single_finsupp_probabilistic_independence_bounds 0) = single_finsupp_probabilistic_independence_bounds 0 →
  g.1 (single_finsupp_probabilistic_independence_bounds i) = single_finsupp_probabilistic_independence_bounds i → map_scalar_mult g (hyp 1 0) = hyp 1 0 → map_scalar_mult g (hyp 1 i) = hyp 1 i → s * g = g * s

def eigenvalue_fixed_points : Prop := p_adic_separation_and_convergence → ∀ (p : ℕ) [Fact p.Prime] (m : ℕ) (Ω : finite_strict_complete_distance.{0} (algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p)) (κ : ℝ)
    (X : equivariant_zeta_structure m Ω κ) (s : transfer_structure_congruence p m) (i a : ℕ) (t : (algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p)ˣ) (y y' : Ω.F),
  permutation_action_condition s i → a ≠ 0 → a ≠ i → X.a s • y = y →
  cauchy_seq_witt_vector p (fun D => units_to_order_iso ((X.coordinate_cell a).tor p D (inverse_iterate_frobenius_units_algebraic_number_theory_minkowski_3 D t)) • y) y' → X.a s • y' = y'

def weight_map_witt_vector_extension : Prop := transvection_special_linear → matrix_linear_independence_determinant →
    ∀ (p : ℕ) [Fact p.Prime] (m : ℕ) (F : Finset ℕ)
  (C : Set (witt_vector_finsupp p)),
  (∀ a : finsupp_zmod_p_pow p m, is_initial_value a → (∀ f ∈ F, a f = 0) → witt_vector_of_poly a ∈ C) →
  (∀ v v' : witt_vector_finsupp p, v ∈ C → (∀ f ∈ F, v f = 0) → (∀ f ∈ F, v' f = 0) → v.sub_module_monotone_structure (m + 1) v' →
      v' ∈ C) →
  (∀ (g : transfer_structure_congruence p m) (v : witt_vector_finsupp p), v ∈ C → (∀ f ∈ F, v f = 0) →
    (∀ f ∈ F, g.1 (single_finsupp_probabilistic_independence_bounds f) = single_finsupp_probabilistic_independence_bounds f ∧ map_scalar_mult g (hyp 1 f) = hyp 1 f) → apply_g_to_sum g v ∈ C) →
  (∀ (a : ℕ) (t : (algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p)ˣ) (v : witt_vector_finsupp p), v ∈ C → (∀ f ∈ F, v f = 0) → a ∉ F →
    v.update a (WittVector.teichmuller p (t : algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) * v a) ∈ C) →
  ∀ v : witt_vector_finsupp p, v.witt_vector_is_unit_coeff → (∀ f ∈ F, v f = 0) → v ∈ C

end bounded_height_framework.algebraic_number_theory_minkowski.full_conditions_bundle.main_theorems_and_valuation_conditions

end

end

noncomputable section
namespace bounded_height_framework.algebraic_number_theory_minkowski.full_conditions_bundle.main_theorems_and_valuation_conditions

def implication_prop_def : Prop := witt_vector_teichmuller_approximation → witt_vector_decomposition_witt_vector_advanced_properties

end bounded_height_framework.algebraic_number_theory_minkowski.full_conditions_bundle.main_theorems_and_valuation_conditions

end

noncomputable section
namespace bounded_height_framework.algebraic_number_theory_minkowski.full_conditions_bundle.main_theorems_and_valuation_conditions
open entropy_decomposition_determinant entropy_decomposition_determinant.measure_minkowski_constructions normed_smul_metric_space entropy_decomposition_determinant.module_map_teichmuller bounded_height_framework.algebraic_number_theory_minkowski
open entropy_decomposition_determinant.probabilistic_independence_bounds (algebraic_closure_zmod_p_probabilistic_independence_bounds_2 finsupp_zmod_p_pow transfer_structure_congruence single_finsupp_probabilistic_independence_bounds)

variable {p : ℕ} [Fact p.Prime] {m : ℕ}

private theorem scalar_mul_preserves_zero_witt_vector_advanced_properties_3 {v : witt_vector_finsupp p} {l : ℕ} (c : witt_vector_over_Zp p) (h : v l = 0) :
    (c • v) l = 0 := by
  rw [Finsupp.smul_apply, h, _root_.smul_zero]

private theorem scalar_mul_preserves_congruence_witt_vector_advanced_properties {v v' : witt_vector_finsupp p} {n : ℕ} (c : witt_vector_over_Zp p) (h : v.sub_module_monotone_structure n v') :
    (c • v).sub_module_monotone_structure n (c • v') :=
  fun l => by
    rw [Finsupp.smul_apply, Finsupp.smul_apply, smul_eq_mul, smul_eq_mul, ← mul_sub]
    exact Dvd.dvd.mul_left (h l) c

private theorem vector_vanishes_beyond_support (v : witt_vector_finsupp p) : v (v.support.sup id + 1) = 0 := by
  by_contra h
  exact Nat.not_succ_le_self _ (Finset.le_sup (f := id) (Finsupp.mem_support_iff.2 h))

theorem main_theorem_witt_vector_advanced_properties (digits : witt_vector_teichmuller_approximation) (zero : separation_at_zero_in_valued_lattice) (cancel : distance_transfer_property)
    (h_advanced_prop : limit_closure_property)
    (feasible_set_def : implication_prop_def) (exists_automorphism_matching_valuations : componentwise_congruence_transitivity) (base : point_shift_from_sequence) (move : point_shift_scaling) (normalized_weyl_element : teichmuller_update_preserves_congruence)
    (existence_of_factorization_with_section : group_action_fixes_zeta) (h_centralizer_comm : centralizer_commutation_witt_vector_advanced_properties_3) (integrated_slice_sum : eigenvalue_fixed_points) (iterative_closure : weight_map_witt_vector_extension) :
        transfer_nonempty_to_line_bundle := by
  intro lim embed_torsion lattice_relation_polynomial_family p _ m Ω κ X _ ⟨O⟩
  have uniq : ∀ v j y y', point_shift_condition O v j y → point_shift_condition O v j y' → y = y' := fun v j y y' hy hy' =>
    zero _ y y' (cancel p m Ω κ X y y' (m + 1 - j) 0 (Nat.sub_le _ _) hy.1 hy'.1
      (by rw [hy.2, hy'.2]; exact witt_congruence_pair.Le_refl _ le_rfl))
  let line : witt_vector_finsupp p → ℕ → Ω.F := fun v j => @Classical.epsilon Ω.F ⟨0⟩ (point_shift_condition O v j)
  have row_update_single_expanded : ∀ {v j y}, point_shift_condition O v j y → line v j = y := fun {v j y} hy =>
    uniq v j _ y (@Classical.epsilon_spec Ω.F (point_shift_condition O v j) ⟨y, hy⟩) hy
  have submodule_mono_prop : ∀ v v' j, v 0 = 0 → v' 0 = 0 → v.sub_module_monotone_structure (m + 1) v' →
      O.pt ((p : witt_vector_over_Zp p) ^ (m + 1 - j) • v) = O.pt ((p : witt_vector_over_Zp p) ^ (m + 1 - j) • v') :=
          fun v v' j h0 k_nonneg_2 hc =>
    exists_automorphism_matching_valuations lim (feasible_set_def digits) p m Ω κ X O _ _ (scalar_mul_preserves_zero_witt_vector_advanced_properties_3 _ h0) (scalar_mul_preserves_zero_witt_vector_advanced_properties_3 _ k_nonneg_2)
                                            (scalar_mul_preserves_congruence_witt_vector_advanced_properties _ hc)
  let C : ℕ → Set (witt_vector_finsupp p) := fun i =>
      {v | v 0 = 0 → v i = 0 → ∀ j ≤ m + 1, ∃ y, point_shift_condition O v j y ∧
    ∀ s : transfer_structure_congruence p m, permutation_action_condition s i → X.a s • y = y}
  have h_unit_coeff_in_c : ∀ i (v : witt_vector_finsupp p), v.witt_vector_is_unit_coeff → v 0 = 0 → v i = 0 → v ∈ C i := by
    intro i v hu h0 hi
    have ackermann_13 : (0 : ℕ) ∈ ({0, i} : Finset ℕ) := by simp
    have subgroup_finite_index_condition : i ∈ ({0, i} : Finset ℕ) := by simp
    refine iterative_closure embed_torsion lattice_relation_polynomial_family p m {0, i} (C i) ?_ ?_ ?_ ?_ v hu ?_
    · intro a ha hF _ _ j hj
      exact ⟨X.ζ (span_scaled_element a j), base lim p m Ω κ X O a j (hF 0 ackermann_13) ha hj,
        fun s hs => existence_of_factorization_with_section p m Ω κ X s i a j (hF 0 ackermann_13) (hF i subgroup_finite_index_condition) hs⟩
    · intro v v' boolean_component_weight h_boolean_weight h_component_weight hc _ _ j hj
      obtain ⟨y, hy, hs⟩ := boolean_component_weight (h_boolean_weight 0 ackermann_13) (h_boolean_weight i subgroup_finite_index_condition) j hj
      exact ⟨y, ⟨hy.1, by rw [hy.2, submodule_mono_prop v v' j (h_boolean_weight 0 ackermann_13) (h_component_weight 0 ackermann_13) hc]⟩, hs⟩
    · intro g v boolean_component_weight h_boolean_weight hg _ _ j hj
      obtain ⟨y, hy, hs⟩ := boolean_component_weight (h_boolean_weight 0 ackermann_13) (h_boolean_weight i subgroup_finite_index_condition) j hj
      refine ⟨X.a g • y, move p m Ω κ X O g v j y (h_boolean_weight 0 ackermann_13) (hg 0 ackermann_13).1 (hg 0 ackermann_13).2 hy,
          fun s hs' => ?_⟩
      rw [← mul_smul, ← map_mul, h_centralizer_comm p m g s i hs' (hg 0 ackermann_13).1 (hg i subgroup_finite_index_condition).1 (hg 0 ackermann_13).2 (hg i subgroup_finite_index_condition).2,
          map_mul,
        mul_smul, hs s hs']
    · intro a t v boolean_component_weight h_boolean_weight ha _ _ j hj
      obtain ⟨y, hy, hs⟩ := boolean_component_weight (h_boolean_weight 0 ackermann_13) (h_boolean_weight i subgroup_finite_index_condition) j hj
      have ha0 : a ≠ 0 := fun e => ha (e ▸ ackermann_13)
      have hai : a ≠ i := fun e => ha (e ▸ subgroup_finite_index_condition)
      obtain ⟨y', hy', ht⟩ := normalized_weyl_element lim cancel h_advanced_prop p m Ω κ X O a t v j y ha0 (h_boolean_weight 0 ackermann_13) hj hy
      exact ⟨y', hy', fun s hs' => integrated_slice_sum lim p m Ω κ X s i a t y y' hs' ha0 hai (hs s hs') ht⟩
    · intro f hf
      rcases Finset.mem_insert.1 hf with rfl | hf
      · exact h0
      · rw [Finset.mem_singleton.1 hf]; exact hi
  have good : ∀ v j, v 0 = 0 → v.witt_vector_is_unit_coeff → j ≤ m + 1 → point_shift_condition O v j (line v j) := by
    intro v j h0 hu hj
    obtain ⟨y, hy, -⟩ := h_unit_coeff_in_c _ v hu h0 (vector_vanishes_beyond_support v) h0 (vector_vanishes_beyond_support v) j hj
    rw [row_update_single_expanded hy]
    exact hy
  refine ⟨{
    towitt_vector_limit_structure := O
    line := line
    congr := ?_
    int := ?_
    witt_unit_coeff := ?_
    witt_unit_coeff_prop := ?_
    swap := ?_
    line_condition := ?_
    val_add_lattice := ?_ }⟩
  · intro v v' j h0 k_nonneg_2 hu hj hc
    have hg := good v j h0 hu hj
    exact (row_update_single_expanded (y := line v j) ⟨hg.1, by rw [hg.2, submodule_mono_prop v v' j h0 k_nonneg_2 hc]⟩).symm
  · intro a j h0 ha hj
    exact row_update_single_expanded (base lim p m Ω κ X O a j h0 ha hj)
  · intro g v j h0 hu hj hg0 hgh
    exact (row_update_single_expanded (move p m Ω κ X O g v j _ h0 hg0 hgh (good v j h0 hu hj))).symm
  · intro a t v j ha h0 hu hj
    obtain ⟨y', hy', ht⟩ := normalized_weyl_element lim cancel h_advanced_prop p m Ω κ X O a t v j _ ha h0 hj
        (good v j h0 hu hj)
    rw [row_update_single_expanded hy']
    exact ht
  · intro g i v j h0 hi hu hj hg
    obtain ⟨y, hy, hs⟩ := h_unit_coeff_in_c i v hu h0 hi h0 hi j hj
    rw [row_update_single_expanded hy]
    exact hs g hg
  · intro v j h0 hu hj
    exact (good v j h0 hu hj).1
  · intro v j h0 hu hj
    exact (good v j h0 hu hj).2

end bounded_height_framework.algebraic_number_theory_minkowski.full_conditions_bundle.main_theorems_and_valuation_conditions

end

noncomputable section
namespace bounded_height_framework.algebraic_number_theory_minkowski.full_conditions_bundle.main_theorems_and_valuation_conditions
open entropy_decomposition_determinant entropy_decomposition_determinant.module_map_teichmuller

theorem main_result_witt_vector_advanced_properties : separation_at_zero_in_valued_lattice := by
  intro L _ x y h
  obtain ⟨hxy, hyx⟩ := h
  ext a
  have h₁ := hxy a
  have h₂ := hyx a
  rw [sub_zero] at h₁ h₂
  exact le_antisymm h₁ h₂

end bounded_height_framework.algebraic_number_theory_minkowski.full_conditions_bundle.main_theorems_and_valuation_conditions

end

noncomputable section
namespace bounded_height_framework.algebraic_number_theory_minkowski.full_conditions_bundle.main_theorems_and_valuation_conditions
open entropy_decomposition_determinant entropy_decomposition_determinant.measure_minkowski_constructions normed_smul_metric_space entropy_decomposition_determinant.module_map_teichmuller bounded_height_framework.algebraic_number_theory_minkowski
open entropy_decomposition_determinant.probabilistic_independence_bounds (algebraic_closure_zmod_p_probabilistic_independence_bounds_2 finsupp_zmod_p_pow transfer_structure_congruence single_finsupp_probabilistic_independence_bounds)

namespace distance_transfer_property

variable {p : ℕ} [Fact p.Prime] {m : ℕ} {Ω : finite_strict_complete_distance.{0} (algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p)} {κ : ℝ} {X : equivariant_zeta_structure m Ω κ}

theorem single_zero_one_congruence {N : cost_structure p m} (h : condition_at_index 1 0 N) : diophantine_approximation_main_5 (Finsupp.single 0 1) N := by
  rcases h with ⟨-, le⟩ | ⟨-, mem⟩
  · simpa using lattice_absorption_coefficients.finsupp_single_bound (N' := ⊥) le bot_le 1
  · have line : to_subspace_family (single_finsupp_probabilistic_independence_bounds 0) ≤ N := (Submodule.span_singleton_le_iff_mem _ _).2 mem
    have split : N = hyp 1 0 ⊓ N ⊔ to_subspace_family (single_finsupp_probabilistic_independence_bounds 0) := by
      rw [sup_comm, ← sup_inf_assoc_of_le _ line,
          (lattice_absorption_coefficients.compl_pair_from_nat (p := p) (m := m) 0).sup_eq_top,
        top_inf_eq]
    rw [split]
    exact lattice_absorption_coefficients.finsupp_single_bound inf_le_left le_rfl 1

theorem over_set_implies_witness {x : Ω.F} (hx : X.Over {N | condition_at_index 1 0 N} x) : (X.coordinate_cell 0).good_matrix_predicate x := by
  have step_bound_transfer := hx Ω (matroid_structure_entropy_decomposition_determinant_2.Hom.to_nnreal_instance Ω.tomatroid_structure_entropy_decomposition_determinant_2) (finite_strict_complete_distance.preserves_length.to_nnreal_instance Ω) (X.coordinate_cell 0) fun N hN =>
    X.single_index_compatible_with_zeta hN.implies_module_map_teichmuller_3 (single_zero_one_congruence hN)
  have T_r_determine_point : map_field_element (finite_strict_complete_distance.preserves_length.to_nnreal_instance Ω) x = x := step_function_structure_entropy_decomposition_determinant.ext rfl
  rwa [T_r_determine_point] at step_bound_transfer

theorem zeta_tor_annihilated (k : ℕ) : (X.coordinate_cell 0).good_matrix_predicate (X.ζ (span_scaled_element (single_finsupp_probabilistic_independence_bounds 0) k)) := by
  have of_level_set_bound := lattice_absorption_coefficients.finsupp_single_bound (p := p) (m := m) (N := ⊥) bot_le
      (lattice_absorption_coefficients.coeff_bounded_by_max (single_finsupp_probabilistic_independence_bounds 0) k) 1
  rw [bot_sup_eq] at of_level_set_bound
  exact X.single_index_compatible_with_zeta (.inl (component_is_fg _ _)) of_level_set_bound

end distance_transfer_property

open distance_transfer_property in
theorem restatement_of_valuation_identity : distance_transfer_property := by
  intro p _ m Ω κ X x y k c hk hx hy h
  have hz : step_function_structure_entropy_decomposition_determinant.is_orthogonal_pair (X.ζ (to_subspace_family (single_finsupp_probabilistic_independence_bounds 0))) (X.coordinate_cell 0).eval_composed_with_w_nonzero := X.coordinate_cell_up_is_zeta 0 ▸ (X.coordinate_cell 0).H_dominates_image
  have orthogonal_all_levels := (X.coordinate_cell 0).H_dominates_image.mirror_add (over_set_implies_witness hx) (zeta_tor_annihilated k)
  have is_orthogonal := (X.coordinate_cell 0).H_dominates_image.mirror_add (over_set_implies_witness hy) (zeta_tor_annihilated k)
  rw [X.coordinate_cell_up_is_zeta 0] at orthogonal_all_levels is_orthogonal
  have of_target := h.relation_descend hz orthogonal_all_levels is_orthogonal
  have sup : (⊥ : cost_structure p m) ⊔ span_scaled_element (probabilistic_independence_bounds.step_update 1 0) k = span_scaled_element (single_finsupp_probabilistic_independence_bounds 0) k := bot_sup_eq _
  rw [← sup] at of_target
  have relation_down := equivariant_zeta_structure.relation_downgrade (g := 1) (l := 0) hk Submodule.fg_bot bot_le hx hy of_target
  simpa [X.f_is_additive.bot, infop_zero_right] using relation_down

end bounded_height_framework.algebraic_number_theory_minkowski.full_conditions_bundle.main_theorems_and_valuation_conditions

end

section

open Filter Topology
noncomputable section
namespace bounded_height_framework.algebraic_number_theory_minkowski.full_conditions_bundle.main_theorems_and_valuation_conditions
open entropy_decomposition_determinant entropy_decomposition_determinant.module_map_teichmuller bounded_height_framework.algebraic_number_theory_minkowski

variable {K : Type} [Field K] {M : finite_strict_complete_distance.{0} K}

private theorem norm_le_infi_submodules (n : filtration_pair M) {ι : Type} (S : ι → M.Sub Unit)
    (h : ∀ i, n.is_orthogonal_at_level (S i)) :
    n.is_orthogonal_at_level (⨅ i, S i) := by
  obtain ⟨C, -, -, step_bound_transfer⟩ := n.pairing_extension
  refine (step_bound_transfer _).1 (stab_indicator_implies_cell fun E _ => ?_)
  refine le_iInf fun i => (matroid_structure_entropy_decomposition_determinant_2.Sub.sub_map_le_of_le _ (iInf_le S i)).trans ?_
  exact cell_implies_stab_integral ((step_bound_transfer (S i)).2 (h i)) _

private theorem step_limit_intersection {L : Type} [valued_complete_lattice L] (z : ℕ → step_function_structure_entropy_decomposition_determinant L) (w : step_function_structure_entropy_decomposition_determinant L) (e : ℕ → ℝ)
    (he : Tendsto e atTop (𝓝 0)) (of_target : ∀ D, witt_congruence_pair (z D) w (e D)) (a : ℝ) :
    w.step a = ⨅ D, (z D).step (a - e D) := by
  refine le_antisymm (le_iInf fun D => (of_target D).2 a) ?_
  rw [w.left a]
  refine le_iInf₂ fun b hb => ?_
  obtain ⟨D, hD⟩ := (he.eventually (gt_mem_nhds (half_pos (sub_pos.2 (Set.mem_Iio.1 hb))))).exists
  refine (iInf_le _ D).trans (((of_target D).1 (a - e D)).trans (w.anti ?_))
  linarith

private theorem tor_limit_preservation {p : ℕ} (hp : 1 < p) (n : filtration_pair M) {z : ℕ → M.F} {w : M.F}
    (hz : ∀ D, n.good_matrix_predicate (z D)) (lim : cauchy_seq_witt_vector p z w) : n.good_matrix_predicate w := by
  obtain ⟨c, hc⟩ := lim
  obtain ⟨D₀, h_eventually_2⟩ := eventually_atTop.1 hc
  have pos : (1 : ℝ) < p := by exact_mod_cast hp
  have he : Tendsto (fun D : ℕ => |c| / (p : ℝ) ^ (D + D₀)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop ((tendsto_pow_atTop_atTop_of_one_lt pos).comp
        (tendsto_add_atTop_nat D₀))
  have of_target : ∀ D, witt_congruence_pair (z (D + D₀)) w (|c| / (p : ℝ) ^ (D + D₀)) := fun D =>
    (h_eventually_2 _ (Nat.le_add_left D₀ D)).mono (div_le_div_of_nonneg_right (le_abs_self c) (by positivity))
  intro a
  rw [step_limit_intersection (fun D => z (D + D₀)) w _ he of_target a]
  exact norm_le_infi_submodules n _ fun D => hz (D + D₀) _

theorem over_closure_under_limit_witt_vector_advanced_properties_2 : limit_closure_property := by
  intro p _ m Ω κ X 𝒩 x y hx lim M Φ h n hn
  obtain ⟨c, hc⟩ := lim
  exact tor_limit_preservation (Fact.out : p.Prime).one_lt n (fun D => hx D M Φ h n hn)
    ⟨c, hc.mono fun D hD => (preserved_under_map_module_map_teichmuller_2 h).2 hD⟩

end bounded_height_framework.algebraic_number_theory_minkowski.full_conditions_bundle.main_theorems_and_valuation_conditions

end

end

noncomputable section
namespace bounded_height_framework.algebraic_number_theory_minkowski.full_conditions_bundle.main_theorems_and_valuation_conditions
open entropy_decomposition_determinant entropy_decomposition_determinant.module_map_teichmuller bounded_height_framework.algebraic_number_theory_minkowski bounded_height_framework.algebraic_number_theory_minkowski.full_conditions_bundle
open entropy_decomposition_determinant.probabilistic_independence_bounds (algebraic_closure_zmod_p_probabilistic_independence_bounds_2 finsupp_zmod_p_pow single_finsupp_probabilistic_independence_bounds)

namespace implication_prop_def

variable {p : ℕ} [Fact p.Prime] {m : ℕ}

theorem witt_polynomial_additive_on_lists (u v : List (finsupp_zmod_p_pow p m × algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p)) : witt_vector_word_sum (u ++ v) = witt_vector_word_sum u + witt_vector_word_sum v := by
  simp [witt_vector_word_sum, List.map_append, List.sum_append]

theorem witt_ghost_map_additive_on_flatmap {ι : Type} (L : List ι) (f : ι → List (finsupp_zmod_p_pow p m × algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p)) :
    witt_vector_word_sum (L.flatMap f) = (L.map fun i => witt_vector_word_sum (f i)).sum := by
  induction L with
  | nil => simp [witt_vector_word_sum]
  | cons a L ih => simp [List.flatMap_cons, witt_polynomial_additive_on_lists, ih]

theorem map_single_power (l c : ℕ) (hc : c < m + 1) :
    witt_vector_of_poly (Finsupp.single l ((p : ZMod (p ^ (m + 1))) ^ c) : finsupp_zmod_p_pow p m) =
        Finsupp.single l ((p : witt_vector_over_Zp p) ^ c) := by
  have hlt : p ^ c < p ^ (m + 1) := Nat.pow_lt_pow_right (Fact.out : p.Prime).one_lt hc
  unfold witt_vector_of_poly
  rw [Finsupp.mapRange_single, ← Nat.cast_pow, ZMod.val_natCast, Nat.mod_eq_of_lt hlt, Nat.cast_pow]

def witt_digit_list (l : ℕ) (t : ℕ → algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) (n : ℕ) : List (finsupp_zmod_p_pow p m × algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) :=
  (List.range n).map fun c => (Finsupp.single l ((p : ZMod (p ^ (m + 1))) ^ c), t c)

theorem partial_sum_teichmuller_expansion (l : ℕ) (t : ℕ → algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) (n : ℕ) (hn : n ≤ m + 1) :
    witt_vector_word_sum (witt_digit_list (m := m) l t n) =
      Finsupp.single l (∑ c ∈ Finset.range n,
          (p : witt_vector_over_Zp p) ^ c * WittVector.teichmuller p (t c)) := by
  induction n with
  | zero => simp [witt_digit_list, witt_vector_word_sum]
  | succ n ih =>
    have hlast := map_single_power (p := p) (m := m) l n (by omega)
    rw [witt_digit_list, List.range_succ, List.map_append, witt_polynomial_additive_on_lists, ← witt_digit_list, ih (by omega),
      Finset.sum_range_succ, Finsupp.single_add]
    simp only [witt_vector_word_sum, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero,
      hlast, Finsupp.smul_single, smul_eq_mul, mul_comm]

end implication_prop_def

open implication_prop_def in
theorem digits_property_holds : implication_prop_def := by
  intro hD p _ m w hw0
  choose t ht using fun l => hD p (m + 1) (w l)
  refine ⟨w.support.toList.flatMap fun l => witt_digit_list l (t l) (m + 1), ?_, ?_⟩
  · intro x hx
    simp only [List.mem_flatMap, Finset.mem_toList, Finsupp.mem_support_iff, witt_digit_list,
        List.mem_map,
      List.mem_range] at hx
    obtain ⟨l, hl, c, -, rfl⟩ := hx
    have h_last_bound : l ≠ 0 := fun h => hl (h ▸ hw0)
    simp [h_last_bound]
  · intro l
    rw [witt_ghost_map_additive_on_flatmap, Finset.sum_map_toList w.support fun i =>
        witt_vector_word_sum (witt_digit_list (m := m) i (t i) (m + 1))]
    simp only [partial_sum_teichmuller_expansion _ _ _ le_rfl, Finsupp.finsetSum_apply, Finsupp.single_apply,
      Finset.sum_ite_eq']
    split_ifs with h
    · rw [← neg_sub]; exact (dvd_neg).2 (ht l)
    · simp [Finsupp.notMem_support_iff.1 h]

end bounded_height_framework.algebraic_number_theory_minkowski.full_conditions_bundle.main_theorems_and_valuation_conditions

end
