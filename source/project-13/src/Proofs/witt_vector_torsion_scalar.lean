import Proofs.witt_vector_decomposition_2
import Proofs.torus_level_action

section

open Filter
noncomputable section
namespace bounded_height_framework.algebraic_number_theory_minkowski.full_conditions_bundle.main_theorems_and_valuation_conditions
open entropy_decomposition_determinant entropy_decomposition_determinant.measure_minkowski_constructions normed_smul_metric_space entropy_decomposition_determinant.module_map_teichmuller bounded_height_framework.algebraic_number_theory_minkowski
open entropy_decomposition_determinant.probabilistic_independence_bounds (algebraic_closure_zmod_p_probabilistic_independence_bounds_2 finsupp_zmod_p_pow transfer_structure_congruence single_finsupp_probabilistic_independence_bounds)

namespace componentwise_congruence_transitivity

theorem congruence_transitive {p : ℕ} [Fact p.Prime] {n : ℕ} {u v w : witt_vector_finsupp p} (huv : u.sub_module_monotone_structure n v)
    (hvw : v.sub_module_monotone_structure n w) : u.sub_module_monotone_structure n w := fun l => by
  have h := dvd_add (huv l) (hvw l)
  rwa [sub_add_sub_cancel] at h

end componentwise_congruence_transitivity

theorem witt_vector_equivalence : componentwise_congruence_transitivity := by
  intro h_intro_47 h_intro_assumption p _ m Ω κ X O w w' hw _ hc
  obtain ⟨u, hu, huw⟩ := h_intro_assumption p m w hw
  exact (h_intro_47 p Ω _).2.1 _ _ (O.word u w hu huw) (O.word u w' hu (componentwise_congruence_transitivity.congruence_transitive huw hc))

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

namespace point_shift_from_sequence
variable {p m : ℕ}

theorem torsion_free_scalar_mult {a : finsupp_zmod_p_pow p m} (ha : is_initial_value a) {c : ZMod (p ^ (m + 1))} (h : c • a = 0) :
    c = 0 := by
  obtain ⟨g, rfl⟩ := ha
  have e : g.1 (c • single_finsupp_probabilistic_independence_bounds 0) = g.1 0 := by rw [map_smul, map_zero]; exact h
  simpa using DFunLike.congr_fun (g.1.injective e) 0

theorem vanishing_coeff_disjointness {a : finsupp_zmod_p_pow p m} (h0 : a 0 = 0) (j : ℕ) : to_subspace_family (single_finsupp_probabilistic_independence_bounds 0) ⊓ span_scaled_element a j = ⊥ := by
  refine eq_bot_iff.2 fun x hx => ?_
  obtain ⟨hx₁, hx₂⟩ := Submodule.mem_inf.1 hx
  obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.1 hx₁
  obtain ⟨d, hd⟩ := Submodule.mem_span_singleton.1 hx₂
  have e := DFunLike.congr_fun hd 0
  simp [h0] at e
  simp [← e]

variable [Fact p.Prime]

theorem valuation_of_shifted_element_teichmuller_scalar_mult_coefficients {a : finsupp_zmod_p_pow p m} (h0 : a 0 = 0) (ha : is_initial_value a) {j : ℕ} (hj : j ≤ m + 1) :
    to_subspace_family (single_finsupp_probabilistic_independence_bounds 0 + (p : ZMod (p ^ (m + 1))) ^ (m + 1 - j) • a) ⊓ to_subspace_family (single_finsupp_probabilistic_independence_bounds 0) = span_scaled_element (single_finsupp_probabilistic_independence_bounds 0) (m + 1 - j) := by
  set b := (p : ZMod (p ^ (m + 1))) ^ (m + 1 - j) • a with hb
  have kill : (p : ZMod (p ^ (m + 1))) ^ j • b = 0 := by
    rw [hb, smul_smul, ← pow_add, Nat.add_sub_cancel' hj, box_submodule_divisibility.prime_pow_exceeds_modulus_is_zero le_rfl, zero_smul]
  rw [span_scaled_element, Nat.sub_sub_self hj]
  refine le_antisymm (fun x hx => ?_) ((Submodule.span_singleton_le_iff_mem _ _).2 ?_)
  · obtain ⟨hx₁, hx₂⟩ := Submodule.mem_inf.1 hx
    obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.1 hx₁
    have hcb : c • b ∈ to_subspace_family (single_finsupp_probabilistic_independence_bounds 0) ⊓ span_scaled_element a j := by
      refine Submodule.mem_inf.2 ⟨?_, Submodule.smul_mem _ c (Submodule.mem_span_singleton_self _)⟩
      have := Submodule.sub_mem _ hx₂ (Submodule.smul_mem _ c
          (Submodule.mem_span_singleton_self (single_finsupp_probabilistic_independence_bounds 0 : finsupp_zmod_p_pow p m)))
      rwa [smul_add, add_sub_cancel_left] at this
    rw [vanishing_coeff_disjointness h0, Submodule.mem_bot, hb, smul_smul] at hcb
    have hc := torsion_free_scalar_mult ha hcb
    rw [mul_comm, ← box_submodule_divisibility.prime_pow_modulus_divides_iff_zero, box_submodule_divisibility.dvd_prime_pow_mul_cancel le_rfl, Nat.sub_sub_self hj] at hc
    obtain ⟨d, rfl⟩ := hc
    rw [smul_add, mul_comm _ d, mul_smul, mul_smul, kill, _root_.smul_zero, add_zero]
    exact Submodule.smul_mem _ d (Submodule.mem_span_singleton_self _)
  · refine Submodule.mem_inf.2 ⟨?_, Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self _)⟩
    have := Submodule.smul_mem (to_subspace_family (single_finsupp_probabilistic_independence_bounds 0 + b)) ((p : ZMod (p ^ (m + 1))) ^ j)
        (Submodule.mem_span_singleton_self _)
    rwa [smul_add, kill, add_zero] at this

theorem scalar_mult_compatibility_with_map (a : finsupp_zmod_p_pow p m) (k : ℕ) :
    (witt_vector_of_poly ((p : ZMod (p ^ (m + 1))) ^ k • a)).sub_module_monotone_structure (m + 1) ((p : witt_vector_over_Zp p) ^ k • witt_vector_of_poly a) := by
  intro l
  set n := p ^ k * (a l).val with hn
  have cast : ((p : ZMod (p ^ (m + 1))) ^ k • a) l = (n : ZMod (p ^ (m + 1))) := by
    simp [hn]
  have e : (n : witt_vector_over_Zp p) = ((p ^ (m + 1) : ℕ) : witt_vector_over_Zp p) * (n / p ^ (m + 1) : ℕ) +
      (n % p ^ (m + 1) : ℕ) := by
    rw [← Nat.cast_mul, ← Nat.cast_add, Nat.div_add_mod]
  have e' : (p : witt_vector_over_Zp p) ^ k * ((a l).val : witt_vector_over_Zp p) = n := by simp [hn]
  refine ⟨-((n / p ^ (m + 1) : ℕ) : witt_vector_over_Zp p), ?_⟩
  simp only [witt_vector_of_poly, Finsupp.mapRange_apply, Finsupp.smul_apply, smul_eq_mul, cast,
      ZMod.val_natCast, e', e]
  push_cast
  ring

variable {Ω : finite_strict_complete_distance.{0} (algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p)} {κ : ℝ} {X : equivariant_zeta_structure m Ω κ}

theorem zeta_element_from_witt_vector {b : finsupp_zmod_p_pow p m} (hb : b 0 = 0) (D : ℕ) :
    X.power_2 D (map_second_component_frobenius D [(b, 1)]) = X.ζ (to_subspace_family (single_finsupp_probabilistic_independence_bounds 0 + b)) := by
  have h1 : Units.mk0 (1 : algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) one_ne_zero = 1 := Units.ext rfl
  have hr : inverse_iterate_frobenius (p := p) D 1 = 1 := map_one (iterateFrobeniusEquiv (algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) p D).symm
  simp only [map_second_component_frobenius, List.map_cons, List.map_nil, hr, equivariant_zeta_structure.power_2, equivariant_zeta_structure.prod_X_over_list, List.prod_cons,
      List.prod_nil, mul_one]
  rw [equivariant_zeta_structure.indicator_nnreal_module_map_teichmuller, dite_eq_right one_ne_zero, h1, map_one, inv_one, map_one, one_mul, mul_one,
    X.action_on_zeta_equiv _ (Or.inl (Submodule.fg_span_singleton _)), equiv_map_commute, elementary_row_equiv_apply, Finsupp.single_eq_same,
        one_smul,
    Finsupp.erase_of_notMem_support (by simpa using hb)]

theorem point_evaluation_scalar_mult (hL : p_adic_separation_and_convergence) (O : witt_vector_limit_structure X) {a : finsupp_zmod_p_pow p m} (h0 : a 0 = 0) (k : ℕ) :
    O.pt ((p : witt_vector_over_Zp p) ^ k • witt_vector_of_poly a) = X.ζ (to_subspace_family (single_finsupp_probabilistic_independence_bounds 0 + (p : ZMod (p ^ (m + 1))) ^ k • a)) := by
  set b := (p : ZMod (p ^ (m + 1))) ^ k • a with homogeneous_poly_eval_bound_galois_valuation_analytic_structure
  have hb : b 0 = 0 := by simp [homogeneous_poly_eval_bound_galois_valuation_analytic_structure, h0]
  have hw : (witt_vector_word_sum [(b, (1 : algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p))]).sub_module_monotone_structure (m + 1) ((p : witt_vector_over_Zp p) ^ k • witt_vector_of_poly a) := by
    simpa [witt_vector_word_sum] using scalar_mult_compatibility_with_map a k
  have lim := O.word [(b, 1)] _ (by simpa using hb) hw
  have const : cauchy_seq_witt_vector p (fun D => X.power_2 D (map_second_component_frobenius D [(b, 1)])) (X.ζ (to_subspace_family (single_finsupp_probabilistic_independence_bounds 0 + b))) :=
    ⟨0, .of_forall fun D => by dsimp only; rw [zeta_element_from_witt_vector hb]; exact witt_congruence_pair.Le_refl _ (zero_div _).ge⟩
  exact (hL p Ω _).2.1 _ _ lim const

end point_shift_from_sequence

open point_shift_from_sequence in
theorem point_shift_from_initial_sequence : point_shift_from_sequence := by
  intro hL p _ m Ω κ X O a j h0 ha hj
  set b := (p : ZMod (p ^ (m + 1))) ^ (m + 1 - j) • a with homogeneous_poly_eval_bound_galois_valuation_analytic_structure
  have fg : ∀ v : finsupp_zmod_p_pow p m, fg_or_eventually (to_subspace_family v) := fun v => Or.inl (Submodule.fg_span_singleton v)
  have hE : span_scaled_element (single_finsupp_probabilistic_independence_bounds 0 : finsupp_zmod_p_pow p m) (m + 1 - j) ≤ to_subspace_family (single_finsupp_probabilistic_independence_bounds 0) :=
    (Submodule.span_singleton_le_iff_mem _ _).2
        (Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self _))
  have disjoint_spans_preserved := vanishing_coeff_disjointness h0 j
  refine ⟨equivariant_zeta_structure.Over.zeta (X := X) (show condition_at_index 1 0 (span_scaled_element a j) from Or.inl
      ⟨Submodule.fg_span_singleton _, ?_⟩), ?_⟩
  · exact (Submodule.span_singleton_le_iff_mem _ _).2 (hyperbolic_fixed_point.2 (by simp [h0]))
  have hLE : span_scaled_element a j ⊓ span_scaled_element (single_finsupp_probabilistic_independence_bounds 0 : finsupp_zmod_p_pow p m) (m + 1 - j) = ⊥ :=
    eq_bot_iff.2 (disjoint_spans_preserved ▸ le_inf (inf_le_right.trans hE) inf_le_left)
  have hsup : span_scaled_element a j ⊔ span_scaled_element (single_finsupp_probabilistic_independence_bounds 0 : finsupp_zmod_p_pow p m) (m + 1 - j) ⊔ to_subspace_family (single_finsupp_probabilistic_independence_bounds 0) = to_subspace_family (single_finsupp_probabilistic_independence_bounds 0 + b) ⊔ to_subspace_family (single_finsupp_probabilistic_independence_bounds 0) := by
    rw [sup_assoc, sup_eq_right.2 hE]
    refine le_antisymm (sup_le ((Submodule.span_singleton_le_iff_mem _ _).2 ?_) le_sup_right)
      (sup_le ((Submodule.span_singleton_le_iff_mem _ _).2 ?_) le_sup_right)
    · have := Submodule.sub_mem _ (Submodule.mem_sup_left
          (Submodule.mem_span_singleton_self (single_finsupp_probabilistic_independence_bounds 0 + b)))
        (Submodule.mem_sup_right (Submodule.mem_span_singleton_self (single_finsupp_probabilistic_independence_bounds 0 : finsupp_zmod_p_pow p m)) :
          (single_finsupp_probabilistic_independence_bounds 0 : finsupp_zmod_p_pow p m) ∈ to_subspace_family (single_finsupp_probabilistic_independence_bounds 0 + b) ⊔ to_subspace_family (single_finsupp_probabilistic_independence_bounds 0))
      rwa [add_sub_cancel_left] at this
    · exact Submodule.add_mem _ (Submodule.mem_sup_right (Submodule.mem_span_singleton_self _))
        (Submodule.mem_sup_left (Submodule.mem_span_singleton_self _))
  have hinf : (span_scaled_element a j ⊔ span_scaled_element (single_finsupp_probabilistic_independence_bounds 0 : finsupp_zmod_p_pow p m) (m + 1 - j)) ⊓ to_subspace_family (single_finsupp_probabilistic_independence_bounds 0) =
      span_scaled_element (single_finsupp_probabilistic_independence_bounds 0 : finsupp_zmod_p_pow p m) (m + 1 - j) := by
    rw [sup_comm, sup_inf_assoc_of_le _ hE, inf_comm, disjoint_spans_preserved, sup_bot_eq]
  rw [X.f_is_additive.mod (span_scaled_element a j) (span_scaled_element (single_finsupp_probabilistic_independence_bounds 0 : finsupp_zmod_p_pow p m) (m + 1 - j)) (fg _) (fg _), hLE, X.f_is_additive.bot, infop_zero_right,
    X.f_is_additive.mod (span_scaled_element a j ⊔ span_scaled_element (single_finsupp_probabilistic_independence_bounds 0 : finsupp_zmod_p_pow p m) (m + 1 - j)) (to_subspace_family (single_finsupp_probabilistic_independence_bounds 0 : finsupp_zmod_p_pow p m))
        (.inl ((Submodule.fg_span_singleton _).sup (Submodule.fg_span_singleton _))) (fg _),
    point_evaluation_scalar_mult hL O h0, X.f_is_additive.mod (to_subspace_family (single_finsupp_probabilistic_independence_bounds 0 + b)) (to_subspace_family (single_finsupp_probabilistic_independence_bounds 0 : finsupp_zmod_p_pow p m)) (fg _) (fg _), hsup, hinf,
        valuation_of_shifted_element_teichmuller_scalar_mult_coefficients h0 ha hj]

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

namespace point_shift_scaling

variable {p : ℕ} [Fact p.Prime] {m : ℕ}

theorem map_commutes_with_scalar_mul (g : transfer_structure_congruence p m) (c : witt_vector_over_Zp p) (v : witt_vector_finsupp p) : apply_g_to_sum g (c • v) =
    c • apply_g_to_sum g v := by
  unfold apply_g_to_sum
  rw [Finsupp.sum_smul_index (h := fun l x => x • witt_vector_of_poly (g.1 (single_finsupp_probabilistic_independence_bounds l))) fun _ => zero_smul _ _,
      Finsupp.smul_sum]
  exact Finset.sum_congr rfl fun _ _ => mul_smul _ _ _

theorem fix_zero_implies_fix_iterated_basis (g : transfer_structure_congruence p m) (hg : g.1 (single_finsupp_probabilistic_independence_bounds 0) = single_finsupp_probabilistic_independence_bounds 0) (k : ℕ) : map_scalar_mult g (span_scaled_element (single_finsupp_probabilistic_independence_bounds 0) k) =
    span_scaled_element (single_finsupp_probabilistic_independence_bounds 0) k := by
  rw [map_commutes_with_generator, hg]

theorem action_fixes_special_element (g : transfer_structure_congruence p m) (hg : g.1 (single_finsupp_probabilistic_independence_bounds 0) = single_finsupp_probabilistic_independence_bounds 0) : map_scalar_mult g (to_subspace_family (single_finsupp_probabilistic_independence_bounds 0 : finsupp_zmod_p_pow p m)) = to_subspace_family (single_finsupp_probabilistic_independence_bounds 0) := by
  rw [to_subspace_family, map_preserves_span_module_map_teichmuller, Set.image_singleton, hg]

theorem action_preserves_group_action_compatibility {g : transfer_structure_congruence p m} (hg : g.1 (single_finsupp_probabilistic_independence_bounds 0) = single_finsupp_probabilistic_independence_bounds 0) (hh : map_scalar_mult g (hyp 1 0) = hyp 1 0) {N : cost_structure p m}
    (h : condition_at_index 1 0 N) : condition_at_index 1 0 (map_scalar_mult g N) := by
  have indicator_weighted_sum_circuit_complexity_encoding := h.map_scalar_mult g
  have hyp_eq : hyp (g * 1) 0 = hyp 1 0 := by rw [← map_of_hyp_submodule, hh]
  unfold condition_at_index at indicator_weighted_sum_circuit_complexity_encoding ⊢
  rw [hyp_eq] at indicator_weighted_sum_circuit_complexity_encoding
  simp only [probabilistic_independence_bounds.step_update, mul_one, hg] at indicator_weighted_sum_circuit_complexity_encoding
  exact indicator_weighted_sum_circuit_complexity_encoding

variable {Ω : finite_strict_complete_distance.{0} (algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p)} {κ : ℝ} {X : equivariant_zeta_structure m Ω κ}

theorem equivariant_map_commutes_with_action (g : transfer_structure_congruence p m) {M : finite_strict_complete_distance.{0} (algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p)} {Φ : Ω.tomatroid_structure_entropy_decomposition_determinant_2.Hom M.tomatroid_structure_entropy_decomposition_determinant_2} (h : finite_strict_complete_distance.preserves_length Φ)
    (x : Ω.F) :
    map_field_element h (X.a g • x) = map_field_element ((X.act.hom_is_group_hom g).comp h) x :=
  step_function_structure_entropy_decomposition_determinant.ext (funext fun _ => rfl)

theorem action_preserves_over_set {g : transfer_structure_congruence p m} (hg : g.1 (single_finsupp_probabilistic_independence_bounds 0) = single_finsupp_probabilistic_independence_bounds 0) (hh : map_scalar_mult g (hyp 1 0) = hyp 1 0) {y : Ω.F}
    (hy : X.Over {N | condition_at_index 1 0 N} y) : X.Over {N | condition_at_index 1 0 N} (X.a g • y) := fun M Φ h n hn => by
  rw [equivariant_map_commutes_with_action]
  refine hy M _ _ n fun N hN => ?_
  rw [← equivariant_map_commutes_with_action, X.action_on_zeta_equiv g (condition_at_index.implies_module_map_teichmuller_3 hN)]
  exact hn _ (action_preserves_group_action_compatibility hg hh hN)

end point_shift_scaling

open point_shift_scaling in
theorem witt_vector_addition_is_group_hom : point_shift_scaling := by
  intro p _ m Ω κ X O g v j y boolean_component_weight hg hh hy
  obtain ⟨line_condition, law⟩ := hy
  refine ⟨action_preserves_over_set hg hh line_condition, ?_⟩
  have off : ((p : witt_vector_over_Zp p) ^ (m + 1 - j) • v) 0 = 0 := by
    rw [Finsupp.smul_apply, boolean_component_weight, _root_.smul_zero]
  have zeta_eval_triple := X.action_on_zeta_equiv g (.inl (component_is_fg (single_finsupp_probabilistic_independence_bounds 0) (m + 1 - j)))
  have root_in_subfield := X.action_on_zeta_equiv g (.inl (Submodule.fg_span_singleton (single_finsupp_probabilistic_independence_bounds 0 : finsupp_zmod_p_pow p m)))
  rw [fix_zero_implies_fix_iterated_basis g hg] at zeta_eval_triple
  rw [action_fixes_special_element g hg] at root_in_subfield
  rw [← map_commutes_with_scalar_mul, ← O.move g _ off hg hh, ← zeta_eval_triple, ← root_in_subfield, ← val_preserving_equiv_subgroup.smul_sup_2, ← val_preserving_equiv_subgroup.smul_sup_2,
      ← val_preserving_equiv_subgroup.smul_sup_2, law]

end bounded_height_framework.algebraic_number_theory_minkowski.full_conditions_bundle.main_theorems_and_valuation_conditions

end

end

section

open Filter
noncomputable section
namespace bounded_height_framework.algebraic_number_theory_minkowski.full_conditions_bundle.main_theorems_and_valuation_conditions
open entropy_decomposition_determinant entropy_decomposition_determinant.measure_minkowski_constructions normed_smul_metric_space entropy_decomposition_determinant.module_map_teichmuller bounded_height_framework.algebraic_number_theory_minkowski
open entropy_decomposition_determinant.probabilistic_independence_bounds (algebraic_closure_zmod_p_probabilistic_independence_bounds_2 finsupp_zmod_p_pow transfer_structure_congruence single_finsupp_probabilistic_independence_bounds)

variable {p : ℕ} [Fact p.Prime] {m : ℕ} {Ω : finite_strict_complete_distance.{0} (algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p)} {κ : ℝ} {X : equivariant_zeta_structure m Ω κ}

private theorem scalar_update_commute (c s : witt_vector_over_Zp p) (v : witt_vector_finsupp p) (a : ℕ) :
    (c • v).update a (s * (c • v) a) = c • v.update a (s * v a) := by
  ext l
  rcases eq_or_ne l a with rfl | h
  · simp [mul_left_comm]
  · simp [Finsupp.update_apply, h]

private theorem zeta_of_fg_module {a : ℕ} (ha : a ≠ 0) {N : cost_structure p m} (hN : N.FG) (h : N ≤ to_subspace_family (single_finsupp_probabilistic_independence_bounds 0)) :
    (X.coordinate_cell a).good_matrix_predicate (X.ζ N) := by
  have of_level_set_bound := lattice_absorption_coefficients.finsupp_single_bound (N := N) (N' := ⊥) (a := a)
    (h.trans (lattice_absorption_coefficients.cross_coefficient_bound 1 (Ne.symm ha))) bot_le 1
  rw [sup_bot_eq] at of_level_set_bound
  exact X.single_index_compatible_with_zeta (.inl hN) of_level_set_bound

private theorem over_set_preserved_under_tor_action {a : ℕ} (ha : a ≠ 0) (D : ℕ) (r : (algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p)ˣ) {y : Ω.F}
    (hy : X.Over {N | condition_at_index 1 0 N} y) :
    X.Over {N | condition_at_index 1 0 N} (units_to_order_iso ((X.coordinate_cell a).tor p D r) • y) := by
  refine equivariant_zeta_structure.Over.stdBasis_2 ?_ hy
  rw [filtration_pair.tor_coe]
  refine equivariant_zeta_structure.unit_over_predicate.over_of_apply ?_ ?_ _
  · rw [X.coordinate_cell_up_is_zeta]
    exact equivariant_zeta_structure.Over.zeta (lattice_absorption_coefficients.orthogonality_condition_lattice_absorption_coefficients ha).1
  · rw [X.single_index_downward_eq_zeta]
    exact equivariant_zeta_structure.Over.zeta (lattice_absorption_coefficients.orthogonality_condition_lattice_absorption_coefficients ha).2

theorem witt_vector_multiplication_is_group_hom : teichmuller_update_preserves_congruence := by
  intro lim cancel h_cancel p _ m Ω κ X O a t v j y ha cons_le_sum_pairs hj ⟨hy, infimum_related_value⟩
  have hk : m + 1 - j ≤ m + 1 := Nat.sub_le _ _
  have h_units_action_eq : ∀ D, units_to_order_iso ((X.coordinate_cell a).tor p D (inverse_iterate_frobenius_units_algebraic_number_theory_minkowski_3 D t)) • X.ζ (span_scaled_element (single_finsupp_probabilistic_independence_bounds 0) (m + 1 - j)) =
      X.ζ (span_scaled_element (single_finsupp_probabilistic_independence_bounds 0) (m + 1 - j)) := fun D =>
    torus_twist_zeta.tor_scalar_acts_trivially (zeta_of_fg_module ha (component_is_fg _ _) (lattice_absorption_coefficients.coeff_bounded_by_max _ _)) D _
  have fixing_group : ∀ D, units_to_order_iso ((X.coordinate_cell a).tor p D (inverse_iterate_frobenius_units_algebraic_number_theory_minkowski_3 D t)) • X.ζ (to_subspace_family (single_finsupp_probabilistic_independence_bounds 0)) = X.ζ (to_subspace_family (single_finsupp_probabilistic_independence_bounds 0)) :=
      fun D =>
    torus_twist_zeta.tor_scalar_acts_trivially (zeta_of_fg_module ha (Submodule.fg_span_singleton _) le_rfl) D _
  have indicator_weighted_sum_circuit_complexity_encoding : ∀ D, (units_to_order_iso ((X.coordinate_cell a).tor p D (inverse_iterate_frobenius_units_algebraic_number_theory_minkowski_3 D t)) • y ⊞₂ X.ζ (span_scaled_element (single_finsupp_probabilistic_independence_bounds 0) (m + 1 - j))) ⊞₂
      X.ζ (to_subspace_family (single_finsupp_probabilistic_independence_bounds 0)) =
      units_to_order_iso ((X.coordinate_cell a).tor p D (inverse_iterate_frobenius_units_algebraic_number_theory_minkowski_3 D t)) • O.pt ((p : witt_vector_over_Zp p) ^ (m + 1 - j) • v) ⊞₂ X.ζ
          (to_subspace_family (single_finsupp_probabilistic_independence_bounds 0)) := by
    intro D
    calc _ = units_to_order_iso ((X.coordinate_cell a).tor p D (inverse_iterate_frobenius_units_algebraic_number_theory_minkowski_3 D t)) •
          ((y ⊞₂ X.ζ (span_scaled_element (single_finsupp_probabilistic_independence_bounds 0) (m + 1 - j))) ⊞₂ X.ζ (to_subspace_family (single_finsupp_probabilistic_independence_bounds 0))) := by
          rw [val_preserving_equiv_subgroup.smul_sup_2, val_preserving_equiv_subgroup.smul_sup_2, h_units_action_eq, fixing_group]
      _ = _ := by rw [infimum_related_value, val_preserving_equiv_subgroup.smul_sup_2, fixing_group]
  have h0 : ((p : witt_vector_over_Zp p) ^ (m + 1 - j) • v) 0 = 0 := by simp [cons_le_sum_pairs]
  obtain ⟨c, hc⟩ := O.normalized_weyl_element a t _ ha h0
  rw [scalar_update_commute] at hc
  have eventual_property_implies_finite_dim_extension : ∀ᶠ D in atTop, witt_congruence_pair ((units_to_order_iso ((X.coordinate_cell a).tor p D (inverse_iterate_frobenius_units_algebraic_number_theory_minkowski_3 D t)) • y ⊞₂ X.ζ
      (span_scaled_element (single_finsupp_probabilistic_independence_bounds 0) (m + 1 - j))) ⊞₂
      X.ζ (to_subspace_family (single_finsupp_probabilistic_independence_bounds 0))) (O.pt ((p : witt_vector_over_Zp p) ^ (m + 1 - j) • v.update a
          (WittVector.teichmuller p (t : algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) * v a)) ⊞₂
      X.ζ (to_subspace_family (single_finsupp_probabilistic_independence_bounds 0))) (|c| / (p : ℝ) ^ D) := hc.mono fun D hD => by
    rw [indicator_weighted_sum_circuit_complexity_encoding]
    refine (hD.box (witt_congruence_pair.Le_refl _ le_rfl)).mono ?_
    rw [add_zero]
    exact div_le_div_of_nonneg_right (le_abs_self c) (pow_nonneg (Nat.cast_nonneg p) D)
  obtain ⟨D₀, h_eventually_2⟩ := eventually_atTop.1 eventual_property_implies_finite_dim_extension
  have cauchy_schwarz_pos_def : ∃ c : ℝ, ∀ᶠ D in atTop, ∀ D' ≥ D,
      witt_congruence_pair (units_to_order_iso ((X.coordinate_cell a).tor p D (inverse_iterate_frobenius_units_algebraic_number_theory_minkowski_3 D t)) • y)
      (units_to_order_iso ((X.coordinate_cell a).tor p D' (inverse_iterate_frobenius_units_algebraic_number_theory_minkowski_3 D' t)) • y) (c / (p : ℝ) ^ D) := by
    refine ⟨2 * |c|, eventually_atTop.2 ⟨D₀, fun D hD D' hD' => ?_⟩⟩
    refine cancel p m Ω κ X _ _ (m + 1 - j) _ hk (over_set_preserved_under_tor_action ha D _ hy) (over_set_preserved_under_tor_action ha D' _ hy) ?_
    refine ((h_eventually_2 D hD).trans (h_eventually_2 D' (hD.trans hD')).symm).mono ?_
    have one : (1 : ℝ) ≤ p := by exact_mod_cast (Fact.out : p.Prime).one_lt.le
    have le : |c| / (p : ℝ) ^ D' ≤ |c| / (p : ℝ) ^ D :=
      div_le_div_of_nonneg_left (abs_nonneg c) (pow_pos (by linarith) D) (pow_le_pow_right₀ one hD')
    rw [mul_div_assoc]
    linarith
  obtain ⟨y', hy'⟩ := (lim p Ω _).1 cauchy_schwarz_pos_def
  refine ⟨y', ⟨h_cancel p m Ω κ X _ _ y' (fun D => over_set_preserved_under_tor_action ha D _ hy) hy', ?_⟩, hy'⟩
  obtain ⟨c', hc'⟩ := hy'
  refine (lim p Ω _).2.1 _ _ ⟨c', hc'.mono fun D hD => ?_⟩ ⟨|c|, eventual_property_implies_finite_dim_extension⟩
  simpa using (hD.box (witt_congruence_pair.Le_refl (X.ζ (span_scaled_element (single_finsupp_probabilistic_independence_bounds 0) (m + 1 - j))) le_rfl)).box
      (witt_congruence_pair.Le_refl (X.ζ (to_subspace_family (single_finsupp_probabilistic_independence_bounds 0))) le_rfl)

end bounded_height_framework.algebraic_number_theory_minkowski.full_conditions_bundle.main_theorems_and_valuation_conditions

end

end

noncomputable section
namespace bounded_height_framework.algebraic_number_theory_minkowski.full_conditions_bundle.main_theorems_and_valuation_conditions
open entropy_decomposition_determinant entropy_decomposition_determinant.measure_minkowski_constructions normed_smul_metric_space entropy_decomposition_determinant.module_map_teichmuller bounded_height_framework.algebraic_number_theory_minkowski
open entropy_decomposition_determinant.probabilistic_independence_bounds (algebraic_closure_zmod_p_probabilistic_independence_bounds_2 finsupp_zmod_p_pow transfer_structure_congruence single_finsupp_probabilistic_independence_bounds)

namespace group_action_fixes_zeta

variable {p m : ℕ}

theorem fixes_basis_implies_fixes_finsupp {g : transfer_structure_congruence p m} {i : ℕ} {a : finsupp_zmod_p_pow p m} (h0 : a 0 = 0) (hi : a i = 0)
    (hg : permutation_action_condition g i) :
    g.1 a = a := by
  conv_lhs => rw [← Finsupp.sum_single a]
  rw [map_finsuppSum]
  conv_rhs => rw [← Finsupp.sum_single a]
  refine Finsupp.sum_congr fun l hl => ?_
  have h_last_bound : l ≠ 0 := fun e => Finsupp.mem_support_iff.1 hl (e ▸ h0)
  have hli : l ≠ i := fun e => Finsupp.mem_support_iff.1 hl (e ▸ hi)
  have hs : Finsupp.single l (a l) = a l • single_finsupp_probabilistic_independence_bounds (p := p) (j := m) l := by simp [single_finsupp_probabilistic_independence_bounds]
  rw [hs, map_smul, hg l, Equiv.swap_apply_of_ne_of_ne h_last_bound hli]

theorem map_commutes_with_generator {g : transfer_structure_congruence p m} {i : ℕ} {a : finsupp_zmod_p_pow p m} (h0 : a 0 = 0) (hi : a i = 0) (hg : permutation_action_condition g i)
    (j : ℕ) :
    map_scalar_mult g (span_scaled_element a j) = span_scaled_element a j := by
  rw [map_scalar_mult, span_scaled_element, Submodule.map_span, Set.image_singleton, LinearEquiv.coe_coe, map_smul,
      fixes_basis_implies_fixes_finsupp h0 hi hg]

end group_action_fixes_zeta

theorem statement_witt_vector_advanced_properties : group_action_fixes_zeta := by
  intro p _ m Ω κ X g i a j h0 hi hg
  rw [X.action_on_zeta_equiv g (Or.inl (component_is_fg a j)), group_action_fixes_zeta.map_commutes_with_generator h0 hi hg]

end bounded_height_framework.algebraic_number_theory_minkowski.full_conditions_bundle.main_theorems_and_valuation_conditions

end

noncomputable section
namespace bounded_height_framework.algebraic_number_theory_minkowski.full_conditions_bundle.main_theorems_and_valuation_conditions
open entropy_decomposition_determinant entropy_decomposition_determinant.module_map_teichmuller
open entropy_decomposition_determinant.probabilistic_independence_bounds (finsupp_zmod_p_pow transfer_structure_congruence single_finsupp_probabilistic_independence_bounds)

variable {p m : ℕ}

private lemma single_k_in_hyperplane_l {k l : ℕ} (exists_compatible_beta : k ≠ l) : (single_finsupp_probabilistic_independence_bounds k : finsupp_zmod_p_pow p m) ∈ hyp (1 : transfer_structure_congruence p m) l :=
  Submodule.subset_span ⟨k, Set.mem_compl_singleton_iff.2 exists_compatible_beta, rfl⟩

private lemma hyp_element_vanishes_at_index {l : ℕ} {x : finsupp_zmod_p_pow p m} (hx : x ∈ hyp (1 : transfer_structure_congruence p m) l) :
    x l = 0 := by
  have hle : hyp (1 : transfer_structure_congruence p m) l ≤ LinearMap.ker (Finsupp.lapply l) := by
    refine Submodule.span_le.2 ?_
    rintro _ ⟨k, hk, rfl⟩
    have exists_compatible_beta : k ≠ l := Set.mem_compl_singleton_iff.1 hk
    simp [entropy_decomposition_determinant.probabilistic_independence_bounds.step_update, single_finsupp_probabilistic_independence_bounds, exists_compatible_beta]
  simpa using hle hx

private lemma transvection_maps_single_to_swapped_single {s : transfer_structure_congruence p m} {i : ℕ} (hs : permutation_action_condition s i) (k : ℕ)
    (c : ZMod (p ^ (m + 1))) :
    s.1 (Finsupp.single k c) = Finsupp.single (Equiv.swap 0 i k) c := by
  have hk : (Finsupp.single k c : finsupp_zmod_p_pow p m) = c • single_finsupp_probabilistic_independence_bounds k := by simp [single_finsupp_probabilistic_independence_bounds]
  rw [hk, map_smul, hs k]
  simp [single_finsupp_probabilistic_independence_bounds]

private lemma transvection_fixes_vanishing_element {s : transfer_structure_congruence p m} {i : ℕ} (hs : permutation_action_condition s i) {x : finsupp_zmod_p_pow p m}
    (h0 : x 0 = 0)
    (hi : x i = 0) : s.1 x = x := by
  conv_lhs => rw [← Finsupp.sum_single x]
  rw [Finsupp.sum, map_sum]
  conv_rhs => rw [← Finsupp.sum_single x]
  refine Finset.sum_congr rfl fun k hk => ?_
  have transition_matrix_existence : k ≠ 0 := by rintro rfl; exact (Finsupp.mem_support_iff.1 hk) h0
  have hki : k ≠ i := by rintro rfl; exact (Finsupp.mem_support_iff.1 hk) hi
  rw [transvection_maps_single_to_swapped_single hs, Equiv.swap_apply_of_ne_of_ne transition_matrix_existence hki]

private lemma transvection_commutes_with_group_on_basis {g s : transfer_structure_congruence p m} {i : ℕ} (hs : permutation_action_condition s i) (hg0 : g.1 (single_finsupp_probabilistic_independence_bounds 0) = single_finsupp_probabilistic_independence_bounds 0)
    (hgi : g.1 (single_finsupp_probabilistic_independence_bounds i) = single_finsupp_probabilistic_independence_bounds i) (height_bound_with_discriminant_height_and_lattice_definitions : map_scalar_mult g (hyp 1 0) = hyp 1 0) (hhi : map_scalar_mult g (hyp 1 i) = hyp 1 i)
    (k : ℕ) :
    s.1 (g.1 (single_finsupp_probabilistic_independence_bounds k)) = g.1 (s.1 (single_finsupp_probabilistic_independence_bounds k)) := by
  by_cases transition_matrix_existence : k = 0
  · subst transition_matrix_existence
    rw [hg0, hs 0, Equiv.swap_apply_left, hgi]
  by_cases hki : k = i
  · subst hki
    rw [hgi, hs k, Equiv.swap_apply_right, hg0]
  have h_in_hyp : g.1 (single_finsupp_probabilistic_independence_bounds k) ∈ hyp (1 : transfer_structure_congruence p m) 0 := by
    rw [← height_bound_with_discriminant_height_and_lattice_definitions]; exact Submodule.mem_map_of_mem (single_k_in_hyperplane_l transition_matrix_existence)
  have h_in_hyp_image : g.1 (single_finsupp_probabilistic_independence_bounds k) ∈ hyp (1 : transfer_structure_congruence p m) i := by
    rw [← hhi]; exact Submodule.mem_map_of_mem (single_k_in_hyperplane_l hki)
  rw [transvection_fixes_vanishing_element hs (hyp_element_vanishes_at_index h_in_hyp)
      (hyp_element_vanishes_at_index h_in_hyp_image), hs k,
    Equiv.swap_apply_of_ne_of_ne transition_matrix_existence hki]

theorem instance_witt_vector_advanced_properties_2 : centralizer_commutation_witt_vector_advanced_properties_3 := by
  intro p _ m g s i hs hg0 hgi height_bound_with_discriminant_height_and_lattice_definitions hhi
  refine Subtype.ext (LinearEquiv.toLinearMap_injective (Finsupp.lhom_ext fun k c => ?_))
  have hk : (Finsupp.single k c : finsupp_zmod_p_pow p m) = c • single_finsupp_probabilistic_independence_bounds k := by simp [single_finsupp_probabilistic_independence_bounds]
  simp only [Subgroup.coe_mul, LinearEquiv.coe_toLinearMap, LinearEquiv.mul_apply, hk, map_smul]
  rw [transvection_commutes_with_group_on_basis hs hg0 hgi height_bound_with_discriminant_height_and_lattice_definitions hhi k]

end bounded_height_framework.algebraic_number_theory_minkowski.full_conditions_bundle.main_theorems_and_valuation_conditions

end
