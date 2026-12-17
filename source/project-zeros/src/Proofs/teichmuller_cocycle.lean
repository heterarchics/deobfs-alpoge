module

public import Proofs.witt_vector_shift
public import Proofs.hyperplane_complement
public import Proofs.teichmuller_lift_properties
public import Proofs.normed_lattice_inner_product
public import Proofs.cotorsion_add_identities
public import Proofs.asymptotic_relation_properties
public import Proofs.telescoped_product_tor_units
public import Proofs.matroid_filtration_valuation
public import Proofs.measurable_function_basics
public import Proofs.level_set_submodule
public import Proofs.step_function_symmetry
public import Proofs.finitely_generated_submodule
public import Proofs.zmod_digit_extraction

@[expose] public section

open Filter
open scoped NNReal BigOperators
noncomputable section
namespace spectral_character_approximation.witt_vector_p_adic_framework.witt_vector_fundamentals.main_theorems_and_valuation_conditions
open entropy_decomposition_determinant entropy_decomposition_determinant.measure_minkowski_constructions normed_smul_metric_space entropy_decomposition_determinant.module_map_teichmuller spectral_character_approximation.witt_vector_p_adic_framework
open entropy_decomposition_determinant.probabilistic_independence_bounds (algebraic_closure_zmod_p_probabilistic_independence_bounds_3 finsupp_zmod_p_pow transfer_structure_congruence single_finsupp_probabilistic_independence_bounds alg_closure_zmod_p_probabilistic_independence_bounds dense_data_structure Core)

namespace teichmuller_cocycle_properties

variable {p m : ℕ} [Fact p.Prime]

open Classical in
def teichmuller_cocycle {M : finite_strict_complete_distance.{0} (algebraic_closure_zmod_p_probabilistic_independence_bounds_3 p)} (L : finsupp_zmod_p_pow p m → filtration_pair M) (D : ℕ) : finsupp_zmod_p_pow p m → List (finsupp_zmod_p_pow p m × algebraic_closure_zmod_p_probabilistic_independence_bounds_3 p) → (weighted_family M)ˣ
  | _, [] => 1
  | v, l :: u => if h : l.2 = 0 then teichmuller_cocycle L D v u else
      ((L v).tor p D (Units.mk0 _ h))⁻¹ * (L (v + l.1)).tor p D (Units.mk0 _ h) * teichmuller_cocycle L D (v + l.1) u

variable {Ω : finite_strict_complete_distance.{0} (algebraic_closure_zmod_p_probabilistic_independence_bounds_3 p)} {κ : ℝ} (X : equivariant_zeta_structure m Ω κ)

theorem teichmuller_cocycle_agrees (D : ℕ) (v : finsupp_zmod_p_pow p m) (u : List (finsupp_zmod_p_pow p m × algebraic_closure_zmod_p_probabilistic_independence_bounds_3 p)) : X.min_gap_nnreal D v u = teichmuller_cocycle X.step_function_neg_half D v u := by
  induction u generalizing v with
  | nil => rfl
  | cons l u ih => simp only [equivariant_zeta_structure.min_gap_nnreal, teichmuller_cocycle, ih]

theorem teichmuller_cocycle_naturality {M M' : finite_strict_complete_distance.{0} (algebraic_closure_zmod_p_probabilistic_independence_bounds_3 p)} {Φ : M.tomatroid_structure_entropy_decomposition_determinant_4.Hom M'.tomatroid_structure_entropy_decomposition_determinant_4} (hΦ : finite_strict_complete_distance.preserves_length Φ) (L : finsupp_zmod_p_pow p m → filtration_pair M)
    (D : ℕ) (v : finsupp_zmod_p_pow p m) (u : List (finsupp_zmod_p_pow p m × algebraic_closure_zmod_p_probabilistic_independence_bounds_3 p)) :
    Units.map (hom_induces_alg_endo_subalgebra_map Φ).toMonoidHom (teichmuller_cocycle L D v u) = teichmuller_cocycle (fun w => filtration_pair.map hΦ (L w)) D v u := by
  induction u generalizing v with
  | nil => exact map_one _
  | cons l u ih =>
    simp only [teichmuller_cocycle]
    split_ifs
    · exact ih v
    · rw [map_mul, map_mul, map_inv, filtration_pair.tor_map_naturality, filtration_pair.tor_map_naturality, ih]

theorem teichmuller_cocycle_change_of_lattice {M : finite_strict_complete_distance.{0} (algebraic_closure_zmod_p_probabilistic_independence_bounds_3 p)} (L L' : finsupp_zmod_p_pow p m → filtration_pair M) (g : transfer_structure_congruence p m) (P : AddSubmonoid (finsupp_zmod_p_pow p m))
    (hL : ∀ w ∈ P, L w = L' (g.1 w)) (D : ℕ) (u : List (finsupp_zmod_p_pow p m × algebraic_closure_zmod_p_probabilistic_independence_bounds_3 p)) (hu : ∀ l ∈ u, l.1 ∈ P) :
    ∀ v ∈ P, teichmuller_cocycle L D v u = teichmuller_cocycle L' D (g.1 v) (u.map fun l => (g.1 l.1, l.2)) := by
  induction u with
  | nil => intro v _; rfl
  | cons l u ih =>
    intro v boolean_component_weight
    have ih := ih fun l hl => hu l (List.mem_cons_of_mem _ hl)
    have hl := add_mem boolean_component_weight (hu l List.mem_cons_self)
    simp only [List.map_cons, teichmuller_cocycle]
    split_ifs
    · exact ih v boolean_component_weight
    · rw [hL v boolean_component_weight, hL _ hl, ih _ hl, map_add]

theorem sum_list_commutes_with_lattice_map (g : transfer_structure_congruence p m) (u : List (finsupp_zmod_p_pow p m × algebraic_closure_zmod_p_probabilistic_independence_bounds_3 p)) : step_integral (u.map fun l => (g.1 l.1, l.2)) = g.1 (step_integral u) := by
  rw [step_integral, step_integral, map_list_sum, List.map_map, List.map_map]
  refine congrArg _ (List.map_congr_left fun l _ => ?_)
  by_cases h : l.2 = 0 <;> simp [h]

theorem sum_list_in_submonoid {P : AddSubmonoid (finsupp_zmod_p_pow p m)} {u : List (finsupp_zmod_p_pow p m × algebraic_closure_zmod_p_probabilistic_independence_bounds_3 p)} (h : ∀ l ∈ u, l.1 ∈ P) : step_integral u ∈ P := by
  refine list_sum_mem fun x hx => ?_
  obtain ⟨l, hl, rfl⟩ := List.mem_map.1 hx
  split_ifs
  exacts [zero_mem _, h l hl]

theorem eq_smul_up_at_zero (D : ℕ) (u : List (finsupp_zmod_p_pow p m × algebraic_closure_zmod_p_probabilistic_independence_bounds_3 p)) : X.power_2 D u = units_to_order_iso_sub (X.min_gap_nnreal D 0 u) • (X.step_function_neg_half (step_integral u)).up := by
  have h := X.a_smul_eq_smul_up D 0 u
  rwa [unit_from_truncation_zero, map_one, one_smul, zero_add] at h

theorem teichmuller_factorization_naturality {M : finite_strict_complete_distance.{0} (algebraic_closure_zmod_p_probabilistic_independence_bounds_3 p)} {Φ : Ω.tomatroid_structure_entropy_decomposition_determinant_4.Hom M.tomatroid_structure_entropy_decomposition_determinant_4} (hΦ : finite_strict_complete_distance.preserves_length Φ) (D : ℕ)
    (u : List (finsupp_zmod_p_pow p m × algebraic_closure_zmod_p_probabilistic_independence_bounds_3 p)) :
    transported_element hΦ (X.power_2 D u) = units_to_order_iso_sub (teichmuller_cocycle (fun w => filtration_pair.map hΦ (X.step_function_neg_half w)) D 0 u) • (filtration_pair.map hΦ (X.step_function_neg_half (step_integral u))).up := by
  rw [eq_smul_up_at_zero, map_field_element_smul_units, teichmuller_cocycle_agrees, teichmuller_cocycle_naturality]
  rfl

theorem action_compatibility_with_homomorphism {M : finite_strict_complete_distance.{0} (algebraic_closure_zmod_p_probabilistic_independence_bounds_3 p)} {Φ : Ω.tomatroid_structure_entropy_decomposition_determinant_4.Hom M.tomatroid_structure_entropy_decomposition_determinant_4} (hΦ : finite_strict_complete_distance.preserves_length Φ) (g : transfer_structure_congruence p m) (x : Ω.F) :
    transported_element hΦ (X.a g • x) = transported_element ((X.act.hom_is_group_hom g).comp hΦ) x :=
  step_function_structure_entropy_decomposition_determinant.ext (funext fun _ => rfl)

theorem composition_evaluation_order {M M' M'' : finite_strict_complete_distance.{0} (algebraic_closure_zmod_p_probabilistic_independence_bounds_3 p)} {Φ : M.tomatroid_structure_entropy_decomposition_determinant_4.Hom M'.tomatroid_structure_entropy_decomposition_determinant_4} {Ψ : M'.tomatroid_structure_entropy_decomposition_determinant_4.Hom M''.tomatroid_structure_entropy_decomposition_determinant_4}
    (hΦ : finite_strict_complete_distance.preserves_length Φ) (hΨ : finite_strict_complete_distance.preserves_length Ψ) (x : M.F) : transported_element (hΦ.comp hΨ) x = transported_element hΨ (transported_element hΦ x) :=
  step_function_structure_entropy_decomposition_determinant.ext (funext fun _ => rfl)

omit [Fact p.Prime] in
theorem shift_fixes_vanishing_vector {s : transfer_structure_congruence p m} {i : ℕ} (hs : permutation_action_condition s i) {w : finsupp_zmod_p_pow p m} (h0 : w 0 = 0) (hi : w i = 0) :
    s.1 w = w := by
  conv_lhs => rw [← Finsupp.sum_single w]
  conv_rhs => rw [← Finsupp.sum_single w]
  simp only [Finsupp.sum, map_sum]
  refine Finset.sum_congr rfl fun l hl => ?_
  have hw := Finsupp.mem_support_iff.1 hl
  have h_last_bound_3 : l ≠ 0 := by rintro rfl; exact hw h0
  have hli : l ≠ i := by rintro rfl; exact hw hi
  have e := hs l
  rw [Equiv.swap_apply_of_ne_of_ne h_last_bound_3 hli] at e
  rw [← Finsupp.smul_single_one, map_smul]
  exact congrArg _ e

theorem shift_maps_unit_vector {s : transfer_structure_congruence p m} {i : ℕ} (hs : permutation_action_condition s i) : cyclic_permutation s (hyp 1 0) = hyp 1 i := by
  rw [map_hyp_mul, mul_one, hyp, hyp]
  congr 1
  ext v
  constructor
  · rintro ⟨l, hl, rfl⟩
    refine ⟨Equiv.swap 0 i l, fun e => hl ?_, (hs l).symm⟩
    exact (Equiv.swap_apply_eq_iff.1 e).trans (Equiv.swap_apply_right 0 i)
  · rintro ⟨l, hl, rfl⟩
    refine ⟨Equiv.swap 0 i l, fun e => hl ?_, ?_⟩
    · exact (Equiv.swap_apply_eq_iff.1 e).trans (Equiv.swap_apply_left 0 i)
    · change s.1 (single_finsupp_probabilistic_independence_bounds _) = single_finsupp_probabilistic_independence_bounds l
      rw [hs, Equiv.swap_apply_self]

theorem action_comp_evaluation {M : finite_strict_complete_distance.{0} (algebraic_closure_zmod_p_probabilistic_independence_bounds_3 p)} {φ : Ω.tomatroid_structure_entropy_decomposition_determinant_4.Hom M.tomatroid_structure_entropy_decomposition_determinant_4} (hφ : finite_strict_complete_distance.preserves_length φ) (z : cost_structure p m → M.F)
    (hz : ∀ N, fg_or_eventually N → transported_element hφ (X.ζ N) = z N) {s : transfer_structure_congruence p m} {i : ℕ} (hs : permutation_action_condition s i) {w : finsupp_zmod_p_pow p m}
    (h0 : w 0 = 0) (hi : w i = 0) :
    transported_element ((X.act.hom_is_group_hom s).comp hφ) (X.step_function_neg_half w).up = z (q0_pow_2b_minus_1 (single_finsupp_probabilistic_independence_bounds i + w)) ∧
      transported_element ((X.act.hom_is_group_hom s).comp hφ) (X.step_function_neg_half w).eval_composed_with_w_nonzero = z (hyp 1 i) := by
  constructor
  · change transported_element _ (X.ζ (q0_pow_2b_minus_1 (single_finsupp_probabilistic_independence_bounds 0 + w.erase 0))) = _
    rw [← action_compatibility_with_homomorphism, X.zeta_mul_action s (.inl (Submodule.fg_span_singleton _)), map_span_eq_span_image, Set.image_singleton, map_add,
      Finsupp.erase_of_notMem_support (by simpa using h0), shift_fixes_vanishing_vector hs h0 hi, hs, Equiv.swap_apply_left]
    exact hz _ (.inl (Submodule.fg_span_singleton _))
  · change transported_element _ (X.ζ (hyp 1 0)) = _
    rw [← action_compatibility_with_homomorphism, X.zeta_mul_action s (.inr (co_ideal_hyperplane_decomposition.hyp_one_is_principal 0)), shift_maps_unit_vector hs]
    exact hz _ (.inr (co_ideal_hyperplane_decomposition.hyp_one_is_principal i))

omit [Fact p.Prime] in
theorem embed_additivity (ι : ℕ ↪ ℕ) (a b : finsupp_zmod_p_pow p m) : teichmuller_rep_eval ι (a + b) = teichmuller_rep_eval ι a + teichmuller_rep_eval ι b := by
  funext ω
  simp [teichmuller_rep_eval, probabilistic_independence_bounds.submodule_x, Finsupp.sum_add_index', add_mul]

def vanishing_submonoid (h : exists_renaming_subgroup) (g : transfer_structure_congruence p m) (ι : ℕ ↪ ℕ) (i : ℕ) : AddSubmonoid (finsupp_zmod_p_pow p m) where
  carrier := {w | w 0 = 0 ∧ w i = 0 ∧ g.1 w 0 = 0 ∧ g.1 w i = 0 ∧ loc_action h (teichmuller_rep_eval ι w) = teichmuller_rep_eval ι (g.1 w)}
  add_mem' := by
    rintro a b ⟨a0, independent_x, independent_pair_cond, h_independent, ha⟩ ⟨index_three, bi, c_pow_ne_zero, h_bi, hb⟩
    refine ⟨by simp [a0, index_three], by simp [independent_x, bi], by simp [independent_pair_cond, c_pow_ne_zero], by simp [h_independent, h_bi], ?_⟩
    rw [map_add, embed_additivity, embed_additivity, ← ha, ← hb]
    rfl
  zero_mem' := by
    refine ⟨rfl, rfl, by simp, by simp, ?_⟩
    simp only [map_zero]
    funext ω
    simp [teichmuller_rep_eval, probabilistic_independence_bounds.submodule_x]

end teichmuller_cocycle_properties

open teichmuller_cocycle_properties in
theorem equivariant_action_on_monomials_membership : teichmuller_cocycle_properties := by
  intro h_intro_var_19 w_hypothesis_2 p _ _ W _ D S U lam m hU hUI intro_hypothesis ι Ω κ X φ hφ h_special_eigenvector_2 h g s i E u hs kernel_preservation_bounded_height_polynomials_and_eigenform_exi hu explicit_5x5_matrix hfix
  let K := (X.act.hom_is_group_hom s).comp hφ
  have hu' : ∀ l ∈ u, l.1 ∈ vanishing_submonoid h g ι i := hu
  have hL : ∀ w ∈ vanishing_submonoid h g ι i, filtration_pair.map (K.comp (W.log_bound_invariant h)) (X.step_function_neg_half w) = filtration_pair.map K (X.step_function_neg_half (g.1 w)) := by
    rintro w ⟨h0, hi, hg0, hgi, boolean_component_weight⟩
    obtain ⟨up, eval_composed_with_w_nonzero⟩ := action_comp_evaluation X hφ _ h_special_eigenvector_2 hs h0 hi
    obtain ⟨up', h_single_index⟩ := action_comp_evaluation X hφ _ h_special_eigenvector_2 hs hg0 hgi
    refine filtration_pair.ext ?_ ?_
    · change transported_element (K.comp (W.log_bound_invariant h)) (X.step_function_neg_half w).up = transported_element K (X.step_function_neg_half (g.1 w)).up
      rw [composition_evaluation_order K (W.log_bound_invariant h), up, up']
      have e := w_hypothesis_2 p W D S U lam m hU hUI intro_hypothesis ι h (single_finsupp_probabilistic_independence_bounds i + w) (single_finsupp_probabilistic_independence_bounds i + g.1 w) (m + 1)
        (unit_digit_implies_property (l := i) (by simp [hi])) (unit_digit_implies_property (l := i) (by simp [hgi])) le_rfl
        (by rw [embed_additivity, embed_additivity, ← boolean_component_weight]; exact congrArg (· + loc_action h (teichmuller_rep_eval ι w)) explicit_5x5_matrix)
      rwa [span_scaled_succ_eq_span, span_scaled_succ_eq_span] at e
    · change transported_element (K.comp (W.log_bound_invariant h)) (X.step_function_neg_half w).eval_composed_with_w_nonzero = transported_element K (X.step_function_neg_half (g.1 w)).eval_composed_with_w_nonzero
      rw [composition_evaluation_order K (W.log_bound_invariant h), eval_composed_with_w_nonzero, h_single_index]
      exact hfix _ (h_intro_var_19 p W D S U lam m ι i hU hUI intro_hypothesis).2
  rw [action_compatibility_with_homomorphism, action_compatibility_with_homomorphism, show h • transported_element K (X.power_2 E u) = transported_element (K.comp (W.log_bound_invariant h)) (X.power_2 E u) from
    step_function_structure_entropy_decomposition_determinant.ext (funext fun _ => rfl), teichmuller_factorization_naturality, teichmuller_factorization_naturality, teichmuller_cocycle_change_of_lattice _ (fun w => filtration_pair.map K (X.step_function_neg_half w)) g _ hL E u hu' 0
    (zero_mem _), map_zero,
    sum_list_commutes_with_lattice_map, hL _ (sum_list_in_submonoid hu')]

end spectral_character_approximation.witt_vector_p_adic_framework.witt_vector_fundamentals.main_theorems_and_valuation_conditions
