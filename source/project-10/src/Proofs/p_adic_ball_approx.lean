module

public import Proofs.p_adic_series_valuation

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace entropy_decomposition_determinant.probabilistic_independence_bounds.filtration_tag_submodule
open normed_smul_metric_space katet_metric_space Module
variable {p : ℕ} [Fact p.Prime] {W : alg_closure_zmod_p_probabilistic_independence_bounds p} {j : ℕ}

theorem p_adic_ball_monotone {d d' : ℕ} (h : d ≤ d') : supported_submodule_probabilistic_independence_bounds_2 p d ≤ supported_submodule_probabilistic_independence_bounds_2 p d' :=
  Finsupp.supported_mono (Finset.coe_subset.2 (Finset.range_mono h))
theorem mem_p_adic_ball_iff_support {d : ℕ} {v : finsupp_zmod_p p} : v ∈ supported_submodule_probabilistic_independence_bounds_2 p d ↔ v.support ⊆ Finset.range d :=
  (Finsupp.mem_supported _ _).trans Finset.coe_subset
theorem basis_element_in_ball {i d : ℕ} (h : i < d) : e p i ∈ supported_submodule_probabilistic_independence_bounds_2 p d :=
  Finsupp.single_mem_supported _ _ (by simpa using h)
theorem eventually_in_p_adic_balls (v : finsupp_zmod_p p) : ∀ᶠ d in atTop, v ∈ supported_submodule_probabilistic_independence_bounds_2 p d :=
  (eventually_gt_atTop (v.support.sup id)).mono fun _ hd => mem_p_adic_ball_iff_support.2 fun _ hi =>
    Finset.mem_range.2 ((Finset.le_sup (f := id) hi).trans_lt hd)
instance finite_module_of_truncated_finsupp (d : ℕ) : Module.Finite (ZMod p) (supported_submodule_probabilistic_independence_bounds_2 p d) := by
  rw [supported_submodule_probabilistic_independence_bounds_2, Finsupp.supported_eq_span_single]
  exact .span_of_finite _ ((Finset.finite_toSet _).image _)
theorem submodule_join_ker_eq_top {d : ℕ} {term_index_type : Submodule (ZMod p) (finsupp_zmod_p p)} (hB : term_index_type ≤ supported_submodule_probabilistic_independence_bounds_2 p d) {φ : monic_homogeneous_degree_condition p} {v : finsupp_zmod_p p}
    (boolean_component_weight : v ∈ term_index_type) (hφ : φ v ≠ 0) : term_index_type ⊔ LinearMap.ker φ ⊓ supported_submodule_probabilistic_independence_bounds_2 p d = supported_submodule_probabilistic_independence_bounds_2 p d := by
  refine le_antisymm (sup_le hB inf_le_right) fun w hw => ?_
  have hc : (φ w / φ v) • v ∈ term_index_type := term_index_type.smul_mem _ boolean_component_weight
  refine Submodule.mem_sup.2 ⟨_, hc, w - (φ w / φ v) • v, ⟨?_, sub_mem hw (hB hc)⟩, add_sub_cancel _ _⟩
  simp [hφ]
def submodule_distance_sq (term_index_type h_cartan_matrix : Submodule (ZMod p) (finsupp_zmod_p p)) : ℝ :=
  (finrank (ZMod p) term_index_type + finrank (ZMod p) h_cartan_matrix - 2 * finrank (ZMod p) (term_index_type ⊓ h_cartan_matrix : Submodule (ZMod p) (finsupp_zmod_p p))) *
    Real.log p

abbrev is_approx_condition (j d : ℕ) (u : W.M.F) : Prop := stabilizer_of_fixed_point (coordinate_projection_probabilistic_independence_bounds (variable_set_upto_n (p ^ (j + 1)) even_embedding d)) u
theorem is_approx_condition.mono {d d' : ℕ} {u : W.M.F} (h : is_approx_condition j d u) (hd : d ≤ d') : is_approx_condition j d' u :=
  stabilizer_of_fixed_point.mono h fun _ _ e => funext fun n => congrFun e ⟨n.1, Finset.image_subset_image (Finset.range_mono hd) n.2⟩
theorem is_approx_condition.box {d : ℕ} {u u' : W.M.F} (h : is_approx_condition j d u) (h' : is_approx_condition j d u') : is_approx_condition j d (u ⊞₂ u') :=
  (config_range_nonempty_closed _).1.box _ h _ h'
omit [Fact p.Prime] in
theorem indep_of_construction (d : ℕ) : Indep (lift_to_zmod_p_pow (single_finsupp_probabilistic_independence_bounds d : finsupp_zmod_p_pow p j)) (coordinate_projection_probabilistic_independence_bounds (variable_set_upto_n (p ^ (j + 1)) even_embedding d)) := by
  refine indep_of_disjoint_supports_probabilistic_independence_bounds (I := {index_shift_fn (p ^ (j + 1)) (even_embedding d)}) (I' := variable_set_upto_n (p ^ (j + 1)) even_embedding d) ?_ ?_ ?_
  · intro ω ω' e
    simp only [lift_to_zmod_p_pow, single_finsupp_probabilistic_independence_bounds, eval_single_basis, single_entry_row]
    rw [e _ (by simp)]
  · exact fun ω ω' e => funext fun n => e n n.2
  · refine Finset.disjoint_singleton_left.2 fun hd => ?_
    obtain ⟨i, hi, e⟩ := Finset.mem_image.1 hd
    exact (Finset.mem_range.1 hi).ne (even_embedding.injective (congrArg Prod.snd e))
theorem nonzero_on_basis (d : ℕ) : reduce_mod_p_probabilistic_independence_bounds_2 (single_finsupp_probabilistic_independence_bounds d : finsupp_zmod_p_pow p j) ≠ 0 := fun e =>
  (is_unit_iff_digit_zero_ne_zero (p := p) (n := j) 1).1 isUnit_one (by simpa [reduce_mod_p_probabilistic_independence_bounds_2] using DFunLike.congr_fun e d)

variable [W.IsDense] {D : dense_data_structure W} {η l : ℝ} (h : sieve_parameter_conditions p η l) {G : modular_function_space W j} (hG : good_function_structure_probabilistic_independence_bounds D η l j G)
  {term_index_type h_cartan_matrix : Submodule (ZMod p) (finsupp_zmod_p p)} {d₀ d : ℕ}
include h hG
theorem approx_condition_holds_for_construction (hB : term_index_type ≤ supported_submodule_probabilistic_independence_bounds_2 p d) : is_approx_condition j d (choose_good_lift G term_index_type d) := (properties_triple h hG hB).2.1
private theorem up_property (d : ℕ) : is_nonpositive_on_special_set (G.up (j + 1) (lift_to_zmod_p_pow (single_finsupp_probabilistic_independence_bounds d))) ∧ stabilizer_of_fixed_point (lift_to_zmod_p_pow (single_finsupp_probabilistic_independence_bounds d : finsupp_zmod_p_pow p j)) (G.up (j + 1) (lift_to_zmod_p_pow (single_finsupp_probabilistic_independence_bounds d))) :=
  have Z_equiv := (hG.G_up_n_properties h j.le_succ).1
  ⟨Z_equiv.phi_satisfies_property _ (nonzero_a_gives_independent (nonzero_on_basis d)), Z_equiv.eqv.holds_operator_norm_indicator_properties (nonzero_a_gives_independent (nonzero_on_basis d))⟩

theorem approx_stability_under_depth (hB : term_index_type ≤ supported_submodule_probabilistic_independence_bounds_2 p d₀) {u : W.M.F} (hu : is_approx_condition j d₀ u) (hd : d₀ ≤ d) :
    inner_product_form (choose_good_lift G term_index_type d) u = inner_product_form (choose_good_lift G term_index_type d₀) u := by
  induction d, hd using Nat.le_induction with
  | base => rfl
  | succ d hd ih =>
    have hB' := hB.trans (p_adic_ball_monotone hd)
    have hN := up_property h hG d
    have := (pythagorean_independent_families (indep_of_construction d) hN.1 (x' := 0) (fun q _ => (inner_zero_right_normed_cone_structure_2 q).le) (by simpa using hN.1) hN.2
      (config_range_nonempty_closed _).1.zero (approx_condition_holds_for_construction h hG hB') (hu.mono hd)).2.1
    rw [succ_decomposition_probabilistic_independence_bounds h hG hB', add2_comm, ← ih]
    simpa using this

theorem equality_preservation_under_depth (hB : term_index_type ≤ supported_submodule_probabilistic_independence_bounds_2 p d₀) (hB' : h_cartan_matrix ≤ supported_submodule_probabilistic_independence_bounds_2 p d₀) {u u' : W.M.F} (hu : is_approx_condition j d₀ u) (hu' : is_approx_condition j d₀ u')
    (e : choose_good_lift G term_index_type d₀ ⊞₂ u = choose_good_lift G h_cartan_matrix d₀ ⊞₂ u') (hd : d₀ ≤ d) : choose_good_lift G term_index_type d ⊞₂ u = choose_good_lift G h_cartan_matrix d ⊞₂ u' := by
  induction d, hd using Nat.le_induction with
  | base => exact e
  | succ d hd ih =>
    have hN := up_property h hG d
    have step : ∀ {term_index_type : Submodule (ZMod p) (finsupp_zmod_p p)} {u : W.M.F}, term_index_type ≤ supported_submodule_probabilistic_independence_bounds_2 p d₀ → is_approx_condition j d₀ u →
        choose_good_lift G term_index_type (d + 1) ⊞₂ u = G.up (j + 1) (lift_to_zmod_p_pow (single_finsupp_probabilistic_independence_bounds d)) ⊞₂ (choose_good_lift G term_index_type d ⊞₂ u) := fun hB hu => by
      have hB := hB.trans (p_adic_ball_monotone hd)
      rw [succ_decomposition_probabilistic_independence_bounds h hG hB, (isometry_and_assoc_independent (indep_of_construction d) hN.1 hN.2 (approx_condition_holds_for_construction h hG hB) (hu.mono hd)).2,
        add2_comm (choose_good_lift G _ d)]
    rw [step hB hu, step hB' hu', ih]

theorem distance_formula_evaluation_maps_and_complement_decomposition (hB : term_index_type ≤ supported_submodule_probabilistic_independence_bounds_2 p d) (hB' : h_cartan_matrix ≤ supported_submodule_probabilistic_independence_bounds_2 p d) : dist (choose_good_lift G term_index_type d) (choose_good_lift G h_cartan_matrix d) = √(submodule_distance_sq term_index_type h_cartan_matrix) := by
  rw [← Real.sqrt_sq (dist_nonneg (x := choose_good_lift G term_index_type d)), dist_sq_formula_geodesic_square_embedding, ← dist_self_eq_norm_sq, ← dist_self_eq_norm_sq, (pair_formula_and_meet_join h hG hB hB).1,
    (pair_formula_and_meet_join h hG hB' hB').1, (pair_formula_and_meet_join h hG hB hB').1, inf_idem, inf_idem, submodule_distance_sq]
  congr 1
  ring
omit [W.IsDense] h hG in
theorem distance_sq_nonneg (hB : term_index_type ≤ supported_submodule_probabilistic_independence_bounds_2 p d) (hB' : h_cartan_matrix ≤ supported_submodule_probabilistic_independence_bounds_2 p d) : 0 ≤ submodule_distance_sq term_index_type h_cartan_matrix := by
  have : Module.Finite (ZMod p) term_index_type := Submodule.finiteDimensional_of_le hB
  have : Module.Finite (ZMod p) h_cartan_matrix := Submodule.finiteDimensional_of_le hB'
  have h₁ : (finrank (ZMod p) (term_index_type ⊓ h_cartan_matrix : Submodule (ZMod p) (finsupp_zmod_p p)) : ℝ) ≤ finrank (ZMod p) term_index_type :=
    Nat.cast_le.2 (Submodule.finrank_mono inf_le_left)
  have h₂ : (finrank (ZMod p) (term_index_type ⊓ h_cartan_matrix : Submodule (ZMod p) (finsupp_zmod_p p)) : ℝ) ≤ finrank (ZMod p) h_cartan_matrix :=
    Nat.cast_le.2 (Submodule.finrank_mono inf_le_right)
  exact mul_nonneg (by linarith) (Real.log_natCast_nonneg p)

theorem evaluation_of_single_construction (hB : term_index_type ≤ supported_submodule_probabilistic_independence_bounds_2 p d₀) (hd : d₀ ≤ d) : inner_product_form (mf_truncation G d) (choose_good_lift G term_index_type d₀) = d₀ * (j * eval_option_pl_u η) := by
  rw [← bot_eq_x h hG, approx_stability_under_depth h hG bot_le (approx_condition_holds_for_construction h hG hB) hd, (pair_formula_and_meet_join h hG bot_le hB).1]
  simp
theorem evaluation_additive_evaluation_maps_and_complement_decomposition (hB : term_index_type ≤ supported_submodule_probabilistic_independence_bounds_2 p d₀) (hB' : h_cartan_matrix ≤ supported_submodule_probabilistic_independence_bounds_2 p d₀) (hd : d₀ ≤ d) :
    inner_product_form (mf_truncation G d) (choose_good_lift G term_index_type d₀ ⊞₂ choose_good_lift G h_cartan_matrix d₀) = inner_product_form (mf_truncation G d) (choose_good_lift G term_index_type d₀) + inner_product_form (mf_truncation G d) (choose_good_lift G h_cartan_matrix d₀) := by
  rw [evaluation_of_single_construction h hG hB hd, evaluation_of_single_construction h hG hB' hd, ← bot_eq_x h hG,
    approx_stability_under_depth h hG bot_le ((approx_condition_holds_for_construction h hG hB).box (approx_condition_holds_for_construction h hG hB')) hd, bot_eq_x h hG, weight_function_additive_on_join h hG hB hB',
    evaluation_of_single_construction h hG hB le_rfl, evaluation_of_single_construction h hG hB' le_rfl]
theorem filter_decomposition_additivity (hB : term_index_type ≤ supported_submodule_probabilistic_independence_bounds_2 p d₀) (hB' : h_cartan_matrix ≤ supported_submodule_probabilistic_independence_bounds_2 p d₀) (and_subspace_intersection_trivial : term_index_type ⊓ h_cartan_matrix = ⊥) (hd : d₀ ≤ d) :
    choose_good_lift G term_index_type d ⊞₂ choose_good_lift G h_cartan_matrix d₀ = choose_good_lift G (term_index_type ⊔ h_cartan_matrix) d₀ ⊞₂ mf_truncation G d ∧
    inner_product_form (mf_truncation G d) (choose_good_lift G term_index_type d ⊞₂ choose_good_lift G h_cartan_matrix d₀) = inner_product_form (mf_truncation G d) (choose_good_lift G term_index_type d) + inner_product_form (mf_truncation G d) (choose_good_lift G h_cartan_matrix d₀) := by
  have hS := sup_le hB hB'
  have e : choose_good_lift G term_index_type d ⊞₂ choose_good_lift G h_cartan_matrix d₀ = mf_truncation G d ⊞₂ choose_good_lift G (term_index_type ⊔ h_cartan_matrix) d₀ := by
    rw [← bot_eq_x h hG]
    exact equality_preservation_under_depth h hG hB bot_le (approx_condition_holds_for_construction h hG hB') (approx_condition_holds_for_construction h hG hS)
      (by rw [(pair_formula_and_meet_join h hG hB hB').2, and_subspace_intersection_trivial, add2_comm]) hd
  have self : ∀ x w : W.M.F, inner_product_form x (x ⊞₂ w) = inner_product_form x x + inner_product_form x w := fun x w => by
    rw [inner_product_form, dist_self_add_eq_norm, norm_add_sq_x, dist_self_eq_norm_sq]; ring
  refine ⟨e.trans (add2_comm _ _), ?_⟩
  rw [e, self, evaluation_of_single_construction h hG hS hd, evaluation_of_single_construction h hG hB' hd, evaluation_of_single_construction h hG (hB.trans (p_adic_ball_monotone hd)) le_rfl]
  nth_rw 2 [← bot_eq_x h hG]
  rw [evaluation_of_single_construction h hG bot_le le_rfl]

omit [Fact p.Prime] h hG in
theorem one_subfield_membership_stabilized (d : ℕ) : eventually_stabilizing_equiv.stabilized_up_to_n (1 : transfer_structure_congruence p j) d :=
  ⟨fun _ _ => rfl, fun _ hl => Finsupp.support_single_subset.trans (by simpa using hl)⟩
theorem unit_join_with_correction_vanishes (d₀ : ℕ) : diagonal_plus_convolution_lift D η l (1 : transfer_structure_congruence p j) d₀ ⊞₂ canonical_lift G d₀ = 0 :=
  (add2_comm _ _).trans (main_construction_properties_probabilistic_independence_bounds_2 h hG (one_subfield_membership_stabilized d₀)).1
theorem dual_Y_covers_X_f (hB : term_index_type ≤ supported_submodule_probabilistic_independence_bounds_2 p d₀) (hd : d₀ ≤ d) :
    step_function_structure_entropy_decomposition_determinant.is_orthogonal_all_levels (canonical_lift G d₀) (diagonal_plus_convolution_lift D η l (1 : transfer_structure_congruence p j) d₀) (choose_good_lift G term_index_type d) := (main_construction_properties_probabilistic_independence_bounds_2 h hG (one_subfield_membership_stabilized d₀)).2.2.2.1 term_index_type d hB hd
theorem z_f_independent_of_x_f (hB : term_index_type ≤ supported_submodule_probabilistic_independence_bounds_2 p d₀) (hd : d₀ ≤ d) : normed_smul_metric_space.sieve_parameter_conditions (diagonal_plus_convolution_lift D η l (1 : transfer_structure_congruence p j) d₀) (canonical_lift G d₀) (choose_good_lift G term_index_type d) :=
  normed_smul_metric_space.sieve_parameter_conditions.symm (((main_construction_properties_probabilistic_independence_bounds_2 h hG (one_subfield_membership_stabilized d₀)).1.step_decomposition_iff _).1 (dual_Y_covers_X_f h hG hB hd))
theorem measure_additivity_with_correction (hB : term_index_type ≤ supported_submodule_probabilistic_independence_bounds_2 p d₀) (hB' : h_cartan_matrix ≤ supported_submodule_probabilistic_independence_bounds_2 p d₀) (hd : d₀ ≤ d) :
    inner_product_form (choose_good_lift G term_index_type d) (choose_good_lift G h_cartan_matrix d₀ ⊞₂ diagonal_plus_convolution_lift D η l (1 : transfer_structure_congruence p j) d₀) =
      inner_product_form (choose_good_lift G term_index_type d) (choose_good_lift G h_cartan_matrix d₀) + inner_product_form (choose_good_lift G term_index_type d) (diagonal_plus_convolution_lift D η l (1 : transfer_structure_congruence p j) d₀) :=
  normed_smul_metric_space.sieve_parameter_conditions.inner_add_le_right (unit_join_with_correction_vanishes h hG d₀) (z_f_independent_of_x_f h hG hB' le_rfl) (z_f_independent_of_x_f h hG hB hd)
theorem measure_vanishes_under_ordering (hB : term_index_type ≤ h_cartan_matrix) (hB' : h_cartan_matrix ≤ supported_submodule_probabilistic_independence_bounds_2 p d₀) (hd : d₀ ≤ d) :
    inner_product_form (choose_good_lift G term_index_type d) (choose_good_lift G h_cartan_matrix d₀ ⊞₂ diagonal_plus_convolution_lift D η l (1 : transfer_structure_congruence p j) d₀) = 0 := by
  have hA := hB.trans hB'
  have par : _ + _ = (0 : ℝ) := z_f_independent_of_x_f h hG hA hd
  rw [canonical_lift, approx_stability_under_depth h hG hA (approx_condition_holds_for_construction h hG le_rfl) hd, (pair_formula_and_meet_join h hG hA le_rfl).1, inf_eq_left.2 hA] at par
  rw [measure_additivity_with_correction h hG hA hB' hd, approx_stability_under_depth h hG hA (approx_condition_holds_for_construction h hG hB') hd, (pair_formula_and_meet_join h hG hA hB').1, inf_eq_left.2 hB,
    add_comm, par]

end entropy_decomposition_determinant.probabilistic_independence_bounds.filtration_tag_submodule
