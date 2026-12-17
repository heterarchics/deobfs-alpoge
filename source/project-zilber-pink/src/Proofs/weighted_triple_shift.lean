module

public import Proofs.probabilistic_independence_bounds_9
public import Proofs.onepoint_probabilistic_bounds
public import Proofs.group_action_independence

namespace entropy_decomposition_determinant.structure_equiv_lift.entropy_decomposition_determinant.probabilistic_independence_bounds.weighted_triple_approximation
export _root_.entropy_decomposition_determinant.probabilistic_independence_bounds.weighted_triple_approximation (entropy_threshold_condition independent_free_convolution_associativity add_right_lipschitz_sieve_projection_bounds group_action_projection_contraction exists_shift_fixing_independent exists_simultaneous_shift_two)
export _root_.entropy_decomposition_determinant.probabilistic_independence_bounds.weighted_triple_approximation (predicate_closed_under_addition_sieve_projection_bounds holds_for_shifted measurable_smul_closed add_subadditive_norm le_variance_entropy_bound conditional_expectation_is_contraction)
export _root_.entropy_decomposition_determinant.probabilistic_independence_bounds.weighted_triple_approximation (indep_mixture_marginalization stabilizer_preserves_compatible)
end entropy_decomposition_determinant.structure_equiv_lift.entropy_decomposition_determinant.probabilistic_independence_bounds.weighted_triple_approximation
namespace entropy_decomposition_determinant.structure_equiv_lift.entropy_decomposition_determinant.probabilistic_independence_bounds
export _root_.entropy_decomposition_determinant.probabilistic_independence_bounds (indep_box_projection_eq fixed_set_of_cocycle_nonempty_closed flow_near_additivity_bound flow_preserves_measurability flow_is_contraction integer_module_rank_bound)
export _root_.entropy_decomposition_determinant.probabilistic_independence_bounds (flow_commutes_with_group_action_probabilistic_independence_bounds_3 proj_onto_set barycenter_eq_of_equivalent projection_commutes_with_addition)
end entropy_decomposition_determinant.structure_equiv_lift.entropy_decomposition_determinant.probabilistic_independence_bounds
namespace entropy_decomposition_determinant.structure_equiv_lift.entropy_decomposition_determinant.probabilistic_independence_bounds.proper_analytic_action_data
export _root_.entropy_decomposition_determinant.probabilistic_independence_bounds.proper_analytic_action_data (H)
end entropy_decomposition_determinant.structure_equiv_lift.entropy_decomposition_determinant.probabilistic_independence_bounds.proper_analytic_action_data
namespace entropy_decomposition_determinant.structure_equiv_lift
end entropy_decomposition_determinant.structure_equiv_lift
open entropy_decomposition_determinant.structure_equiv_lift

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace entropy_decomposition_determinant.structure_equiv_lift.entropy_decomposition_determinant.probabilistic_independence_bounds
open _root_.entropy_decomposition_determinant _root_.entropy_decomposition_determinant.probabilistic_independence_bounds
open normed_smul_metric_space katet_metric_space sieve_projection_bounds

variable {p : ℕ} [Fact p.Prime] {W : alg_closure_zmod_p_probabilistic_independence_bounds p} {Γ Δ : Type}

namespace weighted_triple_approximation
open _root_.entropy_decomposition_determinant.probabilistic_independence_bounds.weighted_triple_approximation
section good_family_preservation
variable {m : ℕ} [NeZero m] {E₁ E₂ : saturation_set → ZMod m}

omit [NeZero m] in
theorem scaled_difference_preserves_property {Z : saturation_set → Δ} (h₁ : measurable_wrt E₁ Z) (h₂ : measurable_wrt E₂ Z) (s : ℤ) :
    measurable_wrt (height_inv_real_le_two E₁ E₂ s) Z := by
  intro ω ω' h
  simp only [height_inv_real_le_two, h₁ ω ω' h, h₂ ω ω' h]

theorem uniformity_scaled_pair (h : proper_analytic_action_data (pair_height_add E₁ E₂)) (s : ℤ) : proper_analytic_action_data (pair_height_add (height_inv_real_le_two E₁ E₂ s) E₂) := by
  let e : ZMod m × ZMod m ≃ ZMod m × ZMod m :=
    { toFun := fun a => (a.1 + (s : ZMod m) * a.2, a.2)
      invFun := fun a => (a.1 - (s : ZMod m) * a.2, a.2)
      left_inv := fun a => by simp
      right_inv := fun a => by simp }
  exact independent_family_measure.equiv_preserves_valid_config h e

omit [NeZero m] in
theorem shift_preserves_independence_weighted_triple_approximation_3 {Z : saturation_set → Δ} (h : Indep (pair_height_add E₁ E₂) Z) (s : ℤ) :
    Indep (pair_height_add (height_inv_real_le_two E₁ E₂ s) E₂) Z :=
  h.mono (indep_pair_transitivity (scaled_difference_preserves_property (array_satisfies_property_with_shift _ _) (Z_satisfies_property_with_shift _ _) s) (Z_satisfies_property_with_shift _ _)) (Z_independent_of_itself Z)

omit [NeZero m] in
theorem shift_additive_decomposition_weighted_triple_approximation_3 (V₁ V₂ : saturation_set → ZMod m) (s : ℤ) : height_inv_real_le_two (fun ω => E₁ ω + V₁ ω) (fun ω => E₂ ω + V₂ ω) s =
    fun ω => height_inv_real_le_two E₁ E₂ s ω + height_inv_real_le_two V₁ V₂ s ω := by
  funext ω
  simp only [height_inv_real_le_two]
  ring

omit [NeZero m] in
theorem shift_commutes_with_group_action (g : equiv_relabeling_as_monodromy_matrix) (s : ℤ) : loc_action g (height_inv_real_le_two E₁ E₂ s) = height_inv_real_le_two (loc_action g E₁) (loc_action g E₂) s := rfl

end good_family_preservation

abbrev weighted_triple_map_definition (θ : ℝ≥0) (y : Fin 3 → W.M.F) : W.M.F := predicate_monotone_in_radius_v2 W θ (one_point_weighted_sum_probabilistic_independence_bounds p (fun v => (degree_triple v : ℤ)) y 6)
variable [W.IsDense] (hp : 7 ≤ p)
include hp
theorem scaled_family_satisfies_condition {Z : saturation_set → Γ} (one_point_weighted_sum_probabilistic_independence_bounds : Loc Z) {y : Fin 3 → W.M.F} (hy : ∀ v, stabilizer_of_coloring Z (y v)) (θ : ℝ≥0) :
    stabilizer_of_coloring Z (weighted_triple_map_definition θ y) :=
  flow_preserves_measurability one_point_weighted_sum_probabilistic_independence_bounds (weighted_sum_preserves_independence (coefficients_injective_mod_p hp) hy 6) θ

theorem scaled_family_group_equivariance {Z : saturation_set → Γ} (one_point_weighted_sum_probabilistic_independence_bounds : Loc Z) {y : Fin 3 → W.M.F} (hy : ∀ v, stabilizer_of_coloring Z (y v))
    (θ : ℝ≥0) (g : equiv_relabeling_as_monodromy_matrix) : g • weighted_triple_map_definition θ y = weighted_triple_map_definition θ fun v => g • y v := by
  rw [weighted_triple_map_definition, flow_commutes_with_group_action_probabilistic_independence_bounds_3 g ((weighted_sum_preserves_independence (coefficients_injective_mod_p hp) hy 6).coloring_stabilizer_with_local_implies_exists_coloring_stabilizer one_point_weighted_sum_probabilistic_independence_bounds), weighted_sum_commutes_with_group_action (coefficients_injective_mod_p hp)]

theorem scaled_family_lipschitz_bound {Z : saturation_set → Γ} {Z' : saturation_set → Δ} (one_point_weighted_sum_probabilistic_independence_bounds : Loc Z) (hZ' : Loc Z') {y y' : Fin 3 → W.M.F}
    (hy : ∀ v, stabilizer_of_coloring Z (y v)) (hy' : ∀ v, stabilizer_of_coloring Z' (y' v)) (θ : ℝ≥0) :
    dist (weighted_triple_map_definition θ y) (weighted_triple_map_definition θ y') ≤ ∑ v, dist (y v) (y' v) :=
  (flow_is_contraction ((weighted_sum_preserves_independence (coefficients_injective_mod_p hp) hy 6).coloring_stabilizer_with_local_implies_exists_coloring_stabilizer one_point_weighted_sum_probabilistic_independence_bounds) ((weighted_sum_preserves_independence (coefficients_injective_mod_p hp) hy' 6).coloring_stabilizer_with_local_implies_exists_coloring_stabilizer hZ')
    θ).trans (lipschitz_bound_probabilistic_independence_bounds p (coefficients_injective_mod_p hp) y y' 6)

theorem scaled_family_group_displacement_bound {Z : saturation_set → Γ} (one_point_weighted_sum_probabilistic_independence_bounds : Loc Z) {y : Fin 3 → W.M.F} (hy : ∀ v, stabilizer_of_coloring Z (y v))
    (θ : ℝ≥0) (g : equiv_relabeling_as_monodromy_matrix) : dist (g • weighted_triple_map_definition θ y) (weighted_triple_map_definition θ y) ≤ ∑ v, dist (g • y v) (y v) := by
  rw [scaled_family_group_equivariance hp one_point_weighted_sum_probabilistic_independence_bounds hy]
  exact scaled_family_lipschitz_bound hp (one_point_weighted_sum_probabilistic_independence_bounds.loc_action g) one_point_weighted_sum_probabilistic_independence_bounds (fun v => (hy v).smul g) hy θ

omit hp [W.IsDense] in
theorem tower_component_properties [NeZero p] {n : ℕ} {lam η : ℝ} {T : flat_sequence W n lam η} {j : ℕ} (hj : j < n)
    {r : (saturation_set → ZMod (p ^ n)) → W.M.F} (hr : r = T.f j ∨ r = T.G (j + 1)) :
    eqv_and_measurable_structure r ∧ Le r (gamma_condition W) := by
  rcases hr with rfl | rfl
  exacts [⟨T.transform_G_has_property j hj, T.f_eval_valuation_le_one j hj⟩, ⟨T.G_satisfies_property (j + 1) hj, T.G_monotone_in_A (j + 1) hj⟩]

end weighted_triple_approximation
open weighted_triple_approximation

variable [NeZero p] [W.IsDense] {n : ℕ} {lam η : ℝ} {T : flat_sequence W n lam η}
theorem scaling_iff_under_over (hp : 7 ≤ p) {j : ℕ} (hj : j < n) {r : (saturation_set → ZMod (p ^ n)) → W.M.F}
    (hr : r = T.f j ∨ r = T.G (j + 1)) {E₁ E₂ : saturation_set → ZMod (p ^ n)} (hE : proper_analytic_action_data (pair_height_add E₁ E₂))
    {Z : saturation_set → Δ} (hi : Indep (pair_height_add E₁ E₂) Z) {y : Fin 3 → W.M.F} (hy : ∀ v, stabilizer_of_coloring Z (y v)) (σ : equiv_relabeling_as_monodromy_matrix)
    {δ : ℝ} :
    let x := fun v : Fin 3 => lam.toNNReal • r (height_inv_real_le_two E₁ E₂ (degree_triple v)) ⊞₂ lam.toNNReal • T.G j E₂
    let Y_sum_component := predicate_monotone_in_radius_v2 W (epsilon_bound_probabilistic_independence_bounds η lam) (one_point_weighted_sum_probabilistic_independence_bounds p (fun v => (degree_triple v : ℤ)) y 6)
    let Φ := T.q j (height_inv_real_le_two E₁ E₂ 6) ⊞₂ epsilon_bound_v2 η lam • T.G j E₂
    ∑ v, dist (σ • (x v ⊞₂ y v)) (x v ⊞₂ y v) ≤ δ → dist (σ • (Φ ⊞₂ Y_sum_component)) (Φ ⊞₂ Y_sum_component) ≤
      δ + 2 * √(2 * (∑ v, p_adic_norm_formula (x v) + epsilon_bound_probabilistic_independence_bounds η lam * √(H (pair_height_add E₁ E₂))) * p_adic_norm_formula (proj_onto_set Y_sum_component)) := by
  intro x Y_sum_component Φ hδ
  obtain ⟨hN, h_k_g_snd, hsplit⟩ := T.prime_ge7_tower_bound j hj r hr E₁ E₂ hE
  have hinj := coefficients_injective_mod_p hp
  have hG := T.G_satisfies_property j hj.le
  have fx : ∀ v, stabilizer_of_coloring (pair_height_add E₁ E₂) (x v) := fun v =>
    predicate_closed_under_addition_sieve_projection_bounds (measurable_smul_closed (((tower_component_properties hj hr).1.eqv.span_implies (indep_pair_iff_probabilistic_independence_bounds_3.1 (uniformity_scaled_pair hE _)).1).mono
      (scaled_difference_preserves_property (array_satisfies_property_with_shift _ _) (Z_satisfies_property_with_shift _ _) _)) _)
      (measurable_smul_closed ((hG.eqv.span_implies (indep_pair_iff_probabilistic_independence_bounds_3.1 hE).2.1).mono (Z_satisfies_property_with_shift _ _)) _)
  have triple_y_one_one_y_inv := weighted_sum_preserves_independence hinj fx 6
  have successor_x := weighted_sum_preserves_independence hinj hy 6
  set w := one_point_weighted_sum_probabilistic_independence_bounds p (fun v => (degree_triple v : ℤ)) x 6 ⊞₂ one_point_weighted_sum_probabilistic_independence_bounds p (fun v => (degree_triple v : ℤ)) y 6 with hw
  have twist_map : stabilizer_of_coloring (pair_height_add (pair_height_add E₁ E₂) Z) w :=
    predicate_closed_under_addition_sieve_projection_bounds (triple_y_one_one_y_inv.mono (array_satisfies_property_with_shift _ _)) (successor_x.mono (Z_satisfies_property_with_shift _ _))
  have hloc := hi.1.pair_height_add hi.2.1
  obtain ⟨h_inv_pow6_lower, double_submodule_via_product, iterate_six_unfold⟩ := indep_pair_iff_probabilistic_independence_bounds_3.1 (uniformity_scaled_pair hE 6)
  have hΦ : is_nonpositive_on_special_set Φ := (indep_box_projection_eq iterate_six_unfold ((T.h_eqv_measurable j hj).valid_implies_well_formed _ h_inv_pow6_lower) ((T.h_eqv_measurable j hj).eqv.span_implies h_inv_pow6_lower)
    (measurable_smul_closed (hG.eqv.span_implies double_submodule_via_product) _)).2 ((hG.valid_implies_well_formed _ double_submodule_via_product).smul _)
  have hcb := flow_near_additivity_bound hE hi triple_y_one_one_y_inv successor_x (epsilon_bound_probabilistic_independence_bounds η lam) hN (h_k_g_snd ▸ hΦ)
  rw [h_k_g_snd] at hcb
  have hε := (le_abs_self _).trans (Real.abs_le_sqrt (hcb.trans (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left (add_le_add (bound_probabilistic_independence_bounds p hinj x 6) le_rfl) zero_le_two)
    (norm_nonneg_normed_cone_structure_3 _))))
  set matrix_to_complex := predicate_monotone_in_radius_v2 W (epsilon_bound_probabilistic_independence_bounds η lam) w with h_aeval_eq_submodule
  have hσ : dist (σ • matrix_to_complex) matrix_to_complex ≤ δ := by
    rw [h_aeval_eq_submodule, flow_commutes_with_group_action_probabilistic_independence_bounds_3 σ (twist_map.coloring_stabilizer_with_local_implies_exists_coloring_stabilizer hloc)]
    refine (flow_is_contraction ((twist_map.smul σ).coloring_stabilizer_with_local_implies_exists_coloring_stabilizer (hloc.loc_action σ)) (twist_map.coloring_stabilizer_with_local_implies_exists_coloring_stabilizer hloc) _).trans ?_
    rw [hw, ← hsplit Z y hi hy, weighted_sum_commutes_with_group_action hinj]
    exact (lipschitz_bound_probabilistic_independence_bounds p hinj _ _ 6).trans hδ
  have h4 := dist_triangle4 (σ • (Φ ⊞₂ Y_sum_component)) (σ • matrix_to_complex) matrix_to_complex (Φ ⊞₂ Y_sum_component)
  rw [_root_.dist_smul, dist_comm (Φ ⊞₂ Y_sum_component)] at h4
  linarith

namespace weighted_triple_approximation
open _root_.entropy_decomposition_determinant.probabilistic_independence_bounds.weighted_triple_approximation
structure base_change_data (m : ℕ) [NeZero m] (lam η τ κ ℓ : ℝ) : Prop where
  log_sum_nonneg : 0 ≤ lam
  valuation_vanishes_on_aeval : 0 ≤ η
  in_unit_interval_good_regime_parameter_bounds : η ≤ 1
  mutual_info_fano_fintype : entropy_threshold_condition (ZMod m) τ κ
  cross_rel : √(Real.log (Fintype.card (ZMod m))) ≤ ℓ

namespace base_change_data
variable {m : ℕ} [NeZero m] {τ κ ℓ : ℝ} (h : base_change_data m lam η τ κ ℓ)
include h
theorem lam_toNNReal_coe_eq : (lam.toNNReal : ℝ) = lam := Real.coe_toNNReal _ h.log_sum_nonneg

theorem nat_cast_eq : (epsilon_bound_probabilistic_independence_bounds η lam : ℝ) = lam * (2 - η / 2) :=
  Real.coe_toNNReal _ (mul_nonneg h.log_sum_nonneg (by linarith [h.in_unit_interval_good_regime_parameter_bounds]))

theorem formula_epsilon_bound_formulas_3 : (epsilon_bound_v2 η lam : ℝ) = lam * (1 + η / 2) :=
  Real.coe_toNNReal _ (mul_nonneg h.log_sum_nonneg (by linarith [h.valuation_vanishes_on_aeval]))

theorem kappa_is_nonnegative : 0 ≤ κ := le_trans (by positivity) h.mutual_info_fano_fintype.2

theorem upper_bound_epsilon_bound_formulas_2 : (epsilon_bound_v2 η lam : ℝ) ≤ 2 * lam := by
  rw [h.formula_epsilon_bound_formulas_3]; nlinarith [h.log_sum_nonneg, h.in_unit_interval_good_regime_parameter_bounds]

theorem upper_bound_epsilon_bound_formulas_3 : (epsilon_bound_probabilistic_independence_bounds η lam : ℝ) ≤ 2 * lam := by
  rw [h.nat_cast_eq]; nlinarith [h.log_sum_nonneg, h.valuation_vanishes_on_aeval]

theorem epsilon_bound_sum_equals_three_lambda : epsilon_bound_probabilistic_independence_bounds η lam + epsilon_bound_v2 η lam = 3 * lam.toNNReal :=
  NNReal.eq (by push_cast; rw [h.nat_cast_eq, h.formula_epsilon_bound_formulas_3, h.lam_toNNReal_coe_eq]; ring)

end base_change_data

variable {τ κ ℓ : ℝ} (ok : base_change_data (p ^ n) lam η τ κ ℓ) (hp : 7 ≤ p) {j : ℕ} (hj : j < n)
include ok hp hj
theorem dist_bound_under_move_and_flat_conditions {r : (saturation_set → ZMod (p ^ n)) → W.M.F} (hr : r = T.f j ∨ r = T.G (j + 1))
    {A₁ A₂ D : saturation_set → ZMod (p ^ n)} (hA : proper_analytic_action_data (pair_height_add A₁ A₂)) {Z : saturation_set → Δ}
    (hi : Indep (pair_height_add A₁ A₂) Z) (hD : proper_analytic_action_data D) (analytic_const_impl : measurable_wrt D Z) {c : Fin 3 → W.M.F}
    (hc : ∀ v, stabilizer_of_coloring Z (c v)) (σ : equiv_relabeling_as_monodromy_matrix) {δ π : ℝ}
    (flat : σ • (T.G j A₂ ⊞₂ T.G j D) = T.G j A₂ ⊞₂ T.G j D)
    (move : ∀ v, dist (σ • (lam.toNNReal • r (height_inv_real_le_two A₁ A₂ (degree_triple v)) ⊞₂ c v))
      (lam.toNNReal • r (height_inv_real_le_two A₁ A₂ (degree_triple v)) ⊞₂ c v) ≤ δ)
    {Y_sum_component : W.M.F} (unique_derivation_implies_homogeneous_irreducibility : Y_sum_component = weighted_triple_map_definition (epsilon_bound_probabilistic_independence_bounds η lam) fun v => c v ⊞₂ lam.toNNReal • T.G j D)
    (hπ : p_adic_norm_formula (proj_onto_set Y_sum_component) ≤ π) :
    dist (σ • ((T.q j (height_inv_real_le_two A₁ A₂ 6) ⊞₂ epsilon_bound_v2 η lam • T.G j A₂) ⊞₂ Y_sum_component))
      ((T.q j (height_inv_real_le_two A₁ A₂ 6) ⊞₂ epsilon_bound_v2 η lam • T.G j A₂) ⊞₂ Y_sum_component) ≤ 3 * δ + 2 * √(20 * lam * ℓ * π) := by
  have hG := T.G_satisfies_property j hj.le
  have hrn := tower_component_properties hj hr
  have weighted_derivative_combination := measurable_smul_closed ((hG.eqv.span_implies hD).mono analytic_const_impl) lam.toNNReal
  have key := scaling_iff_under_over (δ := 3 * δ) hp hj hr hA hi (fun v => predicate_closed_under_addition_sieve_projection_bounds (hc v) weighted_derivative_combination) σ
  dsimp only at key
  subst unique_derivation_implies_homogeneous_irreducibility
  have hℓ : 0 ≤ ℓ := (Real.sqrt_nonneg _).trans ok.cross_rel
  have hsum : ∀ a : ℝ, ∑ _v : Fin 3, a = 3 * a := fun a => by simp
  obtain ⟨-, pi_pow_mem_A, -⟩ := indep_pair_iff_probabilistic_independence_bounds_3.1 hA
  refine (key ((Finset.sum_le_sum fun v _ => ?_).trans (hsum δ).le)).trans
    (add_le_add le_rfl (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt ?_) zero_le_two))
  · obtain ⟨h_basis_ext_2, -, indep_mono⟩ := indep_pair_iff_probabilistic_independence_bounds_3.1 (uniformity_scaled_pair hA (degree_triple v))
    rw [independent_free_convolution_associativity indep_mono (shift_preserves_independence_weighted_triple_approximation_3 hi _) ((hrn.1.valid_implies_well_formed _ h_basis_ext_2).smul _) (measurable_smul_closed (hrn.1.eqv.span_implies h_basis_ext_2) _)
      ((hG.valid_implies_well_formed _ pi_pow_mem_A).smul _) (measurable_smul_closed (hG.eqv.span_implies pi_pow_mem_A) _) (hc v) weighted_derivative_combination, smul_add_distributive]
    refine (shift_preserves_distance_orthogonal_shift_algebra _ _ _ _).trans ?_
    rw [← box_equivariant, smul_comm σ lam.toNNReal (T.G j A₂ ⊞₂ T.G j D), flat, dist_self, zero_add]
    exact move v
  have hnx : ∀ L E, proper_analytic_action_data L → proper_analytic_action_data E →
      p_adic_norm_formula (lam.toNNReal • r L ⊞₂ lam.toNNReal • T.G j E) ≤ 2 * lam * ℓ := fun L E h_basis_ext_2 sub_zero_one => by
    have a1 := mul_le_mul_of_nonneg_left ((le_variance_entropy_bound hrn.1 hrn.2 h_basis_ext_2).trans ok.cross_rel) ok.log_sum_nonneg
    have a2 := mul_le_mul_of_nonneg_left ((le_variance_entropy_bound hG (T.G_monotone_in_A j hj.le) sub_zero_one).trans ok.cross_rel)
      ok.log_sum_nonneg
    refine (add_subadditive_norm _ _).trans ?_
    rw [norm_smul_nnreal, norm_smul_nnreal, ok.lam_toNNReal_coe_eq]
    linarith
  have hS := (Finset.sum_le_sum fun (v : Fin 3) _ =>
    hnx _ _ (indep_pair_iff_probabilistic_independence_bounds_3.1 (uniformity_scaled_pair hA (degree_triple v))).1 pi_pow_mem_A).trans (hsum _).le
  have hc0 : (Fintype.card (ZMod (p ^ n)) : ℝ) ≠ 0 := Nat.cast_ne_zero.2 Fintype.card_ne_zero
  have hH : √(H (pair_height_add A₁ A₂)) ≤ 3 / 2 * ℓ := Real.sqrt_le_iff.2 ⟨by linarith, by
    rw [proper_analytic_action_data.H hA, Fintype.card_prod, Nat.cast_mul, Real.log_mul hc0 hc0]
    nlinarith [(Real.sqrt_le_iff.1 ok.cross_rel).2]⟩
  have hθ := mul_le_mul ok.upper_bound_epsilon_bound_formulas_3 hH (Real.sqrt_nonneg _) (by linarith [ok.log_sum_nonneg])
  have pi_ne_zero_2 := (norm_nonneg_normed_cone_structure_3 _).trans hπ
  have h_sub_ne_zero := mul_le_mul (add_le_add hS hθ) hπ (norm_nonneg_normed_cone_structure_3 _) (by nlinarith [ok.log_sum_nonneg])
  nlinarith [ok.log_sum_nonneg, mul_nonneg (mul_nonneg ok.log_sum_nonneg hℓ) pi_ne_zero_2]

theorem main_counting_estimate_with_move {r : (saturation_set → ZMod (p ^ n)) → W.M.F} (hr : r = T.f j ∨ r = T.G (j + 1))
    {V D : saturation_set → ZMod (p ^ n)} {Z : saturation_set → Δ} (one_point_weighted_sum_probabilistic_independence_bounds : Loc Z) (hD : proper_analytic_action_data D) (analytic_const_impl : measurable_wrt D Z)
    (v_measurable_wrt_z : measurable_wrt V Z) {c : Fin 3 → W.M.F} (hc : ∀ v, stabilizer_of_coloring Z (c v)) {δ π : ℝ}
    (move : ∀ (v : Fin 3) L, proper_analytic_action_data L → Indep L Z →
      dist (lam.toNNReal • r (fun ω => L ω + height_inv_real_le_two V D (degree_triple v) ω) ⊞₂ c v) (lam.toNNReal • r L ⊞₂ c v)
        ≤ δ)
    {Y_sum_component : W.M.F} (unique_derivation_implies_homogeneous_irreducibility : Y_sum_component = weighted_triple_map_definition (epsilon_bound_probabilistic_independence_bounds η lam) fun v => c v ⊞₂ lam.toNNReal • T.G j D)
    (hπ : p_adic_norm_formula (proj_onto_set Y_sum_component) ≤ π) {C : saturation_set → Γ} (hC : measurable_wrt C Z) {f : Γ → ZMod (p ^ n)}
    (hf : probability_x (fun ω => height_inv_real_le_two V D 6 ω ≠ f (C ω)) ≤ τ) :
    approx_shift_invariance (3 * δ + 2 * √(20 * lam * ℓ * π) + 2 * lam * κ) (T.q j) C f (preserves_truncation C Y_sum_component) := by
  have hG := T.G_satisfies_property j hj.le
  have h_rat_between := T.h_eqv_measurable j hj
  obtain ⟨A, lex_value_group, h_free_eval⟩ := integer_module_rank_bound (ZMod (p ^ n) × ZMod (p ^ n)) one_point_weighted_sum_probabilistic_independence_bounds
  set A₁ := fun ω => (A ω).1
  set A₂ := fun ω => (A ω).2
  have hA : proper_analytic_action_data (pair_height_add A₁ A₂) := lex_value_group
  have hi : Indep (pair_height_add A₁ A₂) Z := h_free_eval
  obtain ⟨σ, h₁, h₂, map_homogeneous_eq⟩ := exists_simultaneous_shift_two hA hi v_measurable_wrt_z analytic_const_impl
  have hL : ∀ s, loc_action σ (height_inv_real_le_two A₁ A₂ s) = fun ω => height_inv_real_le_two A₁ A₂ s ω + height_inv_real_le_two V D s ω := fun s => by
    rw [shift_commutes_with_group_action, h₁, h₂, shift_additive_decomposition_weighted_triple_approximation_3]
  have weighted_derivative_combination := measurable_smul_closed ((hG.eqv.span_implies hD).mono analytic_const_impl) lam.toNNReal
  have h_stabilizer_mem : stabilizer_of_coloring Z Y_sum_component := unique_derivation_implies_homogeneous_irreducibility ▸ scaled_family_satisfies_condition hp one_point_weighted_sum_probabilistic_independence_bounds (fun v => predicate_closed_under_addition_sieve_projection_bounds (hc v) weighted_derivative_combination) _
  obtain ⟨-, h_indep_bound_6, -⟩ := indep_pair_iff_probabilistic_independence_bounds_3.1 hA
  have flat : σ • (T.G j A₂ ⊞₂ T.G j D) = T.G j A₂ ⊞₂ T.G j D := by
    rw [smul_add_distributive, hG.eqv σ A₂ h_indep_bound_6, hG.eqv σ D hD, h₂, stabilizer_preserves_compatible map_homogeneous_eq analytic_const_impl]
    exact T.h_le_refl j hj.le A₂ D (indep_pair_iff_probabilistic_independence_bounds_3.2 ⟨h_indep_bound_6, hD, hi.mono (Z_satisfies_property_with_shift _ _) analytic_const_impl⟩)
  have hW := dist_bound_under_move_and_flat_conditions ok hp hj hr hA hi hD analytic_const_impl hc σ flat (fun v => by
    obtain ⟨h_basis_ext_2, -, -⟩ := indep_pair_iff_probabilistic_independence_bounds_3.1 (uniformity_scaled_pair hA (degree_triple v))
    rw [smul_add_distributive, smul_comm σ lam.toNNReal, (tower_component_properties hj hr).1.eqv σ _ h_basis_ext_2, hL, hc v σ map_homogeneous_eq]
    exact move v _ h_basis_ext_2 ((shift_preserves_independence_weighted_triple_approximation_3 hi _).mono (array_satisfies_property_with_shift _ _) (Z_independent_of_itself Z))) unique_derivation_implies_homogeneous_irreducibility hπ
  obtain ⟨h_inv_pow6_lower, double_submodule_via_product, iterate_six_unfold⟩ := indep_pair_iff_probabilistic_independence_bounds_3.1 (uniformity_scaled_pair hA 6)
  have iZ := (shift_preserves_independence_weighted_triple_approximation_3 hi 6).mono (array_satisfies_property_with_shift _ _) (Z_independent_of_itself Z)
  have perm_invariant_family_pointwise := scaled_difference_preserves_property v_measurable_wrt_z analytic_const_impl 6
  set P := pair_height_add (height_inv_real_le_two A₁ A₂ 6) Z
  have polynomial_expression_quadratic_form_packing_bounds : measurable_wrt (loc_action σ P) P ∧ measurable_wrt P (loc_action σ P) := by
    change measurable_wrt (pair_height_add (loc_action σ (height_inv_real_le_two A₁ A₂ 6)) (loc_action σ Z)) P ∧
      measurable_wrt P (pair_height_add (loc_action σ (height_inv_real_le_two A₁ A₂ 6)) (loc_action σ Z))
    rw [hL, map_homogeneous_eq]
    refine ⟨fun ω ω' e => ?_, fun ω ω' e => ?_⟩ <;> simp only [P, pair_height_add, Prod.mk.injEq] at e ⊢
    · rw [e.1, perm_invariant_family_pointwise ω ω' e.2]; exact ⟨rfl, e.2⟩
    · rw [perm_invariant_family_pointwise ω ω' e.2] at e; exact ⟨add_right_cancel e.1, e.2⟩
  have h_sigma_pow := (group_action_projection_contraction polynomial_expression_quadratic_form_packing_bounds.1 polynomial_expression_quadratic_form_packing_bounds.2 _).trans hW
  have homogeneous_component_id : preserves_truncation Z Y_sum_component = Y_sum_component := proj_of_mem_eq_self ((fixed_set_of_cocycle_nonempty_closed Z).1.closed_convex_cone_implies_closed_convex_nonempty (fixed_set_of_cocycle_nonempty_closed Z).2) h_stabilizer_mem
  rw [indep_mixture_marginalization iterate_six_unfold (shift_preserves_independence_weighted_triple_approximation_3 hi 6) (Z_independent_of_itself Z) (h_rat_between.valid_implies_well_formed _ h_inv_pow6_lower) (h_rat_between.eqv.span_implies h_inv_pow6_lower)
    ((hG.valid_implies_well_formed _ double_submodule_via_product).smul _) (measurable_smul_closed (hG.eqv.span_implies double_submodule_via_product) _) h_stabilizer_mem, homogeneous_component_id, smul_add_distributive,
    h_rat_between.eqv σ _ h_inv_pow6_lower, hL, h_stabilizer_mem σ map_homogeneous_eq] at h_sigma_pow
  obtain ⟨τ', e₁, e₂⟩ :=
    exists_shift_fixing_independent (f := fun ω => f (C ω)) h_inv_pow6_lower iZ fun ω ω' e => congrArg f (hC ω ω' e)
  have u1 : proper_analytic_action_data fun ω => height_inv_real_le_two A₁ A₂ 6 ω + f (C ω) := e₁ ▸ h_inv_pow6_lower.loc_action τ'
  have i_two_ge_one : Indep (fun ω => height_inv_real_le_two A₁ A₂ 6 ω + f (C ω)) Z := by
    have := iZ.loc_action τ'; rwa [e₁, e₂] at this
  have third_component_5 := ok.mutual_info_fano_fintype.le_distance_bound_with_threshold h_rat_between.eqv (T.Q_leq_hom_subgroup j hj) (hL 6 ▸ h_inv_pow6_lower.loc_action σ) u1
    (by simpa only [ne_eq, add_right_inj] using hf)
  refine delta_approx_from_dist_bound h_rat_between.eqv (holds_for_shifted C Y_sum_component) h_inv_pow6_lower (iZ.mono (Z_independent_of_itself _) hC) ?_
  rw [← projection_commutes_with_addition i_two_ge_one hC (h_rat_between.valid_implies_well_formed _ u1) (h_rat_between.eqv.span_implies u1) h_stabilizer_mem,
    ← projection_commutes_with_addition iZ hC (h_rat_between.valid_implies_well_formed _ h_inv_pow6_lower) (h_rat_between.eqv.span_implies h_inv_pow6_lower) h_stabilizer_mem,
    barycenter_eq_of_equivalent (Z' := pair_height_add (height_inv_real_le_two A₁ A₂ 6) C) (fun ω ω' e => by
      simp only [pair_height_add, Prod.mk.injEq] at e ⊢; exact ⟨by rw [e.1, e.2], e.2⟩) (fun ω ω' e => by
      simp only [pair_height_add, Prod.mk.injEq] at e ⊢; obtain ⟨e1, e2⟩ := e; rw [e2] at e1
      exact ⟨add_right_cancel e1, e2⟩)]
  refine (conditional_expectation_is_contraction _ _ _).trans ((dist_triangle _ (T.q j (fun ω => height_inv_real_le_two A₁ A₂ 6 ω + height_inv_real_le_two V D 6 ω) ⊞₂ Y_sum_component)
    _).trans ?_)
  have := (add_right_lipschitz_sieve_projection_bounds _ _ Y_sum_component).trans third_component_5
  rw [dist_comm] at this
  nlinarith [ok.upper_bound_epsilon_bound_formulas_2, ok.kappa_is_nonnegative]

end weighted_triple_approximation
end entropy_decomposition_determinant.structure_equiv_lift.entropy_decomposition_determinant.probabilistic_independence_bounds
