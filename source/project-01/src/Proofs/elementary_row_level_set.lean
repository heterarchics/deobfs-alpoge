module

public import Proofs.witt_filtration_zeta_map
public import Proofs.periodic_norm_bound
import Proofs.zeta_map_complementary_subgroups
import Proofs.co_ideal_hyperplane_complement
import Proofs.measurable_cell_lp2

@[expose] public section

open MeasureTheory Filter Topology
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace entropy_decomposition_determinant.module_map_teichmuller
open normed_smul_metric_space entropy_decomposition_determinant.probabilistic_independence_bounds

section Modules
variable {p m : ℕ}
abbrev card_product_bound_T (v : localization_at_prime_derivation_existence_localization p m) : cost_structure p m := Submodule.span _ {v}
def level_set_submodule (p m : ℕ) (k : ℕ →₀ ℤ) (c : ℤ) : cost_structure p m := Finsupp.supported _ _ {l | k l = c}
def level_set_preservation_module_map_teichmuller (g : transfer_structure_congruence p m) (k k' : ℕ →₀ ℤ) : Prop := ∀ c, sigma_fst_is_type_fn g (level_set_submodule p m k c) = level_set_submodule p m k' c
def diophantine_approximation_main_2 (k : ℕ →₀ ℤ) (N : cost_structure p m) : Prop := N = ⨆ c, N ⊓ level_set_submodule p m k c
def elementary_row_map (a : ℕ) (u : localization_at_prime_derivation_existence_localization p m) : localization_at_prime_derivation_existence_localization p m →ₗ[ZMod (p ^ (m + 1))] localization_at_prime_derivation_existence_localization p m :=
  LinearMap.id + (Finsupp.lapply a).smulRight (u.erase a)
theorem elementary_row_map_apply (a : ℕ) (u v : localization_at_prime_derivation_existence_localization p m) : elementary_row_map a u v = v + v a • u.erase a := rfl
theorem elementary_row_map_involutive (a : ℕ) (u v : localization_at_prime_derivation_existence_localization p m) : elementary_row_map a (-u) (elementary_row_map a u v) = v := by simp [elementary_row_map_apply]
def elementary_row_equiv (a : ℕ) (u : localization_at_prime_derivation_existence_localization p m) : transfer_structure_congruence p m :=
  ⟨{ elementary_row_map a u with
      invFun := elementary_row_map a (-u), left_inv := elementary_row_map_involutive a u, right_inv := fun v => by simpa using elementary_row_map_involutive a (-u) v },
    (eventually_gt_atTop a).mono fun l hl => by
      change elementary_row_map a u _ = _
      simp [elementary_row_map_apply, Finsupp.single_eq_of_ne hl.ne]⟩
theorem elementary_row_equiv_apply (a : ℕ) (u v : localization_at_prime_derivation_existence_localization p m) : (elementary_row_equiv a u).1 v = v + v a • u.erase a := rfl
theorem elementary_row_additive (a : ℕ) (u u' : localization_at_prime_derivation_existence_localization p m) : elementary_row_equiv a (u + u') = elementary_row_equiv a u * elementary_row_equiv a u' := by
  refine Subtype.ext (LinearEquiv.ext fun v => ?_)
  change _ = (elementary_row_equiv a u).1 ((elementary_row_equiv a u').1 v)
  simp only [elementary_row_equiv_apply, Finsupp.erase_add, smul_add, Finsupp.add_apply, Finsupp.smul_apply, Finsupp.erase_same,
    _root_.smul_zero, add_zero]
  abel
theorem Z_update_trivial (a : ℕ) : elementary_row_equiv a (0 : localization_at_prime_derivation_existence_localization p m) = 1 := Subtype.ext (LinearEquiv.ext fun v => by simp [elementary_row_equiv_apply])
theorem hyperbolic_fixed_point {a : ℕ} {v : localization_at_prime_derivation_existence_localization p m} : v ∈ hyp (1 : transfer_structure_congruence p m) a ↔ v a = 0 := co_ideal_hyperplane_decomposition.mem_hyperplane_iff_eval_zero
def proj_comp_distrib (a : ℕ) : localization_at_prime_derivation_existence_localization p m →ₗ[ZMod (p ^ (m + 1))] localization_at_prime_derivation_existence_localization p m := LinearMap.id - (Finsupp.lsingle a).comp (Finsupp.lapply a)
def weighted_root_sum (i a b : ℕ) (s : ZMod (p ^ (m + 1))) : cost_structure p m := card_product_bound_T (p ^ i • (single_finsupp_probabilistic_independence_bounds a + s • single_finsupp_probabilistic_independence_bounds b)) ⊔ card_product_bound_T (p ^ (i + 1) • single_finsupp_probabilistic_independence_bounds b)
end Modules

variable {p m : ℕ} [Fact p.Prime] {Ω : finite_strict_complete_distance.{0} (alg_closure p)} {κ : ℝ} (X : equivariant_zeta_structure m Ω κ) {ι : Type}

namespace equivariant_zeta_structure
def a : transfer_structure_congruence p m →* val_preserving_equiv_subgroup (Ω.Sub Unit) := group_to_order_iso_hom X.act
theorem action_on_zeta_equiv (g : transfer_structure_congruence p m) {N : cost_structure p m} (h : fg_or_eventually N) : X.a g • X.ζ N = X.ζ (sigma_fst_is_type_fn g N) := X.r_equivariance_under_sl2z g N h
def busemann_linf_action (g : transfer_structure_congruence p m) (N : filtration_pair Ω) : filtration_pair Ω := N.map (X.act.hom_is_group_hom g)
theorem tor_action_commute (g : transfer_structure_congruence p m) (N : filtration_pair Ω) (D : ℕ) (t : (alg_closure p)ˣ) :
    X.a g * units_to_order_iso (N.tor p D t) = units_to_order_iso ((X.busemann_linf_action g N).tor p D t) * X.a g := by
  rw [a, group_action_units_conjugation, N.torus_map_commutes_with_homomorphism (X.act.hom_is_group_hom g)]; rfl
theorem preserves_under_action_witt_ring_over_predicate_2 {g : transfer_structure_congruence p m} {N : filtration_pair Ω} {y : ℕ → ι → Ω.F} (h : uniformly_bounded_sequence N p y) :
    uniformly_bounded_sequence (X.busemann_linf_action g N) p fun D i => X.a g • y D i :=
  h.imp fun _ hc => hc.mono fun _ hD i => (filtration_pair.proper_valuation_subring.norm_bound_map_equiv (X.act.hom_is_group_hom g)).2 (hD i)

theorem complement_implies_isCompl_zeta {A A' : cost_structure p m} (hA : A.FG) (hA' : eventually_in_submodule A') (h : IsCompl A A') : step_function_structure_entropy_decomposition_determinant.is_orthogonal_pair (X.ζ A) (X.ζ A') :=
  X.f_is_additive.tozeta_modular_properties.H_dominates_image (.inl hA) (.inr hA') h
def sum_product_algebra_identity {A A' : cost_structure p m} (hA : A.FG) (hA' : eventually_in_submodule A') (h : IsCompl A A') : filtration_pair Ω := ⟨_, _, X.complement_implies_isCompl_zeta hA hA' h⟩
theorem decomposition_property_of_complement {A A' N : cost_structure p m} (hA : A.FG) (hA' : eventually_in_submodule A') (h : IsCompl A A') (hN : fg_or_eventually N)
    (e : N = N ⊓ A ⊔ N ⊓ A') : (X.sum_product_algebra_identity hA hA' h).good_matrix_predicate (X.ζ N) := X.f_is_additive.tozeta_modular_properties.lift_preserves hA hA' h hN e
theorem zeta_of_disjoint_join {N N' : cost_structure p m} (h : fg_or_eventually N) (h' : fg_or_eventually N') (d : Disjoint N N') :
    X.ζ (N ⊔ N') = X.ζ N ⊞₂ X.ζ N' := (X.f_is_additive.tozeta_modular_properties.zeta_map_disjoint_add h h' d).symm
private theorem depends_only_on_value_at_a {a : ℕ} {v w : localization_at_prime_derivation_existence_localization p m} (ratio_le_sum_cross : v a = 1) (hw : w a = 1) :
    (X.ζ (card_product_bound_T v)).ad_equiv_t_scalar_action = (X.ζ (card_product_bound_T w)).ad_equiv_t_scalar_action := by
  have H_dominates_image := fun {v : localization_at_prime_derivation_existence_localization p m} (h : v a = 1) =>
    X.complement_implies_isCompl_zeta (Submodule.fg_span_singleton v) (co_ideal_hyperplane_decomposition.hyperplane_eventually_in_submodule a) (co_ideal_hyperplane_decomposition.span_one_compl_hyperplane h)
  rw [(H_dominates_image ratio_le_sum_cross).symm.ad_equiv_t_scalar_action, (H_dominates_image hw).symm.ad_equiv_t_scalar_action]
theorem trivial_at_zero {a : ℕ} {v : localization_at_prime_derivation_existence_localization p m} (h : v a = 1) : (X.ζ (card_product_bound_T v)).ad_equiv_t_scalar_action = (X.ζ (card_product_bound_T (single_finsupp_probabilistic_independence_bounds 0))).ad_equiv_t_scalar_action := by
  rcases eq_or_ne a 0 with rfl | ne
  · exact X.depends_only_on_value_at_a h (by simp)
  · exact (X.depends_only_on_value_at_a (w := single_finsupp_probabilistic_independence_bounds 0 + single_finsupp_probabilistic_independence_bounds a) h (by simp [ne])).trans (X.depends_only_on_value_at_a (a := 0) (by simp [ne]) (by simp))
theorem vanishes_on_reals (c : ℝ) : (X.ζ (card_product_bound_T (single_finsupp_probabilistic_independence_bounds 0))).ad_equiv_t_scalar_action {c} = 0 := by
  have fg : (card_product_bound_T (single_finsupp_probabilistic_independence_bounds 0 : localization_at_prime_derivation_existence_localization p m)).FG := Submodule.fg_span_singleton _
  refine X.f_is_additive.le_of_le_R (.inl fg) (fun h0 => ?_) c
  have len : log_relative_index (card_product_bound_T (single_finsupp_probabilistic_independence_bounds 0 : localization_at_prime_derivation_existence_localization p m)) ⊥ = (m + 1 : ℕ) := by
    rw [card_product_bound_T, ← succ_eq_span_singleton_module_map_teichmuller_2]
    exact distance_of_chain_step (unnamed_module_map_teichmuller 1 0) le_rfl
  have sq := X.f_is_additive.tozeta_modular_properties.zeta_fg_squared_equals_kappa_times_log_relative_index fg
  rw [h0, len, norm_zero_normed_cone_structure_2, zero_pow two_ne_zero] at sq
  exact (mul_pos X.f_is_additive.pos (by positivity)).ne sq

theorem pairing_extension : ∃ C : measure_cell_structure (ℕ → ℝ) (Ω.Sub Unit), ∀ l c,
    C.cell {x | c ≤ x l} = (X.ζ (card_product_bound_T (single_finsupp_probabilistic_independence_bounds l))).step c ∧ C.cell {x | c ≤ -x l} = (X.ζ (hyp 1 l)).step c :=
  (X.f_is_additive.tozeta_modular_properties.zeta_span_hyperplane_monotone_sequence 1).pairing_extension.imp fun _ h => h.1
def C : measure_cell_structure (ℕ → ℝ) (Ω.Sub Unit) := X.pairing_extension.choose
def _root_.entropy_decomposition_determinant.module_map_teichmuller.linear_map_preserves_reduction (k : ℕ →₀ ℤ) (x : ℕ → ℝ) : ℝ := k.sum fun l c => c * x l
private theorem cell_lower_bound_is_step (l : ℕ) (c : ℝ) : X.C.cell {x | c ≤ x l} = (X.ζ (card_product_bound_T (single_finsupp_probabilistic_independence_bounds l))).step c :=
  (X.pairing_extension.choose_spec l c).1
private theorem cell_neg_lower_bound_is_step (l : ℕ) (c : ℝ) : X.C.cell {x | c ≤ -x l} = (X.ζ (hyp 1 l)).step c :=
  (X.pairing_extension.choose_spec l c).2
private theorem integral_step_zero_fn : linear_map_preserves_reduction 0 = 0 := funext fun _ => Finsupp.sum_zero_index
private theorem eval_finsupp_single_is_projection (a : ℕ) : linear_map_preserves_reduction (Finsupp.single a 1) = fun x => x a := by
  funext x
  simp [linear_map_preserves_reduction]
private theorem linear_form_additive (k k' : ℕ →₀ ℤ) : linear_map_preserves_reduction (k + k') = linear_map_preserves_reduction k + linear_map_preserves_reduction k' :=
  funext fun _ => Finsupp.sum_add_index' (by simp) (by simp [add_mul])
private theorem eval_finsupp_smul (c : ℤ) (k : ℕ →₀ ℤ) : linear_map_preserves_reduction (c • k) = fun x => c * linear_map_preserves_reduction k x := by
  funext x
  rw [linear_map_preserves_reduction, Finsupp.sum_smul_index' (by simp), linear_map_preserves_reduction, Finsupp.mul_sum]
  simp [mul_assoc]
private theorem eval_finsupp_neg (k : ℕ →₀ ℤ) : linear_map_preserves_reduction (-k) = -linear_map_preserves_reduction k := by
  funext x
  simpa using congrFun (eval_finsupp_smul (-1) k) x
theorem eval_finsupp_is_cell (k : ℕ →₀ ℤ) : measurable_sq_integrable X.C (linear_map_preserves_reduction k) :=
  ⟨Finset.measurable_sum _ fun l _ => (measurable_pi_apply l).const_mul _, memLp_finsetSum _ fun l _ =>
    (measurable_filtration_measure.measurable_cell_determines_Lp2 X.C (measurable_pi_apply l) (X.cell_lower_bound_is_step l)).const_mul _⟩
def power_bound_by_tower (k : ℕ →₀ ℤ) : filtration_pair Ω := element_from_sq_integrable (X.eval_finsupp_is_cell k)
def coordinate_cell (a : ℕ) : filtration_pair Ω := X.power_bound_by_tower (Finsupp.single a 1)
private theorem cell_eq_of_eval_eq {k : ℕ →₀ ℤ} {f : (ℕ → ℝ) → ℝ} (e : linear_map_preserves_reduction k = f) (hf : measurable_sq_integrable X.C f) : X.power_bound_by_tower k = element_from_sq_integrable hf := by
  subst e
  rfl
private theorem coordinate_cell_decomposition (a : ℕ) :
    X.coordinate_cell a = X.sum_product_algebra_identity (Submodule.fg_span_singleton (single_finsupp_probabilistic_independence_bounds a)) (co_ideal_hyperplane_decomposition.hyperplane_eventually_in_submodule a) (co_ideal_hyperplane_decomposition.span_one_compl_hyperplane (by simp)) :=
  (X.cell_eq_of_eval_eq (eval_finsupp_single_is_projection a) (eval_finsupp_single_is_projection a ▸ X.eval_finsupp_is_cell _)).trans (uniqueness_from_step_data _ (X.cell_lower_bound_is_step a) (X.cell_neg_lower_bound_is_step a))
private theorem cell_additive_up_and_down (k k' : ℕ →₀ ℤ) :
    (X.power_bound_by_tower (k + k')).up = (X.power_bound_by_tower k).up ⊞₂ (X.power_bound_by_tower k').up ∧ (X.power_bound_by_tower (k + k')).eval_composed_with_w_nonzero = (X.power_bound_by_tower k).eval_composed_with_w_nonzero ⊞₂ (X.power_bound_by_tower k').eval_composed_with_w_nonzero := by
  rw [X.cell_eq_of_eval_eq (linear_form_additive k k') ((X.eval_finsupp_is_cell k).add (X.eval_finsupp_is_cell k'))]
  have e := (X.eval_finsupp_is_cell k).mem.toLp_add (X.eval_finsupp_is_cell k').mem
  exact ⟨(congrArg X.C.tag_of e).trans (X.C.to_stepFunction_add _ _),
    (congrArg (fun f => X.C.tag_of (-f)) e).trans ((congrArg X.C.tag_of (neg_add _ _)).trans (X.C.to_stepFunction_add _ _))⟩
private theorem zero_cell_components_zero : (X.power_bound_by_tower 0).up = 0 ∧ (X.power_bound_by_tower 0).eval_composed_with_w_nonzero = 0 := by
  rw [X.cell_eq_of_eval_eq integral_step_zero_fn ⟨measurable_zero, .zero⟩]
  exact ⟨X.C.to_stepFunction_zero, (congrArg X.C.tag_of neg_zero).trans X.C.to_stepFunction_zero⟩
theorem coordinate_cell_up_is_zeta (a : ℕ) : (X.coordinate_cell a).up = X.ζ (card_product_bound_T (single_finsupp_probabilistic_independence_bounds a)) := congrArg filtration_pair.up (X.coordinate_cell_decomposition a)
theorem single_index_downward_eq_zeta (a : ℕ) : (X.coordinate_cell a).eval_composed_with_w_nonzero = X.ζ (hyp 1 a) := congrArg filtration_pair.eval_composed_with_w_nonzero (X.coordinate_cell_decomposition a)
private theorem finset_indicator_up_down_decomposition (s : Finset ℕ) {k : ℕ →₀ ℤ} (hk : ∀ l, k l = if l ∈ s then 1 else 0) :
    (X.power_bound_by_tower k).up = X.ζ (co_ideal_hyperplane_decomposition.co p m s) ∧ (X.power_bound_by_tower k).eval_composed_with_w_nonzero = X.ζ (co_ideal_hyperplane_decomposition.co p m (s : Set ℕ)ᶜ) := by
  induction s using Finset.induction_on generalizing k with
  | empty =>
    obtain rfl : k = 0 := Finsupp.ext (by simpa using hk)
    simpa [co_ideal_hyperplane_decomposition.co, X.f_is_additive.bot, X.f_is_additive.top] using X.zero_cell_components_zero
  | insert a s ha ih =>
    have split : k = Finsupp.single a 1 + k.erase a := by
      rw [← show k a = 1 by simp [hk], Finsupp.single_add_erase]
    obtain ⟨up, eval_composed_with_w_nonzero⟩ := ih (k := k.erase a) fun l => by
      rcases eq_or_ne l a with rfl | ne
      · simp [ha]
      · simp [hk, ne]
    have sub : ({a} : Set ℕ) ⊆ (s : Set ℕ)ᶜ := by simpa using ha
    rw [split, (X.cell_additive_up_and_down _ _).1, (X.cell_additive_up_and_down _ _).2, up, eval_composed_with_w_nonzero, ← coordinate_cell, coordinate_cell_up_is_zeta, single_index_downward_eq_zeta, card_product_bound_T, co_ideal_hyperplane_decomposition.span_singleton_eq_co_singleton, co_ideal_hyperplane_decomposition.hyp_singleton_complement,
      Finset.coe_insert, Set.insert_eq, Set.compl_union]
    constructor
    · rw [co_ideal_hyperplane_decomposition.co, co_ideal_hyperplane_decomposition.co, co_ideal_hyperplane_decomposition.co, Finsupp.supported_union]
      exact X.f_is_additive.tozeta_modular_properties.zeta_map_disjoint_add (.inl (by simpa using co_ideal_hyperplane_decomposition.co_finset_fg {a})) (.inl (co_ideal_hyperplane_decomposition.co_finset_fg s))
        (Finsupp.disjoint_supported_supported (Set.subset_compl_iff_disjoint_right.1 sub))
    · rw [co_ideal_hyperplane_decomposition.co, co_ideal_hyperplane_decomposition.co, co_ideal_hyperplane_decomposition.co, Finsupp.supported_inter]
      exact X.f_is_additive.tozeta_modular_properties.zeta_map_codisjoint_add (.inr (co_ideal_hyperplane_decomposition.cofinite_set_co_ideal_eventually_in_submodule (by simp))) (.inr (co_ideal_hyperplane_decomposition.cofinite_set_co_ideal_eventually_in_submodule (by simp)))
        ((co_ideal_hyperplane_decomposition.co_compl_is_compl {a}).symm.codisjoint.mono_right (Finsupp.supported_mono sub))
theorem indicator_up_down_via (s : Finset ℕ) {k : ℕ →₀ ℤ} (hk : ∀ l, k l = if l ∈ s then 1 else 0) :
    (X.power_bound_by_tower k).up = X.ζ (level_set_submodule p m k 1) ∧ (X.power_bound_by_tower k).eval_composed_with_w_nonzero = X.ζ (level_set_submodule p m k 0) := by
  have one : {l | k l = 1} = (s : Set ℕ) := by
    ext l
    simp [hk]
  have zero : {l | k l = 0} = (s : Set ℕ)ᶜ := by
    ext l
    simp [hk]
  rw [level_set_submodule, level_set_submodule, one, zero]
  exact X.finset_indicator_up_down_decomposition s hk
theorem zero_eq_single_index_zero : X.conditional_on_K_parameters 0 = X.coordinate_cell 0 := filtration_pair.ext (by simp [coordinate_cell_up_is_zeta, conditional_on_K_parameters]) (X.single_index_downward_eq_zeta 0).symm
theorem single_index_neg_eq_inverse (k : ℕ →₀ ℤ) : X.power_bound_by_tower (-k) = (X.power_bound_by_tower k).int_neg_primrec := by
  rw [X.cell_eq_of_eval_eq (eval_finsupp_neg k) ⟨(X.eval_finsupp_is_cell k).image_measurable_set.neg, (X.eval_finsupp_is_cell k).mem.neg⟩]
  have e := (X.eval_finsupp_is_cell k).mem.toLp_neg
  exact filtration_pair.ext (congrArg X.C.tag_of e) ((congrArg (fun f => X.C.tag_of (-f)) e).trans (congrArg X.C.tag_of (neg_neg _)))
theorem single_index_up_down_compatible (k k' : ℕ →₀ ℤ) : (X.power_bound_by_tower k).good_matrix_predicate (X.power_bound_by_tower k').up ∧ (X.power_bound_by_tower k).good_matrix_predicate (X.power_bound_by_tower k').eval_composed_with_w_nonzero :=
  ⟨X.C.embedding_triple_property _ _, X.C.embedding_triple_property _ _⟩
private theorem level_set_co_image_and_single_index (k : ℕ →₀ ℤ) {c : ℤ} (hc : c ≠ 0) :
    ((co_ideal_hyperplane_decomposition.co p m {l | k l = c}).FG ∧ eventually_in_submodule (co_ideal_hyperplane_decomposition.co p m {l | k l = c}ᶜ)) ∧
    (X.power_bound_by_tower (co_ideal_hyperplane_decomposition.is_unit_of_is_unit_submodule k c)).up = X.ζ (co_ideal_hyperplane_decomposition.co p m {l | k l = c}) ∧
      (X.power_bound_by_tower (co_ideal_hyperplane_decomposition.is_unit_of_is_unit_submodule k c)).eval_composed_with_w_nonzero = X.ζ (co_ideal_hyperplane_decomposition.co p m {l | k l = c}ᶜ) := by
  have e : {l | k l = c} = (k.support.filter (k · = c) : Set ℕ) := by
    ext l
    simpa using fun h => h ▸ hc
  have mem : ∀ l, l ∈ k.support.filter (k · = c) ↔ k l = c := fun l => (Set.ext_iff.1 e l).symm
  rw [e]
  exact ⟨⟨co_ideal_hyperplane_decomposition.co_finset_fg _, co_ideal_hyperplane_decomposition.cofinite_set_co_ideal_eventually_in_submodule (by rw [compl_compl]; exact Finset.finite_toSet _)⟩,
    X.finset_indicator_up_down_decomposition _ fun l => by simp only [co_ideal_hyperplane_decomposition.indicator_nonzero_eval k hc, mem]⟩
private def stabilizer_subgroup_of_element (z : Ω.F) : AddSubgroup (ℕ →₀ ℤ) where
  carrier := {k | (X.power_bound_by_tower k).good_matrix_predicate z}
  zero_mem' := by
    change step_function_structure_entropy_decomposition_determinant.good_matrix_predicate _ _ z
    rw [X.zero_cell_components_zero.1, X.zero_cell_components_zero.2]
    exact fun a => by simp [step_function_structure_entropy_decomposition_determinant.is_orthogonal_at_level]
  add_mem' {k k'} h h' := by
    change step_function_structure_entropy_decomposition_determinant.good_matrix_predicate _ _ z
    rw [(X.cell_additive_up_and_down k k').1, (X.cell_additive_up_and_down k k').2]
    exact (X.power_bound_by_tower k').H_dominates_image.triple_relation_sum_preservation (X.power_bound_by_tower k).H_dominates_image (X.single_index_up_down_compatible k' k).1 (X.single_index_up_down_compatible k' k).2 h' h
  neg_mem' {k} h := by
    change (X.power_bound_by_tower (-k)).good_matrix_predicate z
    rw [single_index_neg_eq_inverse]
    exact step_function_structure_entropy_decomposition_determinant.good_matrix_predicate.symm h
theorem single_index_compatible_with_zeta {k : ℕ →₀ ℤ} {N : cost_structure p m} (h : fg_or_eventually N) (e : diophantine_approximation_main_2 k N) : (X.power_bound_by_tower k).good_matrix_predicate (X.ζ N) := by
  have mem : ∑ c ∈ k.frange, c • co_ideal_hyperplane_decomposition.is_unit_of_is_unit_submodule k c ∈ X.stabilizer_subgroup_of_element (X.ζ N) := sum_mem fun c hc => zsmul_mem (by
    obtain ⟨⟨fg, cof⟩, up, eval_composed_with_w_nonzero⟩ := X.level_set_co_image_and_single_index k (Finsupp.mem_frange.1 hc).1
    change step_function_structure_entropy_decomposition_determinant.good_matrix_predicate _ _ _
    rw [up, eval_composed_with_w_nonzero]
    exact X.decomposition_property_of_complement fg cof (co_ideal_hyperplane_decomposition.co_compl_is_compl _) h (co_ideal_hyperplane_decomposition.submodule_split_by_level_sets e c)) c
  rwa [co_ideal_hyperplane_decomposition.sum_ite_eq_left k subset_rfl] at mem
theorem single_index_compatible_with_action (k k' : ℕ →₀ ℤ) (f : ℝ → alg_closure p) : (X.power_bound_by_tower k).commutes_with_all_tovs ((X.power_bound_by_tower k').fin_succ_is_type_fn f) :=
  filtration_pair.mem_of_stab_up_down_and_function (X.single_index_up_down_compatible k k').1 (X.single_index_up_down_compatible k k').2 f
private def graph_subgroup_of_action (g : transfer_structure_congruence p m) : AddSubgroup ((ℕ →₀ ℤ) × (ℕ →₀ ℤ)) where
  carrier := {q | X.busemann_linf_action g (X.power_bound_by_tower q.1) = X.power_bound_by_tower q.2}
  zero_mem' := filtration_pair.ext ((congrArg (X.act.to_module_map g) X.zero_cell_components_zero.1).trans ((X.act.smul_preserves_zero g).trans X.zero_cell_components_zero.1.symm))
    ((congrArg (X.act.to_module_map g) X.zero_cell_components_zero.2).trans ((X.act.smul_preserves_zero g).trans X.zero_cell_components_zero.2.symm))
  add_mem' {q q'} h h' := by
    have up : ∀ {N N'}, X.busemann_linf_action g N = N' → X.act.to_module_map g N.up = N'.up := congrArg filtration_pair.up
    have eval_composed_with_w_nonzero : ∀ {N N'}, X.busemann_linf_action g N = N' → X.act.to_module_map g N.eval_composed_with_w_nonzero = N'.eval_composed_with_w_nonzero := congrArg filtration_pair.eval_composed_with_w_nonzero
    refine filtration_pair.ext ?_ ?_
    · change X.act.to_module_map g (X.power_bound_by_tower (q.1 + q'.1)).up = (X.power_bound_by_tower (q.2 + q'.2)).up
      rw [(X.cell_additive_up_and_down _ _).1, (X.cell_additive_up_and_down _ _).1, X.act.smul_preserves_sup, up h, up h']
    · change X.act.to_module_map g (X.power_bound_by_tower (q.1 + q'.1)).eval_composed_with_w_nonzero = (X.power_bound_by_tower (q.2 + q'.2)).eval_composed_with_w_nonzero
      rw [(X.cell_additive_up_and_down _ _).2, (X.cell_additive_up_and_down _ _).2, X.act.smul_preserves_sup, eval_composed_with_w_nonzero h, eval_composed_with_w_nonzero h']
  neg_mem' {q} h := by
    change X.busemann_linf_action g (X.power_bound_by_tower (-q.1)) = X.power_bound_by_tower (-q.2)
    rw [single_index_neg_eq_inverse, single_index_neg_eq_inverse]
    exact congrArg filtration_pair.int_neg_primrec h
private theorem level_set_pair_in_graph_subgroup {g : transfer_structure_congruence p m} {k k' : ℕ →₀ ℤ} (h : level_set_preservation_module_map_teichmuller g k k') (c : ℤ) :
    (co_ideal_hyperplane_decomposition.is_unit_of_is_unit_submodule k c, co_ideal_hyperplane_decomposition.is_unit_of_is_unit_submodule k' c) ∈ X.graph_subgroup_of_action g := by
  rcases eq_or_ne c 0 with rfl | hc
  · rw [co_ideal_hyperplane_decomposition.indicator_zero_is_zero, co_ideal_hyperplane_decomposition.indicator_zero_is_zero]
    exact zero_mem _
  obtain ⟨⟨fg, cof⟩, up, eval_composed_with_w_nonzero⟩ := X.level_set_co_image_and_single_index k hc
  obtain ⟨-, up', h_single_index⟩ := X.level_set_co_image_and_single_index k' hc
  have off : sigma_fst_is_type_fn g (co_ideal_hyperplane_decomposition.co p m {l | k l = c}ᶜ) = co_ideal_hyperplane_decomposition.co p m {l | k' l = c}ᶜ := by
    rw [co_ideal_hyperplane_decomposition.co_complement_sup_decomposition, co_ideal_hyperplane_decomposition.co_complement_sup_decomposition, sigma_fst_is_type_fn, Submodule.map_iSup]
    exact iSup_congr fun c' => h c'
  refine filtration_pair.ext ?_ ?_
  · change X.act.to_module_map g (X.power_bound_by_tower (co_ideal_hyperplane_decomposition.is_unit_of_is_unit_submodule k c)).up = (X.power_bound_by_tower (co_ideal_hyperplane_decomposition.is_unit_of_is_unit_submodule k' c)).up
    rw [up, up', X.r_equivariance_under_sl2z g _ (.inl fg)]
    exact congrArg X.ζ (h c)
  · change X.act.to_module_map g (X.power_bound_by_tower (co_ideal_hyperplane_decomposition.is_unit_of_is_unit_submodule k c)).eval_composed_with_w_nonzero = (X.power_bound_by_tower (co_ideal_hyperplane_decomposition.is_unit_of_is_unit_submodule k' c)).eval_composed_with_w_nonzero
    rw [eval_composed_with_w_nonzero, h_single_index, X.r_equivariance_under_sl2z g _ (.inr cof), off]
theorem action_maps_single_index {g : transfer_structure_congruence p m} {k k' : ℕ →₀ ℤ} (h : level_set_preservation_module_map_teichmuller g k k') : X.busemann_linf_action g (X.power_bound_by_tower k) = X.power_bound_by_tower k' := by
  have mem : ∑ c ∈ k.frange ∪ k'.frange, c • (co_ideal_hyperplane_decomposition.is_unit_of_is_unit_submodule k c, co_ideal_hyperplane_decomposition.is_unit_of_is_unit_submodule k' c) ∈ X.graph_subgroup_of_action g :=
    sum_mem fun c _ => zsmul_mem (X.level_set_pair_in_graph_subgroup h c) c
  have e : ∑ c ∈ k.frange ∪ k'.frange, c • (co_ideal_hyperplane_decomposition.is_unit_of_is_unit_submodule k c, co_ideal_hyperplane_decomposition.is_unit_of_is_unit_submodule k' c) = (k, k') :=
    Prod.ext (Prod.fst_sum.trans (co_ideal_hyperplane_decomposition.sum_ite_eq_left k Finset.subset_union_left))
      (Prod.snd_sum.trans (co_ideal_hyperplane_decomposition.sum_ite_eq_left k' Finset.subset_union_right))
  rwa [e] at mem
theorem action_on_shift {g : transfer_structure_congruence p m} (h : sigma_fst_is_type_fn g (hyp 1 0) = hyp 1 0) {u : localization_at_prime_derivation_existence_localization p m} (hu : g.1 (single_finsupp_probabilistic_independence_bounds 0) = single_finsupp_probabilistic_independence_bounds 0 + u.erase 0)
    (v : localization_at_prime_derivation_existence_localization p m) : X.busemann_linf_action g (X.conditional_on_K_parameters v) = X.conditional_on_K_parameters (u + g.1 (v.erase 0)) := by
  have off : g.1 (v.erase 0) 0 = 0 :=
    hyperbolic_fixed_point.1 (h.le (Submodule.mem_map_of_mem (hyperbolic_fixed_point.2 Finsupp.erase_same)))
  have e : g.1 (single_finsupp_probabilistic_independence_bounds 0 + v.erase 0) = single_finsupp_probabilistic_independence_bounds 0 + (u + g.1 (v.erase 0)).erase 0 := by
    rw [map_add, hu, Finsupp.erase_add, Finsupp.erase_of_notMem_support (f := g.1 _) (by simpa using off), add_assoc]
  refine filtration_pair.ext ?_ ?_
  · refine (X.r_equivariance_under_sl2z g _ (.inl (Submodule.fg_span_singleton _))).trans (congrArg X.ζ ?_)
    rw [sigma_fst_is_type_fn, Submodule.map_span, Set.image_singleton]
    exact congrArg card_product_bound_T e
  · exact (X.r_equivariance_under_sl2z g _ (.inr (co_ideal_hyperplane_decomposition.hyperplane_eventually_in_submodule 0))).trans (congrArg X.ζ h)
theorem compatible_with_zeta (v : localization_at_prime_derivation_existence_localization p m) {N : cost_structure p m} (h : fg_or_eventually N) (hN : N ≤ hyp 1 0) : (X.conditional_on_K_parameters v).good_matrix_predicate (X.ζ N) :=
  X.f_is_additive.tozeta_modular_properties.zeta_map_compl_le_sup (Submodule.fg_span_singleton _) (co_ideal_hyperplane_decomposition.hyperplane_eventually_in_submodule 0) (co_ideal_hyperplane_decomposition.span_one_compl_hyperplane (by simp)) h (.inr hN)

variable {X} {k k' : ℕ →₀ ℤ} {y : ℕ → ι → Ω.F}
theorem single_index_add_compatible (h : uniformly_bounded_sequence (X.power_bound_by_tower k) p y) (h' : uniformly_bounded_sequence (X.power_bound_by_tower k') p y) : uniformly_bounded_sequence (X.power_bound_by_tower (k + k')) p y := by
  obtain ⟨c, h⟩ := h
  obtain ⟨c', h'⟩ := h'
  rw [X.cell_eq_of_eval_eq (linear_form_additive k k') ((X.eval_finsupp_is_cell k).add (X.eval_finsupp_is_cell k'))]
  exact ⟨c + c', (h.and h').mono fun D hD i => norm_bound_sum _ _ (hD.1 i) (hD.2 i)⟩
theorem neg_index_preserves_relation (h : uniformly_bounded_sequence (X.power_bound_by_tower k) p y) : uniformly_bounded_sequence (X.power_bound_by_tower (-k)) p y := X.single_index_neg_eq_inverse k ▸ h.int_neg_primrec
theorem additive_index_combines_scalars (h : uniformly_bounded_sequence (X.power_bound_by_tower k) p y) (h' : uniformly_bounded_sequence (X.power_bound_by_tower k') p y) (t : ι → (alg_closure p)ˣ) :
    approx_convergence p (fun D i => units_to_order_iso ((X.power_bound_by_tower (k + k')).tor p D (t i)) • y D i)
      fun D i => units_to_order_iso ((X.power_bound_by_tower k).tor p D (t i) * (X.power_bound_by_tower k').tor p D (t i)) • y D i := by
  obtain ⟨c, h⟩ := h
  obtain ⟨c', h'⟩ := h'
  rw [X.cell_eq_of_eval_eq (linear_form_additive k k') ((X.eval_finsupp_is_cell k).add (X.eval_finsupp_is_cell k'))]
  exact ⟨c + c', (h.and h').mono fun D hD i =>
    torsion_point_approximation _ _ (Fact.out : p.Prime).ne_zero (hD.1 i) (hD.2 i) (t i)⟩
theorem power_multiple_index_descent {y : Ω.F} (e : ℕ) (h : uniformly_bounded_sequence (X.power_bound_by_tower ((p ^ e : ℤ) • k)) p fun _ (_ : Unit) => y) :
    uniformly_bounded_sequence (X.power_bound_by_tower k) p fun _ (_ : Unit) => y := by
  have constraint_edge_eval : linear_map_preserves_reduction ((p ^ e : ℤ) • k) = fun x => (p : ℝ) ^ e * linear_map_preserves_reduction k x := by
    rw [eval_finsupp_smul]
    norm_cast
  rw [X.cell_eq_of_eval_eq constraint_edge_eval ((X.eval_finsupp_is_cell k).mul _)] at h
  obtain ⟨c, h⟩ := h
  obtain ⟨D₀, h⟩ := eventually_atTop.1 h
  refine ⟨c * (p : ℝ) ^ e, (eventually_ge_atTop (D₀ + e)).mono fun D hD i => ?_⟩
  obtain ⟨D, rfl⟩ := Nat.exists_eq_add_of_le' (le_of_add_le_right hD)
  exact norm_bound_mul_shift _ (Fact.out : p.Prime).ne_zero e (h D (le_of_add_le_add_right hD) i)
end equivariant_zeta_structure

end entropy_decomposition_determinant.module_map_teichmuller
