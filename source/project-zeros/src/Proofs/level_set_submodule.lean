module

public import Proofs.teichmuller_filtration_lift
public import Proofs.periodic_norm_bounds
import Proofs.zeta_subgroup_relations
import Proofs.hyperplane_complement
import Proofs.cell_lp_function

@[expose] public section

open MeasureTheory Filter Topology
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace entropy_decomposition_determinant.module_map_teichmuller
open normed_smul_metric_space entropy_decomposition_determinant.probabilistic_independence_bounds

section Modules
variable {p m : ℕ}
abbrev q0_pow_2b_minus_1 (v : finsupp_zmod_p_pow p m) : cost_structure p m := Submodule.span _ {v}
def level_set_submodule (p m : ℕ) (k : ℕ →₀ ℤ) (c : ℤ) : cost_structure p m := Finsupp.supported _ _ {l | k l = c}
def level_set_preservation_module_map_teichmuller (g : transfer_structure_congruence p m) (k k' : ℕ →₀ ℤ) : Prop := ∀ c, cyclic_permutation g (level_set_submodule p m k c) = level_set_submodule p m k' c
def diophantine_approximation_main_4 (k : ℕ →₀ ℤ) (N : cost_structure p m) : Prop := N = ⨆ c, N ⊓ level_set_submodule p m k c
def elementary_row_map (a : ℕ) (u : finsupp_zmod_p_pow p m) : finsupp_zmod_p_pow p m →ₗ[ZMod (p ^ (m + 1))] finsupp_zmod_p_pow p m :=
  LinearMap.id + (Finsupp.lapply a).smulRight (u.erase a)
theorem elementary_row_map_apply (a : ℕ) (u v : finsupp_zmod_p_pow p m) : elementary_row_map a u v = v + v a • u.erase a := rfl
theorem trunc_neg_left_inv (a : ℕ) (u v : finsupp_zmod_p_pow p m) : elementary_row_map a (-u) (elementary_row_map a u v) = v := by
  simp [elementary_row_map_apply, Finsupp.erase_neg]
def unit_from_truncation (a : ℕ) (u : finsupp_zmod_p_pow p m) : transfer_structure_congruence p m :=
  ⟨{ elementary_row_map a u with
      invFun := elementary_row_map a (-u), left_inv := trunc_neg_left_inv a u,
      right_inv := fun v => by simpa using trunc_neg_left_inv a (-u) v },
    (eventually_gt_atTop a).mono fun l hl => by
      change elementary_row_map a u _ = _
      simp [elementary_row_map_apply, Finsupp.single_eq_of_ne hl.ne]⟩
theorem elementary_row_equiv_apply (a : ℕ) (u v : finsupp_zmod_p_pow p m) : (unit_from_truncation a u).1 v = v + v a • u.erase a := rfl
theorem unit_from_truncation_additive (a : ℕ) (u u' : finsupp_zmod_p_pow p m) : unit_from_truncation a (u + u') = unit_from_truncation a u * unit_from_truncation a u' :=
  Subtype.ext <| LinearEquiv.ext fun v => by
    simp [elementary_row_equiv_apply, Finsupp.erase_add, smul_add]; abel
theorem unit_from_truncation_zero (a : ℕ) : unit_from_truncation a (0 : finsupp_zmod_p_pow p m) = 1 :=
  Subtype.ext <| LinearEquiv.ext fun v => by simp [elementary_row_equiv_apply]
theorem hyp_one_iff_vanishes {a : ℕ} {v : finsupp_zmod_p_pow p m} : v ∈ hyp (1 : transfer_structure_congruence p m) a ↔ v a = 0 :=
  co_ideal_hyperplane_decomposition.mem_hyperplane_iff_eval_zero
def identity_minus_single_apply (a : ℕ) : finsupp_zmod_p_pow p m →ₗ[ZMod (p ^ (m + 1))] finsupp_zmod_p_pow p m :=
  LinearMap.id - (Finsupp.lsingle a).comp (Finsupp.lapply a)
def build_lattice_element (i a b : ℕ) (s : ZMod (p ^ (m + 1))) : cost_structure p m :=
  q0_pow_2b_minus_1 (p ^ i • (single_finsupp_probabilistic_independence_bounds a + s • single_finsupp_probabilistic_independence_bounds b)) ⊔ q0_pow_2b_minus_1 (p ^ (i + 1) • single_finsupp_probabilistic_independence_bounds b)
end Modules

variable {p m : ℕ} [Fact p.Prime] {Ω : finite_strict_complete_distance.{0} (algebraic_closure_zmod_p_probabilistic_independence_bounds_3 p)} {κ : ℝ} (X : equivariant_zeta_structure m Ω κ) {ι : Type}

namespace equivariant_zeta_structure
def a : transfer_structure_congruence p m →* val_preserving_equiv_subgroup (Ω.Sub Unit) := group_to_order_iso_sub X.act
theorem zeta_mul_action (g : transfer_structure_congruence p m) {N : cost_structure p m} (h : fg_or_eventually N) : X.a g • X.ζ N = X.ζ (cyclic_permutation g N) :=
  X.r_equivariance_under_sl2z g N h
def map_submodule_by_action (g : transfer_structure_congruence p m) (N : filtration_pair Ω) : filtration_pair Ω := N.map (X.act.hom_is_group_hom g)
theorem tor_commute_a (g : transfer_structure_congruence p m) (N : filtration_pair Ω) (D : ℕ) (t : (algebraic_closure_zmod_p_probabilistic_independence_bounds_3 p)ˣ) :
    X.a g * units_to_order_iso_sub (N.tor p D t) = units_to_order_iso_sub ((X.map_submodule_by_action g N).tor p D t) * X.a g :=
  (group_units_cross_relation _ g _).trans (congrArg (units_to_order_iso_sub · * X.a g) (Units.ext (N.hom_commutes_with _ _)))
theorem preserves_under_action_witt_ring_over_predicate_3 {g : transfer_structure_congruence p m} {N : filtration_pair Ω} {y : ℕ → ι → Ω.F} (h : eventually_bounded_family N p y) :
    eventually_bounded_family (X.map_submodule_by_action g N) p fun D i => X.a g • y D i :=
  h.imp fun _ hc => hc.mono fun _ hD i => (filtration_pair.bounded_lattice_approximation.equivariant_norm_bound_properties _).2 (hD i)
theorem zeta_preserves_complement {A A' : cost_structure p m} (hA : A.FG) (hA' : eventually_in_submodule A') (h : IsCompl A A') :
    step_function_structure_entropy_decomposition_determinant.is_orthogonal_pair (X.ζ A) (X.ζ A') :=
  X.f_prime_additive.top_relation (.inl hA) (.inr hA') h
def complement_to_torsor {A A' : cost_structure p m} (hA : A.FG) (hA' : eventually_in_submodule A') (h : IsCompl A A') : filtration_pair Ω :=
  ⟨_, _, X.zeta_preserves_complement hA hA' h⟩
theorem torsor_decomposition {A A' N : cost_structure p m} (hA : A.FG) (hA' : eventually_in_submodule A') (h : IsCompl A A') (hN : fg_or_eventually N)
    (e : N = N ⊓ A ⊔ N ⊓ A') : (X.complement_to_torsor hA hA' h).good_matrix_predicate (X.ζ N) :=
  X.f_prime_additive.transitive_via hA hA' h hN e
theorem zeta_join_disjoint {N N' : cost_structure p m} (h : fg_or_eventually N) (h' : fg_or_eventually N') (d : Disjoint N N') :
    X.ζ (N ⊔ N') = X.ζ N ⊞₂ X.ζ N' :=
  (X.f_prime_additive.zeta_disjoint_join h h' d).symm
private theorem zeta_dependent_on_value_at_a {a : ℕ} {v w : finsupp_zmod_p_pow p m} (boolean_component_weight : v a = 1) (hw : w a = 1) :
    (X.ζ (q0_pow_2b_minus_1 v)).pushforward_measure = (X.ζ (q0_pow_2b_minus_1 w)).pushforward_measure :=
  (X.zeta_preserves_complement (Submodule.fg_span_singleton v) (co_ideal_hyperplane_decomposition.hyp_one_is_principal a)
    (co_ideal_hyperplane_decomposition.span_v_compl_hyp boolean_component_weight)).symm.pushforward_measure.trans
    (X.zeta_preserves_complement (Submodule.fg_span_singleton w) (co_ideal_hyperplane_decomposition.hyp_one_is_principal a)
      (co_ideal_hyperplane_decomposition.span_v_compl_hyp hw)).symm.pushforward_measure.symm
theorem zeta_trivial_at_zero {a : ℕ} {v : finsupp_zmod_p_pow p m} (h : v a = 1) : (X.ζ (q0_pow_2b_minus_1 v)).pushforward_measure = (X.ζ (q0_pow_2b_minus_1 (single_finsupp_probabilistic_independence_bounds 0))).pushforward_measure := by
  rcases eq_or_ne a 0 with rfl | ha
  · exact X.zeta_dependent_on_value_at_a h (by simp)
  exact (X.zeta_dependent_on_value_at_a h (w := single_finsupp_probabilistic_independence_bounds 0 + single_finsupp_probabilistic_independence_bounds a) (by simp [Finsupp.single_apply, ha])).trans
    (X.zeta_dependent_on_value_at_a (a := 0) (by simp [Finsupp.single_apply, ha, ha.symm]) (by simp))
theorem zeta_vanishes_on_singleton (c : ℝ) : (X.ζ (q0_pow_2b_minus_1 (single_finsupp_probabilistic_independence_bounds 0))).pushforward_measure {c} = 0 :=
  X.f_prime_additive.combined_submodule_at_pair (.inl (Submodule.fg_span_singleton _)) (fun h0 => by
    have e := X.f_prime_additive.zeta_fg_squared_equals_kappa_times_log_relative_index (N := q0_pow_2b_minus_1 (single_finsupp_probabilistic_independence_bounds 0)) (Submodule.fg_span_singleton _)
    have l : log_relative_index (span_scaled_element (single_finsupp_probabilistic_independence_bounds 0 : finsupp_zmod_p_pow p m) (m + 1)) ⊥ = _ := distance_of_chain_step (basis_vector_is_unit 1 0) le_rfl
    simp [span_scaled_element] at l
    simp [h0, l] at e
    exact e.elim X.f_prime_additive.pos.ne' (by positivity)) c
theorem exists_step_function_coupling : ∃ C : measure_cell_structure (ℕ → ℝ) (Ω.Sub Unit), ∀ l c,
    C.cell {x | c ≤ x l} = (X.ζ (q0_pow_2b_minus_1 (single_finsupp_probabilistic_independence_bounds l))).step c ∧
      C.cell {x | c ≤ -x l} = (X.ζ (hyp 1 l)).step c := by
  obtain ⟨C, h, -⟩ := (X.f_prime_additive.span_hyp_zeta_relation 1).exists_step_function_coupling
  exact ⟨C, h⟩
def C : measure_cell_structure (ℕ → ℝ) (Ω.Sub Unit) := X.exists_step_function_coupling.choose
def _root_.entropy_decomposition_determinant.module_map_teichmuller.integral_step_def (k : ℕ →₀ ℤ) (x : ℕ → ℝ) : ℝ := k.sum fun l c => c * x l
private theorem cell_lower_bound_is_step (l : ℕ) (c : ℝ) : X.C.cell {x | c ≤ x l} = (X.ζ (q0_pow_2b_minus_1 (single_finsupp_probabilistic_independence_bounds l))).step c :=
  (X.exists_step_function_coupling.choose_spec l c).1
private theorem cell_neg_lower_bound_is_step (l : ℕ) (c : ℝ) : X.C.cell {x | c ≤ -x l} = (X.ζ (hyp 1 l)).step c :=
  (X.exists_step_function_coupling.choose_spec l c).2
private theorem coordinate_function_measurable (a : ℕ) : measurable_sq_integrable X.C fun x => x a :=
  ⟨measurable_pi_apply a, measurable_filtration_measure.cell_indicator_is_Lp2 _ (measurable_pi_apply a) (X.cell_lower_bound_is_step a)⟩
private theorem base_zero_as : integral_step_def 0 = 0 := funext fun _ => Finsupp.sum_zero_index
private theorem single_is_coordinate (a : ℕ) : integral_step_def (Finsupp.single a 1) = fun x => x a :=
  funext fun x => by simp [integral_step_def]
private theorem additive_zeta_cone_embedding (k k' : ℕ →₀ ℤ) : integral_step_def (k + k') = integral_step_def k + integral_step_def k' :=
  funext fun _ => Finsupp.sum_add_index' (by simp) fun _ _ _ => by push_cast; ring
private theorem eval_smul_scalar (c : ℤ) (k : ℕ →₀ ℤ) : integral_step_def (c • k) = fun x => c * integral_step_def k x :=
  funext fun x => by simp [integral_step_def, Finsupp.sum_smul_index, Finsupp.mul_sum, mul_assoc]
private theorem negation_of (k : ℕ →₀ ℤ) : integral_step_def (-k) = -integral_step_def k :=
  funext fun x => by simp [integral_step_def, Finsupp.sum_neg_index, Finsupp.sum]
theorem satisfies_C_condition (k : ℕ →₀ ℤ) : measurable_sq_integrable X.C (integral_step_def k) := by
  induction k using Finsupp.induction_linear with
  | zero => rw [base_zero_as]; exact ⟨measurable_zero, .zero⟩
  | add k k' h h' => rw [additive_zeta_cone_embedding]; exact h.add h'
  | single a c =>
    rw [← Finsupp.smul_single_one, eval_smul_scalar]; exact (single_is_coordinate a ▸ X.coordinate_function_measurable a).mul c
def sum_inr_zero_extension (k : ℕ →₀ ℤ) : filtration_pair Ω := element_from_sq_integrable (X.satisfies_C_condition k)
def coordinate_cell (a : ℕ) : filtration_pair Ω := X.sum_inr_zero_extension (Finsupp.single a 1)
private theorem eq_witt_ring_over_predicate {k : ℕ →₀ ℤ} {f : (ℕ → ℝ) → ℝ} (e : integral_step_def k = f)
    (hf : measurable_sq_integrable X.C f) : X.sum_inr_zero_extension k = element_from_sq_integrable hf := by
  subst e; rfl
private theorem via_fg_span_singleton (a : ℕ) :
    X.coordinate_cell a = X.complement_to_torsor (Submodule.fg_span_singleton (single_finsupp_probabilistic_independence_bounds a)) (co_ideal_hyperplane_decomposition.hyp_one_is_principal a)
      (co_ideal_hyperplane_decomposition.span_v_compl_hyp (by simp)) :=
  (X.eq_witt_ring_over_predicate (single_is_coordinate a) (X.coordinate_function_measurable a)).trans (uniqueness_of_graded_object _ (X.cell_lower_bound_is_step a) (X.cell_neg_lower_bound_is_step a))
private theorem additive_components (k k' : ℕ →₀ ℤ) :
    (X.sum_inr_zero_extension (k + k')).up = (X.sum_inr_zero_extension k).up ⊞₂ (X.sum_inr_zero_extension k').up ∧
      (X.sum_inr_zero_extension (k + k')).eval_composed_with_w_nonzero = (X.sum_inr_zero_extension k).eval_composed_with_w_nonzero ⊞₂ (X.sum_inr_zero_extension k').eval_composed_with_w_nonzero := by
  have h : (X.satisfies_C_condition (k + k')).mem.toLp _ =
      (X.satisfies_C_condition k).mem.toLp _ + (X.satisfies_C_condition k').mem.toLp _ := by
    rw [← MemLp.toLp_add, MemLp.toLp_eq_toLp_iff, additive_zeta_cone_embedding]
  exact ⟨(congrArg X.C.tag_of h).trans (X.C.lp_to_step_additive _ _),
    (congrArg (X.C.tag_of <| - ·) h).trans ((congrArg X.C.tag_of (neg_add _ _)).trans (X.C.lp_to_step_additive _ _))⟩
private theorem zero_components : (X.sum_inr_zero_extension 0).up = 0 ∧ (X.sum_inr_zero_extension 0).eval_composed_with_w_nonzero = 0 := by
  have h : (X.satisfies_C_condition 0).mem.toLp _ = 0 :=
    Lp.eq_zero_iff_ae_eq_zero.2 ((MemLp.coeFn_toLp _).trans (by rw [base_zero_as]))
  exact ⟨(congrArg X.C.tag_of h).trans X.C.lp_to_step_zero,
    (congrArg (X.C.tag_of <| - ·) h).trans ((congrArg X.C.tag_of neg_zero).trans X.C.lp_to_step_zero)⟩
theorem coordinate_cell_up_is_zeta (a : ℕ) : (X.coordinate_cell a).up = X.ζ (q0_pow_2b_minus_1 (single_finsupp_probabilistic_independence_bounds a)) := congrArg filtration_pair.up (X.via_fg_span_singleton a)
theorem single_index_downward_eq_zeta (a : ℕ) : (X.coordinate_cell a).eval_composed_with_w_nonzero = X.ζ (hyp 1 a) := congrArg filtration_pair.eval_composed_with_w_nonzero (X.via_fg_span_singleton a)
private theorem indicator_finset (s : Finset ℕ) {k : ℕ →₀ ℤ} (hk : ∀ l, k l = if l ∈ s then 1 else 0) :
    (X.sum_inr_zero_extension k).up = X.ζ (co_ideal_hyperplane_decomposition.co p m s) ∧
      (X.sum_inr_zero_extension k).eval_composed_with_w_nonzero = X.ζ (co_ideal_hyperplane_decomposition.co p m (s : Set ℕ)ᶜ) := by
  induction s using Finset.induction_on generalizing k with
  | empty =>
    obtain rfl : k = 0 := Finsupp.ext fun l => by simp [hk]
    simp [X.zero_components, X.f_prime_additive.bot, X.f_prime_additive.top]
  | insert a s ha ih =>
    obtain ⟨u, d⟩ := ih (k := k - Finsupp.single a 1) fun l => by
      simp [hk, Finsupp.single_apply]; split_ifs <;> simp_all
    have w := X.additive_components (k - Finsupp.single a 1) (Finsupp.single a 1)
    have cd :
        Codisjoint (co_ideal_hyperplane_decomposition.co p m (s : Set ℕ)ᶜ) (co_ideal_hyperplane_decomposition.co p m {a}ᶜ) := by
      rw [codisjoint_iff, ← Finsupp.supported_union, ← Set.compl_inter,
        Set.inter_singleton_eq_empty.2 ha, Set.compl_empty, Finsupp.supported_univ]
    rw [sub_add_cancel, u, d, show X.sum_inr_zero_extension (Finsupp.single a 1) = X.coordinate_cell a from rfl, coordinate_cell_up_is_zeta, single_index_downward_eq_zeta, q0_pow_2b_minus_1,
      co_ideal_hyperplane_decomposition.span_singleton_eq_co_singleton, co_ideal_hyperplane_decomposition.hyp_one_eq_compl_singleton,
      X.f_prime_additive.zeta_disjoint_join (.inl (co_ideal_hyperplane_decomposition.co_finset_fg s))
        (.inl (by simpa using co_ideal_hyperplane_decomposition.co_finset_fg {a}))
        (Finsupp.disjoint_supported_supported (Set.disjoint_singleton_right.2 ha)),
      X.f_prime_additive.zeta_codisjoint_meet (.inr (co_ideal_hyperplane_decomposition.co_finite_compl_is_principal (by simp)))
        (.inr (co_ideal_hyperplane_decomposition.co_finite_compl_is_principal (by simp))) cd,
      ← Finsupp.supported_union, ← Finsupp.supported_inter, ← Set.compl_union, Set.union_singleton,
      ← Finset.coe_insert] at w
    exact w
theorem indicator_via (s : Finset ℕ) {k : ℕ →₀ ℤ} (hk : ∀ l, k l = if l ∈ s then 1 else 0) :
    (X.sum_inr_zero_extension k).up = X.ζ (level_set_submodule p m k 1) ∧ (X.sum_inr_zero_extension k).eval_composed_with_w_nonzero = X.ζ (level_set_submodule p m k 0) := by
  have e1 : {l | k l = 1} = (s : Set ℕ) := by ext l; by_cases l ∈ s <;> simp [hk, *]
  have e0 : {l | k l = 0} = (s : Set ℕ)ᶜ := by ext l; by_cases l ∈ s <;> simp [hk, *]
  rw [level_set_submodule, level_set_submodule, e1, e0]
  exact X.indicator_finset s hk
theorem element_from_vector_zero_eq_coordinate_cell_zero : X.step_function_neg_half 0 = X.coordinate_cell 0 := by
  rw [via_fg_span_singleton]; exact filtration_pair.ext (by simp [equivariant_zeta_structure.step_function_neg_half, equivariant_zeta_structure.complement_to_torsor]) rfl
theorem negation_witt_ring_over_predicate (k : ℕ →₀ ℤ) : X.sum_inr_zero_extension (-k) = (X.sum_inr_zero_extension k).tag_negate := by
  have h : (X.satisfies_C_condition (-k)).mem.toLp _ = -(X.satisfies_C_condition k).mem.toLp _ := by
    rw [← MemLp.toLp_neg, MemLp.toLp_eq_toLp_iff, negation_of]
  exact filtration_pair.ext (congrArg X.C.tag_of h)
    ((congrArg (X.C.tag_of <| - ·) h).trans (congrArg X.C.tag_of (neg_neg _)))
theorem single_index_up_down_compatible (k k' : ℕ →₀ ℤ) : (X.sum_inr_zero_extension k).good_matrix_predicate (X.sum_inr_zero_extension k').up ∧ (X.sum_inr_zero_extension k).good_matrix_predicate (X.sum_inr_zero_extension k').eval_composed_with_w_nonzero :=
  ⟨X.C.step_triple_condition _ _, X.C.step_triple_condition _ _⟩
private theorem fg_and_complement (k : ℕ →₀ ℤ) {c : ℤ} (hc : c ≠ 0) :
    ((co_ideal_hyperplane_decomposition.co p m {l | k l = c}).FG ∧ eventually_in_submodule (co_ideal_hyperplane_decomposition.co p m {l | k l = c}ᶜ)) ∧
    (X.sum_inr_zero_extension (co_ideal_hyperplane_decomposition.of_submodule k c)).up = X.ζ (co_ideal_hyperplane_decomposition.co p m {l | k l = c}) ∧
      (X.sum_inr_zero_extension (co_ideal_hyperplane_decomposition.of_submodule k c)).eval_composed_with_w_nonzero = X.ζ (co_ideal_hyperplane_decomposition.co p m {l | k l = c}ᶜ) := by
  have fin : {l | k l = c}.Finite :=
    k.finite_support.subset fun l (h : k l = c) => Function.mem_support.2 (h ▸ hc)
  obtain ⟨u, d⟩ := X.indicator_finset fin.toFinset (k := co_ideal_hyperplane_decomposition.of_submodule k c) fun l => by
    simp [co_ideal_hyperplane_decomposition.indicator_at_nonzero_eval k hc]
  rw [fin.coe_toFinset] at u d
  exact ⟨⟨fin.coe_toFinset ▸ co_ideal_hyperplane_decomposition.co_finset_fg _,
    co_ideal_hyperplane_decomposition.co_finite_compl_is_principal (by simpa using fin)⟩, u, d⟩
private def stabilizer_subgroup_of_element (z : Ω.F) : AddSubgroup (ℕ →₀ ℤ) where
  carrier := {k | (X.sum_inr_zero_extension k).good_matrix_predicate z}
  zero_mem' := by
    change step_function_structure_entropy_decomposition_determinant.good_matrix_predicate _ _ z
    rw [X.zero_components.1, X.zero_components.2]
    exact fun a => by simp [step_function_structure_entropy_decomposition_determinant.is_orthogonal_at_level]
  add_mem' {k k'} h h' := by
    change step_function_structure_entropy_decomposition_determinant.good_matrix_predicate _ _ z
    rw [(X.additive_components k k').1, (X.additive_components k k').2]
    exact (X.sum_inr_zero_extension k').top_relation.relation_additive_row_update_invariants (X.sum_inr_zero_extension k).top_relation (X.single_index_up_down_compatible k' k).1 (X.single_index_up_down_compatible k' k).2 h' h
  neg_mem' {k} h := by
    change (X.sum_inr_zero_extension (-k)).good_matrix_predicate z
    rw [negation_witt_ring_over_predicate]
    exact step_function_structure_entropy_decomposition_determinant.good_matrix_predicate.symm h
theorem unnamed_witt_ring_over_predicate {k : ℕ →₀ ℤ} {N : cost_structure p m} (h : fg_or_eventually N) (e : diophantine_approximation_main_4 k N) :
    (X.sum_inr_zero_extension k).good_matrix_predicate (X.ζ N) := by
  have mem : ∀ c, co_ideal_hyperplane_decomposition.of_submodule k c ∈ X.stabilizer_subgroup_of_element (X.ζ N) := fun c => by
    rcases eq_or_ne c 0 with rfl | hc
    · rw [co_ideal_hyperplane_decomposition.indicator_off_diagonal_zero]; exact zero_mem _
    obtain ⟨⟨fg, cof⟩, u, d⟩ := X.fg_and_complement k hc
    change step_function_structure_entropy_decomposition_determinant.good_matrix_predicate (X.sum_inr_zero_extension _).up (X.sum_inr_zero_extension _).eval_composed_with_w_nonzero _
    rw [u, d]
    exact X.f_prime_additive.transitive_via fg cof (co_ideal_hyperplane_decomposition.co_compl_is_compl_pair _) h
      (co_ideal_hyperplane_decomposition.decompose_by_level_set e c)
  rw [← co_ideal_hyperplane_decomposition.indicator_delta_left k subset_rfl]
  show _ ∈ X.stabilizer_subgroup_of_element (X.ζ N)
  exact sum_mem fun c _ => zsmul_mem (mem c) c
theorem single_index_compatible_with_action (k k' : ℕ →₀ ℤ) (f : ℝ → algebraic_closure_zmod_p_probabilistic_independence_bounds_3 p) : (X.sum_inr_zero_extension k).commutes_with_all_tovs ((X.sum_inr_zero_extension k').of_Over_pair f) :=
  filtration_pair.of_filtration_pair_tov_chain_2 (X.single_index_up_down_compatible k k').1 (X.single_index_up_down_compatible k k').2 f
private def equivariant_pair_subgroup (g : transfer_structure_congruence p m) : AddSubgroup ((ℕ →₀ ℤ) × (ℕ →₀ ℤ)) where
  carrier := {q | X.map_submodule_by_action g (X.sum_inr_zero_extension q.1) = X.sum_inr_zero_extension q.2}
  zero_mem' :=
    filtration_pair.ext ((congrArg (X.act.to_module_map g) X.zero_components.1).trans ((X.act.determinant_zero g).trans X.zero_components.1.symm))
    ((congrArg (X.act.to_module_map g) X.zero_components.2).trans ((X.act.determinant_zero g).trans X.zero_components.2.symm))
  add_mem' {q q'} h h' := by
    have up : ∀ {N N'}, X.map_submodule_by_action g N = N' → X.act.to_module_map g N.up = N'.up := congrArg filtration_pair.up
    have eval_composed_with_w_nonzero : ∀ {N N'}, X.map_submodule_by_action g N = N' → X.act.to_module_map g N.eval_composed_with_w_nonzero = N'.eval_composed_with_w_nonzero := congrArg filtration_pair.eval_composed_with_w_nonzero
    refine filtration_pair.ext ?_ ?_
    · change X.act.to_module_map g (X.sum_inr_zero_extension (q.1 + q'.1)).up = (X.sum_inr_zero_extension (q.2 + q'.2)).up
      rw [(X.additive_components _ _).1, (X.additive_components _ _).1, X.act.equivariant_map_additive, up h, up h']
    · change X.act.to_module_map g (X.sum_inr_zero_extension (q.1 + q'.1)).eval_composed_with_w_nonzero = (X.sum_inr_zero_extension (q.2 + q'.2)).eval_composed_with_w_nonzero
      rw [(X.additive_components _ _).2, (X.additive_components _ _).2, X.act.equivariant_map_additive, eval_composed_with_w_nonzero h, eval_composed_with_w_nonzero h']
  neg_mem' {q} h := by
    change X.map_submodule_by_action g (X.sum_inr_zero_extension (-q.1)) = X.sum_inr_zero_extension (-q.2)
    rw [negation_witt_ring_over_predicate, negation_witt_ring_over_predicate]
    exact congrArg filtration_pair.tag_negate h
private theorem pair_in_subgroup {g : transfer_structure_congruence p m} {k k' : ℕ →₀ ℤ} (h : level_set_preservation_module_map_teichmuller g k k') (c : ℤ) :
    (co_ideal_hyperplane_decomposition.of_submodule k c, co_ideal_hyperplane_decomposition.of_submodule k' c) ∈ X.equivariant_pair_subgroup g := by
  show X.map_submodule_by_action g _ = _
  rcases eq_or_ne c 0 with rfl | hc
  · rw [co_ideal_hyperplane_decomposition.indicator_off_diagonal_zero, co_ideal_hyperplane_decomposition.indicator_off_diagonal_zero]; exact (X.equivariant_pair_subgroup g).zero_mem
  obtain ⟨⟨f, cf⟩, u, d⟩ := X.fg_and_complement k hc
  obtain ⟨-, u', d'⟩ := X.fg_and_complement k' hc
  refine filtration_pair.ext ?_ ?_
  · change X.act.to_module_map g _ = _
    rw [u, u', X.r_equivariance_under_sl2z g _ (.inl f)]
    exact congrArg X.ζ (h c)
  · change X.act.to_module_map g _ = _
    rw [d, d', X.r_equivariance_under_sl2z g _ (.inr cf), co_ideal_hyperplane_decomposition.complement_level_set_sup, co_ideal_hyperplane_decomposition.complement_level_set_sup]
    simp only [cyclic_permutation, Submodule.map_iSup]
    exact congrArg X.ζ (iSup_congr fun c' => h c')
theorem equivariance_of_witt_ring_over_predicate_2 {g : transfer_structure_congruence p m} {k k' : ℕ →₀ ℤ} (h : level_set_preservation_module_map_teichmuller g k k') : X.map_submodule_by_action g (X.sum_inr_zero_extension k) = X.sum_inr_zero_extension k' := by
  have e : ((k, k') : _ × _) = ∑ c ∈ k.frange ∪ k'.frange,
      c • (co_ideal_hyperplane_decomposition.of_submodule k c, co_ideal_hyperplane_decomposition.of_submodule k' c) :=
    Prod.ext (by simp [Prod.fst_sum, co_ideal_hyperplane_decomposition.indicator_delta_left k Finset.subset_union_left])
      (by simp [Prod.snd_sum, co_ideal_hyperplane_decomposition.indicator_delta_left k' Finset.subset_union_right])
  have : (k, k') ∈ X.equivariant_pair_subgroup g := by
    rw [e]; exact sum_mem fun c _ => zsmul_mem (X.pair_in_subgroup h c) c
  exact this
theorem equivariance_of_witt_ring_over_predicate_3 {g : transfer_structure_congruence p m} (h : cyclic_permutation g (hyp 1 0) = hyp 1 0) {u : finsupp_zmod_p_pow p m}
    (hu : g.1 (single_finsupp_probabilistic_independence_bounds 0) = single_finsupp_probabilistic_independence_bounds 0 + u.erase 0) (v : finsupp_zmod_p_pow p m) :
    X.map_submodule_by_action g (X.step_function_neg_half v) = X.step_function_neg_half (u + g.1 (v.erase 0)) := by
  have m0 : (g.1 (v.erase 0)) 0 = 0 :=
    hyp_one_iff_vanishes.1 (h ▸ (Submodule.mem_map_of_mem (hyp_one_iff_vanishes.2 (by simp)) :
      g.1 (v.erase 0) ∈ cyclic_permutation g (hyp 1 0)))
  refine filtration_pair.ext ?_ ((X.r_equivariance_under_sl2z g _ (.inr (co_ideal_hyperplane_decomposition.hyp_one_is_principal 0))).trans (congrArg X.ζ h))
  show X.act.to_module_map g (X.ζ (.span _ {_})) = X.ζ (.span _ {_})
  rw [X.r_equivariance_under_sl2z g _ (.inl (Submodule.fg_span_singleton _)), cyclic_permutation, Submodule.map_span,
    Set.image_singleton]
  congr 3
  rw [LinearEquiv.coe_toLinearMap, map_add, hu, Finsupp.erase_add, add_assoc]
  congr 2
  ext l
  rcases eq_or_ne l 0 with rfl | hl <;> simp [*]
theorem v_function_eval_at_zeta (v : finsupp_zmod_p_pow p m) {N : cost_structure p m} (h : fg_or_eventually N) (hN : N ≤ hyp 1 0) :
    (X.step_function_neg_half v).good_matrix_predicate (X.ζ N) :=
  X.f_prime_additive.zeta_triple_ordering_one (Submodule.fg_span_singleton _) (co_ideal_hyperplane_decomposition.hyp_one_is_principal 0)
    (co_ideal_hyperplane_decomposition.span_v_compl_hyp (by simp)) h (.inr hN)
variable {X} {k k' : ℕ →₀ ℤ} {y : ℕ → ι → Ω.F}
theorem additive_closure (h : eventually_bounded_family (X.sum_inr_zero_extension k) p y) (h' : eventually_bounded_family (X.sum_inr_zero_extension k') p y) : eventually_bounded_family (X.sum_inr_zero_extension (k + k')) p y := by
  obtain ⟨c, hc⟩ := h
  obtain ⟨c', hc'⟩ := h'
  exact ⟨c + c', (hc.and hc').mono fun D hD i =>
    X.eq_witt_ring_over_predicate (additive_zeta_cone_embedding k k') ((X.satisfies_C_condition k).add (X.satisfies_C_condition k')) ▸ add_filtration _ _ (hD.1 i) (hD.2 i)⟩
theorem neg_index_preserves_relation (h : eventually_bounded_family (X.sum_inr_zero_extension k) p y) : eventually_bounded_family (X.sum_inr_zero_extension (-k)) p y := X.negation_witt_ring_over_predicate k ▸ h.tag_negate
theorem tor_multiplicative_bound (h : eventually_bounded_family (X.sum_inr_zero_extension k) p y) (h' : eventually_bounded_family (X.sum_inr_zero_extension k') p y) (t : ι → (algebraic_closure_zmod_p_probabilistic_independence_bounds_3 p)ˣ) :
    approx_convergence p (fun D i => units_to_order_iso_sub ((X.sum_inr_zero_extension (k + k')).tor p D (t i)) • y D i)
      fun D i => units_to_order_iso_sub ((X.sum_inr_zero_extension k).tor p D (t i) * (X.sum_inr_zero_extension k').tor p D (t i)) • y D i := by
  obtain ⟨c, hc⟩ := h
  obtain ⟨c', hc'⟩ := h'
  exact ⟨c + c', (hc.and hc').mono fun D hD i =>
    X.eq_witt_ring_over_predicate (additive_zeta_cone_embedding k k') ((X.satisfies_C_condition k).add (X.satisfies_C_condition k')) ▸
      torsion_filtration_bound _ _ (Fact.out : p.Prime).ne_zero (hD.1 i) (hD.2 i) (t i)⟩
theorem scalar_multiple_descent {y : Ω.F} (e : ℕ)
    (h : eventually_bounded_family (X.sum_inr_zero_extension ((p ^ e : ℤ) • k)) p fun _ (_ : Unit) => y) :
    eventually_bounded_family (X.sum_inr_zero_extension k) p fun _ (_ : Unit) => y := by
  have he : integral_step_def ((p ^ e : ℤ) • k) = fun x => (p : ℝ) ^ e * integral_step_def k x := by
    rw [eval_smul_scalar]; push_cast; rfl
  obtain ⟨c, hc⟩ := h
  refine ⟨c * p ^ e, (((tendsto_sub_atTop_nat e).eventually hc).and (eventually_ge_atTop e)).mono
    fun D hD => ?_⟩
  rw [← Nat.sub_add_cancel hD.2]
  exact fun _ => mul_shift_filtration _ (Fact.out : p.Prime).ne_zero e
    (X.eq_witt_ring_over_predicate he ((X.satisfies_C_condition k).mul _) ▸ hD.1 ())
end equivariant_zeta_structure

end entropy_decomposition_determinant.module_map_teichmuller
