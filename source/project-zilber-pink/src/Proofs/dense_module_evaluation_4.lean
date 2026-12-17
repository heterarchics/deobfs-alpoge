module

public import Proofs.zmod_span_decomposition

namespace entropy_decomposition_determinant.structure_equiv_lift.entropy_decomposition_determinant.probabilistic_independence_bounds
export _root_.entropy_decomposition_determinant.probabilistic_independence_bounds (group_action_on_matroid W_const_eq_zero is_nonzero_vanishing_eventually eventually_basis_fixing_subgroup eventually_identity_linear_equiv_subgroup H)
export _root_.entropy_decomposition_determinant.probabilistic_independence_bounds (full_equivalence_data inner_disjoint_support_zero equiv_is_measurable dual_eval_map eval_smul_probabilistic_independence_bounds_3 omega_comap)
export _root_.entropy_decomposition_determinant.probabilistic_independence_bounds (t_pow_r_eq renaming_hom_eval renaming_hom_preserves_renaming independent_implies_convolution_surjective_mod_p indep_pair_iff_probabilistic_independence_bounds_3)
end entropy_decomposition_determinant.structure_equiv_lift.entropy_decomposition_determinant.probabilistic_independence_bounds
namespace entropy_decomposition_determinant.structure_equiv_lift.entropy_decomposition_determinant.probabilistic_independence_bounds.eventually_identity_linear_equiv_subgroup
export _root_.entropy_decomposition_determinant.probabilistic_independence_bounds.eventually_identity_linear_equiv_subgroup (monotone_predicate_le eventually_identity_stabilized_eventually)
end entropy_decomposition_determinant.structure_equiv_lift.entropy_decomposition_determinant.probabilistic_independence_bounds.eventually_identity_linear_equiv_subgroup
namespace entropy_decomposition_determinant.structure_equiv_lift.entropy_decomposition_determinant.probabilistic_independence_bounds.proper_analytic_action_data
export _root_.entropy_decomposition_determinant.probabilistic_independence_bounds.proper_analytic_action_data (comp)
end entropy_decomposition_determinant.structure_equiv_lift.entropy_decomposition_determinant.probabilistic_independence_bounds.proper_analytic_action_data
namespace entropy_decomposition_determinant.structure_equiv_lift
end entropy_decomposition_determinant.structure_equiv_lift
open entropy_decomposition_determinant.structure_equiv_lift

@[expose] public section

open Filter Topology MeasureTheory

open scoped NNReal BigOperators

set_option linter.dupNamespace false

noncomputable section

namespace entropy_decomposition_determinant.structure_equiv_lift.entropy_decomposition_determinant.probabilistic_independence_bounds
open _root_.entropy_decomposition_determinant _root_.entropy_decomposition_determinant.probabilistic_independence_bounds

open normed_smul_metric_space katet_metric_space

namespace dense_module_embedding

variable {p : ℕ} [Fact p.Prime] {W : alg_closure_zmod_p_probabilistic_independence_bounds p} {ι : ℕ ↪ ℕ}

theorem bounded_support_step.mono {s t : Finset ℕ} {φ : complex_structure_matrix p} (h : bounded_support_step s φ) (hst : s ⊆ t) :
    bounded_support_step t φ := fun l hl => h l fun hls => hl (hst hls)

theorem eventually_range {φ : complex_structure_matrix p} (h : is_nonzero_vanishing_eventually p φ) :
    ∀ᶠ n in atTop, bounded_support_step (Finset.range n) φ := by
  obtain ⟨N, hN⟩ := Filter.eventually_atTop.1 h.2
  exact Filter.eventually_atTop.2 ⟨N, fun n hn l hl => hN l (by simp at hl; omega)⟩

private theorem exists_range {s : Finset ℕ} {φ : complex_structure_matrix p} (h : bounded_support_step s φ) :
    ∃ n, bounded_support_step (Finset.range n) φ :=
  ⟨s.sup id + 1, h.mono fun _ hl =>
    Finset.mem_range.2 (Nat.lt_succ_of_le (Finset.le_sup (f := id) hl))⟩

theorem bounded_support_step.implies_dense_module_evaluation {s : Finset ℕ} {φ : complex_structure_matrix p} (h : bounded_support_step s φ) (h₀ : φ ≠ 0) : is_nonzero_vanishing_eventually p φ :=
  let ⟨n, hn⟩ := exists_range h
  ⟨h₀, Filter.eventually_atTop.2 ⟨n, fun m hm => hn m (by simpa using hm)⟩⟩

theorem singleton_dense_module_evaluation (l : ℕ) : bounded_support_step {l} (dual_eval_map p l) := fun m hm => by
  simp_all [dual_eval_map]

def def_dense_module_evaluation (W : alg_closure_zmod_p_probabilistic_independence_bounds p) (ι : ℕ ↪ ℕ) (φ : complex_structure_matrix p) : W.M.F :=
  build_module_element W ι (Finset.range (sInf {n | bounded_support_step (Finset.range n) φ})) φ

theorem dense_approx_eq_finite_sum [W.IsDense] {s : Finset ℕ} {φ : complex_structure_matrix p} (h : bounded_support_step s φ) :
    def_dense_module_evaluation W ι φ = build_module_element W ι s φ := construction_independent_of_choice (Nat.sInf_mem (exists_range h)) h

theorem dense_approx_eq_singleton [W.IsDense] (l : ℕ) : def_dense_module_evaluation W ι (dual_eval_map p l) = indexed_module_construction W (image_finset_under_embedding_dense_module_evaluation p ι {l}) := by
  have h0 : gamma_condition W (eval_family_on_support ι (hyp {l} (dual_eval_map p l))) = gamma_condition W (fun _ : saturation_set => ()) := by
    refine W_eq_of_mutual_equiv (fun ω ω' _ => funext fun d => ?_) fun _ _ _ => rfl
    have hd : d.1 = 0 := Finsupp.ext fun m => by
      by_cases hm : m = l
      · subst hm; simpa [dual_eval_map] using d.2.2
      · exact Finsupp.notMem_support_iff.1 fun h => hm (by simpa using d.2.1 h)
    simp [eval_family_on_support, hd, four_point_cayley_matrix]
  rw [dense_approx_eq_finite_sum (singleton_dense_module_evaluation l), build_module_element, h0, W_const_eq_zero, midpoint_zero_left]

theorem eval_eq_eval_of_embedding (l : ℕ) : gamma_condition W (four_point_cayley_matrix p ι (e p l)) = gamma_condition W (coordinate_projection_probabilistic_independence_bounds (image_finset_under_embedding_dense_module_evaluation p ι {l})) := by
  refine W_eq_of_mutual_equiv (fun ω ω' h => ?_) fun ω ω' h => (eval_family_eq_iff_pointwise ι).2 fun m hm => ?_
  · simpa [e, eval_single_probabilistic_independence_bounds] using (eval_family_eq_iff_pointwise ι (s := {l})).1 h l (Finset.mem_singleton_self l)
  · simpa [Finset.mem_singleton.1 hm, e, eval_single_probabilistic_independence_bounds] using h

def project_all (ι : ℕ ↪ ℕ) : eventually_basis_fixing_subgroup p →* equiv_relabeling_as_monodromy_matrix :=
  (t_pow_r_eq p ι).comp (Subgroup.inclusion (show eventually_basis_fixing_subgroup p ≤ eventually_identity_linear_equiv_subgroup (ZMod p) from fun _ h => h))

theorem hom_action_compat (g : eventually_basis_fixing_subgroup p) (d : finsupp_zmod_p p) : loc_action (project_all ι g) (four_point_cayley_matrix p ι d) = four_point_cayley_matrix p ι (g.1 d) :=
  renaming_hom_eval ι prime_at_least_two _ d

def multiplicative_action_instance (W : alg_closure_zmod_p_probabilistic_independence_bounds p) (ι : ℕ ↪ ℕ) : group_action_on_matroid (eventually_basis_fixing_subgroup p) W.M where
  hom := (W.act.preimage_2 (project_all ι)).hom
  one := (W.act.preimage_2 (project_all ι)).one
  mul := (W.act.preimage_2 (project_all ι)).mul
  theta_log_map g := W.log_bound_invariant (project_all ι g)

theorem action_smul_eq_hom_smul (g : eventually_basis_fixing_subgroup p) (y : W.M.F) : (multiplicative_action_instance W ι).to_module_map g y = project_all ι g • y := rfl

theorem order_divides_action_preserves {g : eventually_identity_linear_equiv_subgroup (ZMod p)} {n : ℕ} (hg : eventually_identity_linear_equiv_subgroup.monotone_predicate_le g n) {d : finsupp_zmod_p p} (hd : mem_support_pair p n d) :
    mem_support_pair p n (g.1 d) := by
  have hle : Finsupp.supported (ZMod p) (ZMod p) (↑(Finset.range n) : Set ℕ) ≤
      (Finsupp.supported (ZMod p) (ZMod p) (↑(Finset.range n) : Set ℕ)).comap
        ((g : finsupp_zmod_p p ≃ₗ[ZMod p] finsupp_zmod_p p) : finsupp_zmod_p p →ₗ[ZMod p] finsupp_zmod_p p) := by
    nth_rw 1 [Finsupp.supported_eq_span_single]
    exact Submodule.span_le.2 fun _ ⟨l, hl, e⟩ =>
      e ▸ Finset.coe_subset.2 (hg.2 l (Finset.mem_range.1 hl))
  exact Finset.coe_subset.1 (hle ((Finsupp.mem_supported _ _).2 (Finset.coe_subset.2 hd)))

theorem dense_smul_equiv [W.IsDense] (g : eventually_basis_fixing_subgroup p) {φ : complex_structure_matrix p} (hφ : is_nonzero_vanishing_eventually p φ) :
    project_all ι g • def_dense_module_evaluation W ι φ = def_dense_module_evaluation W ι (φ ∘ₗ g.1.symm.toLinearMap) := by
  let inc := Subgroup.inclusion (show eventually_basis_fixing_subgroup p ≤ eventually_identity_linear_equiv_subgroup (ZMod p) from fun _ h => h)
  obtain ⟨n, hg, hg', hn⟩ := ((eventually_identity_linear_equiv_subgroup.eventually_identity_stabilized_eventually (inc g)).and
    ((eventually_identity_linear_equiv_subgroup.eventually_identity_stabilized_eventually (inc g⁻¹)).and (eventually_range hφ))).exists
  have hn' : bounded_support_step (Finset.range n) (φ ∘ₗ g.1.symm.toLinearMap) := fun l hl => by
    have hfix : g.1.symm (Finsupp.single l 1) = Finsupp.single l 1 := hg'.1 l (by simpa using hl)
    simpa [hfix] using hn l hl
  rw [dense_approx_eq_finite_sum hn, dense_approx_eq_finite_sum hn', group_action_on_construction, build_module_element,
    renaming_fixes_set (g := project_all ι g) (I := image_finset_under_embedding_dense_module_evaluation p ι (Finset.range n)) (renaming_hom_preserves_renaming ι prime_at_least_two hg)]
  congr 1
  refine W_eq_of_mutual_equiv (fun ω ω' h => funext fun d => ?_) (fun ω ω' h => funext fun d => ?_)
  · have key := congrFun h ⟨g.1 d.1, order_divides_action_preserves hg d.2.1, by simpa using d.2.2⟩
    have e := congrFun (hom_action_compat (ι := ι) g d.1)
    simp only [eval_family_on_support, loc_action, Function.comp] at key e ⊢
    rwa [e, e]
  · have key := congrFun h ⟨g.1.symm d.1, order_divides_action_preserves hg' d.2.1, d.2.2⟩
    have e := congrFun (hom_action_compat (ι := ι) g (g.1.symm d.1))
    simp only [eval_family_on_support, loc_action, Function.comp, LinearEquiv.apply_symm_apply] at key e ⊢
    rwa [← e, ← e]

theorem scalar_invariance_dense {c : ZMod p} (hc : c ≠ 0) (φ : complex_structure_matrix p) : def_dense_module_evaluation W ι (c • φ) = def_dense_module_evaluation W ι φ := by
  have hs : {n | bounded_support_step (Finset.range n) (c • φ)} = {n | bounded_support_step (Finset.range n) φ} := by
    ext n; simp [bounded_support_step, hc]
  have hh : ∀ s, hyp s (c • φ) = hyp s φ := fun s => by ext d; simp [hyp, hc]
  rw [def_dense_module_evaluation, def_dense_module_evaluation, hs, build_module_element, build_module_element, hh]

theorem nonzero_embedded_is_nonzero {d : finsupp_zmod_p p} (hd : d ≠ 0) : proper_analytic_action_data (four_point_cayley_matrix p ι d) :=
  proper_analytic_action_data.comp (independent_implies_convolution_surjective_mod_p ι (fun _ : Unit => d) (linearIndependent_unique_iff.2 hd))
    (equiv_is_measurable (Equiv.funUnique Unit _))

theorem lin_indep_pair_nonzero {d d' : finsupp_zmod_p p} (h : LinearIndependent (ZMod p) ![d, d']) :
    proper_analytic_action_data (pair_height_add (four_point_cayley_matrix p ι d) (four_point_cayley_matrix p ι d')) :=
  proper_analytic_action_data.comp (independent_implies_convolution_surjective_mod_p ι ![d, d'] h) (equiv_is_measurable (finTwoArrowEquiv _))

theorem basis_elements_lin_indep : LinearIndependent (ZMod p) ![e p 0, e p 1] :=
  LinearIndependent.pair_iff.2 fun s t hst => by
    simpa [e] using And.intro (congrArg (· 0) hst) (congrArg (· 1) hst)

theorem scalar_invariance_eval {c : ZMod p} (hc : c ≠ 0) (E : saturation_set → ZMod p) : gamma_condition W (fun ω => c * E ω) = gamma_condition W E :=
  W_eq_of_mutual_equiv (fun _ _ h => by simp only [h]) fun _ _ h => mul_left_cancel₀ hc h

theorem sum_swap_under_lin_indep {d d' : finsupp_zmod_p p} (h : LinearIndependent (ZMod p) ![d, d']) :
    gamma_condition W (four_point_cayley_matrix p ι (d + d')) ⊞₂ gamma_condition W (four_point_cayley_matrix p ι d') =
      gamma_condition W (four_point_cayley_matrix p ι d) ⊞₂ gamma_condition W (four_point_cayley_matrix p ι d') := by
  have h' := LinearIndependent.pair_add_left_iff.2 h
  rw [← (indep_pair_map_add_and_orthogonal (indep_pair_iff_probabilistic_independence_bounds_3.1 (lin_indep_pair_nonzero (ι := ι) h')).2.2).1,
    ← (indep_pair_map_add_and_orthogonal (indep_pair_iff_probabilistic_independence_bounds_3.1 (lin_indep_pair_nonzero (ι := ι) h)).2.2).1]
  refine W_eq_of_mutual_equiv (fun ω ω' e => ?_) (fun ω ω' e => ?_) <;>
    simp only [pair_height_add, Prod.mk.injEq, binary_form_additive] at e ⊢
  · exact ⟨by rw [e.1, e.2], e.2⟩
  · exact ⟨add_right_cancel (e.1.trans (by rw [e.2])), e.2⟩

variable [W.IsDense]

theorem dense_decomposition_pair {φ : complex_structure_matrix p} (hφ : bounded_support_step {0, 1} φ) {d : finsupp_zmod_p p} (hd : d ∈ hyp {0, 1} φ)
    (span : ∀ a b : ZMod p, φ (a • e p 0 + b • e p 1) = 0 →
      ∃ c : ZMod p, c • d = a • e p 0 + b • e p 1) :
    def_dense_module_evaluation W ι φ = gamma_condition W (four_point_cayley_matrix p ι d) ⊞₂ indexed_module_construction W (image_finset_under_embedding_dense_module_evaluation p ι {0, 1}) := by
  have hsub : hyp {0, 1} φ ⊆ Submodule.span (ZMod p) {d} := by
    intro d' hd'
    have h_frobenius_defect_eq : d' = d' 0 • e p 0 + d' 1 • e p 1 := by
      ext (_ | _ | l) <;> simp [e]
      exact Finsupp.notMem_support_iff.1 fun h => by simpa using hd'.1 h
    obtain ⟨c, hc⟩ := span (d' 0) (d' 1) (by rw [← h_frobenius_defect_eq]; exact hd'.2)
    exact Submodule.mem_span_singleton.2 ⟨c, hc.trans h_frobenius_defect_eq.symm⟩
  rw [dense_approx_eq_finite_sum hφ, build_module_element, span_singleton_generates_same_image hd hsub]

omit [W.IsDense] in
private theorem shift_rearrangement {n n' x y : W.M.F} (h : n ⊞₂ n' = 0) (hx : normed_smul_metric_space.valid_params_probabilistic_independence_bounds n n' x)
    (hy : normed_smul_metric_space.valid_params_probabilistic_independence_bounds n n' y) :
    (x ⊞₂ n) ⊞₂ (y ⊞₂ n) = ((x ⊞₂ y) ⊞₂ n) ⊞₂ n := by
  rw [← normed_smul_metric_space.valid_params_probabilistic_independence_bounds.shift_associativity h (hx.box h (zero_mem_congruence_set_proved h)) hy, op_commutativity (x ⊞₂ n) y,
    ← normed_smul_metric_space.valid_params_probabilistic_independence_bounds.shift_associativity h hy hx, op_commutativity y x]

theorem shifted_pair_addition_comm : def_dense_module_evaluation W ι (dual_eval_map p 0 + dual_eval_map p 1) ⊞₂ def_dense_module_evaluation W ι (dual_eval_map p 1) =
    def_dense_module_evaluation W ι (dual_eval_map p 0) ⊞₂ def_dense_module_evaluation W ι (dual_eval_map p 1) := by
  have s0 : (e p 0).support ⊆ {0, 1} := Finsupp.support_single_subset.trans (by simp)
  have s1 : (e p 1).support ⊆ {0, 1} := Finsupp.support_single_subset.trans (by simp)
  have sc_from_ack_two : ((-1 : ZMod p) • e p 1 + e p 0).support ⊆ {0, 1} :=
    Finsupp.support_add.trans (Finset.union_subset (Finsupp.support_smul.trans s1) s0)
  have hA := dense_decomposition_pair (W := W) (ι := ι) (φ := dual_eval_map p 0 + dual_eval_map p 1) (fun l hl => by
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hl
      simp [dual_eval_map, Ne.symm hl.1, Ne.symm hl.2]) ⟨sc_from_ack_two, by simp [dual_eval_map, e]⟩ fun a b h => ⟨a, by
      simp [dual_eval_map, e] at h
      rw [show b = -a by linear_combination h]
      module⟩
  have hB := dense_decomposition_pair (W := W) (ι := ι) (d := e p 0) ((singleton_dense_module_evaluation 1).mono (by simp))
    ⟨s0, by simp [dual_eval_map, e]⟩ fun a b h => ⟨a, by simp [dual_eval_map, e] at h; simp [h]⟩
  have hC := dense_decomposition_pair (W := W) (ι := ι) (d := e p 1) ((singleton_dense_module_evaluation 0).mono (by simp))
    ⟨s1, by simp [dual_eval_map, e]⟩ fun a b h => ⟨b, by simp [dual_eval_map, e] at h; simp [h]⟩
  have hi : LinearIndependent (ZMod p) ![(-1 : ZMod p) • e p 1, e p 0] := by
    rw [neg_one_smul, LinearIndependent.pair_neg_left_iff]
    exact LinearIndependent.pair_symm_iff.1 basis_elements_lin_indep
  have weight_inverse_exists := pairing_holds (W := W) (image_finset_under_embedding_dense_module_evaluation p ι {0, 1})
  have h := (op_commutativity _ _).trans weight_inverse_exists
  have par := fun {y : W.M.F} (hy : renaming_disjoint_stabilizer_probabilistic_independence_bounds_3 (image_finset_under_embedding_dense_module_evaluation p ι {0, 1}) y) =>
    normed_smul_metric_space.valid_params_probabilistic_independence_bounds.symm ((weight_inverse_exists.bilinear_form_tau_equivalence _).1 hy.transitive_via)
  rw [hA, hB, hC, shift_rearrangement h (par (support_subset_implies_membership sc_from_ack_two)) (par (support_subset_implies_membership s0)),
    shift_rearrangement h (par (support_subset_implies_membership s1)) (par (support_subset_implies_membership s0)),
    sum_swap_under_lin_indep hi, eval_smul_probabilistic_independence_bounds_3, scalar_invariance_eval (neg_ne_zero.2 one_ne_zero)]

def dense_embedding_construction_dense_module_evaluation_3 (W : alg_closure_zmod_p_probabilistic_independence_bounds p) [W.IsDense] (ι : ℕ ↪ ℕ) : full_equivalence_data (multiplicative_action_instance W ι) where
  F d := gamma_condition W (four_point_cayley_matrix p ι d)
  H := def_dense_module_evaluation W ι
  module_map_equiv g d _ := by rw [action_smul_eq_hom_smul, W_equivariance _ (eval_is_local d), hom_action_compat]
  module_map_eq g _ hφ := dense_smul_equiv g hφ
  f_map_smul c d hc := by rw [eval_smul_probabilistic_independence_bounds_3, scalar_invariance_eval hc]
  h_map_smul _ φ hc := scalar_invariance_dense hc φ
  mean := (loc_implies_of_construction (eval_is_local _)).step_mean
  weight_inverse_exists := by
    rw [eval_eq_eval_of_embedding, dense_approx_eq_singleton]
    exact pairing_holds _
  inner_product_zero := (indep_pair_map_add_and_orthogonal (indep_pair_iff_probabilistic_independence_bounds_3.1 (lin_indep_pair_nonzero basis_elements_lin_indep)).2.2).2
  inner_product_zero_3 := by
    rw [dense_approx_eq_singleton]
    exact inner_disjoint_support_zero (image_finset_disjoint ι (by simp)) (loc_implies_of_construction (eval_is_local _))
      (support_subset_implies_membership Finsupp.support_single_subset) (indexed_family_in_target_set _)
  orthogonality_eq := by
    rw [dense_approx_eq_singleton, dense_approx_eq_singleton]
    exact inner_disjoint_support_zero (image_finset_disjoint ι (by simp)) (indexed_family_is_closed _) (indexed_family_in_target_set _) (indexed_family_in_target_set _)
  f_add_indep_swap := sum_swap_under_lin_indep basis_elements_lin_indep
  h_entropy_sum_eq := shifted_pair_addition_comm

end dense_module_embedding

end entropy_decomposition_determinant.structure_equiv_lift.entropy_decomposition_determinant.probabilistic_independence_bounds
