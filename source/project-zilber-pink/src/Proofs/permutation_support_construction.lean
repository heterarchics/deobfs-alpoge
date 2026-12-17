module

public import Proofs.dense_orbit_bracket_invariance

public import Proofs.equivariant_embedding_construction_2

import Proofs.agreement_on_index_sets

namespace entropy_decomposition_determinant.structure_equiv_lift.entropy_decomposition_determinant.probabilistic_independence_bounds.embedding_homomorphism_construction
export _root_.entropy_decomposition_determinant.probabilistic_independence_bounds.embedding_homomorphism_construction (coeff_basis_outside_range)
end entropy_decomposition_determinant.structure_equiv_lift.entropy_decomposition_determinant.probabilistic_independence_bounds.embedding_homomorphism_construction
namespace entropy_decomposition_determinant.structure_equiv_lift.entropy_decomposition_determinant.probabilistic_independence_bounds
export _root_.entropy_decomposition_determinant.probabilistic_independence_bounds (twist_by_subgroup_element smul_F_eq_F_move membership_implies_pairing finsupp_perm_as_gl_element comap_domain_linear restrict_embed_inverse)
export _root_.entropy_decomposition_determinant.probabilistic_independence_bounds (lmap_domain_finsupp)
end entropy_decomposition_determinant.structure_equiv_lift.entropy_decomposition_determinant.probabilistic_independence_bounds
namespace entropy_decomposition_determinant.structure_equiv_lift
end entropy_decomposition_determinant.structure_equiv_lift
open entropy_decomposition_determinant.structure_equiv_lift

@[expose] public section

open Filter

open scoped NNReal BigOperators

noncomputable section

namespace entropy_decomposition_determinant.structure_equiv_lift.entropy_decomposition_determinant.probabilistic_independence_bounds.embedding_homomorphism_construction
open _root_.entropy_decomposition_determinant _root_.entropy_decomposition_determinant.probabilistic_independence_bounds _root_.entropy_decomposition_determinant.probabilistic_independence_bounds.embedding_homomorphism_construction

open normed_smul_metric_space

variable {p : ℕ} [hp : Fact p.Prime] {i : ℕ} {u u' : ℕ ↪ ℕ}

abbrev all : ℕ ↪ ℕ := Function.Embedding.refl ℕ

def project_all (g : eventually_basis_fixing_subgroup p) : equiv_relabeling_as_monodromy_matrix := t_pow_r_eq p all g

theorem perm_commutes_with_map (g : eventually_basis_fixing_subgroup p) (d : finsupp_zmod_p p) : loc_action (project_all g) (four_point_cayley_matrix p all d) = four_point_cayley_matrix p all (g.1 d) :=
  renaming_hom_eval all hp.out.two_le g d

theorem element_in_span_below {d : finsupp_zmod_p p} (h : mem_support_pair p i d) : d ∈ Submodule.span (ZMod p)
    (e p '' Set.Iio i) := by
  rw [← Finsupp.sum_single d]
  refine Submodule.sum_mem _ fun l hl => ?_
  rw [← mul_one (d l), ← smul_eq_mul, ← Finsupp.smul_single]
  exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨l, Finset.mem_range.1 (h hl), rfl⟩)

theorem relation_preserved_under_map_scaled_gamma_and_measure_construction {g : eventually_basis_fixing_subgroup p} (hg : eventually_identity_linear_equiv_subgroup.monotone_predicate_le (R := ZMod p) g i) {d : finsupp_zmod_p p}
    (h : mem_support_pair p i d) : mem_support_pair p i (g.1 d) := by
  exact dense_module_embedding.order_divides_action_preserves hg h

structure perm_agreeing_below (i : ℕ) (u u' : ℕ ↪ ℕ) where
  σ : Equiv.Perm ℕ
  fin : ∀ᶠ n in atTop, σ n = n
  eq : ∀ m < i, σ (u m) = u' m

theorem perm_agreeing_below.omega_S_nonempty (i : ℕ) (u u' : ℕ ↪ ℕ) : Nonempty (perm_agreeing_below i u u') := by
  induction i with
  | zero => exact ⟨⟨1, Eventually.of_forall fun _ => rfl, fun m hm => absurd hm
      (Nat.not_lt_zero m)⟩⟩
  | succ i ih =>
    obtain ⟨c⟩ := ih
    refine ⟨⟨Equiv.swap (c.σ (u i)) (u' i) * c.σ, ?_, fun m hm => ?_⟩⟩
    · filter_upwards [c.fin, eventually_gt_atTop (c.σ (u i)), eventually_gt_atTop (u' i)]
        with n hn h₁ h₂
      rw [Equiv.Perm.mul_apply, hn, Equiv.swap_apply_of_ne_of_ne h₁.ne' h₂.ne']
    rw [Equiv.Perm.mul_apply]
    rcases Nat.lt_succ_iff_lt_or_eq.1 hm with hm | rfl
    · rw [c.eq m hm]
      refine Equiv.swap_apply_of_ne_of_ne (fun he => hm.ne ?_) (fun he => hm.ne (u'.injective he))
      rw [← c.eq m hm] at he
      exact u.injective (c.σ.injective he)
    · exact Equiv.swap_apply_left _ _

def perm_agreeing_below.shifted_finsupp_construction (c : perm_agreeing_below i u u') (p : ℕ) [Fact p.Prime] : eventually_basis_fixing_subgroup p := finsupp_perm_as_gl_element c.σ c.fin

private theorem perm_agreeing_below.shifted_finsupp_apply_eq_map_domain (c : perm_agreeing_below i u u') (v : finsupp_zmod_p p) :
    (c.shifted_finsupp_construction p).1 v = Finsupp.mapDomain c.σ v := by
  simp [perm_agreeing_below.shifted_finsupp_construction, finsupp_perm_as_gl_element, Finsupp.domLCongr_apply, Finsupp.equivMapDomain_eq_mapDomain]

theorem perm_agreeing_below.shifted_finsupp_on_basis_element (c : perm_agreeing_below i u u') (n : ℕ) : (c.shifted_finsupp_construction p).1 (e p n) = e p (c.σ n) := by
  rw [c.shifted_finsupp_apply_eq_map_domain]
  exact Finsupp.mapDomain_single

theorem perm_agreeing_below.shifted_finsupp_on_truncated_element (c : perm_agreeing_below i u u') {d : finsupp_zmod_p p} (h : mem_support_pair p i d) : (c.shifted_finsupp_construction p).1
    (lmap_domain_finsupp u d) = lmap_domain_finsupp u' d := by
  rw [c.shifted_finsupp_apply_eq_map_domain]
  simp only [lmap_domain_finsupp, Finsupp.lmapDomain_apply]
  rw [← Finsupp.mapDomain_comp]
  exact Finsupp.mapDomain_congr fun m hm => c.eq m (Finset.mem_range.1 (h hm))

private theorem reindex_basis_element_identity (v : ℕ ↪ ℕ) (φ : complex_structure_matrix p) (m : ℕ) : comap_domain_linear v φ (e p (v m)) = φ (e p m) := by
  simpa [lmap_domain_finsupp, e] using restrict_embed_inverse v φ (e p m)

theorem reindex_vanishes_below_threshold {φ : complex_structure_matrix p} (h : ∀ l, i ≤ l → φ (e p l) = 0) {n : ℕ}
    (hn : ∀ m < i, u m ≠ n) :
    comap_domain_linear u φ (e p n) = 0 := by
  by_cases hr : ∃ m, u m = n
  · obtain ⟨m, rfl⟩ := hr
    rw [reindex_basis_element_identity]; exact h m (not_lt.1 fun hm => hn m hm rfl)
  · exact coeff_basis_outside_range φ hr

theorem perm_agreeing_below.shift_moves_reindexed_function (c : perm_agreeing_below i u u') {φ : complex_structure_matrix p} (h : ∀ l, i ≤ l → φ (e p l) = 0) :
    twist_by_subgroup_element (c.shifted_finsupp_construction p) (comap_domain_linear u φ) = comap_domain_linear u' φ := by
  refine Finsupp.basisSingleOne.ext fun n => ?_
  simp only [Finsupp.coe_basisSingleOne, twist_by_subgroup_element, LinearMap.coe_comp, LinearEquiv.coe_coe,
      Function.comp_apply]
  have hs : (c.shifted_finsupp_construction p).1.symm (Finsupp.single n 1) = e p (c.σ.symm n) := by
    rw [LinearEquiv.symm_apply_eq, c.shifted_finsupp_on_basis_element, Equiv.apply_symm_apply]; rfl
  rw [hs]
  show comap_domain_linear u φ (e p (c.σ.symm n)) = comap_domain_linear u' φ (e p n)
  by_cases hr : ∃ m < i, u' m = n
  · obtain ⟨m, hm, rfl⟩ := hr
    rw [← c.eq m hm, Equiv.symm_apply_apply, reindex_basis_element_identity, c.eq m hm, reindex_basis_element_identity]
  · push Not at hr
    rw [reindex_vanishes_below_threshold h fun m hm he => hr m hm (by rw [← c.eq m hm, he, Equiv.apply_symm_apply]),
      reindex_vanishes_below_threshold h hr]

omit hp in
theorem injective_indexed_shift : Function.Injective (trace_JAJA p) := by
  intro a b hab
  simpa [trace_JAJA] using congrArg Prod.snd hab

theorem agreement_on_image_iff_pointwise (S : Finset ℕ) (ω ω' : saturation_set) :
    submodule_family_from_aux (S.image (trace_JAJA p)) ω ω' ↔ ∀ l ∈ S, submodule_finite_support_basis p l ω = submodule_finite_support_basis p l ω' := by
  rw [nonzero_eval_subtype.agree_on_set_iff, Finset.forall_mem_image]
  exact forall₂_congr fun l _ => dense_module_embedding.eval_eq_iff_pointwise_eq.symm

private theorem perm_agreeing_below.shift_inverse_preserves_evaluation (c : perm_agreeing_below i u u') (l : ℕ) (ω : saturation_set) :
    submodule_finite_support_basis p l ((project_all (c.shifted_finsupp_construction p)).1.symm ω) = submodule_finite_support_basis p (c.σ l) ω := by
  have hf := congrFun (perm_commutes_with_map (c.shifted_finsupp_construction p) (e p l)) ω
  rw [c.shifted_finsupp_on_basis_element] at hf
  simpa [loc_action, e, eval_single_probabilistic_independence_bounds] using hf

theorem perm_agreeing_below.shift_moves_on_finset_image_scaled_gamma_and_measure_construction_2 (c : perm_agreeing_below i u u') (S : Finset ℕ) :
    (submodule_family_from_aux (S.image (trace_JAJA p))).move (project_all (c.shifted_finsupp_construction p)).1 = submodule_family_from_aux ((S.image c.σ).image (trace_JAJA p)) := by
  ext ω ω'
  rw [nonzero_eval_subtype.move_iff_symm, agreement_on_image_iff_pointwise, agreement_on_image_iff_pointwise, Finset.forall_mem_image]
  simp only [c.shift_inverse_preserves_evaluation (p := p)]

theorem perm_agreeing_below.shift_moves_on_finset_image_scaled_gamma_and_measure_construction_3 (c : perm_agreeing_below i u u') (S : Finset ℕ) :
    (identity_lift_in_equivalence_class (S.image (trace_JAJA p))).move (project_all (c.shifted_finsupp_construction p)).1 = identity_lift_in_equivalence_class ((S.image c.σ).image (trace_JAJA p)) := by
  obtain ⟨N, hN⟩ := (eventually_identity_linear_equiv_subgroup.eventually_identity_stabilized_eventually (c.shifted_finsupp_construction p)).exists
  have hT : ∀ (ω : saturation_set) n, (∀ l ∈ Finset.range N, trace_JAJA p l ≠ n) → (project_all (c.shifted_finsupp_construction p)).1.symm ω n = ω n :=
    fun ω n hn => by
      have hx := nonzero_eval_subtype.mask_eq_zero_iff.1 ((renaming_hom_preserves_renaming all hp.out.two_le hN).1 ((project_all (c.shifted_finsupp_construction p)).1.symm ω)) n
        (by simp only [character_set_range, Finset.mem_image, not_exists, not_and]; exact fun l hl => hn l hl)
      simpa [project_all] using hx.symm
  ext ω ω'
  rw [nonzero_eval_subtype.move_iff_symm, nonzero_eval_subtype.mask_eq_zero_iff, nonzero_eval_subtype.mask_eq_zero_iff]
  constructor <;> intro hw n hn <;> by_cases hr : ∃ l, trace_JAJA p l = n
  · obtain ⟨l, rfl⟩ := hr
    have e₁ := c.shift_inverse_preserves_evaluation (p := p) (c.σ.symm l) ω
    have e₂ := c.shift_inverse_preserves_evaluation (p := p) (c.σ.symm l) ω'
    rw [Equiv.apply_symm_apply] at e₁ e₂
    rw [← dense_module_embedding.eval_eq_iff_pointwise_eq, ← e₁, ← e₂, dense_module_embedding.eval_eq_iff_pointwise_eq]
    refine hw _ fun hm => hn (Finset.mem_image.2
        ⟨l, Finset.mem_image.2 ⟨_, ?_, Equiv.apply_symm_apply _ _⟩, rfl⟩)
    obtain ⟨y, hy, h_y_decomp⟩ := Finset.mem_image.1 hm
    rwa [← injective_indexed_shift h_y_decomp]
  · push Not at hr
    rw [← hT ω n fun l _ => hr l, ← hT ω' n fun l _ => hr l]
    exact hw n (by simp [hr])
  · obtain ⟨l, rfl⟩ := hr
    rw [← dense_module_embedding.eval_eq_iff_pointwise_eq, c.shift_inverse_preserves_evaluation (p := p), c.shift_inverse_preserves_evaluation (p := p), dense_module_embedding.eval_eq_iff_pointwise_eq]
    refine hw _ fun hm => hn ?_
    obtain ⟨x, hx, hxe⟩ := Finset.mem_image.1 hm
    obtain ⟨y, hy, rfl⟩ := Finset.mem_image.1 hx
    rw [c.σ.injective (injective_indexed_shift hxe)] at hy
    exact Finset.mem_image.2 ⟨l, hy, rfl⟩
  · push Not at hr
    rw [hT ω n fun l _ => hr l, hT ω' n fun l _ => hr l]
    exact hw n (by simp [hr])

theorem perm_agreeing_below.move (c : perm_agreeing_below i u u') : (submodule_family_from_aux (character_set_range p u i)).move (project_all (c.shifted_finsupp_construction p)).1 = submodule_family_from_aux
    (character_set_range p u' i) ∧
    (identity_lift_in_equivalence_class (character_set_range p u i)).move (project_all (c.shifted_finsupp_construction p)).1 = identity_lift_in_equivalence_class (character_set_range p u' i) := by
  have hn : ∀ v : ℕ ↪ ℕ, character_set_range p v i = ((Finset.range i).image v).image (trace_JAJA p) := fun v => by
    rw [Finset.image_image]; rfl
  have hσ : ((Finset.range i).image u).image c.σ = (Finset.range i).image u' := by
    rw [Finset.image_image]
    exact Finset.image_congr fun m hm => c.eq m (Finset.mem_range.1 (Finset.mem_coe.1 hm))
  rw [hn u, hn u', ← hσ]
  exact ⟨c.shift_moves_on_finset_image_scaled_gamma_and_measure_construction_2 (p := p) _, c.shift_moves_on_finset_image_scaled_gamma_and_measure_construction_3 (p := p) _⟩

omit hp in
theorem disjoint_of_avoiding (h : Disjoint (Set.range u) (Set.range u')) : Disjoint (character_set_range p u i)
    (character_set_range p u' i) := by
  rw [Finset.disjoint_left]
  intro n hn hn'
  obtain ⟨m, -, rfl⟩ := Finset.mem_image.1 hn
  obtain ⟨m', -, he⟩ := Finset.mem_image.1 hn'
  exact Set.disjoint_left.1 h ⟨m, rfl⟩ ⟨m', injective_indexed_shift he⟩

theorem nonzero_embedded_is_nonzero (ι : ℕ ↪ ℕ) {d : finsupp_zmod_p p} (hd : d ≠ 0) : proper_analytic_action_data (four_point_cayley_matrix p ι d) := by
  exact dense_module_embedding.nonzero_embedded_is_nonzero hd

theorem depends_on_scaled_gamma_and_measure_construction (ι : ℕ ↪ ℕ) (φ : complex_structure_matrix p) : DependsOn (dual_element_construction ι i φ)
    (character_set_range p ι i : Set pair_index_type_entropy_decomposition_determinant) := by
  intro ω ω' hw
  funext d
  show four_point_cayley_matrix p ι d.1 ω = four_point_cayley_matrix p ι d.1 ω'
  refine dense_module_embedding.eval_eq_of_support_agreement fun l hl => ?_
  rw [dense_module_embedding.eval_eq_iff_pointwise_eq]
  exact hw _ (Finset.mem_coe.2 (Finset.mem_image.2 ⟨l, d.2.1 hl, rfl⟩))

private theorem inf_complement_eq_bot (I : Finset pair_index_type_entropy_decomposition_determinant) : submodule_family_from_aux I ⊓ identity_lift_in_equivalence_class I = ⊥ := by
  refine eq_bot_iff.2 fun ω ω' hw => ?_
  rw [Setoid.inf_iff_and, nonzero_eval_subtype.agree_on_set_iff, nonzero_eval_subtype.mask_eq_zero_iff] at hw
  funext n
  by_cases hn : n ∈ I
  exacts [hw.1 n hn, hw.2 n hn]

private theorem complement_decomposition {Y : tree_node_tree_pullback_submodule pair_index_type_entropy_decomposition_determinant} {I : Finset pair_index_type_entropy_decomposition_determinant}
    (hY : tree_node_tree_pullback_submodule.is_pull_family Y I) : Y ⊓ identity_lift_in_equivalence_class I ⊔ submodule_family_from_aux I = Y := by
  classical
  refine le_antisymm (sup_le inf_le_left hY) fun ω ω' hw => ?_
  let omega_singleton : coordinate_function_space pair_index_type_entropy_decomposition_determinant := fun n => if n ∈ I then ω' n else ω n
  have h₁ : submodule_family_from_aux I omega_singleton ω' := nonzero_eval_subtype.agree_on_set_iff.2 fun n hn => by simp [omega_singleton, hn]
  have h₃ : (Y ⊓ identity_lift_in_equivalence_class I) ω omega_singleton := Setoid.inf_iff_and.2
    ⟨Y.iseqv.trans hw (Y.iseqv.symm (hY h₁)), nonzero_eval_subtype.mask_eq_zero_iff.2 fun n hn => by simp [omega_singleton, hn]⟩
  exact (Y ⊓ identity_lift_in_equivalence_class I ⊔ submodule_family_from_aux I).iseqv.trans (le_sup_left (b := submodule_family_from_aux I) h₃)
      (le_sup_right (a := Y ⊓ identity_lift_in_equivalence_class I) h₁)

private theorem lift_eval_eq_F {Y : tree_node_tree_pullback_submodule pair_index_type_entropy_decomposition_determinant} {I : Finset pair_index_type_entropy_decomposition_determinant} (hY : tree_node_tree_pullback_submodule.is_pull_family Y I) :
    path_x.lift ((1 : NNReal) : ℝ) I (path_x.transcendence_degree Y I) = path_x.F Y := by
  funext t
  simp only [path_x.lift, path_x.mv_coeff_divisibility, path_x.transcendence_degree, path_x.F, NNReal.coe_one]
  rcases le_or_gt t 0 with h₀ | h₀
  · simp only [h₀, (by linarith : t - 1 ≤ -1), ↓reduceIte, bot_sup_eq, inf_complement_eq_bot]
  rcases le_or_gt t 1 with h₁ | h₁
  · simp only [not_le.2 h₀, h₁, not_le.2 (by linarith : -1 < t - 1), (by linarith : t - 1 ≤ 0),
      ↓reduceIte, complement_decomposition hY]
  · simp only [not_le.2 h₀, not_le.2 h₁, not_le.2 (by linarith : -1 < t - 1),
      not_le.2 (by linarith : 0 < t - 1), ↓reduceIte, top_sup_eq]

theorem F_decomposition_additive {K : Type} [Field K] {W : admissible_structure_entropy_decomposition_determinant K} {Y : tree_node_tree_pullback_submodule pair_index_type_entropy_decomposition_determinant} {I : Finset pair_index_type_entropy_decomposition_determinant} (h : Y.is_pull_family I) :
    W.F (.transcendence_degree Y I) = W.F (.F Y) ⊞₂ indexed_module_construction W I := by
  have hx := path_x.map_preserves_support_admissible_path_inner_product h
  have hl := W.lift 1 I _ hx
  rw [lift_eval_eq_F h, one_smul] at hl
  have hk : step_function_structure_entropy_decomposition_determinant.good_matrix_predicate (gamma_condition W (coordinate_projection_probabilistic_independence_bounds I)) (indexed_module_construction W I) (W.F (path_x.transcendence_degree Y I)) := fun a =>
    membership_implies_pairing (finite_strict_complete_distance.cover_membership_implies_cover_op (matroid_structure_entropy_decomposition_determinant_4.sub_module_closure_inductive.gen ⟨_, a, ⟨I, hx⟩, hx, rfl⟩))
  rw [hl, normed_smul_metric_space.op_commutativity (W.F (path_x.F (submodule_family_from_aux I)))]
  exact ((pairing_holds I).between_add_n_identity hk).symm

variable {W : alg_closure_zmod_p_probabilistic_independence_bounds p} (D : dense_data_structure W)

theorem F_one_d_eq {d : finsupp_zmod_p p} (hd : d ≠ 0) : (D.B all).F 1 d = gamma_condition W (four_point_cayley_matrix p all d) := by
  rw [D.link all 1 d dense_module_embedding.one_is_unit_mod_p hd, D.one _ (dense_module_embedding.nonzero_embedded_is_nonzero hd)]

theorem scalar_mul_F_equiv (g : eventually_basis_fixing_subgroup p) {d : finsupp_zmod_p p} (hd : d ≠ 0) : project_all g • (D.B all).F 1 d =
    (D.B all).F 1 (g.1 d) := by
  have hgd : g.1 d ≠ 0 := (LinearEquiv.map_ne_zero_iff _).2 hd
  rw [F_one_d_eq D hd, F_one_d_eq D hgd, W_equivariance _ (dense_module_embedding.eval_is_local d), perm_commutes_with_map]

private theorem symm_preserves_condition {g : eventually_basis_fixing_subgroup p} (hg : eventually_identity_linear_equiv_subgroup.monotone_predicate_le (R := ZMod p) g i) {d : finsupp_zmod_p p} (hd : mem_support_pair p i d) :
    mem_support_pair p i (g.1.symm d) := by
  let M := Finsupp.supported (ZMod p) (ZMod p) (↑(Finset.range i) : Set ℕ)
  have hM : ∀ v : finsupp_zmod_p p, v ∈ M ↔ mem_support_pair p i v := fun v => by
      rw [Finsupp.mem_supported, Finset.coe_subset]; rfl
  have : Module.Finite (ZMod p) M := Module.Finite.equiv (Finsupp.supportedEquivFinsupp _).symm
  let f : M →ₗ[ZMod p] M := g.1.toLinearMap.restrict fun v boolean_component_weight => (hM _).2 (relation_preserved_under_map_scaled_gamma_and_measure_construction hg ((hM v).1 boolean_component_weight))
  obtain ⟨⟨w, hw⟩, hfw⟩ := (LinearMap.injective_iff_surjective.1 fun a b hab =>
    Subtype.ext (g.1.injective (congrArg Subtype.val hab)) : Function.Surjective f) ⟨d, (hM d).2 hd⟩
  rw [← show g.1 w = d from congrArg Subtype.val hfw, LinearEquiv.symm_apply_apply]
  exact (hM w).1 hw

theorem scalar_mul_H_equiv (g : eventually_basis_fixing_subgroup p) {φ : complex_structure_matrix p} (hφ : is_nonzero_vanishing_eventually p φ) :
    project_all g • (D.B all).H 1 φ = (D.B all).H 1 (twist_by_subgroup_element g φ) := by
  obtain ⟨i, hi⟩ := eventually_atTop.1 (hφ.2.and (eventually_identity_linear_equiv_subgroup.eventually_identity_stabilized_eventually g))
  have hg : eventually_identity_linear_equiv_subgroup.monotone_predicate_le g i := (hi i le_rfl).2
  have h_phi : ∀ l, i ≤ l → φ (e p l) = 0 := fun l hl => (hi l hl).1
  have h_dim_bound_4 : ∀ v, twist_by_subgroup_element g φ v = φ (g.1.symm v) := fun _ => rfl
  have twist_vanishes : ∀ l, i ≤ l → twist_by_subgroup_element g φ (e p l) = 0 := fun l hl => by
    have he : g.1.symm (e p l) = e p l := by rw [LinearEquiv.symm_apply_eq]; exact (hg.1 l hl).symm
    rw [h_dim_bound_4, he]; exact h_phi l hl
  have group_convolution_form : ∀ (ω : saturation_set) (d : finsupp_zmod_p p), four_point_cayley_matrix p all d ((project_all g).1.symm ω) = four_point_cayley_matrix p all (g.1 d) ω :=
    fun ω d => congrFun (perm_commutes_with_map g d) ω
  rw [D.support_truncation all φ i h_phi hφ.1, D.support_truncation all (twist_by_subgroup_element g φ) i twist_vanishes (hφ.twist_by_subgroup_element g).1, smul_add_distributive,
    dense_module_embedding.renaming_fixes_set (g := project_all g) (renaming_hom_preserves_renaming all hp.out.two_le hg), W_equivariance _
        ⟨_, depends_on_scaled_gamma_and_measure_construction all φ⟩]
  congr 1
  refine W_eq_of_mutual_equiv (fun ω ω' hw => ?_) (fun ω ω' hw => ?_) <;> funext d
  · have hd : mem_support_pair p i (g.1 d) ∧ twist_by_subgroup_element g φ (g.1 d) = 0 :=
      ⟨relation_preserved_under_map_scaled_gamma_and_measure_construction hg d.2.1, by rw [h_dim_bound_4, LinearEquiv.symm_apply_apply]; exact d.2.2⟩
    show four_point_cayley_matrix p _ d.1 _ = four_point_cayley_matrix p _ d.1 _
    rw [group_convolution_form, group_convolution_form]
    exact congrFun hw ⟨_, hd⟩
  · have hd : mem_support_pair p i (g.1.symm d) ∧ φ (g.1.symm d) = 0 :=
      ⟨symm_preserves_condition hg d.2.1, by rw [← h_dim_bound_4]; exact d.2.2⟩
    have hw' := congrFun hw ⟨_, hd⟩
    simp only [loc_action, Function.comp_apply, dual_element_construction, group_convolution_form, LinearEquiv.apply_symm_apply] at hw'
    exact hw'

structure coherent_family (i : ℕ) (y : (ℕ ↪ ℕ) → W.M.F) : Prop where
  ring_component_def : ∃ x : path_x pair_index_type_entropy_decomposition_determinant, x.is_valid_path (character_set_range p all i) ∧ W.F x = y all
  carry : ∀ u u' (c : perm_agreeing_below i u u'), project_all (c.shifted_finsupp_construction p) • y u = y u'

theorem coherent_family.exists_preimage_x {y : (ℕ ↪ ℕ) → W.M.F} (h : coherent_family i y) (u : ℕ ↪ ℕ) :
    ∃ x : path_x pair_index_type_entropy_decomposition_determinant, x.is_valid_path (character_set_range p u i) ∧ W.F x = y u := by
  obtain ⟨x, hx, hxy⟩ := h.ring_component_def
  obtain ⟨c⟩ := perm_agreeing_below.omega_S_nonempty i all u
  obtain ⟨hf, ho⟩ := c.move (p := p)
  refine ⟨path_x.move (project_all (c.shifted_finsupp_construction p)).1 x, hx.move hf ho, ?_⟩
  rw [← smul_F_eq_F_move _ ⟨_, hx⟩, hxy, h.carry]

theorem F_coherent_eventually {d : finsupp_zmod_p p} (hd : d ≠ 0) : ∀ᶠ i in atTop, coherent_family i fun u => (D.B all).F 1
    (lmap_domain_finsupp u d) := by
  filter_upwards [eventually_gt_atTop (d.support.sup id)] with i hi
  have hdi : mem_support_pair p i d := fun l hl => Finset.mem_range.2 ((Finset.le_sup (f := id) hl).trans_lt hi)
  have bound_monotone_exponent : ∀ u : ℕ ↪ ℕ, lmap_domain_finsupp u d ≠ 0 := fun u h0 =>
    hd (Finsupp.mapDomain_injective u.injective (h0.trans Finsupp.mapDomain_zero.symm))
  refine ⟨⟨path_x.F (Setoid.ker (four_point_cayley_matrix p all d)), path_x.map_F_preserves_support fun ω ω' hw => ?_, ?_⟩,
      fun u u' c => ?_⟩
  · exact dense_module_embedding.eval_eq_of_support_agreement fun l hl =>
      dense_module_embedding.eval_eq_iff_pointwise_eq.2 (nonzero_eval_subtype.agree_on_set_iff.1 hw _ (Finset.mem_image.2 ⟨l, hdi hl, rfl⟩))
  · rw [show lmap_domain_finsupp all d = d from Finsupp.mapDomain_id, F_one_d_eq D hd]; rfl
  · rw [scalar_mul_F_equiv D _ (bound_monotone_exponent u), c.shifted_finsupp_on_truncated_element hdi]

theorem H_coherent_eventually {φ : complex_structure_matrix p} (hφ : is_nonzero_vanishing_eventually p φ) : ∀ᶠ i in atTop, coherent_family i fun u =>
    (D.B all).H 1 (comap_domain_linear u φ) := by
  obtain ⟨N, hN⟩ := eventually_atTop.1 hφ.2
  filter_upwards [eventually_ge_atTop N] with i hi
  have h_phi : ∀ l, i ≤ l → φ (e p l) = 0 := fun l hl => hN l (hi.trans hl)
  have h_main_implication_6 : tree_node_tree_pullback_submodule.is_pull_family (Setoid.ker (dual_element_construction all i φ)) (character_set_range p all i) :=
    fun ω ω' hw => depends_on_scaled_gamma_and_measure_construction all φ fun n hn => nonzero_eval_subtype.agree_on_set_iff.1 hw n hn
  have fiber_product_construction : comap_domain_linear all φ = φ := Finsupp.basisSingleOne.ext fun n => by
    simp only [Finsupp.coe_basisSingleOne]; exact reindex_basis_element_identity all φ n
  refine ⟨⟨path_x.transcendence_degree (Setoid.ker (dual_element_construction all i φ)) (character_set_range p all i), path_x.map_preserves_support_admissible_path_inner_product h_main_implication_6, ?_⟩,
      fun u u' c => ?_⟩
  · rw [fiber_product_construction, D.support_truncation all φ i h_phi hφ.1]
    exact F_decomposition_additive h_main_implication_6
  · rw [scalar_mul_H_equiv D _ (hφ.comap_domain_linear u), c.shift_moves_reindexed_function h_phi]

end entropy_decomposition_determinant.structure_equiv_lift.entropy_decomposition_determinant.probabilistic_independence_bounds.embedding_homomorphism_construction
