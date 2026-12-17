module

public import Proofs.step_factorization_order
public import Proofs.canonical_pair_filter_map

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace entropy_decomposition_determinant.probabilistic_independence_bounds.isometry_step_approximation
open normed_smul_metric_space katet_metric_space
variable {K : Type} [Field K] {M N : finite_strict_complete_distance.{0} K} (c : matrix_step_filtration_foundations.pair_with_step_bound M)

theorem proj_is_pred (x : M.F) : step_function_structure_entropy_decomposition_determinant.good_matrix_predicate c.z c.z' (c.map_gen_x.to_module_map x) := fun a => c.comap_unit_satisfies_pairing (x.step a)

theorem projection_fixes_separated_point {x : M.F} (h : step_function_structure_entropy_decomposition_determinant.good_matrix_predicate c.z c.z' x) : c.map_gen_x.to_module_map x = x :=
  step_function_structure_entropy_decomposition_determinant.ext (funext fun a => c.comap_unit_eq_self (h a))

theorem proj_add_smul_is_pred {x : M.F} {B : ℝ} (hx : step_function_structure_entropy_decomposition_determinant.bounded_support_step x B) {Λ : ℝ≥0} (h₀ : Λ ≠ 0)
    (hΛ : 2 * B ≤ Λ) : step_function_structure_entropy_decomposition_determinant.good_matrix_predicate c.z c.z' (x ⊞₂ Λ • c.z) := fun s => by
  have pos : (0 : ℝ) < Λ := NNReal.coe_pos.2 (pos_iff_ne_zero.2 h₀)
  obtain ⟨lo, hi⟩ := sup_convolution_step_bound hx (Λ • c.z) s
  rw [step_function_structure_entropy_decomposition_determinant.smul_step_eq_apply h₀] at lo hi
  have distance_p1X_2L : (s + B) / Λ ≤ (s - B) / Λ + 1 := by
    rw [div_add_one pos.ne', div_le_div_iff_of_pos_right pos]; linarith
  refine step_comparison_implies_ordering c.top_relation fun a => ?_
  rcases le_or_gt a ⌈(s - B) / Λ⌉ with le | gt
  · exact .inl (hi.trans ((c.int.1 _).le.trans (c.z.anti le)))
  · have : ((⌈(s - B) / Λ⌉ : ℤ) : ℝ) + 1 ≤ ⌈a⌉ := by exact_mod_cast Int.lt_ceil.2 gt
    refine .inr ((c.int.1 a).le.trans ((c.z.anti ?_).trans lo))
    linarith [Int.le_ceil ((s - B) / Λ)]

theorem proj_add_smul_eq_add_smul {x : M.F} {B : ℝ} (hx : step_function_structure_entropy_decomposition_determinant.bounded_support_step x B) {Λ : ℝ≥0} (h₀ : Λ ≠ 0)
    (hΛ : 2 * B ≤ Λ) : c.map_gen_x.to_module_map x ⊞₂ Λ • c.z = x ⊞₂ Λ • c.z := by
  have hz := projection_fixes_separated_point c c.top_relation.mirror_point_n
  rw [← projection_fixes_separated_point c (proj_add_smul_is_pred c hx h₀ hΛ), inverse_isometry_additive_under_condition, inverse_isometry_preserves_smul, hz]
  rw [inverse_isometry_preserves_smul, hz, inner_smul_right_normed_cone_structure, inner_smul_right_normed_cone_structure, c.isometry_preserves_dist_via_between]

theorem map_proj_eq_map_of_dist_eq (d : finite_strict_complete_distance.chain_transfer_class M N) (hd : step_function_structure_entropy_decomposition_determinant.is_orthogonal_pair (d.to_module_map c.z) (d.to_module_map c.z'))
    {x : M.F} {B : ℝ≥0} (hx : step_function_structure_entropy_decomposition_determinant.bounded_support_step x B) (hip : inner_product_form (d.to_module_map x) (d.to_module_map c.z) = inner_product_form x c.z)
    (hk : step_function_structure_entropy_decomposition_determinant.good_matrix_predicate (d.to_module_map c.z) (d.to_module_map c.z') (d.to_module_map x)) : d.to_module_map (c.map_gen_x.to_module_map x) = d.to_module_map x := by
  set Λ : ℝ≥0 := 2 * B + 1
  have kin := relation_triple_preserved_under_embedding d hd (proj_is_pred c x)
  have e := congrArg d.to_module_map (proj_add_smul_eq_add_smul c hx (Λ := Λ) (by positivity) (by simp [Λ]))
  rw [inverse_isometry_additive_under_condition d (by rw [inverse_isometry_preserves_smul, inner_smul_right_normed_cone_structure, inner_smul_right_normed_cone_structure, kin.2.1]),
    inverse_isometry_additive_under_condition d (by rw [inverse_isometry_preserves_smul, inner_smul_right_normed_cone_structure, inner_smul_right_normed_cone_structure, hip]), inverse_isometry_preserves_smul] at e
  exact (hd.smul Λ).of_stab (hd.mirror_smul_pair kin.1 Λ) (hd.mirror_smul_pair hk Λ) e

theorem equiv_fixes_projection (d : finite_strict_complete_distance.chain_transfer_class M N) (hd : step_function_structure_entropy_decomposition_determinant.is_orthogonal_pair (d.to_module_map c.z) (d.to_module_map c.z')) {x : M.F}
    (hip : inner_product_form (d.to_module_map x) (d.to_module_map c.z) ≤ inner_product_form x c.z)
    (hk : step_function_structure_entropy_decomposition_determinant.good_matrix_predicate (d.to_module_map c.z) (d.to_module_map c.z') (d.to_module_map x)) : d.to_module_map (c.map_gen_x.to_module_map x) = d.to_module_map x := by
  have lim : Tendsto (fun n : ℕ => x.is_rat_trunc n) atTop (𝓝 x) :=
    tendsto_iff_dist_tendsto_zero.2 (by simpa only [dist_comm] using step_function_structure_entropy_decomposition_determinant.shift_approximates_x x)
  have e (n : ℕ) : d.to_module_map (c.map_gen_x.to_module_map (x.is_rat_trunc n)) = d.to_module_map (x.is_rat_trunc n) := by
    have hs := approximation_relation_holds (n : ℝ≥0) x
    refine map_proj_eq_map_of_dist_eq c d hd (step_function_structure_entropy_decomposition_determinant.shift_preserves_orthogonal_pair_lattice_steps x n) ?_ ((hs.map_gen_x d).transitive_via hd hk)
    rw [inner_symm_normed_cone_structure, hs.isometry_preserves_dist_via_between d (by rwa [inner_symm_normed_cone_structure, inner_symm_normed_cone_structure c.z]), inner_symm_normed_cone_structure]
  have l₁ := (((inverse_isometry_lipschitz_one d).continuous.comp (inverse_isometry_lipschitz_one c.map_gen_x).continuous).tendsto x).comp lim
  exact tendsto_nhds_unique (l₁.congr e) (((inverse_isometry_lipschitz_one d).continuous.tendsto x).comp lim)

theorem group_action_commutes_with_pow {G : Type} [Group G] (a : group_action_on_matroid G M) (g : G) (h : a.to_module_map g c.z = c.z)
    (h' : a.to_module_map g c.z' = c.z') (ι : Type) [Fintype ι] (S : M.Sub ι) :
    c.map_gen_x.to_onnf_abbrev ι ((a.hom g).app ι S) = (a.hom g).app ι (c.map_gen_x.to_onnf_abbrev ι S) := by
  have combine_tori (A : M.Sub Unit) : (a.hom g).app ι (matrix_step_filtration_foundations.singletons_iInf fun _ : ι => A) =
      matrix_step_filtration_foundations.singletons_iInf fun _ => (a.hom g).app Unit A := by
    rw [matrix_step_filtration_foundations.singletons_iInf, matrix_step_filtration_foundations.singletons_iInf, ← matroid_structure_entropy_decomposition_determinant_4.group_action_on_matroid.group_action_order_iso_apply, OrderIso.map_iInf]
    exact iInf_congr fun j => (a.hom g).reindex_t_app _ _
  have hz (m : ℝ) : (a.hom g).app Unit (c.z.step m) = c.z.step m := congrArg (step_function_structure_entropy_decomposition_determinant.step · m) h
  have hz' (m : ℝ) : (a.hom g).app Unit (c.z'.step m) = c.z'.step m := congrArg (step_function_structure_entropy_decomposition_determinant.step · m) h'
  show c.chain_equals ι _ = a.togroup_action_on_matroid.group_action_order_iso g ι (c.chain_equals ι S)
  simp only [matrix_step_filtration_foundations.pair_with_step_bound.chain_equals, OrderIso.map_iSup, OrderIso.map_inf, OrderIso.map_sup,
    matroid_structure_entropy_decomposition_determinant_4.group_action_on_matroid.group_action_order_iso_apply, combine_tori, hz, hz']

structure approx_pair_structure_isometry_step_approximation (b b' : M.F) (k : ℕ) (c : matrix_step_filtration_foundations.pair_with_step_bound M) : Prop where
  z : c.z = matrix_step_filtration_foundations.trunc_id_of_bounded (k * k) ((k : ℝ≥0) • b)
  transitive_via : ∀ x, step_function_structure_entropy_decomposition_determinant.good_matrix_predicate b b' x → step_function_structure_entropy_decomposition_determinant.good_matrix_predicate c.z c.z' x

theorem exists_intermediate_for_distinct {b b' : M.F} (h : step_function_structure_entropy_decomposition_determinant.is_orthogonal_pair b b') {k : ℕ} (hk : k ≠ 0) :
    ∃ c, approx_pair_structure_isometry_step_approximation b b' k c := by
  obtain ⟨c, -, hz, hk'⟩ := matrix_step_filtration_foundations.exists_step_function_coupling h (inv_ne_zero (Nat.cast_ne_zero.2 hk)) 0 (k * k)
  exact ⟨c, by rw [hz, inv_inv, step_function_structure_entropy_decomposition_determinant.step_zero_eq_self], fun x hx a => hk' _ (hx a)⟩

private theorem step_commutes_with_submodule_map {x : M.F} {y : N.F} (f : M.Sub Unit → N.Sub Unit) (ht : f ⊤ = ⊤)
    (hb : f ⊥ = ⊥) (h : ∀ a, y.step a = f (x.step a)) (R : ℕ) (a : ℝ) :
    (matrix_step_filtration_foundations.trunc_id_of_bounded R y).step a = f ((matrix_step_filtration_foundations.trunc_id_of_bounded R x).step a) := by
  simp only [matrix_step_filtration_foundations.trunc_id_of_bounded, step_function_structure_entropy_decomposition_determinant.ceil_shift_step_eq, step_function_structure_entropy_decomposition_determinant.restrict_step_eq_ite, h]
  split_ifs <;> simp [ht, hb]

theorem equiv_map_commutes_with_scalar (d : finite_strict_complete_distance.chain_transfer_class M N) (R : ℕ) (x : M.F) :
    d.to_module_map (matrix_step_filtration_foundations.trunc_id_of_bounded R x) = matrix_step_filtration_foundations.trunc_id_of_bounded R (d.to_module_map x) :=
  step_function_structure_entropy_decomposition_determinant.ext (funext fun a => (step_commutes_with_submodule_map _ (d.map_top_is_top Unit) d.determinant_bot_eq_bot (fun _ => rfl) R a).symm)

namespace approx_pair_structure_isometry_step_approximation
variable {c} {b b' : M.F} {k : ℕ} (hc : approx_pair_structure_isometry_step_approximation b b' k c) (h : step_function_structure_entropy_decomposition_determinant.is_orthogonal_pair b b') (hk : k ≠ 0)
include hc hk

theorem z_is_positive : step_factorization_property c.z b := fun a => by
  rw [hc.z]
  simp only [matrix_step_filtration_foundations.trunc_id_of_bounded, step_function_structure_entropy_decomposition_determinant.ceil_shift_step_eq, step_function_structure_entropy_decomposition_determinant.restrict_step_eq_ite]
  split_ifs
  exacts [.inl rfl, .inr (.inr ⟨_, step_function_structure_entropy_decomposition_determinant.smul_step_eq_apply (Nat.cast_ne_zero.2 hk) b _⟩), .inr (.inl rfl)]

theorem limit_is_lipschitz : dist ((k : ℝ≥0)⁻¹ • c.z) b ≤ √M.top_val / k + dist b (b.is_rat_trunc k) := by
  have hk' : (k : ℝ≥0) ≠ 0 := Nat.cast_ne_zero.2 hk
  have Z_satisfies_relation : dist ((k : ℝ≥0)⁻¹ • c.z) (b.is_rat_trunc k) ≤ √M.top_val / k := by
    rw [← inv_smul_smul₀ hk' (b.is_rat_trunc k), normed_smul_metric_space.dist_smul_nnreal, hc.z, matrix_step_filtration_foundations.trunc_id_of_bounded, Nat.cast_mul,
      ball_smul_mul hk', dist_comm, div_eq_inv_mul]
    push_cast
    exact mul_le_mul_of_nonneg_left ((step_function_structure_entropy_decomposition_determinant.approx_point_within_delta one_pos _).trans_eq (one_mul _))
      (by positivity)
  linarith [dist_triangle ((k : ℝ≥0)⁻¹ • c.z) (b.is_rat_trunc k) b, dist_comm b (b.is_rat_trunc k)]

omit hk in
include h in
theorem phi_from_scaled : step_function_structure_entropy_decomposition_determinant.good_matrix_predicate b b' c.z ∧ step_function_structure_entropy_decomposition_determinant.good_matrix_predicate b b' c.z' :=
  relation_symmetric_exchange h c.top_relation (hc.transitive_via b h.mirror_point_n) (hc.transitive_via b' h.between_self)

omit hk in
include h in
theorem dist_le' : dist ((k : ℝ≥0)⁻¹ • c.z') b' = dist ((k : ℝ≥0)⁻¹ • c.z) b :=
  dist_eq_of_between_symm h (c.top_relation.smul _) (h.mirror_smul_x (hc.phi_from_scaled h).2 _)
    (c.top_relation.mirror_smul_pair (hc.transitive_via b h.mirror_point_n) _)

theorem map_gen_x (d : finite_strict_complete_distance.chain_transfer_class M N) (hd : step_function_structure_entropy_decomposition_determinant.is_orthogonal_pair (d.to_module_map b) (d.to_module_map b')) :
    ∃ e, approx_pair_structure_isometry_step_approximation (d.to_module_map b) (d.to_module_map b') k e ∧ e.z = d.to_module_map c.z ∧ e.z' = d.to_module_map c.z' := by
  have val_D_L := relation_triple_preserved_under_embedding d hd (hc.phi_from_scaled (relation_reflects_under_embedding d hd)).2
  obtain ⟨e, he⟩ := exists_intermediate_for_distinct hd hk
  have int_mv_polynomial_eval : e.z = d.to_module_map c.z := by rw [he.z, hc.z, equiv_map_commutes_with_scalar, inverse_isometry_preserves_smul]
  refine ⟨e, he, int_mv_polynomial_eval, (equivalence_uniqueness_isometry_step_approximation e.top_relation ?_ (he.transitive_via _ val_D_L.1)).symm⟩
  rw [int_mv_polynomial_eval]
  exact isometry_preserves_eq_dist d c.top_relation (by rw [inner_symm_normed_cone_structure, (hc.z_is_positive hk).isometry_preserves_dist_via_between d val_D_L.2.1.le, inner_symm_normed_cone_structure])

theorem equiv_fixes_projection (d : finite_strict_complete_distance.chain_transfer_class M N) (hd : step_function_structure_entropy_decomposition_determinant.is_orthogonal_pair (d.to_module_map b) (d.to_module_map b')) {x : M.F}
    (hip : inner_product_form (d.to_module_map x) (d.to_module_map b) ≤ inner_product_form x b) (hx : step_function_structure_entropy_decomposition_determinant.good_matrix_predicate (d.to_module_map b) (d.to_module_map b') (d.to_module_map x)) :
    d.to_module_map (c.map_gen_x.to_module_map x) = d.to_module_map x := by
  obtain ⟨e, he, int_mv_polynomial_eval, w_relation_result⟩ := hc.map_gen_x hk d hd
  have ho := e.top_relation
  have hk' := he.transitive_via _ hx
  rw [int_mv_polynomial_eval, w_relation_result] at ho hk'
  exact isometry_step_approximation.equiv_fixes_projection c d ho ((hc.z_is_positive hk).isometry_preserves_dist_via_between d hip).le hk'

omit hk in
include h in
theorem group_action_fixes_z {G : Type} [Group G] (a : group_action_on_matroid G M) (g : G) (hb : a.to_module_map g b = b)
    (hb' : a.to_module_map g b' = b') : a.to_module_map g c.z = c.z ∧ a.to_module_map g c.z' = c.z' := by
  have index_degree : a.to_module_map g ((k : ℝ≥0) • b) = (k : ℝ≥0) • b := by
    rw [group_action_on_matroid.to_module_map, map_preserves_smul, ← group_action_on_matroid.to_module_map, hb]
  have hz : a.to_module_map g c.z = c.z := by
    rw [hc.z]
    exact step_function_structure_entropy_decomposition_determinant.ext (funext fun s => (step_commutes_with_submodule_map _ (matroid_structure_entropy_decomposition_determinant_4.Hom.hom_map_top_hom_submodule_lattice_action_3 _) (matroid_structure_entropy_decomposition_determinant_4.Hom.hom_map_bot_hom_submodule_lattice_action_3 _)
      (fun t => (congrArg (step_function_structure_entropy_decomposition_determinant.step · t) index_degree).symm) _ s).symm)
  have hw := (preserves_relation_matroid_filtration_valuation_3 (a.hom g) (a.is_pow_of_succ g Unit)).2 (hc.phi_from_scaled h).2
  rw [← group_action_on_matroid.to_module_map, ← group_action_on_matroid.to_module_map, ← group_action_on_matroid.to_module_map, hb, hb'] at hw
  refine ⟨hz, equivalence_uniqueness_isometry_step_approximation c.top_relation ?_ (hc.transitive_via _ hw)⟩
  rw [← hz]
  exact (map_preserves_relation_matroid_filtration_valuation (a.hom g) (a.is_pow_of_succ g Unit)).2 c.top_relation

end approx_pair_structure_isometry_step_approximation

end entropy_decomposition_determinant.probabilistic_independence_bounds.isometry_step_approximation
