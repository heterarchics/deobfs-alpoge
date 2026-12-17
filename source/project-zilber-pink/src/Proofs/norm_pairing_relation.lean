module

public import Proofs.rank_adjusted_count_bounds
public import Proofs.active_weighted_sum_type
public import Proofs.gaussian_bilinear_moment

@[expose] public section

open Finset Filter Topology
noncomputable section
namespace entropy_decomposition_determinant.indexed_norm_entropy_fiber.equivalence_correlation_flat_eval

variable {F F' : Flat} {I : Finset Nat_index_type} {x : path_x Nat_index_type} {r : finite_generation_bound (invariant_point_nearby I) (invariant_point_nearby I)}

theorem flat_comparison_property.norm_equality_under_relation {r₀ : finite_generation_bound (path_x Nat_index_type) (path_x Nat_index_type)} (h : flat_comparison_property F F' I r)
    (h₀ : flat_limit_convergence_indexed_norm_entropy_fiber_3 F r₀) {ι κ : Type} [Fintype ι] [Fintype κ] (b : κ → Tag (path_x Nat_index_type))
    (a : ι → Tag (path_x Nat_index_type)) (m : Matrix κ ι ℚ)
    (hb : ∀ k, is_valid_indexed_element I (b k).c) (ha : ∀ i, is_valid_indexed_element I (a i).c) :
    r.N (Tag.map (extend_by_branch I) ∘ b) (Tag.map (extend_by_branch I) ∘ a) m = r₀.N b a m := by
  apply NNReal.coe_injective
  refine tendsto_nhds_unique (h _ _ m) ?_
  refine ((h₀ I b a m hb ha).comp tendsto_third_coord_prod).congr fun z =>
    ex_respects_eqv_families one_pos (fun k => ?_) (fun i => ?_) m
  · simp only [Function.comp, Tag.map, flat_map_eq_of_mem (hb k), one_mul]
    exact eqv_is_reflexive _
  · simp only [Function.comp, Tag.map, one_mul]
    exact eqv_preserved_under_up (equiv_symm_inner_product_convergence (flat_map_equiv_of_mem (ha i) z)) _

theorem flat_comparison_property.norm_at_inr_point (hF : F.diophantine_approximation_main_3) (h : flat_comparison_property F F' I r) (p : active_positive_weighted_pair I) :
    r.row_monotone_in_tag (.inr p) (extend_by_branch I path_x.integrable_zero_2) :=
  asymptotic_convergence_condition.norm_at_inr_point F one_pos @h filter_tendsto_left_case (.of_forall fun z => (zero_is_valid_truncated_gauge_approximation z).2) (eventually_ex_nonpos hF p)

theorem flat_comparison_property.step_continuity (h : flat_comparison_property F F' I r) (p : active_positive_weighted_pair I) (hx : is_valid_indexed_element I x) :
    Tendsto (fun z : ℕ × triple_nat => (pair_height_add 1 (height_bind_le F I (.inr p) z) (canonical_energy_state I z.2.2.2 x)).ex F 1)
      iterated_ultrafilter_prod (𝓝 (r.one_2 ⟨.inr p, 0⟩ ⟨extend_by_branch I x, 0⟩)) :=
  (asymptotic_convergence_condition.one_2 F @h _ _).congr fun z => ex_respects_eqv one_pos (eqv_is_reflexive _) (flat_map_equiv_of_mem hx z)

theorem power_bound_eventually {ϑ p : ℝ} (hp : p < ϑ) :
    ∀ᶠ n : ℕ in atTop, p < ϑ ^ (1 + (1 / (n + 1) : ℝ)) := by
  have e : Tendsto (fun n : ℕ => ϑ ^ (1 + (1 / (n + 1) : ℝ))) atTop
      (𝓝 (ϑ ^ (1 : ℝ))) := by
    refine tendsto_const_nhds.rpow ?_ (Or.inr one_pos)
    simpa using tendsto_one_div_add_atTop_nhds_zero_nat.const_add (1 : ℝ)
  exact (Real.rpow_one ϑ ▸ e).eventually_const_lt hp

theorem flat_comparison_property.target (hF : F.diophantine_approximation_main_3) (h : flat_comparison_property F F' I r) (hx : is_valid_indexed_element I x)
    (hσ : 0 < indexed_norm I x) (boolean_component_weight : flat_moment_conditions F I x) (b : ℝ) :
    primal_pairing_condition r (extend_by_branch I path_x.integrable_zero_2) (fun y => extend_by_branch I (supported_smul x y)) (indexed_norm I x) b
      (embed_weighted_pair I x b) := by
  rw [extend_index_of_mem_right hx hσ]
  constructor
  · exact flat_comparison_property.norm_at_inr_point hF @h _
  · intro y hy
    refine le_of_forall_gt_imp_ge_of_dense fun q hq => le_of_tendsto
      (flat_comparison_property.step_continuity @h _ (hx.supported_smul y)) (eventually_prod_filter_lift_with_nat fun m => .of_forall fun n => ?_)
    exact smoothed_exponent_upper_bound_eventually hF hx hσ boolean_component_weight (inv_succ_mem_Ioc n).1 (inv_succ_mem_Ioc m) hy hq
  · refine le_of_forall_lt_imp_le_of_dense fun q hq => ?_
    rw [eval_zero_eq_default]
    refine ge_of_tendsto (flat_comparison_property.step_continuity @h _ (constant_is_step_function I))
      (eventually_prod_filter_lift_with_nat fun m => (power_bound_eventually hq).mono fun n hn => ?_)
    filter_upwards [smoothed_lower_bound_eventually hF hx hσ boolean_component_weight (inv_succ_mem_Ioc n).1 (inv_succ_mem_Ioc m) hn]
      with Ξ h_stabilizer_15
    filter_upwards [h_stabilizer_15] with j hj
    exact hj.trans_eq (ex_respects_eqv one_pos (eqv_is_reflexive _) (equiv_symm_inner_product_convergence property_holds_for_default))

theorem negate_b_in_relation {C R : Type} {r : finite_generation_bound C R} {c₀ u : C} {pr : ℝ → R} {σ b : ℝ}
    (hσ : 0 < σ) (h : primal_pairing_condition r.swap_parity_below_bound c₀ pr σ (-b) u) : dual_pairing_condition_indexed_norm_entropy_fiber r c₀ pr σ b u :=
  ⟨matrix_norm_structure_indexed_norm_entropy_fiber.row_monotone_in_tag.convergence_implies_indexed_norm_entropy_fiber h.below,
    fun y hy => by simpa only [commutation_of_embedded_elements, mul_neg] using h.kill y hy,
    (gaussian_cdf_inequality hσ b).trans (h.mass.trans_eq (commutation_of_embedded_elements r _ _))⟩

def flat_option_to (F : Flat) (I : Finset Nat_index_type) : Option (active_positive_weighted_pair I) → ∀ σ : triple_nat, weighted_family (evaluation_continuity_factorization I σ.2.2)
  | none, _ => weighted_family.pair_bounded _
  | some p, σ => (flat_apply_sigma F I p σ).swap_parity_below_bound

def option_to (I : Finset Nat_index_type) (o : Option (active_positive_weighted_pair I)) : invariant_point_nearby I := o.elim (extend_by_branch I path_x.integrable_zero_2) .inr

theorem eventually_nonempty_fiber (I : Finset Nat_index_type) :
    ∀ᶠ σ in (ad_surjective : Filter triple_nat), Nonempty (evaluation_continuity_factorization I σ.2.2) :=
  (tendsto_third_coord_atTop.eventually_ge_atTop #I).mono fun _ => evaluation_continuity_factorization.omega_S_nonempty

theorem filter_property_by_cases : uniformly_bounded_family (ad_surjective : Filter triple_nat) (flat_option_to F I)
  | none => ⟨0, .of_forall fun _ => by simp [flat_option_to, weighted_family.max_distance, weighted_family.pair_bounded]⟩
  | some p => by simpa only [flat_option_to, weighted_family.abs_weight_eq_weight] using flat_apply_sigma_is_uniformly_bounded p

theorem convergence_under_hypothesis (hm : flat_second_coordinate_negation_equivalence F F') (hF' : F'.diophantine_approximation_main_3) :
    uniform_bounded_ratio F (ad_surjective : Filter triple_nat) (flat_option_to F' I)
      fun (_ : Unit) σ => weighted_family.pair_bounded (evaluation_continuity_factorization I σ.2.2) := by
  intro c _
  refine ⟨1, fun η hη => ?_⟩
  filter_upwards [tendsto_third_coord_atTop.eventually_ge_atTop #I] with σ hσ
  have := evaluation_continuity_factorization.omega_S_nonempty hσ
  cases c with
  | none =>
    exact (ex_respects_eqv one_pos (weighted_family.equiv_smul_type η) (weighted_family.equiv_smul_type η)).trans_le
      (bilinear_form_trivial_expectation F zero_le_one 1).le
  | some p =>
    rw [flat_option_to, ← involution_commutes_with_scaling, ex_symmetry_under_involution hm]
    refine (ex_monotone_in_first_arg one_pos (truncation_vanishes_large_index hF' hη.1.le _ hσ).le _).trans ?_
    exact (ex_respects_eqv one_pos (eqv_is_reflexive _) (eqv_implies_proj_property (weighted_family.equiv_smul_type η))).trans_le
      (bilinear_form_trivial_expectation F' zero_le_one 1).le

theorem equivalence_of_constructions (c : Option (active_positive_weighted_pair I)) (z : ℕ × triple_nat) :
    (flat_map_from_index F I (option_to I c) z).Eqv (indexed_family_evaluation (flat_option_to F I) c z) := by
  cases c with
  | none => exact equiv_trans_inner_product_convergence (flat_map_default_extracted_nonzero z) (equiv_symm_inner_product_convergence (weighted_family.equiv_smul_type _))
  | some p => rw [indexed_family_evaluation, flat_option_to, ← involution_commutes_with_scaling]; exact eqv_is_reflexive _

private theorem flat_comparison_property.norm_at_inr_point_v2 (hm : flat_second_coordinate_negation_equivalence F F') (hF' : F'.diophantine_approximation_main_3) (h : flat_comparison_property F F' I r)
    (p : active_positive_weighted_pair I) : r.column_monotone_in_tag (.inr p) (extend_by_branch I path_x.integrable_zero_2) :=
  matrix_norm_structure_indexed_norm_entropy_fiber.row_monotone_in_tag.convergence_implies_indexed_norm_entropy_fiber (flat_comparison_property.norm_at_inr_point hF' (flat_comparison_property.swap_parity_below_bound hm @h) p)

theorem flat_comparison_property.column_norm_nonneg (hm : flat_second_coordinate_negation_equivalence F F') (hF : F.diophantine_approximation_main_3) (hF' : F'.diophantine_approximation_main_3)
    (h : flat_comparison_property F F' I r) {ι ρ : Type} [Fintype ι] [Fintype ρ] [DecidableEq ρ]
    (a : ι → invariant_point_nearby I) (v : Matrix ρ ι ℚ) {c : ℝ} (hc : 0 ≤ c) (ha : ∀ i, ∃ o, option_to I o = a i) :
    (r.N (fun _ : ρ => ⟨extend_by_branch I path_x.integrable_zero_2, 0⟩)
        (Sum.elim (fun i => ⟨a i, c⟩) fun _ : ρ => ⟨extend_by_branch I path_x.integrable_zero_2, 0⟩)
        (Matrix.fromCols v 1) : ℝ) =
      (Real.exp c - 1) * r.N (fun _ : ρ => ⟨extend_by_branch I path_x.integrable_zero_2, 0⟩) (fun i => ⟨a i, 0⟩) v
        + Fintype.card ρ := by
  choose o ho using ha
  obtain rfl : a = fun i => option_to I (o i) := funext fun i => (ho i).symm
  let r' : finite_generation_bound (Option (active_positive_weighted_pair I)) Unit :=
    r.pull (Tag.cell_complex_map (option_to I)) (Tag.cell_complex_map fun _ => extend_by_branch I path_x.integrable_zero_2)
  have hrk : asymptotic_convergence_condition F (A := fun z : ℕ × triple_nat => evaluation_continuity_factorization I z.2.2.2) iterated_ultrafilter_prod 1
      (indexed_family_evaluation (flat_option_to F' I)) (fun _ _ => weighted_family.pair_bounded _) r' :=
    asymptotic_convergence_condition.congr F one_pos (asymptotic_convergence_condition.pull F @h (option_to I) fun _ : Unit => extend_by_branch I path_x.integrable_zero_2)
      (fun c => .of_forall (equivalence_of_constructions c)) fun _ => .of_forall zero_is_valid_truncated_gauge_approximation
  have below : ∀ c, r'.column_monotone_in_tag c none := by
    rintro (_ | p) ι κ _ _ b a m t
    · exact le_rfl
    · have e : ∀ c, Tag.cell_complex_map (option_to I) ∘ (fun o : Option ι => o.elim ⟨c, t⟩ a) =
          fun o => o.elim ⟨option_to I c, t⟩ (Tag.map (option_to I) ∘ a) := by
        intro c; funext o; cases o <;> rfl
      simp only [r', matrix_norm_structure_indexed_norm_entropy_fiber.pull, e]
      exact flat_comparison_property.norm_at_inr_point_v2 hm hF' @h p _ _ m t
  have pure := n_evaluation_expansion_formula hF (eventually_nonempty_fiber I) filter_property_by_cases (convergence_under_hypothesis hm hF')
    (c₀ := none) (.of_forall fun _ => eqv_is_reflexive _) @hrk below o v hc
  simp only [r', matrix_norm_structure_indexed_norm_entropy_fiber.pull, Sum.comp_elim] at pure
  exact pure

theorem exp_shift_norm_identity {C R κ ρ : Type} [Fintype κ] [Fintype ρ] [DecidableEq ρ] {r : finite_generation_bound C R}
    {c₀ : C} {r₀ : R} {b : κ → R} {v : Matrix κ ρ ℚ} {c : ℝ}
    (h : (r.swap_parity_below_bound.N (fun _ : ρ => ⟨c₀, 0⟩)
        (Sum.elim (fun k => ⟨b k, c⟩) fun _ : ρ => ⟨r₀, 0⟩)
        (Matrix.fromCols v.transpose 1) : ℝ) =
      (Real.exp c - 1) * r.swap_parity_below_bound.N (fun _ : ρ => ⟨c₀, 0⟩) (fun k => ⟨b k, 0⟩) v.transpose
        + Fintype.card ρ) :
    (r.N (Sum.elim (fun k => ⟨b k, -c⟩) fun _ : ρ => ⟨r₀, 0⟩)
        (fun _ : ρ => ⟨c₀, 0⟩)
        (Matrix.fromRows v 1) : ℝ) =
      (Real.exp c - 1) * r.N (fun k => ⟨b k, 0⟩) (fun _ : ρ => ⟨c₀, 0⟩) v
        + Fintype.card ρ := by
  rw [r.rmk_dual_spec, r.rmk_dual_spec, Sum.comp_elim, Matrix.transpose_fromCols, Matrix.transpose_transpose,
    Matrix.transpose_one] at h
  simpa only [Function.comp_def, Tag.neg_2, neg_zero] using h

theorem element_in_range_under_active_or_weighted_condition {c : invariant_point_nearby I} {g : ℝ → ℝ}
    (h : c = extend_by_branch I path_x.integrable_zero_2 ∨ ∃ x b, is_valid_indexed_element I x ∧ 0 < indexed_norm I x ∧ c = embed_weighted_pair I x (g b)) :
    ∃ o, option_to I o = c := by
  obtain rfl | ⟨x, b, hx, hσ, rfl⟩ := h
  · exact ⟨none, rfl⟩
  · exact ⟨some ⟨(x, g b), hx, hσ⟩, (extend_index_of_mem_right hx hσ _).symm⟩

structure mirror_pair_structure (F F' : Flat) (r₀ : finite_generation_bound (path_x Nat_index_type) (path_x Nat_index_type)) : Prop where
  mirror : flat_second_coordinate_negation_equivalence F F'
  of_constant_weight : F.diophantine_approximation_main_3
  diophantine_main : F'.diophantine_approximation_main_3
  flat_limit_conv : flat_limit_convergence_indexed_norm_entropy_fiber_3 F r₀
  main_complexity_theorem_bounded_approximation_arrays : compatible_relation r₀

variable {r₀ : finite_generation_bound (path_x Nat_index_type) (path_x Nat_index_type)} (S : mirror_pair_structure F F' r₀) (h : flat_comparison_property F F' I r)
include S h

theorem mirror_pair_structure.evaluated_atom (x : path_x Nat_index_type) (b : ℝ) (hx : is_valid_indexed_element I x) (hσ : 0 < indexed_norm I x) :
    dual_pairing_condition_indexed_norm_entropy_fiber r (extend_by_branch I path_x.integrable_zero_2) (fun y => extend_by_branch I (supported_smul x y)) (indexed_norm I x) b
      (embed_weighted_pair I x (-b)) :=
  negate_b_in_relation hσ <| flat_comparison_property.target S.diophantine_main (flat_comparison_property.swap_parity_below_bound S.mirror @h) hx hσ
    (membership_transfer_equivalence_correlation_flat_eval S.mirror S.flat_limit_conv S.main_complexity_theorem_bounded_approximation_arrays hx) (-b)

theorem mirror_pair_structure.target (x : path_x Nat_index_type) (b : ℝ) (hx : is_valid_indexed_element I x) (hσ : 0 < indexed_norm I x) :
    primal_pairing_condition r (extend_by_branch I path_x.integrable_zero_2) (fun y => extend_by_branch I (supported_smul x y)) (indexed_norm I x) b (embed_weighted_pair I x b) :=
  flat_comparison_property.target S.of_constant_weight @h hx hσ (membership_from_nonnegativity S.flat_limit_conv S.main_complexity_theorem_bounded_approximation_arrays hx) b

omit S h in
def mirror_pair_structure.conditional_polynomial_piece (S : mirror_pair_structure F F' r₀) (h : flat_comparison_property F F' I r) (hs : r.good_shift_structure) :
    indexed_extension_data r₀ I where
  C := invariant_point_nearby I
  R := invariant_point_nearby I
  r := r
  pc := extend_by_branch I
  pr := extend_by_branch I
  trace_zero_sl2_subalgebra x b := embed_weighted_pair I x (-b)
  sτ := embed_weighted_pair I
  integral_scaling_preserves_relation := hs
  agree := flat_comparison_property.norm_equality_under_relation @h S.flat_limit_conv
  source := S.evaluated_atom @h
  target := S.target @h
  column_norm_nonneg a v _ hc ha :=
    flat_comparison_property.column_norm_nonneg S.mirror S.of_constant_weight S.diophantine_main @h a v hc fun i => element_in_range_under_active_or_weighted_condition (ha i)
  row_norm_nonneg b v _ hc hb := exp_shift_norm_identity (flat_comparison_property.column_norm_nonneg S.mirror.symm S.diophantine_main S.of_constant_weight
    (flat_comparison_property.swap_parity_below_bound S.mirror @h) b v.transpose hc fun k => element_in_range_under_active_or_weighted_condition (g := id) (hb k))

end entropy_decomposition_determinant.indexed_norm_entropy_fiber.equivalence_correlation_flat_eval
