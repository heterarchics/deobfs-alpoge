module

public import Proofs.entropy_correction_bounds
public import Proofs.active_weighted_embedding
public import Proofs.gaussian_measure_integral

@[expose] public section

open Finset Filter Topology
noncomputable section
namespace entropy_decomposition_determinant.indexed_norm_entropy_fiber.equivalence_correlation_flat_eval

variable {F F' : Flat} {I : Finset Nat_index_type} {x : path_2 Nat_index_type} {r : finite_gen_and_algebraic_trivial (invariant_point_nearby I) (invariant_point_nearby I)}

theorem flat_comparison_property.norm_product_eq_combined {r₀ : finite_gen_and_algebraic_trivial (path_2 Nat_index_type) (path_2 Nat_index_type)} (h : flat_comparison_property F F' I r) (h₀ : flat_limit_convergence_indexed_norm_entropy_fiber_2 F r₀)
    {ι κ : Type} [Fintype ι] [Fintype κ] (b : κ → Tag (path_2 Nat_index_type)) (a : ι → Tag (path_2 Nat_index_type)) (m : Matrix κ ι ℚ)
    (hb : ∀ k, is_valid_indexed_element I (b k).c) (ha : ∀ i, is_valid_indexed_element I (a i).c) :
    r.N (Tag.map (extend_by_branch I) ∘ b) (Tag.map (extend_by_branch I) ∘ a) m = r₀.N b a m := by
  refine NNReal.coe_injective (tendsto_nhds_unique (h _ _ m) (((h₀ I b a m hb ha).comp tendsto_snd_snd_snd_prod).congr
    fun z => matrix_ex_respects_eqv one_pos (fun k => ?_) (fun i => ?_) m))
  · simp only [Function.comp, Tag.map, flat_case_split_inl_eq (hb k), one_mul]
    exact equiv_refl_inner_product_convergence _
  · simp only [Function.comp, Tag.map, one_mul]
    exact eqv_up_compat (equiv_symm_inner_product_convergence (flat_case_split_inl_snd_eqv (ha i) z)) _

theorem flat_comparison_property.filter_limit_single_component (hF : F.diophantine_approximation_main_2) (h : flat_comparison_property F F' I r) (p : active_positive_weighted_pair I) :
    r.monotone_in_tau (.inr p) (extend_by_branch I path_2.zero_2) :=
  asymptotic_convergence_condition.filter_limit_single_component F one_pos @h filter_tendsto_left_case (Eventually.of_forall fun z => (zero_config_valid z).2) (eventually_ex_nonpos hF p)

theorem flat_comparison_property.dual_relation_holds_for_inr_element (hm : flat_equivalence F F') (hF' : F'.diophantine_approximation_main_2) (h : flat_comparison_property F F' I r) (p : active_positive_weighted_pair I) :
    r.rmk_monotone_in_element (.inr p) (extend_by_branch I path_2.zero_2) :=
  norm_structure_indexed_norm_entropy_fiber.monotone_in_tau.limit_implies_weak_limit (flat_comparison_property.filter_limit_single_component hF' (flat_comparison_property.swap_2 hm @h) p)

theorem flat_comparison_property.step_val_tendsto (h : flat_comparison_property F F' I r) (p : active_positive_weighted_pair I) (hx : is_valid_indexed_element I x) :
    Tendsto (fun z : ℕ × triple_nat => (computable_pair_computable_function_closure_5_2 1 (fg_implies_finite_span F I (.inr p) z) (canonical_energy_state I z.2.2.2 x)).ex F 1) rank_one_matrix_map
      (𝓝 (r.one_2 ⟨.inr p, 0⟩ ⟨extend_by_branch I x, 0⟩)) :=
  (asymptotic_convergence_condition.one_2 F @h _ _).congr fun z => ex_respects_eqv one_pos (equiv_refl_inner_product_convergence _) (flat_case_split_inl_snd_eqv hx z)

theorem power_bound_eventually_exceeds {ϑ p : ℝ} (hp : p < ϑ) : ∀ᶠ n : ℕ in atTop, p < ϑ ^ (1 + (1 / (n + 1) : ℝ)) := by
  have exp_nilpotent_intertiner : Tendsto (fun n : ℕ => 1 + (1 / (n + 1) : ℝ)) atTop (𝓝 1) := by
    simpa using tendsto_one_div_add_atTop_nhds_zero_nat.const_add (1 : ℝ)
  have hlim := (tendsto_const_nhds (x := ϑ)).rpow exp_nilpotent_intertiner (Or.inr one_pos)
  rw [Real.rpow_one] at hlim
  exact hlim.eventually_const_lt hp

theorem flat_comparison_property.target (hF : F.diophantine_approximation_main_2) (h : flat_comparison_property F F' I r) (hx : is_valid_indexed_element I x) (hσ : 0 < indexed_norm I x)
    (ratio_le_sum_cross : asymptotic_moment_conditions F I x) (b : ℝ) :
    primal_pairing_condition r (extend_by_branch I path_2.zero_2) (fun y => extend_by_branch I (truncated_shift x y)) (indexed_norm I x) b (embed_weighted_pair I x b) := by
  rw [embed_weighted_pair_simplification hx hσ]
  refine ⟨flat_comparison_property.filter_limit_single_component hF @h _, fun y hy => le_of_forall_gt_imp_ge_of_dense fun p hp => ?_,
    le_of_forall_lt_imp_le_of_dense fun p hp => ?_⟩
  · exact le_of_tendsto (flat_comparison_property.step_val_tendsto @h _ (hx.truncated_shift y)) (eventually_fourfold_implies_prod fun m =>
      Eventually.of_forall fun n => eventual_exponent_upper_bound hF hx hσ ratio_le_sum_cross (reciprocal_in_Ioc_zero_one n).1 (reciprocal_in_Ioc_zero_one m) hy hp)
  · rw [add_zero_identity_mixed_sub_approximation_convergence]
    refine ge_of_tendsto (flat_comparison_property.step_val_tendsto @h _ (zero_step_function I)) (eventually_fourfold_implies_prod fun m =>
      (power_bound_eventually_exceeds hp).mono fun n hn => ?_)
    filter_upwards [eventual_exponent_lower_bound hF hx hσ ratio_le_sum_cross (reciprocal_in_Ioc_zero_one n).1 (reciprocal_in_Ioc_zero_one m) hn] with Ξ h_stabilizer_3
    filter_upwards [h_stabilizer_3] with j hj
    exact hj.trans_eq (ex_respects_eqv one_pos (equiv_refl_inner_product_convergence _) (equiv_symm_inner_product_convergence zero_element_is_zero))

theorem negate_b_preserves_property {C R : Type} {r : finite_gen_and_algebraic_trivial C R} {c₀ u : C} {pr : ℝ → R} {σ b : ℝ} (hσ : 0 < σ)
    (h : primal_pairing_condition r.swap_2 c₀ pr σ (-b) u) : dual_pairing_condition_indexed_norm_entropy_fiber r c₀ pr σ b u where
  below := norm_structure_indexed_norm_entropy_fiber.monotone_in_tau.limit_implies_weak_limit h.below
  kill y hy := by simpa only [norm_pair_commute, mul_neg] using h.kill y hy
  mass := (normal_cdf_symmetry_inequality hσ b).trans (h.mass.trans_eq (norm_pair_commute r _ _))

def flat_option_to (F : Flat) (I : Finset Nat_index_type) : Option (active_positive_weighted_pair I) → ∀ σ : triple_nat, weighted_family (evaluation_continuity_factorization I σ.2.2)
  | none, _ => weighted_family.delta_family _
  | some p, σ => (flat_apply_sigma F I p σ).swap_2

def option_to (I : Finset Nat_index_type) (o : Option (active_positive_weighted_pair I)) : invariant_point_nearby I := o.elim (extend_by_branch I path_2.zero_2) .inr

theorem nonempty_eventually (I : Finset Nat_index_type) : ∀ᶠ σ in (nondegenerate_locus : Filter triple_nat), Nonempty (evaluation_continuity_factorization I σ.2.2) :=
  (tendsto_snd_snd_atTop.eventually (eventually_ge_atTop #I)).mono fun _ => evaluation_continuity_factorization.tower_morphism_exists

theorem for_flat_option : uniformly_bounded_family (nondegenerate_locus : Filter triple_nat) (flat_option_to F I)
  | none => ⟨0, Eventually.of_forall fun _ => by simp [flat_option_to, weighted_family.nullstellensatz_radical_membership_polynomial_evaluation_and_nullstellensatz, weighted_family.delta_family]⟩
  | some p => by simpa only [flat_option_to, weighted_family.neg_norm_eq_norm] using filter_tendsto_aux p

theorem convergence_result (hm : flat_equivalence F F') (hF' : F'.diophantine_approximation_main_2) :
    uniform_exponent_bound_indexed_norm_entropy_fiber F (nondegenerate_locus : Filter triple_nat) (flat_option_to F' I) fun (_ : Unit) σ => weighted_family.delta_family (evaluation_continuity_factorization I σ.2.2) := by
  refine fun c _ => ⟨1, fun η hη => ?_⟩
  filter_upwards [tendsto_snd_snd_atTop.eventually (eventually_ge_atTop #I)] with σ hσ
  have := evaluation_continuity_factorization.tower_morphism_exists hσ
  rcases c with _ | p
  · exact (ex_respects_eqv one_pos (weighted_family.canonical_scale_well_behaved η) (weighted_family.canonical_scale_well_behaved η)).trans_le (ex_of_scaled_pair_eq_one F zero_le_one 1).le
  · rw [flat_option_to, ← dual_embedding_commutes_with_scaling, ex_swap_symmetry hm]
    refine (ex_monotone_neg one_pos (truncation_vanishes_large_index hF' hη.1.le _ hσ).le _).trans ?_
    exact (ex_respects_eqv one_pos (equiv_refl_inner_product_convergence _) (norm_preserved_equivalence_correlation_flat_eval (weighted_family.canonical_scale_well_behaved η))).trans_le
      (ex_of_scaled_pair_eq_one F' zero_le_one 1).le

theorem equiv_between_maps (c : Option (active_positive_weighted_pair I)) (z : ℕ × triple_nat) :
    (flat_case_split_snd F I (option_to I c) z).Eqv (indexed_family_evaluation (flat_option_to F I) c z) := by
  rcases c with _ | p
  · exact equiv_trans_inner_product_convergence (flat_case_split_special_snd z) (equiv_symm_inner_product_convergence (weighted_family.canonical_scale_well_behaved _))
  · rw [indexed_family_evaluation, flat_option_to, ← dual_embedding_commutes_with_scaling]
    exact equiv_refl_inner_product_convergence _

theorem flat_comparison_property.valid_c_implies_N_property (hm : flat_equivalence F F') (hF : F.diophantine_approximation_main_2) (hF' : F'.diophantine_approximation_main_2) (h : flat_comparison_property F F' I r)
    {ι ρ : Type} [Fintype ι] [Fintype ρ] [DecidableEq ρ] (a : ι → invariant_point_nearby I) (v : Matrix ρ ι ℚ) {c : ℝ} (hc : 0 ≤ c)
    (ha : ∀ i, ∃ o, option_to I o = a i) :
    (r.N (fun _ : ρ => ⟨extend_by_branch I path_2.zero_2, 0⟩) (Sum.elim (fun i => ⟨a i, c⟩) fun _ : ρ => ⟨extend_by_branch I path_2.zero_2, 0⟩)
        (Matrix.fromCols v 1) : ℝ) =
      (Real.exp c - 1) * r.N (fun _ : ρ => ⟨extend_by_branch I path_2.zero_2, 0⟩) (fun i => ⟨a i, 0⟩) v + Fintype.card ρ := by
  choose o ho using ha
  obtain rfl : a = fun i => option_to I (o i) := funext fun i => (ho i).symm
  set r' : finite_gen_and_algebraic_trivial (Option (active_positive_weighted_pair I)) Unit :=
    r.pull (Tag.Tag_map_monotone (option_to I)) (Tag.Tag_map_monotone fun _ => extend_by_branch I path_2.zero_2) with hr'
  have hrk : asymptotic_convergence_condition F (A := fun z : ℕ × triple_nat => evaluation_continuity_factorization I z.2.2.2) rank_one_matrix_map 1 (indexed_family_evaluation (flat_option_to F' I))
      (fun _ _ => weighted_family.delta_family _) r' :=
    asymptotic_convergence_condition.congr F one_pos (asymptotic_convergence_condition.pull F @h (option_to I) fun _ : Unit => extend_by_branch I path_2.zero_2)
      (fun c => Eventually.of_forall (equiv_between_maps c)) fun _ => Eventually.of_forall zero_config_valid
  have hbelow : ∀ c, r'.rmk_monotone_in_element c none := by
    rintro (_ | p) ι κ _ _ b a m t
    · exact le_rfl
    · have e : ∀ c, Tag.Tag_map_monotone (option_to I) ∘ (fun o : Option ι => o.elim ⟨c, t⟩ a) =
          fun o => o.elim ⟨option_to I c, t⟩ (Tag.map (option_to I) ∘ a) := fun c => funext fun o => by cases o <;> rfl
      simp only [hr', norm_structure_indexed_norm_entropy_fiber.pull, e]
      exact flat_comparison_property.dual_relation_holds_for_inr_element hm hF' @h p _ _ m t
  have hpure := entropy_exp_formula hF (nonempty_eventually I) for_flat_option (convergence_result hm hF') (c₀ := none)
    (Eventually.of_forall fun _ => equiv_refl_inner_product_convergence _) @hrk hbelow o v hc
  simp only [hr', norm_structure_indexed_norm_entropy_fiber.pull, Sum.comp_elim] at hpure
  exact hpure

theorem norm_duality_transpose {C R κ ρ : Type} [Fintype κ] [Fintype ρ] [DecidableEq ρ] {r : finite_gen_and_algebraic_trivial C R} {c₀ : C} {r₀ : R}
    {b : κ → R} {v : Matrix κ ρ ℚ} {c : ℝ}
    (h : (r.swap_2.N (fun _ : ρ => ⟨c₀, 0⟩) (Sum.elim (fun k => ⟨b k, c⟩) fun _ : ρ => ⟨r₀, 0⟩)
        (Matrix.fromCols v.transpose 1) : ℝ) =
      (Real.exp c - 1) * r.swap_2.N (fun _ : ρ => ⟨c₀, 0⟩) (fun k => ⟨b k, 0⟩) v.transpose + Fintype.card ρ) :
    (r.N (Sum.elim (fun k => ⟨b k, -c⟩) fun _ : ρ => ⟨r₀, 0⟩) (fun _ : ρ => ⟨c₀, 0⟩) (Matrix.fromRows v 1) : ℝ) =
      (Real.exp c - 1) * r.N (fun k => ⟨b k, 0⟩) (fun _ : ρ => ⟨c₀, 0⟩) v + Fintype.card ρ := by
  rw [r.rmk_dual_spec, r.rmk_dual_spec, Sum.comp_elim, Matrix.transpose_fromCols, Matrix.transpose_transpose,
    Matrix.transpose_one] at h
  simpa only [Function.comp_def, Tag.int_neg_primrec, neg_zero] using h

theorem element_in_range_of_distinguished_or_scaled {c : invariant_point_nearby I} {g : ℝ → ℝ}
    (h : c = extend_by_branch I path_2.zero_2 ∨ ∃ x b, is_valid_indexed_element I x ∧ 0 < indexed_norm I x ∧ c = embed_weighted_pair I x (g b)) : ∃ o, option_to I o = c := by
  rcases h with rfl | ⟨x, b, hx, hσ, rfl⟩
  · exact ⟨none, rfl⟩
  · exact ⟨some ⟨(x, g b), hx, hσ⟩, (embed_weighted_pair_simplification hx hσ _).symm⟩

structure mirror_pair_structure (F F' : Flat) (r₀ : finite_gen_and_algebraic_trivial (path_2 Nat_index_type) (path_2 Nat_index_type)) : Prop where
  mirror : flat_equivalence F F'
  scaled_polynomial : F.diophantine_approximation_main_2
  diophantine_main : F'.diophantine_approximation_main_2
  flat_limit_conv : flat_limit_convergence_indexed_norm_entropy_fiber_2 F r₀
  index_pair_zero_level : compatible_relation r₀

variable {r₀ : finite_gen_and_algebraic_trivial (path_2 Nat_index_type) (path_2 Nat_index_type)} (S : mirror_pair_structure F F' r₀) (h : flat_comparison_property F F' I r)
include S h

theorem mirror_pair_structure.evaluated_atom (x : path_2 Nat_index_type) (b : ℝ) (hx : is_valid_indexed_element I x) (hσ : 0 < indexed_norm I x) :
    dual_pairing_condition_indexed_norm_entropy_fiber r (extend_by_branch I path_2.zero_2) (fun y => extend_by_branch I (truncated_shift x y)) (indexed_norm I x) b (embed_weighted_pair I x (-b)) :=
  negate_b_preserves_property hσ (flat_comparison_property.target S.diophantine_main (flat_comparison_property.swap_2 S.mirror @h) hx hσ
    (field_hom_preserves_integrality S.mirror S.flat_limit_conv S.index_pair_zero_level hx) (-b))

theorem mirror_pair_structure.target (x : path_2 Nat_index_type) (b : ℝ) (hx : is_valid_indexed_element I x) (hσ : 0 < indexed_norm I x) :
    primal_pairing_condition r (extend_by_branch I path_2.zero_2) (fun y => extend_by_branch I (truncated_shift x y)) (indexed_norm I x) b (embed_weighted_pair I x b) :=
  flat_comparison_property.target S.scaled_polynomial @h hx hσ (field_membership_implies_integral_element S.flat_limit_conv S.index_pair_zero_level hx) b

omit S h in
def mirror_pair_structure.option_to_mv_poly (S : mirror_pair_structure F F' r₀) (h : flat_comparison_property F F' I r) (hs : r.good_shift_structure) : indexed_extension_data r₀ I where
  C := invariant_point_nearby I
  R := invariant_point_nearby I
  r := r
  pc := extend_by_branch I
  pr := extend_by_branch I
  coeff_map_sum x b := embed_weighted_pair I x (-b)
  sτ := embed_weighted_pair I
  commutation_preserves_relation := hs
  agree := flat_comparison_property.norm_product_eq_combined @h S.flat_limit_conv
  source := S.evaluated_atom @h
  target := S.target @h
  valid_c_implies_N_property a v _ hc ha := flat_comparison_property.valid_c_implies_N_property S.mirror S.scaled_polynomial S.diophantine_main @h a v hc fun i => element_in_range_of_distinguished_or_scaled (ha i)
  valid_r_implies_N_property b v _ hc hb := norm_duality_transpose (flat_comparison_property.valid_c_implies_N_property S.mirror.symm S.diophantine_main S.scaled_polynomial (flat_comparison_property.swap_2 S.mirror @h)
    b v.transpose hc fun k => element_in_range_of_distinguished_or_scaled (g := id) (hb k))

end entropy_decomposition_determinant.indexed_norm_entropy_fiber.equivalence_correlation_flat_eval
