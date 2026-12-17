module

public import Proofs.lattice_data_approximation
public import Proofs.continuous_lub_selection
import Proofs.measure_limit_convergence
import Proofs.ladder_lattice_join
import Proofs.step_function_lattice_metric

@[expose] public section

open MeasureTheory Filter Topology
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace entropy_decomposition_determinant
open normed_smul_metric_space katet_metric_space
namespace lattice_data
open matroid_structure_entropy_decomposition_determinant_3
variable {A : matroid_structure_entropy_decomposition_determinant_3} {σ : divergence_data} {d : entropy_structure A} (R : (filtration_matroid d σ).Real)

theorem ultrafilter_limit_exists_lattice_data_construction (S : ℕ → A.M.Sub Unit) (h : ∀ J, A.sub_module_closure_inductive (S J)) :
    R.C.is_admissible_sub (R.U (comp_2 S h)) ∧
      Tendsto (fun J => finite_strict_complete_distance.is_pow_of_succ (S J)) σ.𝒰 (𝓝 (R.C.rank_in_subset (R.U (comp_2 S h)))) := by
  exact ⟨upper_integral_property R h, upper_integral_equals_limsup R h ▸ weak_word_continuity S⟩
theorem ultrafilter_limit_monotone {S S' : ℕ → A.M.Sub Unit} (h : ∀ J, A.sub_module_closure_inductive (S J)) (h' : ∀ J, A.sub_module_closure_inductive (S' J))
    (e : Tendsto (fun J => valued_lattice.rel (S J) (S' J)) σ.𝒰 (𝓝 0)) :
    R.U (comp_2 S h) ≤ R.U (comp_2 S' h') := by
  exact upper_integral_meet_invariance R h h' e ▸ R.mono (limit_monotone_in_subsets _ _ fun _ => inf_le_right)
theorem exists_eval_eq_sup {l : lattice_data A σ} (h : l.is_below_scaled_zero) (l' : lattice_data A σ) :
    ∃ l'' : lattice_data A σ, l''.is_below_scaled_zero ∧ R.U l'' = R.U l ⊔ R.U l' := by
  exact ⟨pair_compat l l', h.mono (left_le_meet l l'), join_preserves_upper_bound R l l'⟩
theorem exists_inf_of_dense_pair {l l' : lattice_data A σ} (h : l.is_below_scaled_zero) (h' : l'.is_below_scaled_zero) :
    ∃ l'' : lattice_data A σ, l''.is_below_scaled_zero ∧ R.U l'' = R.U l ⊓ R.U l' := by
  exact ⟨meet_ladder l l', h.meet_ladder h', meet_preserves_lower_bound R h h'⟩
theorem is_below_scaled_zero.shift_label {l : lattice_data A σ} (h : l.is_below_scaled_zero) (ϑ : ℝ) : (shift_label ϑ l).is_below_scaled_zero := by
  obtain ⟨φ, hφ⟩ := h
  exact ⟨φ - ϑ, by rw [neg_sub', sub_neg_eq_add]; exact (shift_subadditive_bounds (-φ) ϑ o).2.trans (shift_is_monotone_lattice_data_construction_3 ϑ hφ)⟩
theorem is_below_scaled_zero.cyclic_permutation {l : lattice_data A σ} (h : l.is_below_scaled_zero) (g : ℕ → exists_renaming_subgroup pair_index_type_entropy_decomposition_determinant) : (cyclic_permutation g l).is_below_scaled_zero := by
  exact h.imp fun φ hφ => (map_monotone_in_order g hφ).trans' (congrArg (lattice_data.shift_label (-φ)) (map_preserves_bottom g)).ge
def upper_range_set : Set R.C.X := {x | ∃ l : lattice_data A σ, l.is_below_scaled_zero ∧ x.pt.1 = R.U l}
private theorem u_range_countable : R.C.descent_target_property {n | ∃ l : lattice_data A σ, l.is_below_scaled_zero ∧ n = R.U l} := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ⟨_, o, top_satisfies_property_lattice_data_construction, rfl⟩⟩ <;> rintro _ ⟨l, h, rfl⟩
  · exact (h.U R).1
  · exact (h.U R).2.1
  · rintro _ ⟨l', -, rfl⟩
    exact (exists_eval_eq_sup R h l').imp fun _ ⟨h, e⟩ => ⟨h, e.symm⟩
  · rintro _ ⟨l', h', rfl⟩
    exact (exists_inf_of_dense_pair R h h').imp fun _ ⟨h, e⟩ => ⟨h, e.symm⟩
  · exact fun ϑ => ⟨_, h.shift_label (-ϑ), (neg_neg ϑ ▸ R.shift_power_identity (-ϑ) l).symm⟩
theorem is_closed_range : closed_convex_nonempty (closure (upper_range_set R)) := by
  exact (u_range_countable R).closure_is_closed_x
theorem zero_coord_preserved_in_closure {x : R.C.X} (hx : x ∈ closure (upper_range_set R))
    (h0 : R.C.toadmissible_lattice_structure_entropy_decomposition_determinant_3.lub_value x.pt.1 = 0) :
    x ∈ closure {x' ∈ upper_range_set R | R.C.toadmissible_lattice_structure_entropy_decomposition_determinant_3.lub_value x'.pt.1 = 0} := by
  exact (u_range_countable R).zero_coord_preserved_in_closure hx h0
variable {𝔏 : Type} [valued_complete_lattice 𝔏] (𝔘 : valued_complete_lattice.ultraproduct_module_structure_matroid_filtration_valuation σ.𝒰 (fun _ => A.M.Sub Unit) 𝔏)
include 𝔘 in
theorem norm_of_lattice_eq_one : top_val 𝔏 = 1 := by
  exact tendsto_nhds_unique 𝔘.ultraproduct_tendsto (tendsto_const_nhds.congr fun _ => A.mass.symm)
theorem exists_decomposition_of_lattice_element (S : 𝔏) : ∃ S' : ℕ → A.M.Sub Unit, (∀ J, A.sub_module_closure_inductive (S' J)) ∧ 𝔘.cls S' = S := by
  obtain ⟨S₀, rfl⟩ := 𝔘.surj S
  choose S' hw hd using fun J => A.dense Unit (S₀ J) (|σ.u J| + 1)⁻¹ (by positivity)
  refine ⟨S', hw, (valued_lattice.edist_eq_zero_implies_eq (tendsto_nhds_unique (𝔘.dist_continuous S₀ S') ?_)).symm⟩
  refine squeeze_zero' (.of_forall fun J => valued_lattice.dist_nonneg_modular_lattice_metric _ _) ?_
    (by simpa using σ.cubic_bounded_ratio_tendsto_zero 1)
  filter_upwards [σ.n_eventually_positive] with J left_kernel_of_one_minus_eps
  refine (hd J).le.trans ?_
  rw [abs_of_pos left_kernel_of_one_minus_eps]
  exact inv_anti₀ left_kernel_of_one_minus_eps (by linarith)
theorem stab_induces_quotient_map : ∃ stab_preserved_under : 𝔏 →o R.C.Sub Unit, (∀ S, R.C.is_admissible_sub (stab_preserved_under S)) ∧
    (∀ S, R.C.rank_in_subset (stab_preserved_under S) = val S) ∧
    ∀ S (h : ∀ J, A.sub_module_closure_inductive (S J)), stab_preserved_under (𝔘.cls S) = R.U (comp_2 S h) := by
  choose rep hw hc using exists_decomposition_of_lattice_element 𝔘
  exact ⟨⟨fun S => R.U (comp_2 (rep S) (hw S)), fun S S' hS => ultrafilter_limit_monotone R _ _
    (𝔘.ultraproduct_le_iff_tendsto_zero.1 (by simpa only [hc] using hS))⟩, fun S => upper_integral_property R _,
    fun S => (upper_integral_equals_limsup R _).trans ((𝔘.val_cls_eq_limit _).symm.trans (congrArg val (hc S))),
    fun S h => le_antisymm (ultrafilter_limit_monotone R _ _ (𝔘.ultraproduct_le_iff_tendsto_zero.1 (hc _).le))
      (ultrafilter_limit_monotone R _ _ (𝔘.ultraproduct_le_iff_tendsto_zero.1 (hc _).ge))⟩
def lattice_to_sub_unit_map : theory_with_continuous_lub 𝔏 := theory_with_continuous_lub.mk_theory_with_continuous_lub R.C (norm_of_lattice_eq_one 𝔘) (stab_induces_quotient_map R 𝔘).choose
  (stab_induces_quotient_map R 𝔘).choose_spec.1
  (stab_induces_quotient_map R 𝔘).choose_spec.2.1
private theorem neg_beta_image_is_u_value (β : ℝ) (S : 𝔏) : ∃ l, R.C.power_2 (-β) ((lattice_to_sub_unit_map R 𝔘).stab_preserved_under S) = R.U l := by
  obtain ⟨S', h, rfl⟩ := exists_decomposition_of_lattice_element 𝔘 S
  exact ⟨shift_label β (comp_2 S' h),
    (congrArg _ ((stab_induces_quotient_map R 𝔘).choose_spec.2.2 S' h)).trans (R.shift_power_identity β _).symm⟩
private theorem finite_step_map_in_closure {y : step_function_structure_entropy_decomposition_determinant 𝔏} (hy : (Set.range y.step).Finite)
    {r : ℝ} (hr : y.bounded_support_step r) :
    (lattice_to_sub_unit_map R 𝔘).step_function_map y ∈ closure (upper_range_set R) := by
  have h_shift_label_pow : ∀ ϑ (l : lattice_data A σ), R.U (shift_label ϑ l) = R.C.power_2 (-ϑ) (R.U l) := R.shift_power_identity
  have safe_set : R.U (o : lattice_data A σ) = R.C.o := R.h_shift_eq
  have lub := (lattice_to_sub_unit_map R 𝔘).range_finite_x y hy
  have lo : R.U (shift_label (-r) o) ≤ ((lattice_to_sub_unit_map R 𝔘).step_function_map y).pt.1 := lub.1 ⟨-r, by
    simp only [hr.low _ le_rfl, (lattice_to_sub_unit_map R 𝔘).top_equals_T_o, h_shift_label_pow, safe_set] <;> rfl⟩
  refine (u_range_countable R).mem_closure_of_lub_condition (φ := r) (lub.2 ?_) ⟨_, ⟨_, ⟨r, le_rfl⟩, rfl⟩, lo⟩
    fun b hb => lub.2 ?_ <;> rintro _ ⟨β, rfl⟩
  · show R.C.power_2 (-β) ((stab_induces_quotient_map R 𝔘).choose (y.step β)) ≤ R.C.power_2 (-r) R.C.o
    by_cases hβ : β ≤ r
    · obtain ⟨S, h, e⟩ := exists_decomposition_of_lattice_element 𝔘 (y.step β)
      rw [← e, (stab_induces_quotient_map R 𝔘).choose_spec.2.2 S h, ← h_shift_label_pow, ← safe_set, ← h_shift_label_pow]
      exact R.mono ((shift_is_monotone_lattice_data_construction_3 β (limit_bounded_by_o h)).trans (monotone_in_param o hβ))
    · rw [hr.high β (lt_of_not_ge hβ)]
      exact ((congrArg _ (lattice_to_sub_unit_map R 𝔘).bot_eq_bot).trans (ring_like_structure_on_relation.shift_preserves_bot _)).le.trans bot_le
  · obtain ⟨l, e⟩ := neg_beta_image_is_u_value R 𝔘 β (y.step β)
    obtain ⟨l'', h'', e''⟩ := exists_eval_eq_sup R ⟨r, le_rfl⟩ l
    exact (e.trans_le (le_sup_right.trans e''.ge)).trans (hb _ ⟨l'', h'', rfl⟩ (by
      rw [e'', ← e]
      exact sup_le lo (lub.1 ⟨β, rfl⟩)))
theorem all_filtered_maps_in_closure (y : step_function_structure_entropy_decomposition_determinant 𝔏) : (lattice_to_sub_unit_map R 𝔘).step_function_map y ∈ closure (upper_range_set R) := by
  have cl : IsClosed {y | (lattice_to_sub_unit_map R 𝔘).step_function_map y ∈ closure (upper_range_set R)} :=
    isClosed_closure.preimage (lattice_to_sub_unit_map R 𝔘).continuous_map_x
  exact cl.closure_subset (Metric.mem_closure_iff.2 fun ε hε =>
    let ⟨z, _, hz, hr, d⟩ := step_function_structure_entropy_decomposition_determinant.finite_step_dense_approximation y hε; ⟨z, finite_step_map_in_closure R 𝔘 hz hr, d⟩)
def pair_equiv_fin_mul : theory_with_continuous_lub 𝔏 :=
  { lattice_to_sub_unit_map R 𝔘 with
    B := closure (upper_range_set R), closed_convex_cone_implies_closed_convex_nonempty := is_closed_range R, point_first_coord_in_unit_ball := all_filtered_maps_in_closure R 𝔘 }
theorem closure_cls_commutes_with_u (S : ℕ → A.M.Sub Unit) (h : ∀ J, A.sub_module_closure_inductive (S J)) :
    (pair_equiv_fin_mul R 𝔘).stab_preserved_under (𝔘.cls S) = R.U (comp_2 S h) := by
  exact (stab_induces_quotient_map R 𝔘).choose_spec.2.2 S h
private theorem exists_meet_preserving_endomorphism (g : ℕ → exists_renaming_subgroup pair_index_type_entropy_decomposition_determinant) : ∃ γ₀ : 𝔏 →o 𝔏,
    (∀ S, γ₀ (𝔘.cls S) = 𝔘.cls fun J => (A.act.hom (g J)).app Unit (S J)) ∧
    (∀ S, val (γ₀ S) = val S) ∧
      γ₀ ⊤ = ⊤ ∧ ∀ S S', γ₀ (S ⊓ S') = γ₀ S ⊓ γ₀ S' := by
  obtain ⟨F, hF, -⟩ := 𝔘.exists_lifted_phi 𝔘 (fun J => (A.act.hom (g J)).app Unit) 1 (.of_forall fun J =>
    ⟨OrderHomClass.mono _, fun S S' _ => by simp only [finite_strict_complete_distance.val_unfold, A.log_bound_invariant, one_mul, le_rfl]⟩)
  refine ⟨F, hF, fun S => ?_, ?_, fun S S' => ?_⟩
  · obtain ⟨S, rfl⟩ := 𝔘.surj S
    simp only [hF, 𝔘.val_cls_eq_limit, finite_strict_complete_distance.val_unfold, A.log_bound_invariant]
  · rw [← 𝔘.ultraproduct_cls_top, hF]
    exact congrArg 𝔘.cls (funext fun J => ((A.act.hom (g J)).app Unit).map_top')
  · obtain ⟨S, rfl⟩ := 𝔘.surj S
    obtain ⟨S', rfl⟩ := 𝔘.surj S'
    simp only [← InfHomClass.map_inf 𝔘.cls, hF]
    exact congrArg 𝔘.cls (funext fun J => InfHomClass.map_inf _ (S J) (S' J))
theorem exists_isometry_preserving_bilinear_form (a : R.C.group_action_on_matroid (ℕ → exists_renaming_subgroup pair_index_type_entropy_decomposition_determinant)) (ha : ∀ g l, a.app g (R.U l) = R.U (cyclic_permutation g l))
    (g : ℕ → exists_renaming_subgroup pair_index_type_entropy_decomposition_determinant) :
    ∃ (γ₀ : 𝔏 → 𝔏) (γ : step_function_structure_entropy_decomposition_determinant 𝔏 → step_function_structure_entropy_decomposition_determinant 𝔏),
      (∀ S, γ₀ (𝔘.cls S) = 𝔘.cls fun J => (A.act.hom (g J)).app Unit (S J)) ∧
      (∀ y β, (γ y).step β = γ₀ (y.step β)) ∧ Isometry γ ∧
      ∀ y n, (pair_equiv_fin_mul R 𝔘).base_point (γ y) = a.map_X_group_action_on_points g ((pair_equiv_fin_mul R 𝔘).base_point y) ∧
        (pair_equiv_fin_mul R 𝔘).b (γ y) (a.map_X_group_action_on_points g n) = (pair_equiv_fin_mul R 𝔘).b y n := by
  obtain ⟨γ₀, h₀, boolean_component_weight, ht, hi⟩ := exists_meet_preserving_endomorphism 𝔘 g
  have scaled_eval_bound_2 : ∀ S, (pair_equiv_fin_mul R 𝔘).stab_preserved_under (γ₀ S) = a.app g ((pair_equiv_fin_mul R 𝔘).stab_preserved_under S) := fun S => by
    obtain ⟨S, h, rfl⟩ := exists_decomposition_of_lattice_element 𝔘 S
    rw [h₀, closure_cls_commutes_with_u R 𝔘 _ (fun J => good_closed_under_group_action _ (h J)), closure_cls_commutes_with_u R 𝔘 S h, ha, map_commutes_with_sup]
  refine ⟨γ₀, step_function_structure_entropy_decomposition_determinant.map_step_function γ₀ boolean_component_weight ht, h₀, fun _ _ => rfl, step_function_structure_entropy_decomposition_determinant.map_is_isometry_orthogonal_pair_lattice_steps γ₀ boolean_component_weight ht hi,
    fun y n => (pair_equiv_fin_mul R 𝔘).isometry_preserves_projection_and_bilinear_form _ (a.action_is_isometry_group_action_on_points g) _
      (step_function_structure_entropy_decomposition_determinant.map_is_isometry_orthogonal_pair_lattice_steps γ₀ boolean_component_weight ht hi).continuous
      (step_function_structure_entropy_decomposition_determinant.map_smul_orthogonal_pair_lattice_steps _ _ _) (fun y => ?_) (fun y hy => ?_) y n⟩
  · rw [step_function_structure_entropy_decomposition_determinant.is_rat_of, step_function_structure_entropy_decomposition_determinant.is_rat_of, step_function_structure_entropy_decomposition_determinant.map_preserves_mean]
    rfl
  · have hy' : (Set.range (step_function_structure_entropy_decomposition_determinant.map_step_function γ₀ boolean_component_weight ht y).step).Finite :=
      (hy.image γ₀).subset (Set.range_subset_iff.2 fun β => ⟨_, ⟨β, rfl⟩, rfl⟩)
    refine filtration_data_field_galois_approximation.ext (Subtype.ext (a.lub_preserved_under_group_action g
      (fun β => R.C.power_in_span_2 _ _ ((pair_equiv_fin_mul R 𝔘).pure _).1)
      (R.C.pointwise_bound _ ((pair_equiv_fin_mul R 𝔘).step_function_map y).pt.2) (R.C.pointwise_bound _ ((pair_equiv_fin_mul R 𝔘).step_function_map _).pt.2)
      ((pair_equiv_fin_mul R 𝔘).range_finite_x y hy) ?_))
    simp only [a.power_2 g _ _ ((pair_equiv_fin_mul R 𝔘).pure _).1, ← scaled_eval_bound_2]
    exact (pair_equiv_fin_mul R 𝔘).range_finite_x _ hy'
theorem map_preserves_closure (a : R.C.group_action_on_matroid (ℕ → exists_renaming_subgroup pair_index_type_entropy_decomposition_determinant)) (ha : ∀ g l, a.app g (R.U l) = R.U (cyclic_permutation g l))
    (g : ℕ → exists_renaming_subgroup pair_index_type_entropy_decomposition_determinant)
    {x : R.C.X} (hx : x ∈ closure (upper_range_set R)) : a.map_X_group_action_on_points g x ∈ closure (upper_range_set R) := by
  exact map_mem_closure (a.action_is_isometry_group_action_on_points g).continuous hx fun x ⟨l, hl, e⟩ =>
    ⟨_, hl.cyclic_permutation g, by rw [← ha, ← e]; rfl⟩
end lattice_data
end entropy_decomposition_determinant
