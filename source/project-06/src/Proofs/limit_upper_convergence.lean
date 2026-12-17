module

public import Proofs.lattice_data_approximation
public import Proofs.continuous_lub_selection
import Proofs.ultrafilter_limit_weights
import Proofs.lattice_join_bounds
import Proofs.modular_lattice_step_metric

@[expose] public section

open MeasureTheory Filter Topology
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace entropy_decomposition_determinant
open normed_smul_metric_space katet_metric_space
namespace lattice_data
open adelic_structure
variable {A : adelic_structure} {σ : divergence_data} {d : entropy_structure A} (R : (filtration_matroid d σ).Real)

theorem limit_upper_exists_and_converges (S : ℕ → A.M.Sub Unit) (h : ∀ J, A.sub_module_closure_inductive (S J)) :
    R.C.is_admissible_sub (R.U (sub_2 S h)) ∧ Tendsto (fun J => finite_strict_complete_distance.log_cubed_bound (S J)) σ.𝒰 (𝓝 (R.C.rank_in_subset (R.U (sub_2 S h)))) :=
  ⟨admissible_sub_limit_is_c_admissible R h, upper_bound_equals_limsup R h ▸ weight_eval_tendsto S⟩
theorem upper_monotone_in_approximation {S S' : ℕ → A.M.Sub Unit} (h : ∀ J, A.sub_module_closure_inductive (S J)) (h' : ∀ J, A.sub_module_closure_inductive (S' J))
    (e : Tendsto (fun J => valued_lattice.rel (S J) (S' J)) σ.𝒰 (𝓝 0)) : R.U (sub_2 S h) ≤ R.U (sub_2 S' h') :=
  (meet_preserves_upper_bound R h h' e).ge.trans (R.mono (ultrafilter_limit_monotone_in_subsets _ _ fun _ => inf_le_right))
theorem exists_upper_sup {l : lattice_data A σ} (h : l.is_below_scaled_zero) (l' : lattice_data A σ) :
    ∃ l'' : lattice_data A σ, l''.is_below_scaled_zero ∧ R.U l'' = R.U l ⊔ R.U l' :=
  ⟨binary_sum l l', h.mono (l_le_join_left l l'), upper_closure_of_join_eq_sup R l l'⟩
theorem exists_upper_inf {l l' : lattice_data A σ} (h : l.is_below_scaled_zero) (h' : l'.is_below_scaled_zero) :
    ∃ l'' : lattice_data A σ, l''.is_below_scaled_zero ∧ R.U l'' = R.U l ⊓ R.U l' :=
  ⟨closed_under l l', h.closed_under h', upper_closure_of_meet_eq_inf R h h'⟩
theorem is_below_scaled_zero.shift_label {l : lattice_data A σ} (h : l.is_below_scaled_zero) (ϑ : ℝ) : (shift_label ϑ l).is_below_scaled_zero := by
  obtain ⟨φ, hφ⟩ := h
  exact ⟨φ - ϑ, (monotone_of_in_threshold o (by linarith)).trans ((shift_additive_bounds (-φ) ϑ o).2.trans (shift_is_monotone_lattice_data_construction_2 ϑ hφ))⟩
theorem is_below_scaled_zero.map_scalar_mult {l : lattice_data A σ} (h : l.is_below_scaled_zero) (g : ℕ → exists_renaming_subgroup pair_index_type_entropy_decomposition_determinant) : (map_scalar_mult g l).is_below_scaled_zero := by
  obtain ⟨φ, hφ⟩ := h
  exact ⟨φ, of_identity_is_identity (A := A) (σ := σ) g ▸ monotone_in_lattice g hφ⟩

def upper_range_set : Set R.C.X := {x | ∃ l : lattice_data A σ, l.is_below_scaled_zero ∧ x.pt.1 = R.U l}
private theorem upper_range_set_is_closed : R.C.filter_structure_shift_lift_convexity {n | ∃ l : lattice_data A σ, l.is_below_scaled_zero ∧ n = R.U l} where
  mem := by rintro _ ⟨l, h, rfl⟩; exact (h.U R).1
  bdd := by rintro _ ⟨l, h, rfl⟩; exact (h.U R).2.1
  sup := by rintro _ ⟨l, h, rfl⟩ _ ⟨l', -, rfl⟩; exact (exists_upper_sup R h l').imp fun _ e => ⟨e.1, e.2.symm⟩
  inf := by rintro _ ⟨l, h, rfl⟩ _ ⟨l', h', rfl⟩; exact (exists_upper_inf R h h').imp fun _ e => ⟨e.1, e.2.symm⟩
  power_2 := by rintro _ ⟨l, h, rfl⟩ ϑ; exact ⟨_, h.shift_label (-ϑ), (neg_neg ϑ ▸ R.shift_power_identity (-ϑ) l :).symm⟩
  ne := ⟨_, o, all_satisfy_property, rfl⟩
theorem closure_upper_is_complete : closed_convex_nonempty (closure (upper_range_set R)) := (upper_range_set_is_closed R).closure_of_P_is_closed
theorem zero_level_preserved_in_closure {x : R.C.X} (hx : x ∈ closure (upper_range_set R)) (h0 : R.C.tonorm_structure_entropy_decomposition_determinant.atom_2 x.pt.1 = 0) :
    x ∈ closure {x' ∈ upper_range_set R | R.C.tonorm_structure_entropy_decomposition_determinant.atom_2 x'.pt.1 = 0} :=
  (upper_range_set_is_closed R).zero_level_preserved_in_closure hx h0

variable {𝔏 : Type} [valued_complete_lattice 𝔏] (𝔘 : valued_complete_lattice.ultrafilter_limit_structure_matroid_filtration_valuation σ.𝒰 (fun _ => A.M.Sub Unit) 𝔏)
include 𝔘 in
theorem measure_of_universe_is_one_lattice_data_construction : top_val 𝔏 = 1 := by
  rw [top_val, ← 𝔘.cls_top_eq_top]
  exact tendsto_nhds_unique (𝔘.tendsto_val ⊤) (tendsto_const_nhds.congr fun _ => A.mass.symm)
theorem every_element_is_limit_of_sequence (S : 𝔏) : ∃ S' : ℕ → A.M.Sub Unit, (∀ J, A.sub_module_closure_inductive (S' J)) ∧ 𝔘.cls S' = S := by
  obtain ⟨S₀, rfl⟩ := 𝔘.surj S
  choose S' word of_target using fun J : ℕ => A.dense Unit (S₀ J) (1 / ((J : ℝ) + 1)) Nat.one_div_pos_of_nat
  refine ⟨S', word, (valued_lattice.eq_of_rel_sum_zero (tendsto_nhds_unique (𝔘.tendsto_val_of_ultraproduct S₀ S') ?_)).symm⟩
  exact squeeze_zero (fun _ => valued_lattice.symmetric_rel_nonneg _ _) (fun J => (of_target J).le)
    (tendsto_one_div_add_atTop_nhds_zero_nat.mono_left σ.le)
theorem exists_functor : ∃ map_stab : 𝔏 →o R.C.Sub Unit, (∀ S, R.C.is_admissible_sub (map_stab S)) ∧ (∀ S, R.C.rank_in_subset (map_stab S) = val S) ∧
    ∀ S (h : ∀ J, A.sub_module_closure_inductive (S J)), map_stab (𝔘.cls S) = R.U (sub_2 S h) := by
  choose rep word cls using every_element_is_limit_of_sequence 𝔘
  refine ⟨⟨fun S => R.U (sub_2 (rep S) (word S)), fun S S' le => ?_⟩, fun S => (limit_upper_exists_and_converges R _ _).1, fun S => ?_,
    fun S h => le_antisymm ?_ ?_⟩
  · exact upper_monotone_in_approximation R _ _ (𝔘.cls_le_iff_tendsto_rel_zero.1 (by rwa [cls, cls]))
  · exact (tendsto_nhds_unique (limit_upper_exists_and_converges R _ (word S)).2 (𝔘.tendsto_val (rep S))).trans (congrArg val (cls S))
  · exact upper_monotone_in_approximation R _ _ (𝔘.cls_le_iff_tendsto_rel_zero.1 (cls _).le)
  · exact upper_monotone_in_approximation R _ _ (𝔘.cls_le_iff_tendsto_rel_zero.1 (cls _).ge)
def canonical_lattice_homomorphism : theory_with_continuous_lub 𝔏 := theory_with_continuous_lub.mk_theory_with_continuous_lub R.C (measure_of_universe_is_one_lattice_data_construction 𝔘) (exists_functor R 𝔘).choose (exists_functor R 𝔘).choose_spec.1
  (exists_functor R 𝔘).choose_spec.2.1
private theorem negated_value_is_upper_of_element (β : ℝ) (S : 𝔏) : ∃ l, R.C.power_2 (-β) ((canonical_lattice_homomorphism R 𝔘).map_stab S) = R.U l := by
  obtain ⟨S, h, rfl⟩ := every_element_is_limit_of_sequence 𝔘 S
  exact ⟨shift_label β (sub_2 S h), (congrArg (R.C.power_2 (-β)) ((exists_functor R 𝔘).choose_spec.2.2 S h)).trans (R.shift_power_identity β _).symm⟩
private theorem finite_step_image_in_closure {y : step_function_structure_entropy_decomposition_determinant 𝔏} (hy : (Set.range y.step).Finite) {r : ℝ} (hr : y.bounded_support_step r) :
    (canonical_lattice_homomorphism R 𝔘).step_function_map y ∈ closure (upper_range_set R) := by
  have lub := (canonical_lattice_homomorphism R 𝔘).range_finite_x y hy
  have low : R.U (shift_label (-r) o) ≤ ((canonical_lattice_homomorphism R 𝔘).step_function_map y).pt.1 := by
    refine le_of_eq_of_le ?_ (lub.1 ⟨-r, rfl⟩)
    simp only [hr.low _ le_rfl, theory_with_continuous_lub.matrix_sub_top_eq_pow]
    exact (R.shift_power_identity (-r) o).trans (congrArg _ R.h_shift_eq)
  refine (upper_range_set_is_closed R).pair_in_closure_of_relation (φ := r) (lub.2 ?_) ⟨_, ⟨_, all_satisfy_property.shift_label _, rfl⟩, low⟩ fun b hb => lub.2 ?_
  · rintro _ ⟨β, rfl⟩
    rcases le_or_gt β r with h | h
    · have pure := (canonical_lattice_homomorphism R 𝔘).pure (y.step β)
      exact ((ring_like_structure_on_relation.shift_le_iff _ pure.1 ring_like_structure_on_relation.zero_in_cone).2 (pure.2.1.trans_eq (ring_like_structure_on_relation.sub_pow_unit_eq_id _))).trans
        (ring_like_structure_on_relation.shift_antitone_in_t (neg_le_neg h) ring_like_structure_on_relation.zero_in_cone)
    · simp only [hr.high _ h, theory_with_continuous_lub.lattice_map_bot_is_bot, ring_like_structure_on_relation.shift_bot_x]
      exact bot_le
  · rintro _ ⟨β, rfl⟩
    obtain ⟨l, e⟩ := negated_value_is_upper_of_element R 𝔘 β (y.step β)
    obtain ⟨l', h', e'⟩ := exists_upper_sup R (all_satisfy_property.shift_label (-r)) l
    exact (e.le.trans (le_sup_right.trans e'.ge)).trans
      (hb _ ⟨l', h', rfl⟩ (e'.le.trans (sup_le low (e.ge.trans (lub.1 ⟨β, rfl⟩)))))
theorem action_maps_into_closure (y : step_function_structure_entropy_decomposition_determinant 𝔏) : (canonical_lattice_homomorphism R 𝔘).step_function_map y ∈ closure (upper_range_set R) := by
  have dense : y ∈ closure {y : step_function_structure_entropy_decomposition_determinant 𝔏 | (canonical_lattice_homomorphism R 𝔘).step_function_map y ∈ closure (upper_range_set R)} :=
    Metric.mem_closure_iff.2 fun ε hε =>
      let ⟨y', _, fin, hr, of_target⟩ := y.finite_range_dense_approximation hε
      ⟨y', finite_step_image_in_closure R 𝔘 fin hr, of_target⟩
  exact (isClosed_closure.preimage (canonical_lattice_homomorphism R 𝔘).continuous_map_x).closure_subset dense
def eval_sparse_power_series : theory_with_continuous_lub 𝔏 :=
  { canonical_lattice_homomorphism R 𝔘 with
    B := closure (upper_range_set R), cone_is_star_convex := closure_upper_is_complete R, point_first_coord_in_unit_ball := action_maps_into_closure R 𝔘 }
theorem evaluation_eq_U (S : ℕ → A.M.Sub Unit) (h : ∀ J, A.sub_module_closure_inductive (S J)) : (eval_sparse_power_series R 𝔘).map_stab (𝔘.cls S) = R.U (sub_2 S h) :=
  (exists_functor R 𝔘).choose_spec.2.2 S h

private theorem exists_continuous_map_preserving_cls_and_meets (g : ℕ → exists_renaming_subgroup pair_index_type_entropy_decomposition_determinant) : ∃ γ₀ : 𝔏 →o 𝔏,
    (∀ S, γ₀ (𝔘.cls S) = 𝔘.cls fun J => (A.act.hom (g J)).app Unit (S J)) ∧ (∀ S, val (γ₀ S) = val S) ∧
      γ₀ ⊤ = ⊤ ∧ ∀ S S', γ₀ (S ⊓ S') = γ₀ S ⊓ γ₀ S' := by
  have log_cubed_bound : ∀ J (S : A.M.Sub Unit), val ((A.act.hom (g J)).app Unit S : A.M.Sub Unit) = val S :=
    fun J => A.log_bound_invariant (g J) Unit
  obtain ⟨γ₀, cls, -⟩ := 𝔘.exists_map_indexed 𝔘 (fun J S => (A.act.hom (g J)).app Unit S) 1
    (.of_forall fun J => ⟨fun _ _ => (A.act.hom (g J)).mono, fun a b _ => by rw [log_cubed_bound, log_cubed_bound, one_mul]⟩)
  refine ⟨γ₀, cls, fun S => ?_, ?_, fun S S' => ?_⟩
  · obtain ⟨S, rfl⟩ := 𝔘.surj S
    simp only [cls, 𝔘.val_cls_eq_limit, log_cubed_bound]
  · rw [← 𝔘.cls_top_eq_top, cls]
    exact congrArg 𝔘.cls (funext fun J => (A.act.hom (g J)).hom_map_top_hom_submodule_lattice_action_2)
  · obtain ⟨S, rfl⟩ := 𝔘.surj S
    obtain ⟨S', rfl⟩ := 𝔘.surj S'
    rw [← InfHomClass.map_inf, cls, cls, cls, ← InfHomClass.map_inf]
    exact congrArg 𝔘.cls (funext fun J => (A.act.hom (g J)).hom_map_inf_hom_submodule_lattice_action_2 _ _)

theorem exists_isometry_preserving_metric (a : R.C.group_action_on_matroid (ℕ → exists_renaming_subgroup pair_index_type_entropy_decomposition_determinant)) (ha : ∀ g l, a.app g (R.U l) = R.U (map_scalar_mult g l)) (g : ℕ → exists_renaming_subgroup pair_index_type_entropy_decomposition_determinant) :
    ∃ (γ₀ : 𝔏 → 𝔏) (γ : step_function_structure_entropy_decomposition_determinant 𝔏 → step_function_structure_entropy_decomposition_determinant 𝔏), (∀ S, γ₀ (𝔘.cls S) = 𝔘.cls fun J => (A.act.hom (g J)).app Unit (S J)) ∧
      (∀ y β, (γ y).step β = γ₀ (y.step β)) ∧ Isometry γ ∧
      ∀ y n, (eval_sparse_power_series R 𝔘).scale_selection (γ y) = a.map_X_group_action_on_points g ((eval_sparse_power_series R 𝔘).scale_selection y) ∧
        (eval_sparse_power_series R 𝔘).b (γ y) (a.map_X_group_action_on_points g n) = (eval_sparse_power_series R 𝔘).b y n := by
  obtain ⟨γ₀, cls, boolean_component_weight, ht, hi⟩ := exists_continuous_map_preserving_cls_and_meets 𝔘 g
  have iso : Isometry (step_function_structure_entropy_decomposition_determinant.ball_map γ₀ boolean_component_weight ht) := .of_dist_eq (step_function_structure_entropy_decomposition_determinant.map_preserves_distance_orthogonal_pair_lattice_steps_2 γ₀ boolean_component_weight ht hi)
  have map_stab : ∀ S, (eval_sparse_power_series R 𝔘).map_stab (γ₀ S) = a.app g ((eval_sparse_power_series R 𝔘).map_stab S) := fun S => by
    obtain ⟨S, h, rfl⟩ := every_element_is_limit_of_sequence 𝔘 S
    rw [cls, evaluation_eq_U R 𝔘 S h, evaluation_eq_U R 𝔘 _ fun J => act_preserves _ (h J), ha, of_sup_eq_mapped_sup]
  refine ⟨γ₀, step_function_structure_entropy_decomposition_determinant.ball_map γ₀ boolean_component_weight ht, cls, fun _ _ => rfl, iso, (eval_sparse_power_series R 𝔘).isometry_equivariance_of_bilinear_form _ (a.map_X_isometry g) _
    iso.continuous (step_function_structure_entropy_decomposition_determinant.projection_smul γ₀ boolean_component_weight ht) (fun y => ?_) fun y hy => ?_⟩
  · rw [step_function_structure_entropy_decomposition_determinant.shift_by_neg_mean, step_function_structure_entropy_decomposition_determinant.shift_by_neg_mean, step_function_structure_entropy_decomposition_determinant.map_mean_preserved]
    rfl
  · have lub := (eval_sparse_power_series R 𝔘).range_finite_x (step_function_structure_entropy_decomposition_determinant.ball_map γ₀ boolean_component_weight ht y)
      ((hy.image γ₀).subset (Set.range_subset_iff.2 fun β => ⟨_, ⟨β, rfl⟩, rfl⟩))
    simp only [step_function_structure_entropy_decomposition_determinant.map_step_eq_apply, map_stab] at lub
    refine chain_of_boxes.ext (Subtype.ext (a.app_commutes_with_lub g (fun β => R.C.power_in_span _ _ ((eval_sparse_power_series R 𝔘).pure _).1)
      (R.C.pointwise_bound _ ((eval_sparse_power_series R 𝔘).step_function_map y).pt.2) (R.C.pointwise_bound _ ((eval_sparse_power_series R 𝔘).step_function_map _).pt.2) ((eval_sparse_power_series R 𝔘).range_finite_x y hy) ?_))
    simp only [a.power_2 g _ _ ((eval_sparse_power_series R 𝔘).pure _).1]
    exact lub
theorem action_preserves_closure (a : R.C.group_action_on_matroid (ℕ → exists_renaming_subgroup pair_index_type_entropy_decomposition_determinant)) (ha : ∀ g l, a.app g (R.U l) = R.U (map_scalar_mult g l)) (g : ℕ → exists_renaming_subgroup pair_index_type_entropy_decomposition_determinant)
    {x : R.C.X} (hx : x ∈ closure (upper_range_set R)) : a.map_X_group_action_on_points g x ∈ closure (upper_range_set R) :=
  map_mem_closure (a.map_X_isometry g).continuous hx fun _ ⟨l, h, e⟩ =>
    ⟨map_scalar_mult g l, h.map_scalar_mult g, (congrArg (a.app g) e).trans (ha g l)⟩

end lattice_data
end entropy_decomposition_determinant
