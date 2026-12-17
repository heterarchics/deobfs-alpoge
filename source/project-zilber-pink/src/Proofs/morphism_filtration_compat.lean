module

public import Proofs.admissible_group_action

import Proofs.submodule_lattice_preserve

@[expose] public section

open scoped NNReal BigOperators

noncomputable section

namespace entropy_decomposition_determinant.probabilistic_independence_bounds

open normed_smul_metric_space

variable {K : Type} [Field K]
structure morphism_structure (W : admissible_structure_entropy_decomposition_determinant K) where
  M : finite_strict_complete_distance.{0} K
  φ : M.tomatroid_structure_entropy_decomposition_determinant_4.Hom W.M.tomatroid_structure_entropy_decomposition_determinant_4
  transitive_via : finite_strict_complete_distance.preserves_length φ
  F : path_x pair_index_type_entropy_decomposition_determinant → M.F
  map_F : ∀ x : path_x pair_index_type_entropy_decomposition_determinant, x.exact_normal_structure → finite_strict_complete_distance.lift_filter_from_submodule φ (transitive_via Unit) (F x) = W.F x
  act : finite_strict_complete_distance.group_action_on_matroid (exists_renaming_subgroup pair_index_type_entropy_decomposition_determinant) M
  map_act : ∀ g ι [Fintype ι] (S : M.Sub ι),
    φ.app ι ((act.hom g).app ι S) = (W.act.hom g).app ι (φ.app ι S)
namespace morphism_structure
variable {W : admissible_structure_entropy_decomposition_determinant K} (b : morphism_structure W)
theorem morphism_preserves_step {x : path_x pair_index_type_entropy_decomposition_determinant} (h : x.exact_normal_structure) (a : ℝ) :
    b.φ.app Unit ((b.F x).step a) = (W.F x).step a := by rw [← b.map_F x h]; rfl
theorem morphism_fiber_injective : Function.Injective (finite_strict_complete_distance.lift_filter_from_submodule b.φ (b.transitive_via Unit)) :=
  (finite_strict_complete_distance.map_is_isometry_matroid_filtration_valuation _ _).injective
theorem lift_sum_formula : b.M.lift_sum_formula = 1 := b.transitive_via.lift_sum_formula.symm.trans W.mass
theorem transfer_map_on_scaled_filtration (g : exists_renaming_subgroup pair_index_type_entropy_decomposition_determinant) (x : path_x pair_index_type_entropy_decomposition_determinant) (a : ℝ) (h : x.exact_normal_structure) :
    (b.act.hom g).app Unit ((b.F x).step a) = (b.F (x.move g.1)).step a :=
  finite_strict_complete_distance.preserves_length.implies_injective_at_zero b.transitive_via <| by
    rw [b.map_act, b.morphism_preserves_step h, W.transfer_map_on_scaled_filtration g x a h, b.morphism_preserves_step (is_entropy_decomposition_determinant_3.move h g.2)]
theorem morphism_preserves_meet {x x' : path_x pair_index_type_entropy_decomposition_determinant} (h : x.exact_normal_structure) (h' : x'.exact_normal_structure) (a a' : ℝ) :
    finite_strict_complete_distance.theta_log_map (M := b.M) ((b.F x).step a ⊓ (b.F x').step a') =
      finite_strict_complete_distance.theta_log_map (M := W.M) ((W.F x).step a ⊓ (W.F x').step a') := by
  rw [← b.morphism_preserves_step h, ← b.morphism_preserves_step h', ← matroid_structure_entropy_decomposition_determinant_4.Hom.hom_map_inf_hom_submodule_lattice_action_3, b.transitive_via]
theorem error_bound_for_injective_evaluation : intersection_formula path_x.exact_normal_structure b.F := fun I x x' hx hx' => by
  simpa only [b.morphism_preserves_meet hx hx'] using W.chain I x x' hx hx'
theorem normal_form_exists (x x' : path_x pair_index_type_entropy_decomposition_determinant) (h : x.exact_normal_structure) (h' : x'.exact_normal_structure) : ∃ p q r, ∀ a a',
    finite_strict_complete_distance.theta_log_map (M := b.M) ((b.F x).step a ⊓ (b.F x').step a') = bivariate_gaussian_probability p q r a a' := by
  simpa only [b.morphism_preserves_meet h h'] using W.normal x x' h h'
theorem scaling (ξ : ℝ≥0) (x : path_x pair_index_type_entropy_decomposition_determinant) (hξ : ξ ≠ 0) (h : x.exact_normal_structure) :
    b.F (x.scaling ξ) = ξ • b.F x := b.morphism_fiber_injective <| by
  rw [b.map_F _ (is_entropy_decomposition_determinant_3.scale h (NNReal.coe_pos.2 hξ.bot_lt)), finite_strict_complete_distance.map_preserves_smul,
    b.map_F _ h, W.scale ξ x hξ h]
theorem add (I I' : Finset pair_index_type_entropy_decomposition_determinant) (x x' : path_x pair_index_type_entropy_decomposition_determinant) (h : x.is_valid_path I) (h' : x'.is_valid_path I')
    (hd : Disjoint I I') : b.F (x.add x') = b.F x ⊞₂ b.F x' := b.morphism_fiber_injective <| by
  rw [finite_strict_complete_distance.map_preserves_addition_matroid_filtration_valuation, b.map_F _ ⟨_, h.add h' hd⟩, b.map_F x ⟨I, h⟩, b.map_F x' ⟨I', h'⟩,
    W.add I I' x x' h h' hd]
theorem lift (ϱ : ℝ≥0) (I : Finset pair_index_type_entropy_decomposition_determinant) (x : path_x pair_index_type_entropy_decomposition_determinant) (h : x.is_valid_path I) :
    b.F (x.lift ϱ I) = (ϱ • b.F (path_x.F (submodule_family_from_aux I))) ⊞₂ b.F x := b.morphism_fiber_injective <| by
  rw [finite_strict_complete_distance.map_preserves_addition_matroid_filtration_valuation, finite_strict_complete_distance.map_preserves_smul, b.map_F x ⟨I, h⟩, b.map_F _ ⟨I, h.lift ϱ.coe_nonneg⟩,
    b.map_F _ ⟨I, path_x.map_F_preserves_support le_rfl⟩, W.lift ϱ I x h]
theorem distance_squared_equals_integral {x x' : path_x pair_index_type_entropy_decomposition_determinant} (h : x.exact_normal_structure) (h' : x'.exact_normal_structure) :
    dist (b.F x) (b.F x') = dist (W.F x) (W.F x') := by
  rw [← b.map_F x h, ← b.map_F x' h', (finite_strict_complete_distance.map_is_isometry_matroid_filtration_valuation _ _).dist_eq]
theorem lift_distance_isometry (ϱ : ℝ≥0) (I : Finset pair_index_type_entropy_decomposition_determinant) (x x' : path_x pair_index_type_entropy_decomposition_determinant) (h : x.is_valid_path I)
    (h' : x'.is_valid_path I) : dist (b.F (x.lift ϱ I)) (b.F (x'.lift ϱ I)) = dist (b.F x) (b.F x') := by
  rw [b.distance_squared_equals_integral ⟨I, h.lift ϱ.coe_nonneg⟩ ⟨I, h'.lift ϱ.coe_nonneg⟩, W.lift_distance_isometry ϱ I x x' h h',
    b.distance_squared_equals_integral ⟨I, h⟩ ⟨I, h'⟩]
theorem sup_step_eq_between_M {ρ κ : Type} [Fintype ρ] (v : Matrix ρ κ K) {y : κ → path_x pair_index_type_entropy_decomposition_determinant}
    (h : ∀ i, (y i).exact_normal_structure) (a : κ → ℝ) :
    finite_strict_complete_distance.theta_log_map (M := b.M) (⨆ i, matroid_structure_entropy_decomposition_determinant_4.Sub.vec_single_of_vanishing (fun r => v r i) ((b.F (y i)).step (a i))) =
      finite_strict_complete_distance.theta_log_map (M := W.M) (⨆ i, matroid_structure_entropy_decomposition_determinant_4.Sub.vec_single_of_vanishing (fun r => v r i) ((W.F (y i)).step (a i))) := by
  rw [← b.transitive_via ρ, b.transitive_via.phi_app_iSup]
  simp only [matroid_structure_entropy_decomposition_determinant_4.Hom.hom_map_smul_family, b.morphism_preserves_step (h _)]
theorem exists_homomorphism_with_evaluation_property {m : ℕ} (c : decomposition_data_entropy_decomposition_determinant m) {ρ κ : Type} [Fintype ρ] [Fintype κ] (v : Matrix ρ κ K)
    (x : κ → Fin m → path_x pair_index_type_entropy_decomposition_determinant) (a : κ → ℝ) (h : ∀ i j, (x i j).is_valid_path (c.I j)) :
    finite_strict_complete_distance.theta_log_map (M := b.M) (⨆ i, matroid_structure_entropy_decomposition_determinant_4.Sub.vec_single_of_vanishing (fun r => v r i) ((b.F (c.pow (x i))).step (a i))) =
      finite_strict_complete_distance.theta_log_map (M := b.M) (⨆ i, matroid_structure_entropy_decomposition_determinant_4.Sub.vec_single_of_vanishing (fun r => v r i)
        ((b.F (path_x.list_sum_admissible_path_inner_product (List.ofFn (x i)))).step (a i))) :=
  (b.sup_step_eq_between_M v (fun i => (c.pow_ofFn_support (h i)).1) a).trans <| (W.power c v x a h).trans
    (b.sup_step_eq_between_M v (fun i => (c.pow_ofFn_support (h i)).2) a).symm
def main_application_U : admissible_structure_entropy_decomposition_determinant K where
  M := b.M
  mass := b.lift_sum_formula
  F := b.F
  act := b.act.togroup_action_on_matroid
  log_bound_invariant := b.act.theta_log_map
  transfer_map_on_scaled_filtration := b.transfer_map_on_scaled_filtration
  chain := b.error_bound_for_injective_evaluation
  normal := b.normal_form_exists
  scale := b.scaling
  add := b.add
  lift := b.lift
  lift_distance_isometry := b.lift_distance_isometry
  power := b.exists_homomorphism_with_evaluation_property
theorem phi_action_commute (g : exists_renaming_subgroup pair_index_type_entropy_decomposition_determinant) (y : b.main_application_U.M.F) :
    finite_strict_complete_distance.lift_filter_from_submodule b.φ (b.transitive_via Unit) (g • y) = g • finite_strict_complete_distance.lift_filter_from_submodule b.φ (b.transitive_via Unit) y :=
  step_function_structure_entropy_decomposition_determinant.ext (funext fun a => b.map_act g Unit (y.step a))
theorem phi_surjective_onto_W : ∀ U ∈ W.step_family, ∃ V ∈ b.main_application_U.step_family, b.φ.app Unit V = U :=
  fun _ ⟨x, a, hx, e⟩ => ⟨(b.F x).step a, ⟨x, a, hx, rfl⟩, e ▸ b.morphism_preserves_step hx a⟩
theorem M_is_univ {ι : Type} [Fintype ι] (h : ∀ S : b.M.Sub ι, b.φ.app ι S ∈ W.M.compatible_subring_structure W.step_family ι) :
    b.main_application_U.M.compatible_subring_structure b.main_application_U.step_family ι = Set.univ :=
  Set.eq_univ_of_forall fun A ε hε => let ⟨_, hB, hd⟩ := h A ε hε
    let ⟨A', hA', e⟩ := finite_strict_complete_distance.lifting_submodule b.φ b.phi_surjective_onto_W hB
    ⟨A', hA', (finite_strict_complete_distance.lattice_join_preservation b.φ (b.transitive_via ι) A A').symm.trans_lt (e ▸ hd)⟩
end morphism_structure
theorem exists_phi_range_eq (W : admissible_structure_entropy_decomposition_determinant K) :
    ∃ b : morphism_structure W, ∀ (ι : Type) [Fintype ι], Set.range (b.φ.app ι) = W.M.compatible_subring_structure W.step_family ι := by
  classical
  have hF (x : path_x pair_index_type_entropy_decomposition_determinant) (hx : x.exact_normal_structure) :
      W.F x ∈ Set.range (finite_strict_complete_distance.lift_filter_from_submodule (W.M.place_hom_to_valuation W.step_family) (finite_strict_complete_distance.app_is_homomorphism Unit)) := by
    rw [finite_strict_complete_distance.cover_range_characterization]; exact fun a => finite_strict_complete_distance.cover_membership_implies_cover_op (matroid_structure_entropy_decomposition_determinant_4.sub_module_closure_inductive.gen ⟨x, a, hx, rfl⟩)
  obtain ⟨act, hact⟩ := finite_strict_complete_distance.group_action_on_matroid.bounded_factorization (𝒰 := W.step_family) (⟨W.act, W.log_bound_invariant⟩ : finite_strict_complete_distance.group_action_on_matroid _ W.M)
    fun g U hU => finite_strict_complete_distance.cover_membership_implies_cover_op (admissible_structure_entropy_decomposition_determinant.sub_module_closure_inductive.multiplicative_action_instance (matroid_structure_entropy_decomposition_determinant_4.sub_module_closure_inductive.gen hU) g)
  exact ⟨⟨W.M.gen W.step_family, W.M.place_hom_to_valuation W.step_family, finite_strict_complete_distance.app_is_homomorphism,
    fun x => if h : x.exact_normal_structure then (hF x h).choose else 0,
    fun x hx => by simpa [hx] using (hF x hx).choose_spec, act, hact⟩,
    fun ι _ => finite_strict_complete_distance.cover_app_range_eq_cover_op⟩
end entropy_decomposition_determinant.probabilistic_independence_bounds
