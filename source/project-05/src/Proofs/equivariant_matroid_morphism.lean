module

public import Proofs.empty_module_placeholder_3
import Proofs.lattice_valuation_preservation

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace entropy_decomposition_determinant.probabilistic_independence_bounds
open normed_smul_metric_space katet_metric_space

variable {K : Type} [Field K]
structure group_action_on_matroid (G : Type) [Group G] (M : finite_strict_complete_distance.{0} K) extends matroid_structure_entropy_decomposition_determinant_2.group_action_on_matroid G M.tomatroid_structure_entropy_decomposition_determinant_2 where
  log_cubed_bound : ∀ g ι [Fintype ι] (S : M.Sub ι), finite_strict_complete_distance.log_cubed_bound (M := M) ((hom g).app ι S) = finite_strict_complete_distance.log_cubed_bound S
variable {G G' : Type} [Group G] [Group G'] {M N P : finite_strict_complete_distance.{0} K}
def group_action_on_matroid.to_module_map (a : group_action_on_matroid G M) (g : G) (x : M.F) : M.F := finite_strict_complete_distance.cone_maps_to_cone (a.hom g) (a.log_cubed_bound g Unit) x
def group_action_on_matroid.comp (a : group_action_on_matroid G M) (ρ : G' →* G) : group_action_on_matroid G' M where
  hom g := a.hom (ρ g)
  one ι _ A := by rw [map_one, a.one]
  mul g h ι _ A := by rw [map_mul, a.mul]
  log_cubed_bound g := a.log_cubed_bound (ρ g)
@[simp] theorem group_action_on_matroid.comp_coe_2 (a : group_action_on_matroid G M) (ρ : G' →* G) (g x) : (a.comp ρ).to_module_map g x = a.to_module_map (ρ g) x := rfl

structure equivariant_matroid_morphism (a : group_action_on_matroid G M) (b : group_action_on_matroid G N) extends finite_strict_complete_distance.submodule_morphism M N where
  r_equivariance_under_sl2z : ∀ g ι [Fintype ι] (S : M.Sub ι), full_step_window_sub ι ((a.hom g).app ι S) = (b.hom g).app ι (full_step_window_sub ι S)
structure group_compatible_matroid_morphism (a : group_action_on_matroid G M) (b : group_action_on_matroid G N) where
  hom : M.tomatroid_structure_entropy_decomposition_determinant_2.Hom N.tomatroid_structure_entropy_decomposition_determinant_2
  log_cubed_bound : ∀ ι [Fintype ι] (S : M.Sub ι), finite_strict_complete_distance.log_cubed_bound (M := N) (hom.app ι S) = finite_strict_complete_distance.log_cubed_bound S
  r_equivariance_under_sl2z : ∀ g ι [Fintype ι] (S : M.Sub ι), hom.app ι ((a.hom g).app ι S) = (b.hom g).app ι (hom.app ι S)
variable {a : group_action_on_matroid G M} {b : group_action_on_matroid G N} {c : group_action_on_matroid G P}
def equivariant_matroid_morphism.to_module_map (d : equivariant_matroid_morphism a b) (x : M.F) : N.F := d.tosubmodule_morphism.to_module_map x
def group_compatible_matroid_morphism.to_module_map (i : group_compatible_matroid_morphism a b) (x : M.F) : N.F := finite_strict_complete_distance.cone_maps_to_cone i.hom (i.log_cubed_bound Unit) x
theorem hom_map_sup_probabilistic_independence_bounds (φ : M.tomatroid_structure_entropy_decomposition_determinant_2.Hom N.tomatroid_structure_entropy_decomposition_determinant_2) {ι κ : Type} [Fintype ι] [Fintype κ] (A : M.Sub ι) (B : M.Sub κ) :
    φ.app (ι ⊕ κ) (A.Sub_sum B) = (φ.app ι A).Sub_sum (φ.app κ B) := φ.BaseChange_app A B
def group_compatible_matroid_morphism.map_gen_x (i : group_compatible_matroid_morphism a b) : equivariant_matroid_morphism a b where
  full_step_window_sub ι _ := ⟨i.hom.app ι, OrderHomClass.mono (i.hom.app ι)⟩
  length_preserved_by_graded := i.log_cubed_bound
  map_top_is_top ι _ := (i.hom.app ι).map_top'
  map_le t A := (i.hom.graded_component_homomorphism_compat t A).ge
  le_comap t B := (i.hom.reindex_t_app t B).le
  mul_commutes_graded_component_idempotent_decomposition_3 A B := hom_map_sup_probabilistic_independence_bounds i.hom A B
  r_equivariance_under_sl2z := i.r_equivariance_under_sl2z
@[simp] theorem group_compatible_matroid_morphism.to_submodule_morphism_coe (i : group_compatible_matroid_morphism a b) (x) : i.map_gen_x.to_module_map x = i.to_module_map x := rfl
def equivariant_matroid_morphism.trans (d : equivariant_matroid_morphism a b) (d' : equivariant_matroid_morphism b c) : equivariant_matroid_morphism a c where
  full_step_window_sub ι _ := (d'.full_step_window_sub ι).comp (d.full_step_window_sub ι)
  length_preserved_by_graded ι _ A := (d'.length_preserved_by_graded ι _).trans (d.length_preserved_by_graded ι A)
  map_top_is_top ι _ := by simp [d.map_top_is_top, d'.map_top_is_top]
  map_le t A := (d'.map_le t _).trans ((d'.full_step_window_sub _).mono (d.map_le t A))
  le_comap t B := ((d'.full_step_window_sub _).mono (d.le_comap t B)).trans (d'.le_comap t _)
  mul_commutes_graded_component_idempotent_decomposition_3 A B := by simp [d.mul_commutes_graded_component_idempotent_decomposition_3, d'.mul_commutes_graded_component_idempotent_decomposition_3]
  r_equivariance_under_sl2z g ι _ S := by simp [d.r_equivariance_under_sl2z, d'.r_equivariance_under_sl2z]
@[simp] theorem equivariant_matroid_morphism.group_lattice_iso_trans_coe (d : equivariant_matroid_morphism a b) (d' : equivariant_matroid_morphism b c) (x) :
    (d.trans d').to_module_map x = d'.to_module_map (d.to_module_map x) := rfl
def group_compatible_matroid_morphism.trans (i : group_compatible_matroid_morphism a b) (i' : group_compatible_matroid_morphism b c) : group_compatible_matroid_morphism a c where
  hom := { app ι _ := (i'.hom.app ι).comp (i.hom.app ι)
           graded_component_homomorphism_compat t A := by simp [i.hom.graded_component_homomorphism_compat, i'.hom.graded_component_homomorphism_compat]
           reindex_t_app t A := by simp [i.hom.reindex_t_app, i'.hom.reindex_t_app] }
  log_cubed_bound ι _ S := (i'.log_cubed_bound ι _).trans (i.log_cubed_bound ι S)
  r_equivariance_under_sl2z g ι _ S := by simp [i.r_equivariance_under_sl2z, i'.r_equivariance_under_sl2z]
@[simp] theorem group_compatible_matroid_morphism.group_lattice_iso_trans_coe (i : group_compatible_matroid_morphism a b) (i' : group_compatible_matroid_morphism b c) (x) : (i.trans i').to_module_map x = i'.to_module_map (i.to_module_map x) := rfl
def group_compatible_matroid_morphism.Le_refl (a : group_action_on_matroid G M) : group_compatible_matroid_morphism a a where
  hom := { app ι _ := BoundedLatticeHom.id _, graded_component_homomorphism_compat _ _ := rfl, reindex_t_app _ _ := rfl }
  log_cubed_bound _ _ _ := rfl
  r_equivariance_under_sl2z _ _ _ _ := rfl
@[simp] theorem group_compatible_matroid_morphism.group_lattice_iso_refl_coe (x) : (group_compatible_matroid_morphism.Le_refl a).to_module_map x = x := rfl
def equivariant_matroid_morphism.project_x (d : equivariant_matroid_morphism a b) (ρ : G' →* G) : equivariant_matroid_morphism (a.comp ρ) (b.comp ρ) :=
  { d.tosubmodule_morphism with r_equivariance_under_sl2z := fun g => d.r_equivariance_under_sl2z (ρ g) }
def group_compatible_matroid_morphism.project_x (i : group_compatible_matroid_morphism a b) (ρ : G' →* G) : group_compatible_matroid_morphism (a.comp ρ) (b.comp ρ) :=
  { hom := i.hom, log_cubed_bound := i.log_cubed_bound, r_equivariance_under_sl2z := fun g => i.r_equivariance_under_sl2z (ρ g) }
@[simp] theorem equivariant_matroid_morphism.group_lattice_iso_reindex_coe (d : equivariant_matroid_morphism a b) (ρ : G' →* G) (x) : (d.project_x ρ).to_module_map x = d.to_module_map x := rfl
@[simp] theorem group_compatible_matroid_morphism.group_lattice_iso_reindex_coe (i : group_compatible_matroid_morphism a b) (ρ : G' →* G) (x) : (i.project_x ρ).to_module_map x = i.to_module_map x := rfl

theorem group_action_on_matroid.action_map_one (x : M.F) : a.to_module_map 1 x = x := step_function_structure_entropy_decomposition_determinant.ext (funext fun _ => a.one Unit _)
theorem group_action_on_matroid.action_map_mul (g h) (x : M.F) : a.to_module_map (g * h) x = a.to_module_map g (a.to_module_map h x) :=
  step_function_structure_entropy_decomposition_determinant.ext (funext fun _ => a.mul g h Unit _)
theorem equivariant_matroid_morphism.iso_map_commutes_with_equiv (d : equivariant_matroid_morphism a b) (g x) : d.to_module_map (a.to_module_map g x) = b.to_module_map g (d.to_module_map x) :=
  step_function_structure_entropy_decomposition_determinant.ext (funext fun _ => d.r_equivariance_under_sl2z g Unit _)
theorem group_compatible_matroid_morphism.iso_map_commutes_with_equiv (i : group_compatible_matroid_morphism a b) (g x) : i.to_module_map (a.to_module_map g x) = b.to_module_map g (i.to_module_map x) :=
  step_function_structure_entropy_decomposition_determinant.ext (funext fun _ => i.r_equivariance_under_sl2z g Unit _)
theorem submodule_invariant_field (d : finite_strict_complete_distance.submodule_morphism M N) : N.top_val = M.top_val := by
  rw [finite_strict_complete_distance.top_val, finite_strict_complete_distance.top_val, ← d.length_preserved_by_graded Unit ⊤, d.map_top_is_top]
section section_context
variable (φ : M.tomatroid_structure_entropy_decomposition_determinant_2.Hom N.tomatroid_structure_entropy_decomposition_determinant_2) (h : ∀ A : M.Sub Unit, finite_strict_complete_distance.log_cubed_bound (M := N) (φ.app Unit A) = finite_strict_complete_distance.log_cubed_bound A)
theorem linear_map_is_isometry : Isometry (finite_strict_complete_distance.cone_maps_to_cone φ h) := finite_strict_complete_distance.isometry_is_isometry φ h
theorem preserves_distance_matroid_filtration_valuation (x y) : inner_product_form (finite_strict_complete_distance.cone_maps_to_cone φ h x) (finite_strict_complete_distance.cone_maps_to_cone φ h y) = inner_product_form x y := finite_strict_complete_distance.preserves_distance_matroid_filtration_valuation φ h x y
theorem isometry_preserves_norm_probabilistic_independence_bounds_2 (x) : norm_from_origin (finite_strict_complete_distance.cone_maps_to_cone φ h x) = norm_from_origin x := (step_function_structure_entropy_decomposition_determinant.f_preserves_dist_and _ _ _ x x).2
theorem isometry_preserves_addition_matroid_filtration_valuation (x y) : finite_strict_complete_distance.cone_maps_to_cone φ h (x ⊞₂ y) = finite_strict_complete_distance.cone_maps_to_cone φ h x ⊞₂ finite_strict_complete_distance.cone_maps_to_cone φ h y := finite_strict_complete_distance.isometry_preserves_addition_matroid_filtration_valuation φ h x y
theorem isometry_preserves_smul_matroid_filtration_valuation (t : ℝ≥0) (x) : finite_strict_complete_distance.cone_maps_to_cone φ h (t • x) = t • finite_strict_complete_distance.cone_maps_to_cone φ h x := step_function_structure_entropy_decomposition_determinant.projection_smul _ _ _ t x
theorem isometry_maps_zero_to_zero_matroid_filtration_valuation : finite_strict_complete_distance.cone_maps_to_cone φ h 0 = 0 := finite_strict_complete_distance.isometry_maps_zero_to_zero_matroid_filtration_valuation φ h
theorem isometry_preserves_component (x) : (finite_strict_complete_distance.cone_maps_to_cone φ h x).step_mean = x.step_mean := finite_strict_complete_distance.isometry_preserves_component φ h x
theorem isometry_commutes_with_inclusion (S) : finite_strict_complete_distance.cone_maps_to_cone φ h (step_function_structure_entropy_decomposition_determinant.ite_one_zero S) = step_function_structure_entropy_decomposition_determinant.ite_one_zero (φ.app Unit S) := step_function_structure_entropy_decomposition_determinant.map_commutes_with_orthogonal_pair_lattice_steps_2 _ _ _ S
theorem isometry_commutes_with_action (A x) : finite_strict_complete_distance.cone_maps_to_cone φ h (step_function_structure_entropy_decomposition_determinant.truncate_step A x) = step_function_structure_entropy_decomposition_determinant.truncate_step A (finite_strict_complete_distance.cone_maps_to_cone φ h x) :=
  step_function_structure_entropy_decomposition_determinant.map_commutes_with_orthogonal_pair_lattice_steps_4 _ _ _ A x
theorem isometry_preserves_relation_iff {x y} : step_function_structure_entropy_decomposition_determinant.is_orthogonal_pair (finite_strict_complete_distance.cone_maps_to_cone φ h x) (finite_strict_complete_distance.cone_maps_to_cone φ h y) ↔ step_function_structure_entropy_decomposition_determinant.is_orthogonal_pair x y := finite_strict_complete_distance.preserves_order_relation φ h
theorem isometry_preserves_ternary_relation_iff {x y z} :
    step_function_structure_entropy_decomposition_determinant.is_orthogonal_all_levels (finite_strict_complete_distance.cone_maps_to_cone φ h x) (finite_strict_complete_distance.cone_maps_to_cone φ h y) (finite_strict_complete_distance.cone_maps_to_cone φ h z) ↔ step_function_structure_entropy_decomposition_determinant.is_orthogonal_all_levels x y z := by
  refine forall_congr' fun t => ?_
  rw [step_function_structure_entropy_decomposition_determinant.is_orthogonal_at_level, step_function_structure_entropy_decomposition_determinant.is_orthogonal_at_level, finite_strict_complete_distance.isometry_step_commutes, ← isometry_commutes_with_inclusion φ h, preserves_distance_matroid_filtration_valuation, preserves_distance_matroid_filtration_valuation]
end section_context
section section_start_11
variable (d : finite_strict_complete_distance.submodule_morphism M N)
theorem distance_increases_under_map_probabilistic_independence_bounds (x y) : inner_product_form x y ≤ inner_product_form (d.to_module_map x) (d.to_module_map y) := (step_function_structure_entropy_decomposition_determinant.f_preserves_dist_and _ _ _ x y).1
theorem map_preserves_norm_probabilistic_independence_bounds_3 (x) : norm_from_origin (d.to_module_map x) = norm_from_origin x := (step_function_structure_entropy_decomposition_determinant.f_preserves_dist_and _ _ _ x x).2
theorem map_is_lipschitz_one_probabilistic_independence_bounds : LipschitzWith 1 d.to_module_map := step_function_structure_entropy_decomposition_determinant.projection_lipschitz_one _ (d.length_preserved_by_graded Unit) (d.map_top_is_top Unit)
theorem d_map_smul (t : ℝ≥0) (x) : d.to_module_map (t • x) = t • d.to_module_map x := step_function_structure_entropy_decomposition_determinant.projection_smul _ _ _ t x
theorem d_map_fst (x) : (d.to_module_map x).step_mean = x.step_mean := step_function_structure_entropy_decomposition_determinant.map_mean_preserved _ _ _ x
theorem d_map_snd (x) : (d.to_module_map x).C_measure_equals = x.C_measure_equals := step_function_structure_entropy_decomposition_determinant.map_measure_preserved _ _ _ x
theorem d_map_add {x y} (h : inner_product_form (d.to_module_map x) (d.to_module_map y) ≤ inner_product_form x y) : d.to_module_map (x ⊞₂ y) = d.to_module_map x ⊞₂ d.to_module_map y :=
  step_function_structure_entropy_decomposition_determinant.norm_preserving_implies_add_hom _ _ _ x y (h.antisymm (distance_increases_under_map_probabilistic_independence_bounds d x y))
theorem orthogonality_preserved_by_partial_spectral_sum {x y} (h : step_function_structure_entropy_decomposition_determinant.is_orthogonal_pair (d.to_module_map x) (d.to_module_map y)) : step_function_structure_entropy_decomposition_determinant.is_orthogonal_pair x y := by
  obtain ⟨hn, hi, -⟩ := dist_zero_characterization h
  rw [map_preserves_norm_probabilistic_independence_bounds_3, map_preserves_norm_probabilistic_independence_bounds_3] at hn
  rw [map_preserves_norm_probabilistic_independence_bounds_3] at hi
  exact dist_zero_sufficient hn (hi ▸ distance_increases_under_map_probabilistic_independence_bounds d x y)
theorem triple_relation_preservation {x x' z} (h : step_function_structure_entropy_decomposition_determinant.is_orthogonal_pair (d.to_module_map x) (d.to_module_map x')) (hz : step_function_structure_entropy_decomposition_determinant.is_orthogonal_all_levels x x' z) :
    step_function_structure_entropy_decomposition_determinant.is_orthogonal_all_levels (d.to_module_map x) (d.to_module_map x') (d.to_module_map z) ∧ inner_product_form (d.to_module_map z) (d.to_module_map x) = inner_product_form z x ∧
      inner_product_form (d.to_module_map z) (d.to_module_map x') = inner_product_form z x' := by
  have h₀ := ((orthogonality_preserved_by_partial_spectral_sum d h).step_decomposition_iff z).1 hz
  have h₁ := h.mirror_inner_product_nonpos (d.to_module_map z)
  have h₂ := distance_increases_under_map_probabilistic_independence_bounds d z x
  have h₃ := distance_increases_under_map_probabilistic_independence_bounds d z x'
  exact ⟨(h.step_decomposition_iff _).2 (by linarith), by linarith, by linarith⟩
end section_start_11
theorem symmetric_relation_transfer {L : Type*} [valued_complete_lattice L] {x x' n n' : step_function_structure_entropy_decomposition_determinant L} (hx : step_function_structure_entropy_decomposition_determinant.is_orthogonal_pair x x') (hn : step_function_structure_entropy_decomposition_determinant.is_orthogonal_pair n n')
    (h : step_function_structure_entropy_decomposition_determinant.is_orthogonal_all_levels n n' x) (h' : step_function_structure_entropy_decomposition_determinant.is_orthogonal_all_levels n n' x') : step_function_structure_entropy_decomposition_determinant.is_orthogonal_all_levels x x' n ∧ step_function_structure_entropy_decomposition_determinant.is_orthogonal_all_levels x x' n' := by
  have h₁ := (hn.step_decomposition_iff x).1 h
  have h₂ := (hn.step_decomposition_iff x').1 h'
  have h₃ := hx.mirror_inner_product_nonpos n
  have h₄ := hx.mirror_inner_product_nonpos n'
  rw [dist_symm_normed_cone_structure x, dist_symm_normed_cone_structure x] at h₁
  rw [dist_symm_normed_cone_structure x', dist_symm_normed_cone_structure x'] at h₂
  exact ⟨(hx.step_decomposition_iff n).2 (by linarith), (hx.step_decomposition_iff n').2 (by linarith)⟩

structure equivariant_module (K : Type) [Field K] (G : Type) [Group G] : Type 1 where
  M : finite_strict_complete_distance.{0} K
  a : group_action_on_matroid G M
  one : M.top_val = 1
@[reducible] def equivariant_module.project_x (O : equivariant_module K G) (ρ : G' →* G) : equivariant_module K G' := ⟨O.M, O.a.comp ρ, O.one⟩
structure partial_rref_form (K : Type) [Field K] (G : Type) [Group G] : Type 1 where
  src : equivariant_module K G
  tgt : equivariant_module K G
  d : equivariant_matroid_morphism src.a tgt.a
@[reducible] def partial_rref_form.project_x (S : partial_rref_form K G) (ρ : G' →* G) : partial_rref_form K G' := ⟨S.src.project_x ρ, S.tgt.project_x ρ, S.d.project_x ρ⟩
@[reducible] def equivariant_module.tower_step_to_data (O : equivariant_module K G) : partial_rref_form K G := ⟨O, O, (group_compatible_matroid_morphism.Le_refl O.a).map_gen_x⟩
structure Ext (S T : partial_rref_form K G) where
  i : group_compatible_matroid_morphism S.src.a T.src.a
  i' : group_compatible_matroid_morphism S.tgt.a T.tgt.a
  comm : ∀ x, T.d.to_module_map (i.to_module_map x) = i'.to_module_map (S.d.to_module_map x)
def Ext.Le_refl (S : partial_rref_form K G) : Ext S S := ⟨group_compatible_matroid_morphism.Le_refl _, group_compatible_matroid_morphism.Le_refl _, fun _ => rfl⟩
def Ext.trans {S T U : partial_rref_form K G} (E : Ext S T) (E' : Ext T U) : Ext S U :=
  ⟨E.i.trans E'.i, E.i'.trans E'.i', fun x => by simp [E'.comm, E.comm]⟩
def Ext.project_x {S T : partial_rref_form K G} (E : Ext S T) (ρ : G' →* G) : Ext (S.project_x ρ) (T.project_x ρ) :=
  ⟨E.i.project_x ρ, E.i'.project_x ρ, E.comm⟩
def complementary_pair (a : group_action_on_matroid G M) : Prop :=
  ∀ u : M.F, (∀ g, a.to_module_map g u = u) → ∃ (N : finite_strict_complete_distance.{0} K) (φ : M.tomatroid_structure_entropy_decomposition_determinant_2.Hom N.tomatroid_structure_entropy_decomposition_determinant_2)
    (h : ∀ ι [Fintype ι] (A : M.Sub ι), finite_strict_complete_distance.log_cubed_bound (M := N) (φ.app ι A) = finite_strict_complete_distance.log_cubed_bound A) (u' : N.F),
    step_function_structure_entropy_decomposition_determinant.is_orthogonal_pair (finite_strict_complete_distance.cone_maps_to_cone φ (h Unit) u) u' ∧ ∀ x, step_function_structure_entropy_decomposition_determinant.is_orthogonal_all_levels (finite_strict_complete_distance.cone_maps_to_cone φ (h Unit) u) u' (finite_strict_complete_distance.cone_maps_to_cone φ (h Unit) x)

end entropy_decomposition_determinant.probabilistic_independence_bounds
