module

public import Proofs.empty_module_placeholder_2
import Proofs.submodule_lattice_preserve

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace entropy_decomposition_determinant.probabilistic_independence_bounds
open normed_smul_metric_space katet_metric_space

variable {K : Type} [Field K]
structure group_action_on_matroid (G : Type) [Group G] (M : finite_strict_complete_distance.{0} K) extends matroid_structure_entropy_decomposition_determinant_4.group_action_on_matroid G M.tomatroid_structure_entropy_decomposition_determinant_4 where
  is_pow_of_succ : ∀ g ι [Fintype ι] (S : M.Sub ι), finite_strict_complete_distance.is_pow_of_succ (M := M) ((hom g).app ι S) = finite_strict_complete_distance.is_pow_of_succ S
variable {G G' : Type} [Group G] [Group G'] {M N P : finite_strict_complete_distance.{0} K}
def group_action_on_matroid.to_module_map (a : group_action_on_matroid G M) (g : G) (x : M.F) : M.F := finite_strict_complete_distance.lift_filter_from_submodule (a.hom g) (a.is_pow_of_succ g Unit) x
def group_action_on_matroid.comp (a : group_action_on_matroid G M) (ρ : G' →* G) : group_action_on_matroid G' M where
  hom g := a.hom (ρ g)
  one ι _ A := by rw [map_one, a.one]
  mul g h ι _ A := by rw [map_mul, a.mul]
  is_pow_of_succ g := a.is_pow_of_succ (ρ g)
@[simp] theorem group_action_on_matroid.comp_coe_x (a : group_action_on_matroid G M) (ρ : G' →* G) (g x) :
    (a.comp ρ).to_module_map g x = a.to_module_map (ρ g) x := rfl
structure equivariant_matroid_morphism (a : group_action_on_matroid G M) (b : group_action_on_matroid G N) extends finite_strict_complete_distance.chain_transfer_class M N where
  r_equivariance_under_sl2z : ∀ g ι [Fintype ι] (S : M.Sub ι), to_onnf_abbrev ι ((a.hom g).app ι S) = (b.hom g).app ι (to_onnf_abbrev ι S)
structure equivariant_morphism_structure (a : group_action_on_matroid G M) (b : group_action_on_matroid G N) where
  hom : M.tomatroid_structure_entropy_decomposition_determinant_4.Hom N.tomatroid_structure_entropy_decomposition_determinant_4
  is_pow_of_succ : ∀ ι [Fintype ι] (S : M.Sub ι), finite_strict_complete_distance.is_pow_of_succ (M := N) (hom.app ι S) = finite_strict_complete_distance.is_pow_of_succ S
  r_equivariance_under_sl2z : ∀ g ι [Fintype ι] (S : M.Sub ι),
    hom.app ι ((a.hom g).app ι S) = (b.hom g).app ι (hom.app ι S)
variable {a : group_action_on_matroid G M} {b : group_action_on_matroid G N} {c : group_action_on_matroid G P}
def equivariant_matroid_morphism.to_module_map (d : equivariant_matroid_morphism a b) (x : M.F) : N.F := d.tochain_transfer_class.to_module_map x
def equivariant_morphism_structure.to_module_map (i : equivariant_morphism_structure a b) (x : M.F) : N.F := finite_strict_complete_distance.lift_filter_from_submodule i.hom (i.is_pow_of_succ Unit) x
theorem morphism_preserves_coprime_join (φ : M.tomatroid_structure_entropy_decomposition_determinant_4.Hom N.tomatroid_structure_entropy_decomposition_determinant_4) {ι κ : Type} [Fintype ι] [Fintype κ] (A : M.Sub ι)
    (B : M.Sub κ) : φ.app (ι ⊕ κ) (A.sum_submodule B) = (φ.app ι A).sum_submodule (φ.app κ B) := φ.hom_map_quotient_map A B
def equivariant_morphism_structure.map_gen_x (i : equivariant_morphism_structure a b) : equivariant_matroid_morphism a b where
  to_onnf_abbrev ι _ := ⟨i.hom.app ι, OrderHomClass.mono (i.hom.app ι)⟩
  length_preserved_by_graded := i.is_pow_of_succ
  map_top_is_top ι _ := (i.hom.app ι).map_top'
  map_le t A := (i.hom.graded_component_homomorphism_compat t A).ge
  le_comap t B := (i.hom.reindex_t_app t B).le
  saturated_commutes_with_quotient A B := morphism_preserves_coprime_join i.hom A B
  r_equivariance_under_sl2z := i.r_equivariance_under_sl2z
@[simp] theorem equivariant_morphism_structure.cone_map_eq_cofinite_map (i : equivariant_morphism_structure a b) (x) : i.map_gen_x.to_module_map x = i.to_module_map x := rfl
def equivariant_matroid_morphism.trans (d : equivariant_matroid_morphism a b) (d' : equivariant_matroid_morphism b c) : equivariant_matroid_morphism a c where
  to_onnf_abbrev ι _ := (d'.to_onnf_abbrev ι).comp (d.to_onnf_abbrev ι)
  length_preserved_by_graded ι _ A := (d'.length_preserved_by_graded ι _).trans (d.length_preserved_by_graded ι A)
  map_top_is_top ι _ := by simp [d.map_top_is_top, d'.map_top_is_top]
  map_le t A := (d'.map_le t _).trans ((d'.to_onnf_abbrev _).mono (d.map_le t A))
  le_comap t B := ((d'.to_onnf_abbrev _).mono (d.le_comap t B)).trans (d'.le_comap t _)
  saturated_commutes_with_quotient A B := by simp [d.saturated_commutes_with_quotient, d'.saturated_commutes_with_quotient]
  r_equivariance_under_sl2z g ι _ S := by simp [d.r_equivariance_under_sl2z, d'.r_equivariance_under_sl2z]
@[simp] theorem equivariant_matroid_morphism.bounded_lattice_equiv_trans_coe (d : equivariant_matroid_morphism a b) (d' : equivariant_matroid_morphism b c) (x) :
    (d.trans d').to_module_map x = d'.to_module_map (d.to_module_map x) := rfl
def equivariant_morphism_structure.trans (i : equivariant_morphism_structure a b) (i' : equivariant_morphism_structure b c) : equivariant_morphism_structure a c where
  hom := { app ι _ := (i'.hom.app ι).comp (i.hom.app ι)
           graded_component_homomorphism_compat t A := by simp [i.hom.graded_component_homomorphism_compat, i'.hom.graded_component_homomorphism_compat]
           reindex_t_app t A := by simp [i.hom.reindex_t_app, i'.hom.reindex_t_app] }
  is_pow_of_succ ι _ S := (i'.is_pow_of_succ ι _).trans (i.is_pow_of_succ ι S)
  r_equivariance_under_sl2z g ι _ S := by simp [i.r_equivariance_under_sl2z, i'.r_equivariance_under_sl2z]
@[simp] theorem equivariant_morphism_structure.bounded_lattice_equiv_trans_coe (i : equivariant_morphism_structure a b) (i' : equivariant_morphism_structure b c) (x) :
    (i.trans i').to_module_map x = i'.to_module_map (i.to_module_map x) := rfl
def equivariant_morphism_structure.norm_self_le (a : group_action_on_matroid G M) : equivariant_morphism_structure a a where
  hom := { app ι _ := BoundedLatticeHom.id _, graded_component_homomorphism_compat _ _ := rfl, reindex_t_app _ _ := rfl }
  is_pow_of_succ _ _ _ := rfl
  r_equivariance_under_sl2z _ _ _ _ := rfl
@[simp] theorem equivariant_morphism_structure.group_lattice_iso_refl_coe (x) : (equivariant_morphism_structure.norm_self_le a).to_module_map x = x := rfl
def equivariant_matroid_morphism.lift_to_power (d : equivariant_matroid_morphism a b) (ρ : G' →* G) : equivariant_matroid_morphism (a.comp ρ) (b.comp ρ) :=
  { d.tochain_transfer_class with r_equivariance_under_sl2z := fun g => d.r_equivariance_under_sl2z (ρ g) }
def equivariant_morphism_structure.lift_to_power (i : equivariant_morphism_structure a b) (ρ : G' →* G) : equivariant_morphism_structure (a.comp ρ) (b.comp ρ) :=
  { hom := i.hom, is_pow_of_succ := i.is_pow_of_succ, r_equivariance_under_sl2z := fun g => i.r_equivariance_under_sl2z (ρ g) }
@[simp] theorem equivariant_matroid_morphism.group_lattice_iso_reindex_coe (d : equivariant_matroid_morphism a b) (ρ : G' →* G) (x) : (d.lift_to_power ρ).to_module_map x = d.to_module_map x := rfl
@[simp] theorem equivariant_morphism_structure.group_lattice_iso_reindex_coe (i : equivariant_morphism_structure a b) (ρ : G' →* G) (x) : (i.lift_to_power ρ).to_module_map x = i.to_module_map x := rfl

theorem group_action_on_matroid.group_action_identity_group_action_on_filtration (x : M.F) : a.to_module_map 1 x = x := step_function_structure_entropy_decomposition_determinant.ext <| funext fun s => a.one Unit (x.step s)
theorem group_action_on_matroid.group_action_mul_group_action_on_filtration (g h) (x : M.F) : a.to_module_map (g * h) x = a.to_module_map g (a.to_module_map h x) :=
  step_function_structure_entropy_decomposition_determinant.ext <| funext fun s => a.mul g h Unit (x.step s)
theorem equivariant_matroid_morphism.morphism_equivariance (d : equivariant_matroid_morphism a b) (g x) : d.to_module_map (a.to_module_map g x) = b.to_module_map g (d.to_module_map x) :=
  step_function_structure_entropy_decomposition_determinant.ext <| funext fun s => d.r_equivariance_under_sl2z g Unit (x.step s)
theorem equivariant_morphism_structure.morphism_equivariance (i : equivariant_morphism_structure a b) (g x) : i.to_module_map (a.to_module_map g x) = b.to_module_map g (i.to_module_map x) :=
  step_function_structure_entropy_decomposition_determinant.ext <| funext fun s => i.r_equivariance_under_sl2z g Unit (x.step s)
theorem isometry_preserves_probabilistic_independence_bounds_2 (d : finite_strict_complete_distance.chain_transfer_class M N) : N.top_val = M.top_val := d.top_val
section section_context
variable (φ : M.tomatroid_structure_entropy_decomposition_determinant_4.Hom N.tomatroid_structure_entropy_decomposition_determinant_4) (h : ∀ A : M.Sub Unit, finite_strict_complete_distance.is_pow_of_succ (M := N) (φ.app Unit A) = finite_strict_complete_distance.is_pow_of_succ A)
theorem linear_map_is_isometry : Isometry (finite_strict_complete_distance.lift_filter_from_submodule φ h) := finite_strict_complete_distance.map_is_isometry_matroid_filtration_valuation φ h
theorem preserves_inner_product (x y) : inner_product_form (finite_strict_complete_distance.lift_filter_from_submodule φ h x) (finite_strict_complete_distance.lift_filter_from_submodule φ h y) = inner_product_form x y := finite_strict_complete_distance.map_preserves_distance_matroid_filtration_valuation φ h x y
theorem isometry_preserves_norm_probabilistic_independence_bounds_4 (x) : norm_from_origin (finite_strict_complete_distance.lift_filter_from_submodule φ h x) = norm_from_origin x := by
  have e := (linear_map_is_isometry φ h).dist_eq x 0
  rwa [finite_strict_complete_distance.map_preserves_zero_matroid_filtration_valuation] at e
theorem map_preserves_addition_matroid_filtration_valuation (x y) : finite_strict_complete_distance.lift_filter_from_submodule φ h (x ⊞₂ y) = finite_strict_complete_distance.lift_filter_from_submodule φ h x ⊞₂ finite_strict_complete_distance.lift_filter_from_submodule φ h y :=
  finite_strict_complete_distance.map_preserves_addition_matroid_filtration_valuation φ h x y
theorem map_preserves_smul (t : ℝ≥0) (x) : finite_strict_complete_distance.lift_filter_from_submodule φ h (t • x) = t • finite_strict_complete_distance.lift_filter_from_submodule φ h x :=
  finite_strict_complete_distance.map_preserves_smul φ h t x
theorem map_preserves_zero_matroid_filtration_valuation : finite_strict_complete_distance.lift_filter_from_submodule φ h 0 = 0 := finite_strict_complete_distance.map_preserves_zero_matroid_filtration_valuation φ h
theorem preserves_valuation (x) : (finite_strict_complete_distance.lift_filter_from_submodule φ h x).step_mean = x.step_mean := step_function_structure_entropy_decomposition_determinant.map_preserves_mean _ _ _ x
theorem isometry_commutes_with_inclusion (S) : finite_strict_complete_distance.lift_filter_from_submodule φ h (step_function_structure_entropy_decomposition_determinant.of_submodule S) = step_function_structure_entropy_decomposition_determinant.of_submodule (φ.app Unit S) := step_function_structure_entropy_decomposition_determinant.f_preserves_step _ _ _ S
theorem isometry_commutes_with (A x) : finite_strict_complete_distance.lift_filter_from_submodule φ h (step_function_structure_entropy_decomposition_determinant.is_rat_trunc A x) = step_function_structure_entropy_decomposition_determinant.is_rat_trunc A (finite_strict_complete_distance.lift_filter_from_submodule φ h x) :=
  finite_strict_complete_distance.isometry_commutes_with φ h A x
theorem map_preserves_relation_matroid_filtration_valuation {x y} : step_function_structure_entropy_decomposition_determinant.is_orthogonal_pair (finite_strict_complete_distance.lift_filter_from_submodule φ h x) (finite_strict_complete_distance.lift_filter_from_submodule φ h y) ↔ step_function_structure_entropy_decomposition_determinant.is_orthogonal_pair x y :=
  ⟨fun e => (linear_map_is_isometry φ h).injective (by rwa [map_preserves_addition_matroid_filtration_valuation, map_preserves_zero_matroid_filtration_valuation]), finite_strict_complete_distance.map_preserves_relation_matroid_filtration_valuation φ h⟩
theorem preserves_relation_matroid_filtration_valuation_3 {x y z} :
    step_function_structure_entropy_decomposition_determinant.good_matrix_predicate (finite_strict_complete_distance.lift_filter_from_submodule φ h x) (finite_strict_complete_distance.lift_filter_from_submodule φ h y) (finite_strict_complete_distance.lift_filter_from_submodule φ h z) ↔ step_function_structure_entropy_decomposition_determinant.good_matrix_predicate x y z := by
  unfold step_function_structure_entropy_decomposition_determinant.good_matrix_predicate step_function_structure_entropy_decomposition_determinant.is_orthogonal_at_level
  simp only [finite_strict_complete_distance.isometry_step_commutes, ← isometry_commutes_with_inclusion φ h, preserves_inner_product]
end section_context
section section_start_8
variable (d : finite_strict_complete_distance.chain_transfer_class M N)
theorem inverse_isometry_distance_increases (x y) : inner_product_form x y ≤ inner_product_form (d.to_module_map x) (d.to_module_map y) := d.determinant_increases_distance x y
theorem inverse_isometry_preserves_norm (x) : norm_from_origin (d.to_module_map x) = norm_from_origin x := d.determinant_preserves_norm x
theorem inverse_isometry_lipschitz_one : LipschitzWith 1 d.to_module_map := d.determinant_lipschitz_one
theorem inverse_isometry_preserves_smul (t : ℝ≥0) (x) : d.to_module_map (t • x) = t • d.to_module_map x := d.equivariant_map_smul t x
theorem inverse_isometry_preserves_probabilistic_independence_bounds_2 (x) : (d.to_module_map x).step_mean = x.step_mean := d.determinant_preserves_second_component x
theorem inverse_isometry_preserves_probabilistic_independence_bounds_3 (x) : (d.to_module_map x).pushforward_measure = x.pushforward_measure := d.determinant_preserves_first_component x
theorem inverse_isometry_additive_under_condition {x y} (h : inner_product_form (d.to_module_map x) (d.to_module_map y) ≤ inner_product_form x y) :
    d.to_module_map (x ⊞₂ y) = d.to_module_map x ⊞₂ d.to_module_map y := d.equivariant_map_additive (h.antisymm (d.determinant_increases_distance x y))
theorem relation_reflects_under_embedding {x y} (h : step_function_structure_entropy_decomposition_determinant.is_orthogonal_pair (d.to_module_map x) (d.to_module_map y)) : step_function_structure_entropy_decomposition_determinant.is_orthogonal_pair x y := by
  obtain ⟨hn, hi, -⟩ := antipodal_properties h
  exact antipodal_converse (by rw [← d.determinant_preserves_norm y, hn, d.determinant_preserves_norm x])
    (by rw [← d.determinant_preserves_norm x, ← hi]; exact d.determinant_increases_distance x y)
theorem relation_triple_preserved_under_embedding {x x' z} (h : step_function_structure_entropy_decomposition_determinant.is_orthogonal_pair (d.to_module_map x) (d.to_module_map x')) (hz : step_function_structure_entropy_decomposition_determinant.good_matrix_predicate x x' z) :
    step_function_structure_entropy_decomposition_determinant.good_matrix_predicate (d.to_module_map x) (d.to_module_map x') (d.to_module_map z) ∧ inner_product_form (d.to_module_map z) (d.to_module_map x) = inner_product_form z x ∧
      inner_product_form (d.to_module_map z) (d.to_module_map x') = inner_product_form z x' := by
  have := ((relation_reflects_under_embedding d h).step_partition_characterization z).1 hz
  refine ⟨(h.step_partition_characterization _).2 ?_, ?_, ?_⟩ <;> linarith [d.determinant_increases_distance z x, d.determinant_increases_distance z x', h.determinant_increases_distance (d.to_module_map z)]
end section_start_8
theorem relation_symmetric_exchange {L : Type*} [valued_complete_lattice L] {x x' n n' : step_function_structure_entropy_decomposition_determinant L} (hx : step_function_structure_entropy_decomposition_determinant.is_orthogonal_pair x x')
    (hn : step_function_structure_entropy_decomposition_determinant.is_orthogonal_pair n n') (h : step_function_structure_entropy_decomposition_determinant.good_matrix_predicate n n' x) (h' : step_function_structure_entropy_decomposition_determinant.good_matrix_predicate n n' x') :
    step_function_structure_entropy_decomposition_determinant.good_matrix_predicate x x' n ∧ step_function_structure_entropy_decomposition_determinant.good_matrix_predicate x x' n' := by
  have e := (hn.step_partition_characterization x).1 h
  have e' := (hn.step_partition_characterization x').1 h'
  rw [inner_symm_normed_cone_structure x n, inner_symm_normed_cone_structure x n'] at e
  rw [inner_symm_normed_cone_structure x' n, inner_symm_normed_cone_structure x' n'] at e'
  exact ⟨(hx.step_partition_characterization n).2 (by linarith [hx.determinant_increases_distance n, hx.determinant_increases_distance n']),
    (hx.step_partition_characterization n').2 (by linarith [hx.determinant_increases_distance n, hx.determinant_increases_distance n'])⟩

structure equivariant_module (K : Type) [Field K] (G : Type) [Group G] : Type 1 where
  M : finite_strict_complete_distance.{0} K
  a : group_action_on_matroid G M
  one : M.top_val = 1
@[reducible] def equivariant_module.lift_to_power (O : equivariant_module K G) (ρ : G' →* G) : equivariant_module K G' := ⟨O.M, O.a.comp ρ, O.one⟩
structure partial_rref_form (K : Type) [Field K] (G : Type) [Group G] : Type 1 where
  src : equivariant_module K G
  tgt : equivariant_module K G
  d : equivariant_matroid_morphism src.a tgt.a
@[reducible] def partial_rref_form.lift_to_power (S : partial_rref_form K G) (ρ : G' →* G) : partial_rref_form K G' :=
  ⟨S.src.lift_to_power ρ, S.tgt.lift_to_power ρ, S.d.lift_to_power ρ⟩
@[reducible] def equivariant_module.germ_dilation (O : equivariant_module K G) : partial_rref_form K G := ⟨O, O, (equivariant_morphism_structure.norm_self_le O.a).map_gen_x⟩
structure Ext (S T : partial_rref_form K G) where
  i : equivariant_morphism_structure S.src.a T.src.a
  i' : equivariant_morphism_structure S.tgt.a T.tgt.a
  comm : ∀ x, T.d.to_module_map (i.to_module_map x) = i'.to_module_map (S.d.to_module_map x)
def Ext.norm_self_le (S : partial_rref_form K G) : Ext S S := ⟨equivariant_morphism_structure.norm_self_le _, equivariant_morphism_structure.norm_self_le _, fun _ => rfl⟩
def Ext.trans {S T U : partial_rref_form K G} (E : Ext S T) (E' : Ext T U) : Ext S U :=
  ⟨E.i.trans E'.i, E.i'.trans E'.i', fun x => by simp [E'.comm, E.comm]⟩
def Ext.lift_to_power {S T : partial_rref_form K G} (E : Ext S T) (ρ : G' →* G) : Ext (S.lift_to_power ρ) (T.lift_to_power ρ) :=
  ⟨E.i.lift_to_power ρ, E.i'.lift_to_power ρ, E.comm⟩
def complementary_pair (a : group_action_on_matroid G M) : Prop :=
  ∀ u : M.F, (∀ g, a.to_module_map g u = u) → ∃ (N : finite_strict_complete_distance.{0} K) (φ : M.tomatroid_structure_entropy_decomposition_determinant_4.Hom N.tomatroid_structure_entropy_decomposition_determinant_4)
    (h : ∀ ι [Fintype ι] (A : M.Sub ι), finite_strict_complete_distance.is_pow_of_succ (M := N) (φ.app ι A) = finite_strict_complete_distance.is_pow_of_succ A) (u' : N.F),
    step_function_structure_entropy_decomposition_determinant.is_orthogonal_pair (finite_strict_complete_distance.lift_filter_from_submodule φ (h Unit) u) u' ∧
      ∀ x, step_function_structure_entropy_decomposition_determinant.good_matrix_predicate (finite_strict_complete_distance.lift_filter_from_submodule φ (h Unit) u) u' (finite_strict_complete_distance.lift_filter_from_submodule φ (h Unit) x)

end entropy_decomposition_determinant.probabilistic_independence_bounds
