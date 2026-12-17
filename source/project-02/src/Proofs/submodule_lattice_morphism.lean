module

public import Proofs.group_action_subspaces
public import Proofs.empty_module_2
import Proofs.matrix_eval_tower_bound

@[expose] public section

open MeasureTheory Filter Topology
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace entropy_decomposition_determinant
open normed_smul_metric_space katet_metric_space
set_option warn.classDefReducibility false
open matroid_structure_entropy_decomposition_determinant_2.Sub ring_like_structure_on_relation closed_sub_lattice_presentation
universe u

structure sub_module_morphism_entropy_decomposition_determinant (M : finite_strict_complete_distance.{0} ℚ) (T : ring_like_structure_on_relation) where
  map_stab : ∀ {ι : Type} [Fintype ι], M.Sub ι →o T.Sub ι
  pure : ∀ {ι} [Fintype ι] (S : M.Sub ι), T.approximation_data_structure_dual_basis_and_approximation (map_stab S) ∧ T.rank_in_subset (map_stab S) = finite_strict_complete_distance.neg_log S
  Sub_sum : ∀ {ι κ} [Fintype ι] [Fintype κ] (S : M.Sub ι) (S' : M.Sub κ),
    map_stab (S.Sub_sum S' : M.Sub (ι ⊕ κ)) = (map_stab S).Sub_sum (map_stab S')
  comap : ∀ {ι κ} [Fintype ι] [Fintype κ] (t : Matrix κ ι ℤ) (S : M.Sub ι) (S' : M.Sub κ),
    map_stab (S ⊓ S'.reindex_T (matrix_map_int_to_ring ℚ t)) = map_stab S ⊓ (map_stab S').reindex_T t
  map : ∀ {ι κ} [Fintype ι] [Fintype κ] (t : Matrix κ ι ℤ) (S : M.Sub ι),
    (map_stab S).map t ≤ map_stab (S.map (matrix_map_int_to_ring ℚ t))

theorem morphism_existence_from_generators (M : finite_strict_complete_distance.{0} ℚ) (hm : M.top_val = 1) (T : ring_like_structure_on_relation) {A : Type} (U : A → M.Sub Unit)
    (V : A → T.Sub Unit) (gen : ∀ (ι : Type) [Fintype ι], M.height_function_structure_valuation_module_main_theorems (Set.range U) ι = Set.univ)
    (pure : ∀ a, T.approximation_data_structure_dual_basis_and_approximation (V a)) (top : ∃ a, U a = ⊤ ∧ V a = T.o)
    (rk : ∀ {ρ κ : Type} [Fintype ρ] [Fintype κ] (v : Matrix ρ κ ℤ) (a : κ → A),
      T.rank_in_subset (T.saturation_2 (matroid_structure_entropy_decomposition_determinant_2.Sub.span_closed v fun i => V (a i))) = finite_strict_complete_distance.neg_log (weighted_sup_of_submodules v fun i => U (a i))) :
    ∃ b : sub_module_morphism_entropy_decomposition_determinant M T, ∀ a, b.map_stab (U a) = V a := by
  obtain ⟨f, atom, h_functor_2, h_functor, map_f⟩ := exists_functor gen pure (top.imp fun _ h => h.1) rk
  have mono : ∀ (ι : Type) [Fintype ι], Monotone fun S => (f ι S).1 := fun ι _ _ _ h =>
    Monotone.of_map_inf (h_functor ι) h
  have map_le : ∀ {ι κ : Type} [Fintype ι] [Fintype κ] (t : Matrix κ ι ℤ) (S : M.Sub ι),
      (f ι S).1.map t ≤ (f κ (S.map (matrix_map_int_to_ring ℚ t))).1 := fun t S => by
    rw [map_f]
    exact mk_closed_sub_le (T.map_preserves t _ (f _ S).2.1) (map_le_o_pow t (f _ S).2.2.1)
  have comap_f : ∀ {ι κ : Type} [Fintype ι] [Fintype κ] (t : Matrix κ ι ℤ) (S : M.Sub ι) (B : M.Sub κ),
      (f ι (S ⊓ B.reindex_T (matrix_map_int_to_ring ℚ t))).1 = (f ι S).1 ⊓ (f κ B).1.reindex_T t := fun {ι κ} _ _ t S B => by
    have hS := (f ι S).2
    have hB := (f κ B).2
    refine (f ι _).2.coatom_maximality (hS.inf_map_2 t hB) (le_inf (mono ι inf_le_left)
      (sub_map_le_iff_le_comap.1 ((map_le t _).trans (mono κ (sub_map_le_iff_le_comap.2 inf_le_right))))) (le_of_eq ?_)
    have h₁ := measure_decomposition_under_map (hS.inf_map_2 t hB) t
    have h₂ := measure_decomposition_under_map hS t
    have h₃ := finite_strict_complete_distance.entropy_map_add_comap (matrix_map_int_to_ring ℚ t) (S ⊓ B.reindex_T (matrix_map_int_to_ring ℚ t))
    have h₄ := finite_strict_complete_distance.entropy_map_add_comap (matrix_map_int_to_ring ℚ t) S
    have h₅ : T.rank_in_subset (T.saturation_2 ((f ι S).1.map t)) = finite_strict_complete_distance.neg_log (S.map (matrix_map_int_to_ring ℚ t) : M.Sub κ) := by
      rw [← h_functor_2, map_f]; rfl
    have h₆ : T.rank_in_subset (T.saturation_2 ((f ι S).1.map t) ⊓ (f κ B).1) = finite_strict_complete_distance.neg_log (S.map (matrix_map_int_to_ring ℚ t) ⊓ B : M.Sub κ) := by
      rw [← h_functor_2, h_functor, map_f]; rfl
    rw [sub_map_inf_comap, inf_assoc, ← matroid_structure_entropy_decomposition_determinant_2.Sub.sub_comap_inf, inf_bot_eq] at h₁ h₃
    rw [projection_inf (T.map_preserves t _ hS.1) (map_le_o_pow t hS.2.1) hB.1 hB.2.1, closure_of_valid_set_is_self hB] at h₁
    rw [h_functor_2] at h₂ ⊢
    linarith
  have f_top_eq_pow : ∀ (ι : Type) [Fintype ι], (f ι ⊤).1 = T.o.pow ι := fun ι _ =>
    (f ι ⊤).2.coatom_maximality top_submodule_is_full_rank.1 (f ι ⊤).2.2.1 (by rw [top_submodule_is_full_rank.2, h_functor_2, finite_strict_complete_distance.val_top_formula, hm, mul_one])
  refine ⟨⟨fun {ι} _ => ⟨fun S => (f ι S).1, mono ι⟩, fun S => ⟨(f _ S).2, h_functor_2 _ S⟩, fun {ι κ} _ _ S B => ?_,
    comap_f, map_le⟩, atom⟩
  change (f _ (S.Sub_sum B)).1 = (f ι S).1.Sub_sum (f κ B).1
  rw [submodule_prod_eq_inf_map, ← top_inf_eq (S.reindex_T _), ← change_ring_map_index (R := ℚ), ← change_ring_map_index (R := ℚ), comap_f, comap_f, f_top_eq_pow,
    inf_assoc, ← submodule_prod_eq_inf_map, pow_add_sub, inf_eq_right.2 (submodule_prod_mono (f ι S).2.2.1 (f κ B).2.2.1)]

namespace sub_module_morphism_entropy_decomposition_determinant
variable {M : finite_strict_complete_distance.{0} ℚ} {T : ring_like_structure_on_relation} (b : sub_module_morphism_entropy_decomposition_determinant M T) {ι κ : Type} [Fintype ι] [Fintype κ]
theorem matrix_sub_top_eq_pow (hm : M.top_val = 1) : b.map_stab (⊤ : M.Sub ι) = T.o.pow ι :=
  (b.pure ⊤).1.coatom_maximality top_submodule_is_full_rank.1 (b.pure ⊤).1.2.1 (by rw [top_submodule_is_full_rank.2, (b.pure ⊤).2, finite_strict_complete_distance.val_top_formula, hm, mul_one])
theorem lattice_map_bot_is_bot : b.map_stab (⊥ : M.Sub ι) = ⊥ :=
  (bot_is_linear_with_zero.1.coatom_maximality (b.pure ⊥).1 bot_le (by rw [bot_is_linear_with_zero.2, (b.pure ⊥).2, finite_strict_complete_distance.val_bot_eq_zero_matroid_filtration_valuation])).symm
theorem lattice_map_inf (S S' : M.Sub ι) : b.map_stab (S ⊓ S') = b.map_stab S ⊓ b.map_stab S' := by
  classical
  simpa only [rank_one_eq_one, sub_comap_one] using b.comap 1 S S'
private theorem op_commutes_with (t : Matrix κ ι ℤ) (S : M.Sub ι) :
    b.map_stab (S.map (matrix_map_int_to_ring ℚ t)) = T.saturation_2 ((b.map_stab S).map t) := by
  have hS := (b.pure S).1
  refine ((projection_properties_shift_lift_convexity (T.map_preserves t _ hS.1) (map_le_o_pow t hS.2.1)).1.coatom_maximality (b.pure _).1
    (projection_le_any (T.map_preserves t _ hS.1) (b.pure _).1 (b.map t S)) (le_of_eq ?_)).symm
  have h := measure_decomposition_under_map hS t
  rw [← b.lattice_map_bot_is_bot, ← b.comap, (b.pure _).2, (b.pure _).2] at h
  rw [(b.pure _).2]
  linarith [finite_strict_complete_distance.entropy_map_add_comap (matrix_map_int_to_ring ℚ t) S]
theorem base_change_sup (S S' : M.Sub ι) : b.map_stab (S ⊔ S') = T.saturation_2 (b.map_stab S ⊔ b.map_stab S') := by
  have hS := (b.pure S).1
  have hS' := (b.pure S').1
  have mem := (T.C ι).sup_mem hS.1 hS'.1
  refine ((projection_properties_shift_lift_convexity mem (sup_le hS.2.1 hS'.2.1)).1.coatom_maximality (b.pure _).1
    (projection_le_any mem (b.pure _).1 (b.map_stab.mono.le_map_sup S S')) (le_of_eq ?_)).symm
  have h := measure_inclusion_exclusion hS.1 hS.2.1 hS'.1 hS'.2.1
  rw [closure_of_valid_set_is_self hS, closure_of_valid_set_is_self hS', closure_of_valid_set_is_self (hS.combine_2 hS'), ← b.lattice_map_inf, (b.pure _).2, (b.pure _).2, (b.pure _).2] at h
  rw [(b.pure _).2]
  linarith [finite_strict_complete_distance.modular_law S S']
theorem rel_scaled_le_bound (S S' : M.Sub ι) {φ : ℝ} (hφ : 0 ≤ φ) :
    T.rel (b.map_stab S) (T.shift_join φ (b.map_stab S')) ≤ ENNReal.ofReal φ * M.rel S S' := by
  refine ((b.pure S).1.rel_scaled_le_bound (b.pure S').1 hφ).trans_eq ?_
  rw [← b.lattice_map_inf, (b.pure _).2, (b.pure _).2, ← finite_strict_complete_distance.rel_toReal_eq_rank_sub inf_le_left, ENNReal.ofReal_mul hφ,
    ENNReal.ofReal_toReal (finite_strict_complete_distance.rank_relation_finite _ _), M.rel_inf_eq_rel]

section group_action_on_matroid
variable {Γ : Type} [Group Γ] (a : matroid_structure_entropy_decomposition_determinant_2.group_action_on_matroid Γ M.tomatroid_structure_entropy_decomposition_determinant_2) (a' : T.group_action_on_matroid Γ) (g : Γ)

private theorem base_change_app_extension (hm : M.top_val = 1) {𝒰 : Set (M.Sub Unit)}
    (h : ∀ U ∈ 𝒰, a'.app g (b.map_stab U) = b.map_stab ((a.hom g).app Unit U)) {S : M.Sub ι} (hS : matroid_structure_entropy_decomposition_determinant_2.sub_module_closure_inductive 𝒰 ι S) :
    a'.app g (b.map_stab S) = b.map_stab ((a.hom g).app ι S) := by
  induction hS with
  | gen hU => exact h _ hU
  | bot => rw [matroid_structure_entropy_decomposition_determinant_2.Hom.hom_map_bot_hom_submodule_lattice_action_2, b.lattice_map_bot_is_bot, a'.app_bot]
  | inf _ _ e e' => rw [matroid_structure_entropy_decomposition_determinant_2.Hom.hom_map_inf_hom_submodule_lattice_action_2, b.lattice_map_inf, b.lattice_map_inf, a'.combine_2 g (b.pure _).1.1 (b.pure _).1.1, e, e']
  | @sup _ _ A B _ _ e e' =>
    have hA := (b.pure A).1
    have hB := (b.pure B).1
    rw [matroid_structure_entropy_decomposition_determinant_2.Hom.hom_map_sup_hom_submodule_lattice_action_2, b.base_change_sup, b.base_change_sup,
      a'.saturation_2 g ((T.C _).sup_mem hA.1 hB.1) (sup_le hA.2.1 hB.2.1), a'.sup g _ hA.1 _ hB.1, e, e']
  | @map _ _ _ _ t A _ e =>
    have hA := (b.pure A).1
    obtain ⟨c, t, hc, rfl⟩ := rational_matrix_scalar_integer t
    rw [submodule_map_smul_matrix_eq hc, matroid_structure_entropy_decomposition_determinant_2.Hom.graded_component_homomorphism_compat, b.op_commutes_with, b.op_commutes_with,
      a'.saturation_2 g (T.map_preserves t _ hA.1) (map_le_o_pow t hA.2.1), a'.map g t _ hA.1, e]
  | @comap _ _ _ _ t B _ e =>
    obtain ⟨c, t, hc, rfl⟩ := rational_matrix_scalar_integer t
    rw [submodule_comap_smul_matrix_eq hc, matroid_structure_entropy_decomposition_determinant_2.Hom.reindex_t_app, ← top_inf_eq (B.reindex_T _),
      ← top_inf_eq (((a.hom g).app _ B).reindex_T _), b.comap, b.comap, b.matrix_sub_top_eq_pow hm,
      a'.inf_map_2 g t _ pow_in_class _ (b.pure B).1.1, a'.o, e]
end group_action_on_matroid

theorem act_commutes_with_hom (hm : M.top_val = 1) {Γ : Type} [Group Γ] (a : matroid_structure_entropy_decomposition_determinant_2.group_action_on_matroid Γ M.tomatroid_structure_entropy_decomposition_determinant_2)
    (ha : ∀ g ι [Fintype ι] (S : M.Sub ι), finite_strict_complete_distance.neg_log (M := M) ((a.hom g).app ι S) = finite_strict_complete_distance.neg_log S) (a' : T.group_action_on_matroid Γ)
    {𝒰 : Set (M.Sub Unit)} (gen : ∀ (ι : Type) [Fintype ι], M.height_function_structure_valuation_module_main_theorems 𝒰 ι = Set.univ)
    (h : ∀ g, ∀ U ∈ 𝒰, a'.app g (b.map_stab U) = b.map_stab ((a.hom g).app Unit U)) (g : Γ) (S : M.Sub ι) :
    a'.app g (b.map_stab S) = b.map_stab ((a.hom g).app ι S) := by
  let f : M.Sub ι → closed_sub T ι := fun S => ⟨a'.app g (b.map_stab S), (a'.theorem_placeholder g (b.pure S).1).1⟩
  let f' : M.Sub ι → closed_sub T ι := fun S => ⟨b.map_stab ((a.hom g).app ι S), (b.pure _).1⟩
  have hf : Monotone f := fun A B le => (a'.instance_size_le_iff g (b.pure A).1.1 (b.pure B).1.1).2 (b.map_stab.mono le)
  have hf' : Monotone f' := fun A B le => b.map_stab.mono ((a.hom g).mono le)
  exact congrArg Subtype.val (valued_lattice.lipschitz_extension_to_linear (s := {B | matroid_structure_entropy_decomposition_determinant_2.sub_module_closure_inductive 𝒰 ι B}) (f := f) (g := f')
    (Set.eq_univ_iff_forall.1 (gen ι))
    (valued_lattice.sub_map_distance_le hf fun A => (a'.theorem_placeholder g (b.pure A).1).2.trans (b.pure A).2)
    (valued_lattice.sub_map_distance_le hf' fun A => (b.pure _).2.trans (ha g ι A))
    (fun B hB => Subtype.ext (b.base_change_app_extension a a' g hm (h g) hB)) S)
end sub_module_morphism_entropy_decomposition_determinant

end entropy_decomposition_determinant
