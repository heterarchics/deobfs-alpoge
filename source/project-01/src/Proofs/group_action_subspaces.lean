module

public import Proofs.empty_module_placeholder_6
import Proofs.shifted_submodule_lattice
import Proofs.matrix_eval_decomposition

@[expose] public section

open MeasureTheory Filter Topology
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace entropy_decomposition_determinant
open normed_smul_metric_space katet_metric_space
set_option warn.classDefReducibility false
universe u

namespace ring_like_structure_on_relation

structure group_action_on_matroid (T : ring_like_structure_on_relation) (Γ : Type) [Group Γ] where
  app : Γ → ∀ {ι : Type} [Fintype ι], T.Sub ι → T.Sub ι
  mem : ∀ g {ι} [Fintype ι], ∀ S ∈ T.C ι, app g S ∈ T.C ι
  one : ∀ {ι} [Fintype ι], ∀ S ∈ T.C ι, app 1 S = S
  mul : ∀ g h {ι} [Fintype ι], ∀ S ∈ T.C ι, app (g * h) S = app g (app h S)
  rel : ∀ g {ι} [Fintype ι], ∀ S ∈ T.C ι, ∀ S' ∈ T.C ι, T.rel (app g S) (app g S') = T.rel S S'
  o : ∀ g ι [Fintype ι], app g (T.o.pow ι) = T.o.pow ι
  sup : ∀ g {ι} [Fintype ι], ∀ S ∈ T.C ι, ∀ S' ∈ T.C ι, app g (S ⊔ S') = app g S ⊔ app g S'
  map : ∀ g {ι κ} [Fintype ι] [Fintype κ] (t : Matrix κ ι ℤ), ∀ S ∈ T.C ι, app g (S.map t) = (app g S).map t
  inf_map_2 : ∀ g {ι κ} [Fintype ι] [Fintype κ] (t : Matrix κ ι ℤ), ∀ S ∈ T.C ι, ∀ B ∈ T.C κ,
    app g (S ⊓ B.reindex_T t) = app g S ⊓ (app g B).reindex_T t
  Sub_sum : ∀ g {ι κ} [Fintype ι] [Fintype κ], ∀ S ∈ T.C ι, ∀ B ∈ T.C κ,
    app g (S.Sub_sum B) = (app g S).Sub_sum (app g B)
  power_sum_product_bound : ∀ g t {ι} [Fintype ι], ∀ S ∈ T.C ι, app g (T.power_sum_product_bound t S) = T.power_sum_product_bound t (app g S)

namespace group_action_on_matroid
variable {T : ring_like_structure_on_relation} {Γ : Type} [Group Γ] (a : T.group_action_on_matroid Γ) {ι κ : Type} [Fintype ι] [Fintype κ]
  {S S' : T.Sub ι}
theorem app_inv_app_left (g : Γ) (hS : S ∈ T.C ι) : a.app g⁻¹ (a.app g S) = S := by
  rw [← a.mul _ _ S hS, inv_mul_cancel, a.one S hS]
theorem app_app_inv_right (g : Γ) (hS : S ∈ T.C ι) : a.app g (a.app g⁻¹ S) = S := by
  rw [← a.mul _ _ S hS, mul_inv_cancel, a.one S hS]
theorem top_le_preimage_iff_mem (g : Γ) (hS : S ∈ T.C ι) (hS' : S' ∈ T.C ι) : a.app g S ≤ a.app g S' ↔ S ≤ S' :=
  ⟨fun h => T.strict (a.rel g S hS S' hS' ▸ T.rel_eq_zero_of_le_modular_lattice_metric h),
    fun h => T.strict ((a.rel g S hS S' hS').trans (T.rel_eq_zero_of_le_modular_lattice_metric h))⟩
theorem combine_x (g : Γ) (hS : S ∈ T.C ι) (hS' : S' ∈ T.C ι) : a.app g (S ⊓ S') = a.app g S ⊓ a.app g S' := by
  classical
  simpa only [matroid_structure_entropy_decomposition_determinant_2.Sub.sub_comap_one] using a.inf_map_2 g 1 S hS S' hS'
theorem app_bot (g : Γ) : a.app g (⊥ : T.Sub ι) = ⊥ := by
  simpa only [matroid_structure_entropy_decomposition_determinant_2.Sub.sub_map_zero] using a.map g (0 : Matrix ι ι ℤ) ⊥ (T.bot_mem' ι)
theorem rel_top_app_left (g : Γ) (hS : S ∈ T.C ι) : T.rel (T.o.pow ι) (a.app g S) = T.rel (T.o.pow ι) S := by
  rw [← a.rel g _ pow_in_class S hS, a.o]
theorem rel_app_top_right (g : Γ) (hS : S ∈ T.C ι) : T.rel (a.app g S) (T.o.pow ι) = T.rel S (T.o.pow ι) := by
  rw [← a.rel g S hS _ pow_in_class, a.o]
theorem app_mem_L (g : Γ) (hS : S ∈ T.L ι) : a.app g S ∈ T.L ι := by
  have hC := T.pointwise_bound ι hS
  rw [le_iff_rel_pow_ne_infinity (a.mem g S hC), a.rel_top_app_left g hC]
  exact (T.fin S hS).2
theorem atom_2 (g : Γ) (hS : S ∈ T.L ι) : T.tonorm_structure_entropy_decomposition_determinant.atom_2 (a.app g S) = T.tonorm_structure_entropy_decomposition_determinant.atom_2 S := by
  rw [norm_structure_entropy_decomposition_determinant.atom_2, norm_structure_entropy_decomposition_determinant.atom_2, a.rel_top_app_left g (T.pointwise_bound ι hS), a.rel_app_top_right g (T.pointwise_bound ι hS)]
theorem app_scaling_top (g : Γ) (t : ℝ) : a.app g (T.power_sum_product_bound t (T.o.pow ι)) = T.power_sum_product_bound t (T.o.pow ι) := by rw [a.power_sum_product_bound g t _ pow_in_class, a.o]
theorem translated_set_property (g : Γ) (h : T.is_admissible_sub S) : T.is_admissible_sub (a.app g S) ∧ T.rank_in_subset (a.app g S) = T.rank_in_subset S := by
  refine ⟨⟨a.mem g S h.1, ?_, fun t ht => ?_⟩, ?_⟩
  · rw [← a.o g ι]
    exact (a.top_le_preimage_iff_mem g h.1 pow_in_class).2 h.2.1
  · rw [← a.app_scaling_top g t, ← a.combine_x g h.1 (T.power_in_span t _ pow_in_class), h.2.2 t ht, a.power_sum_product_bound g t S h.1]
  · rw [rank_in_subset, rank_in_subset, ← a.rel g S h.1 _ (T.power_in_span 1 _ pow_in_class), a.app_scaling_top]
private theorem app_le_commute_inequality (g : Γ) (hS : S ∈ T.C ι) (ho : S ≤ T.o.pow ι) : T.saturation_2 (a.app g S) ≤ a.app g (T.saturation_2 S) :=
  let ⟨p, le, _⟩ := projection_properties_shift_lift_convexity hS ho
  projection_le_any (a.mem g S hS) (a.translated_set_property g p).1 ((a.top_le_preimage_iff_mem g hS p.1).2 le)
theorem saturation_2 (g : Γ) (hS : S ∈ T.C ι) (ho : S ≤ T.o.pow ι) : a.app g (T.saturation_2 S) = T.saturation_2 (a.app g S) := by
  have ho' : a.app g S ≤ T.o.pow ι := a.o g ι ▸ (a.top_le_preimage_iff_mem g hS pow_in_class).2 ho
  have mem := (projection_properties_shift_lift_convexity (a.mem g S hS) ho').1.1
  have back := a.app_le_commute_inequality g⁻¹ (a.mem g S hS) ho'
  rw [a.app_inv_app_left g hS, ← a.top_le_preimage_iff_mem g (projection_properties_shift_lift_convexity hS ho).1.1 (a.mem _ _ mem), a.app_app_inv_right g mem] at back
  exact le_antisymm back (a.app_le_commute_inequality g hS ho)
theorem app_preserves_sup (g : Γ) {s : Set (T.Sub ι)} (hs : ∀ A ∈ s, A ∈ T.C ι) (h : T.is_supremum_in_C s S) :
    T.is_supremum_in_C (a.app g '' s) (a.app g S) := by
  refine ⟨a.mem g S h.1, Set.forall_mem_image.2 fun A hA => (a.top_le_preimage_iff_mem g h.1 (hs A hA)).2 (h.2.1 A hA),
    fun B hB low => ?_⟩
  have hB' := a.mem g⁻¹ B hB
  rw [← a.app_app_inv_right g hB, a.top_le_preimage_iff_mem g hB' h.1]
  refine h.2.2 _ hB' fun A hA => (a.top_le_preimage_iff_mem g hB' (hs A hA)).1 ?_
  rw [a.app_app_inv_right g hB]
  exact low _ ⟨A, hA, rfl⟩

def map_L_unit (g : Γ) (A : T.L Unit) : T.L Unit := ⟨a.app g A.1, a.app_mem_L g A.2⟩
theorem map_L_unit_inf (g : Γ) (A B : T.L Unit) : a.map_L_unit g (A ⊓ B) = a.map_L_unit g A ⊓ a.map_L_unit g B :=
  Subtype.ext (a.combine_x g (T.pointwise_bound _ A.2) (T.pointwise_bound _ B.2))
theorem map_L_unit_val_preserved (g : Γ) (A : T.L Unit) : val (a.map_L_unit g A) = val A := a.atom_2 g A.2
theorem map_L_unit_commutes_shift (g : Γ) (s : ℝ) (A : T.L Unit) : a.map_L_unit g (shifted_valued_lattice.shift s A) = shifted_valued_lattice.shift s (a.map_L_unit g A) := by
  have e : ∀ B : T.L Unit, (shifted_valued_lattice.shift s B).1 = T.power_sum_product_bound (-s) B.1 := fun B => by rw [T.h_power_shift, neg_neg]; rfl
  exact Subtype.ext ((congrArg (a.app g) (e A)).trans ((a.power_sum_product_bound g _ _ (T.pointwise_bound _ A.2)).trans (e (a.map_L_unit g A)).symm))
theorem map_L_unit_fixes_base (g : Γ) : a.map_L_unit g shifted_valued_lattice.base = shifted_valued_lattice.base := Subtype.ext (a.o g Unit)
theorem map_X_pt_le_shift (g : Γ) (n : T.X) (s : ℝ) (hs : 0 ≤ s) :
    a.map_L_unit g n.pt ≤ shifted_valued_lattice.shift s (a.map_L_unit g n.pt) :=
  (chain_of_boxes.map_chain _ (a.map_L_unit_inf g) (a.map_L_unit_val_preserved g) (a.map_L_unit_commutes_shift g) (a.map_L_unit_fixes_base g) n).chain s hs
theorem rel_integrable_Ioi_shifted_base (g : Γ) (n : T.X) : IntegrableOn
    (fun r => valued_lattice.rel (a.map_L_unit g n.pt) (shifted_valued_lattice.shift r shifted_valued_lattice.base)) (Set.Ioi 0) :=
  (chain_of_boxes.map_chain _ (a.map_L_unit_inf g) (a.map_L_unit_val_preserved g) (a.map_L_unit_commutes_shift g) (a.map_L_unit_fixes_base g) n).vanishing_eventually
theorem rel_integrable_Ioi_base_shifted_pt (g : Γ) (n : T.X) : IntegrableOn
    (fun r => valued_lattice.rel shifted_valued_lattice.base (shifted_valued_lattice.shift r (a.map_L_unit g n.pt))) (Set.Ioi 0) :=
  (chain_of_boxes.map_chain _ (a.map_L_unit_inf g) (a.map_L_unit_val_preserved g) (a.map_L_unit_commutes_shift g) (a.map_L_unit_fixes_base g) n).h_nonzero_vanishing
def map_X_group_action_on_points (g : Γ) (n : T.X) : T.X := ⟨a.map_L_unit g n.pt, a.map_X_pt_le_shift g n, a.rel_integrable_Ioi_shifted_base g n, a.rel_integrable_Ioi_base_shifted_pt g n⟩
theorem map_X_identity (n : T.X) : a.map_X_group_action_on_points 1 n = n := chain_of_boxes.ext (Subtype.ext (a.one _ (T.pointwise_bound _ n.pt.2)))
theorem map_X_mul (g h : Γ) (n : T.X) : a.map_X_group_action_on_points (g * h) n = a.map_X_group_action_on_points g (a.map_X_group_action_on_points h n) :=
  chain_of_boxes.ext (Subtype.ext (a.mul g h _ (T.pointwise_bound _ n.pt.2)))
theorem map_X_isometry (g : Γ) : Isometry (a.map_X_group_action_on_points g) :=
  chain_of_boxes.induced_map_is_isometry_coupling_measure_entropy_2 _ (a.map_L_unit_inf g) (a.map_L_unit_val_preserved g) (a.map_L_unit_commutes_shift g) (a.map_L_unit_fixes_base g)
theorem action_fixes_base_point_group_action_on_points (g : Γ) : a.map_X_group_action_on_points g chain_of_boxes.o = chain_of_boxes.o := chain_of_boxes.ext (a.map_L_unit_fixes_base g)
def mul_action_instance_group_action_on_points : MulAction Γ T.X where
  smul := a.map_X_group_action_on_points
  one_smul := a.map_X_identity
  mul_smul := a.map_X_mul
theorem exists_group_hom_to_equiv : ∃ mv : Γ →* (T.X ≃ᵢ T.X), ∀ g n, mv g n = a.map_X_group_action_on_points g n := by
  let e : Γ → (T.X ≃ᵢ T.X) := fun g =>
    { toFun := a.map_X_group_action_on_points g
      invFun := a.map_X_group_action_on_points g⁻¹
      left_inv := fun n => by rw [← map_X_mul, inv_mul_cancel, map_X_identity]
      right_inv := fun n => by rw [← map_X_mul, mul_inv_cancel, map_X_identity]
      isometry_toFun := a.map_X_isometry g }
  exact ⟨MonoidHom.mk' e fun g h => IsometryEquiv.ext (a.map_X_mul g h), fun _ _ => rfl⟩
end group_action_on_matroid

theorem exists_action_lift (T : ring_like_structure_on_relation) {A : Type} (U : A → T.Sub Unit) (gen : T.tonorm_structure_entropy_decomposition_determinant.field_data U)
    {Γ : Type} [Group Γ] (ψ : Γ → A → A) (one : ∀ α, U (ψ 1 α) = U α)
    (mul : ∀ g h α, U (ψ (g * h) α) = U (ψ g (ψ h α)))
    (atom_2 : ∀ g {ρ κ : Type} [Fintype ρ] [Fintype κ] (v : Matrix ρ κ ℤ) (α : κ → A), surjective_pair_condition v →
      T.tonorm_structure_entropy_decomposition_determinant.atom_2 (matroid_structure_entropy_decomposition_determinant_2.Sub.matrix_image v fun i => U (ψ g (α i))) = T.tonorm_structure_entropy_decomposition_determinant.atom_2 (matroid_structure_entropy_decomposition_determinant_2.Sub.matrix_image v fun i => U (α i)))
    (base : ∃ α, U α = T.o ∧ ∀ g, U (ψ g α) = T.o)
    (shift : ∀ t α, ∃ α', U α' = T.power_sum_product_bound t (U α) ∧ ∀ g, U (ψ g α') = T.power_sum_product_bound t (U (ψ g α))) :
    ∃ a : T.group_action_on_matroid Γ, ∀ g α, a.app g (U α) = U (ψ g α) := by
  have c : ∀ g, shift_dilation_lattice_ops.symmetry_data_matrix_quadratic_forms_2 U (U ∘ ψ g) := fun g =>
    { gen := gen
      mem := fun α => gen.1 _
      isom := fun ι _ e e' => by
        simpa only [ENNReal.coe_one, one_mul] using (FullRankSubmoduleExpression.eval_weight_scaling T.tonorm_structure_entropy_decomposition_determinant T.tonorm_structure_entropy_decomposition_determinant U (U ∘ ψ g) gen.1
          (fun α => gen.1 _) 1 (fun v α ratio_le_sum_cross => by rw [NNReal.coe_one, one_mul]; exact atom_2 g v α ratio_le_sum_cross) e e').2
      base := base.imp fun _ h => ⟨h.1, h.2 g⟩
      shift := fun t α => (shift t α).imp fun _ h => ⟨h.1, h.2 g⟩ }
  have shift_dilation_sim : ∀ {ι : Type} [Fintype ι] {S : T.Sub ι}, S ∈ T.C ι → shift_dilation_lattice_ops.relation_structure U (U ∘ ψ 1) S S := fun hS => by
    rw [show U ∘ ψ 1 = U from funext one]
    exact .Le_refl gen hS
  have shift_dilation_sim_2 : ∀ g h {ι : Type} [Fintype ι] {S S' S'' : T.Sub ι}, shift_dilation_lattice_ops.relation_structure U (U ∘ ψ h) S S' →
      shift_dilation_lattice_ops.relation_structure U (U ∘ ψ g) S' S'' → shift_dilation_lattice_ops.relation_structure U (U ∘ ψ (g * h)) S S'' := fun g h _ _ _ _ _ h₁ h₂ => by
    rw [show U ∘ ψ (g * h) = (U ∘ ψ g) ∘ ψ h from funext (mul g h)]
    exact (c g).relation_compose_substitution h₁ h₂
  have mvpoly_eq_sum_monomials_from_support : ∀ g {ι : Type} [Fintype ι], ∀ S' ∈ T.C ι, ∃ S, shift_dilation_lattice_ops.relation_structure U (U ∘ ψ g) S S' := fun g _ _ S' hS' => by
    have h₁ := (c g⁻¹).canonical_choice_related hS'
    have h₂ := (c g).canonical_choice_related h₁.right
    have h := shift_dilation_sim_2 g g⁻¹ h₁ h₂
    rw [mul_inv_cancel] at h
    exact ⟨_, (c 1).unique_2 h (shift_dilation_sim hS') ▸ h₂⟩
  exact ⟨{
    app := fun g => (c g).primrec_fst_of_tuple
    mem := fun g _ _ _ hS => ((c g).canonical_choice_related hS).right
    one := fun _ hS => (c 1).canonical_choice_unique (shift_dilation_sim hS)
    mul := fun g h _ _ _ hS =>
      (c _).canonical_choice_unique (shift_dilation_sim_2 g h ((c h).canonical_choice_related hS) ((c g).canonical_choice_related ((c h).canonical_choice_related hS).right))
    rel := fun g _ _ _ hS _ hS' => (c g).rel_scaled_via_approx ((c g).canonical_choice_related hS) ((c g).canonical_choice_related hS')
    o := fun g _ _ => (c g).canonical_choice_unique (c g).corresponds_pow
    sup := fun g _ _ _ hS _ hS' => (c g).canonical_choice_unique (((c g).canonical_choice_related hS).sup_2 ((c g).canonical_choice_related hS'))
    map := fun g _ _ _ _ t _ hS => (c g).canonical_choice_unique ((c g).relation_map_matrix t ((c g).canonical_choice_related hS))
    inf_map_2 := fun g _ _ _ _ t _ hS _ hB =>
      (c g).canonical_choice_unique ((c g).relation_inf_preservation (mvpoly_eq_sum_monomials_from_support g) t ((c g).canonical_choice_related hS) ((c g).canonical_choice_related hB))
    Sub_sum := fun g _ _ _ _ _ hS _ hB => (c g).canonical_choice_unique (((c g).canonical_choice_related hS).Sub_sum ((c g).canonical_choice_related hB))
    power_sum_product_bound := fun g t _ _ _ hS => (c g).canonical_choice_unique ((c g).relation_preserved_under_T_op t ((c g).canonical_choice_related hS)) },
    fun g α => (c g).canonical_choice_unique ((c g).generators_correlated α)⟩
end ring_like_structure_on_relation

end entropy_decomposition_determinant
