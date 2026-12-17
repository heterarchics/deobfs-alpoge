module
public import Proofs.empty_module_placeholder_3
import Proofs.dilation_shift_lattice
import Proofs.submodule_matrix_evaluation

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
    app g (S ⊓ B.preimage_2 t) = app g S ⊓ (app g B).preimage_2 t
  sum_submodule : ∀ g {ι κ} [Fintype ι] [Fintype κ], ∀ S ∈ T.C ι, ∀ B ∈ T.C κ,
    app g (S.sum_submodule B) = (app g S).sum_submodule (app g B)
  power_2 : ∀ g t {ι} [Fintype ι], ∀ S ∈ T.C ι, app g (T.power_2 t S) = T.power_2 t (app g S)

namespace group_action_on_matroid
variable {T : ring_like_structure_on_relation} {Γ : Type} [Group Γ] (a : T.group_action_on_matroid Γ) {ι κ : Type} [Fintype ι] [Fintype κ]
  {S S' : T.Sub ι}
theorem group_action_left_inverse (g : Γ) (hS : S ∈ T.C ι) : a.app g⁻¹ (a.app g S) = S := by
  rw [← a.mul g⁻¹ g S hS, inv_mul_cancel, a.one S hS]
theorem group_action_right_inverse (g : Γ) (hS : S ∈ T.C ι) : a.app g (a.app g⁻¹ S) = S := by
  rw [← a.mul g g⁻¹ S hS, mul_inv_cancel, a.one S hS]
theorem phi_app_le_iff (g : Γ) (hS : S ∈ T.C ι) (hS' : S' ∈ T.C ι) : a.app g S ≤ a.app g S' ↔ S ≤ S' := by
  constructor <;> intro h <;> apply T.strict
  · rw [← a.rel g S hS S' hS']; exact T.rel_zero_of_le h
  · rw [a.rel g S hS S' hS']; exact T.rel_zero_of_le h
private theorem group_action_galois_correspondence (g : Γ) (hS : S ∈ T.C ι) (hS' : S' ∈ T.C ι) :
    S ≤ a.app g S' ↔ a.app g⁻¹ S ≤ S' := by
  rw [← a.phi_app_le_iff g (a.mem _ _ hS) hS', a.group_action_right_inverse g hS]
theorem inf_2 (g : Γ) (hS : S ∈ T.C ι) (hS' : S' ∈ T.C ι) : a.app g (S ⊓ S') = a.app g S ⊓ a.app g S' := by
  have hI := (T.C ι).inf_mem hS hS'
  have left_kernel_of_one_minus_eps := (T.C ι).inf_mem (a.mem g S hS) (a.mem g S' hS')
  refine le_antisymm (le_inf ((a.phi_app_le_iff g hI hS).2 inf_le_left) ((a.phi_app_le_iff g hI hS').2 inf_le_right)) ?_
  rw [a.group_action_galois_correspondence g left_kernel_of_one_minus_eps hI]
  exact le_inf ((a.group_action_galois_correspondence g left_kernel_of_one_minus_eps hS).1 inf_le_left) ((a.group_action_galois_correspondence g left_kernel_of_one_minus_eps hS').1 inf_le_right)
theorem bot_2 (g : Γ) : a.app g (⊥ : T.Sub ι) = ⊥ := by
  have h := T.bot_mem' ι
  exact le_bot_iff.1 (((a.phi_app_le_iff g h (a.mem _ _ h)).2 bot_le).trans_eq (a.group_action_right_inverse g h))
theorem rel_top_app_left (g : Γ) (hS : S ∈ T.C ι) : T.rel (T.o.pow ι) (a.app g S) = T.rel (T.o.pow ι) S := by
  rw [← a.rel g _ pow_in_class S hS, a.o]
theorem rel_app_top_right (g : Γ) (hS : S ∈ T.C ι) : T.rel (a.app g S) (T.o.pow ι) = T.rel S (T.o.pow ι) := by
  rw [← a.rel g S hS _ pow_in_class, a.o]
theorem step_function_in_lower_set (g : Γ) (hS : S ∈ T.L ι) : a.app g S ∈ T.L ι := by
  have hC := T.pointwise_bound ι hS
  rw [le_iff_rel_pow_ne_infinity (a.mem g S hC), a.rel_top_app_left g hC]
  exact (le_iff_rel_pow_ne_infinity hC).1 hS
theorem lub_value (g : Γ) (hS : S ∈ T.L ι) : T.toadmissible_lattice_structure_entropy_decomposition_determinant_3.lub_value (a.app g S) = T.toadmissible_lattice_structure_entropy_decomposition_determinant_3.lub_value S := by
  rw [admissible_lattice_structure_entropy_decomposition_determinant_3.lub_value, admissible_lattice_structure_entropy_decomposition_determinant_3.lub_value, a.rel_top_app_left g (T.pointwise_bound ι hS), a.rel_app_top_right g (T.pointwise_bound ι hS)]
theorem smul_pow_decomposition (g : Γ) (t : ℝ) : a.app g (T.power_2 t (T.o.pow ι)) = T.power_2 t (T.o.pow ι) := by
  rw [a.power_2 g t _ pow_in_class, a.o]
theorem group_action_preserves_special_property_and_measure (g : Γ) (h : T.is_admissible_sub S) : T.is_admissible_sub (a.app g S) ∧ T.rank_in_subset (a.app g S) = T.rank_in_subset S := by
  obtain ⟨hS, ho, hw⟩ := h
  have hp : ∀ t, T.power_2 t (T.o.pow ι) ∈ T.C ι := fun t => T.power_in_span_2 t _ pow_in_class
  refine ⟨⟨a.mem g S hS, ((a.phi_app_le_iff g hS pow_in_class).2 ho).trans (a.o g ι).le, fun t ht => ?_⟩, ?_⟩
  · rw [← a.smul_pow_decomposition g t, ← a.inf_2 g hS (hp t), hw t ht, a.power_2 g t S hS]
  · rw [ring_like_structure_on_relation.rank_in_subset, ring_like_structure_on_relation.rank_in_subset, ← a.rel g S hS _ (hp 1), a.smul_pow_decomposition]
private theorem group_action_complement_inequality (g : Γ) (hS : S ∈ T.C ι) (ho : S ≤ T.o.pow ι) : T.base_sum_embedding (a.app g S) ≤ a.app g (T.base_sum_embedding S) := by
  obtain ⟨hp, hle, -⟩ := extreme_closure_properties hS ho
  exact extreme_closure_le (a.mem g S hS) (a.group_action_preserves_special_property_and_measure g hp).1 ((a.phi_app_le_iff g hS hp.1).2 hle)
theorem base_sum_embedding (g : Γ) (hS : S ∈ T.C ι) (ho : S ≤ T.o.pow ι) : a.app g (T.base_sum_embedding S) = T.base_sum_embedding (a.app g S) := by
  have hS' := a.mem g S hS
  have ho' : a.app g S ≤ T.o.pow ι := ((a.phi_app_le_iff g hS pow_in_class).2 ho).trans (a.o g ι).le
  have hp := (extreme_closure_properties hS' ho').1.1
  have key := a.group_action_complement_inequality g⁻¹ hS' ho'
  rw [a.group_action_left_inverse g hS] at key
  refine le_antisymm ?_ (a.group_action_complement_inequality g hS ho)
  rw [← a.group_action_right_inverse g hp, a.phi_app_le_iff g (extreme_closure_properties hS ho).1.1 (a.mem _ _ hp)]
  exact key
theorem action_preserves_relation_set (g : Γ) {s : Set (T.Sub ι)} (hs : ∀ A ∈ s, A ∈ T.C ι) (h : T.is_supremum_in_C s S) :
    T.is_supremum_in_C (a.app g '' s) (a.app g S) := by
  obtain ⟨hS, low, h_third_4⟩ := h
  refine ⟨a.mem g S hS, ?_, fun B hB hB' => ?_⟩
  · rintro _ ⟨A, hA, rfl⟩
    exact (a.phi_app_le_iff g hS (hs A hA)).2 (low A hA)
  · rw [a.group_action_galois_correspondence g hB hS]
    exact h_third_4 _ (a.mem _ _ hB) fun A hA => (a.group_action_galois_correspondence g hB (hs A hA)).1 (hB' _ ⟨A, hA, rfl⟩)

def map_L_unit (g : Γ) (A : T.L Unit) : T.L Unit := ⟨a.app g A.1, a.step_function_in_lower_set g A.2⟩
theorem map_L_unit_inf (g : Γ) (A B : T.L Unit) : a.map_L_unit g (A ⊓ B) = a.map_L_unit g A ⊓ a.map_L_unit g B :=
  Subtype.ext (a.inf_2 g (T.pointwise_bound _ A.2) (T.pointwise_bound _ B.2))
theorem map_L_unit_val_preserved (g : Γ) (A : T.L Unit) : val (a.map_L_unit g A) = val A := a.lub_value g A.2
private theorem shift_first_component_negation (s : ℝ) (A : T.L Unit) : (shifted_valued_lattice.shift s A).1 = T.power_2 (-s) A.1 := by
  show (T.shift s Unit A).1 = _
  rw [T.h_power_shift, neg_neg]
theorem action_commutes_with_shift_group_action_on_points (g : Γ) (s : ℝ) (A : T.L Unit) : a.map_L_unit g (shifted_valued_lattice.shift s A) = shifted_valued_lattice.shift s (a.map_L_unit g A) := by
  apply Subtype.ext
  show a.app g (shifted_valued_lattice.shift s A).1 = (shifted_valued_lattice.shift s (a.map_L_unit g A)).1
  rw [shift_first_component_negation, shift_first_component_negation]
  exact a.power_2 g _ _ (T.pointwise_bound _ A.2)
theorem map_L_unit_fixes_base (g : Γ) : a.map_L_unit g shifted_valued_lattice.base = shifted_valued_lattice.base := Subtype.ext (a.o g Unit)
private theorem action_preserves_relation_group_action_on_points (g : Γ) (A B : T.L Unit) : valued_lattice.rel (a.map_L_unit g A) (a.map_L_unit g B) = valued_lattice.rel A B := by
  rw [valued_lattice.rel, valued_lattice.rel, ← a.map_L_unit_inf, a.map_L_unit_val_preserved, a.map_L_unit_val_preserved]
theorem action_point_le_shift (g : Γ) (n : T.X) (s : ℝ) (hs : 0 ≤ s) :
    a.map_L_unit g n.pt ≤ shifted_valued_lattice.shift s (a.map_L_unit g n.pt) := by
  rw [← a.action_commutes_with_shift_group_action_on_points]
  exact (a.phi_app_le_iff g (T.pointwise_bound _ n.pt.2) (T.pointwise_bound _ (shifted_valued_lattice.shift s n.pt).2)).2 (n.chain s hs)
theorem rel_shift_base_integrable (g : Γ) (n : T.X) : IntegrableOn
    (fun r => valued_lattice.rel (a.map_L_unit g n.pt) (shifted_valued_lattice.shift r shifted_valued_lattice.base)) (Set.Ioi 0) := by
  refine n.vanishing_eventually.congr_fun (fun r _ => ?_) measurableSet_Ioi
  dsimp only
  rw [← a.action_preserves_relation_group_action_on_points g n.pt, a.action_commutes_with_shift_group_action_on_points, a.map_L_unit_fixes_base]
theorem rel_base_shift_integrable_group_action_on_points (g : Γ) (n : T.X) : IntegrableOn
    (fun r => valued_lattice.rel shifted_valued_lattice.base (shifted_valued_lattice.shift r (a.map_L_unit g n.pt))) (Set.Ioi 0) := by
  refine n.h_nonzero_vanishing.congr_fun (fun r _ => ?_) measurableSet_Ioi
  dsimp only
  rw [← a.action_preserves_relation_group_action_on_points g shifted_valued_lattice.base, a.map_L_unit_fixes_base, a.action_commutes_with_shift_group_action_on_points]
def map_X_group_action_on_points (g : Γ) (n : T.X) : T.X := ⟨a.map_L_unit g n.pt, a.action_point_le_shift g n, a.rel_shift_base_integrable g n, a.rel_base_shift_integrable_group_action_on_points g n⟩
theorem map_X_identity (n : T.X) : a.map_X_group_action_on_points 1 n = n := filtration_data_field_galois_approximation.ext (Subtype.ext (a.one _ (T.pointwise_bound _ n.pt.2)))
theorem action_mul_compatibility_group_action_on_points (g h : Γ) (n : T.X) : a.map_X_group_action_on_points (g * h) n = a.map_X_group_action_on_points g (a.map_X_group_action_on_points h n) := filtration_data_field_galois_approximation.ext (Subtype.ext (a.mul g h _ (T.pointwise_bound _ n.pt.2)))
theorem action_is_isometry_group_action_on_points (g : Γ) : Isometry (a.map_X_group_action_on_points g) := Isometry.of_dist_eq fun n n' => by
  simp only [filtration_data_field_galois_approximation.dist_eq_integral_sqrt, filtration_data_field_galois_approximation.cross_rel, map_X_group_action_on_points, ← a.action_commutes_with_shift_group_action_on_points, a.action_preserves_relation_group_action_on_points]
theorem action_fixes_base_point_group_action_on_points (g : Γ) : a.map_X_group_action_on_points g filtration_data_field_galois_approximation.o = filtration_data_field_galois_approximation.o := filtration_data_field_galois_approximation.ext (a.map_L_unit_fixes_base g)
def mulAction_on_nonzero_eigenspace_chars : MulAction Γ T.X where
  smul := a.map_X_group_action_on_points
  one_smul := a.map_X_identity
  mul_smul := a.action_mul_compatibility_group_action_on_points
theorem action_as_group_homomorphism_to_isometries : ∃ mv : Γ →* (T.X ≃ᵢ T.X), ∀ g n, mv g n = a.map_X_group_action_on_points g n :=
  ⟨{ toFun := fun g => ⟨⟨a.map_X_group_action_on_points g, a.map_X_group_action_on_points g⁻¹, fun n => by rw [← a.action_mul_compatibility_group_action_on_points, inv_mul_cancel, a.map_X_identity],
       fun n => by rw [← a.action_mul_compatibility_group_action_on_points, mul_inv_cancel, a.map_X_identity]⟩, a.action_is_isometry_group_action_on_points g⟩
     map_one' := IsometryEquiv.ext a.map_X_identity
     map_mul' := fun g h => IsometryEquiv.ext (a.action_mul_compatibility_group_action_on_points g h) }, fun _ _ => rfl⟩
end group_action_on_matroid

theorem pi_group_action_lift (T : ring_like_structure_on_relation) {A : Type} (U : A → T.Sub Unit) (gen : T.toadmissible_lattice_structure_entropy_decomposition_determinant_3.span_relation_cone_pairing_decomposition U)
    {Γ : Type} [Group Γ] (ψ : Γ → A → A) (one : ∀ α, U (ψ 1 α) = U α)
    (mul : ∀ g h α, U (ψ (g * h) α) = U (ψ g (ψ h α)))
    (lub_value : ∀ g {ρ κ : Type} [Fintype ρ] [Fintype κ] (v : Matrix ρ κ ℤ) (α : κ → A), surjective_pair_condition v →
      T.toadmissible_lattice_structure_entropy_decomposition_determinant_3.lub_value (matroid_structure_entropy_decomposition_determinant_4.Sub.matrix_image v fun i => U (ψ g (α i))) = T.toadmissible_lattice_structure_entropy_decomposition_determinant_3.lub_value (matroid_structure_entropy_decomposition_determinant_4.Sub.matrix_image v fun i => U (α i)))
    (base : ∃ α, U α = T.o ∧ ∀ g, U (ψ g α) = T.o)
    (shift : ∀ t α, ∃ α', U α' = T.power_2 t (U α) ∧ ∀ g, U (ψ g α') = T.power_2 t (U (ψ g α))) :
    ∃ a : T.group_action_on_matroid Γ, ∀ g α, a.app g (U α) = U (ψ g α) := by
  have c : ∀ g, shift_dilation_lattice_ops.isomorphism_data_shift_dilation_lattice_ops U fun α => U (ψ g α) := fun g =>
    { gen
      mem := fun α => gen.1 _
      isom := fun ι _ e e' => by
        have h := (FullRankSubmoduleExpression.strong_word_scaling_relation T.toadmissible_lattice_structure_entropy_decomposition_determinant_3 T.toadmissible_lattice_structure_entropy_decomposition_determinant_3 U (fun α => U (ψ g α)) gen.1 (fun α => gen.1 _) 1
          (fun v α boolean_component_weight => by simpa using lub_value g v α boolean_component_weight) e e').2
        simpa using h
      base := let ⟨α, h, h'⟩ := base; ⟨α, h, h' g⟩
      shift := fun t α => let ⟨α', h, h'⟩ := shift t α; ⟨α', h, h' g⟩ }
  have c1 : shift_dilation_lattice_ops.isomorphism_data_shift_dilation_lattice_ops U U := by
    have h := c 1
    rwa [show (fun α => U (ψ 1 α)) = U from funext one] at h
  have comp : ∀ g h, ((fun α => U (ψ g α)) ∘ ψ h) = fun α => U (ψ (g * h) α) :=
    fun g h => funext fun α => (mul g h α).symm
  have curry_factorizes_through_a : ∀ g {ι : Type} [Fintype ι], ∀ Y ∈ T.C ι, ∃ X, shift_dilation_lattice_ops.submodule_correspondence U (fun α => U (ψ g α)) X Y := by
    intro g ι _ Y hY
    have h₁ := (c g⁻¹).approximation_via_canonical_map hY
    have h₂ := (c g).approximation_via_canonical_map h₁.right
    have h₃ := (c g).relation_compose_substitution (f := ψ g⁻¹) h₁ h₂
    rw [comp, mul_inv_cancel, show (fun α => U (ψ 1 α)) = U from funext one] at h₃
    exact ⟨_, c1.unique_2 h₃ (shift_dilation_lattice_ops.submodule_correspondence.norm_self_le gen hY) ▸ h₂⟩
  refine ⟨{ app := fun g {ι} [Fintype ι] S => (c g).canonical_choice S
            mem := fun g {ι} [Fintype ι] S hS => ((c g).approximation_via_canonical_map hS).right
            one := fun {ι} [Fintype ι] S hS => (c 1).canonical_choice_unique (by
              rw [show (fun α => U (ψ 1 α)) = U from funext one]; exact shift_dilation_lattice_ops.submodule_correspondence.norm_self_le gen hS)
            mul := fun g h {ι} [Fintype ι] S hS => (c (g * h)).canonical_choice_unique (by
              have h' := (c g).relation_compose_substitution (f := ψ h) ((c h).approximation_via_canonical_map hS) ((c g).approximation_via_canonical_map ((c h).approximation_via_canonical_map hS).right)
              rwa [comp] at h')
            rel := fun g {ι} [Fintype ι] S hS S' hS' => (c g).rel_scaled_via_approx ((c g).approximation_via_canonical_map hS) ((c g).approximation_via_canonical_map hS')
            o := fun g ι [Fintype ι] => (c g).canonical_choice_unique (c g).corresponds_pow
            sup := fun g {ι} [Fintype ι] S hS S' hS' => (c g).canonical_choice_unique (((c g).approximation_via_canonical_map hS).sup_2 ((c g).approximation_via_canonical_map hS'))
            map := fun g {ι κ} [Fintype ι] [Fintype κ] t S hS => (c g).canonical_choice_unique ((c g).approximation_map_matrix t ((c g).approximation_via_canonical_map hS))
            inf_map_2 := fun g {ι κ} [Fintype ι] [Fintype κ] t S hS B hB =>
              (c g).canonical_choice_unique ((c g).approximation_inf_map (curry_factorizes_through_a g) t ((c g).approximation_via_canonical_map hS) ((c g).approximation_via_canonical_map hB))
            sum_submodule := fun g {ι κ} [Fintype ι] [Fintype κ] S hS B hB => (c g).canonical_choice_unique (((c g).approximation_via_canonical_map hS).sum_submodule ((c g).approximation_via_canonical_map hB))
            power_2 := fun g t {ι} [Fintype ι] S hS => (c g).canonical_choice_unique ((c g).approximation_scalar_mult_isomorphism_relation_approximation t ((c g).approximation_via_canonical_map hS)) },
    fun g α => (c g).canonical_choice_unique ((c g).approximation_of_maps α)⟩
end ring_like_structure_on_relation

end entropy_decomposition_determinant
