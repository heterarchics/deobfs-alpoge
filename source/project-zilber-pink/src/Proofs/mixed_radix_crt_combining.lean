module

public import Proofs.sieve_truncated_sequence
public import Proofs.renaming_dependent_functions
public import Proofs.independent_rename_partition

namespace entropy_decomposition_determinant.structure_equiv_lift
end entropy_decomposition_determinant.structure_equiv_lift
open entropy_decomposition_determinant.structure_equiv_lift

@[expose] public section

noncomputable section
open scoped NNReal
namespace additive_combinatorics_sieve
open entropy_decomposition_determinant entropy_decomposition_determinant.probabilistic_independence_bounds

namespace mixed_radix_combining_and_crt

variable {ι : Type} [Fintype ι] [DecidableEq ι]

def combine_V0_Y0_mod_DH2 (h D : ι → ℕ) (V₀ : saturation_set → ∀ α, ZMod (h α ^ 2)) (Y₀ : saturation_set → ∀ α, ZMod (D α)) :
    saturation_set → ∀ α, ZMod (D α * h α ^ 2) :=
  fun ω α => (((V₀ ω α).val * D α + (Y₀ ω α).val : ℕ) : ZMod (D α * h α ^ 2))

def combine_H_L_Y0_mod_HD (h D : ι → ℕ) (H : saturation_set → ∀ α, ZMod (h α)) (L : saturation_set → ∀ α, ZMod (D α)) (Y₀ : saturation_set → ∀ α, ZMod (D α)) :
    saturation_set → ∀ α, ZMod (h α * D α) :=
  fun ω α => (((H ω α).val * D α + (L ω α).val : ℕ) : ZMod (h α * D α)) - (((Y₀ ω α).val : ℕ) : ZMod (h α * D α))

def adjust_X_mod_q (q exponent_bound h D : ι → ℕ) (P : ℕ) (X : saturation_set → ∀ α, ZMod (q α)) (U : saturation_set → ∀ α, ZMod (exponent_bound α))
    (local_index_type : saturation_set → ∀ α, ZMod (D α * h α ^ 2)) : saturation_set → ∀ α, ZMod (q α) :=
  fun ω α => X ω α + ((P * (local_index_type ω α).val : ℕ) : ZMod (q α)) - (((U ω α).val : ℕ) : ZMod (q α))

def adjust_Z_mod_q (q exponent_bound h D : ι → ℕ) (P : ℕ) (Z : saturation_set → ∀ α, ZMod (q α)) (U : saturation_set → ∀ α, ZMod (exponent_bound α))
    (V₀ : saturation_set → ∀ α, ZMod (h α ^ 2)) : saturation_set → ∀ α, ZMod (q α) :=
  fun ω α => Z ω α + (((U ω α).val : ℕ) : ZMod (q α)) - ((P * D α * (V₀ ω α).val : ℕ) : ZMod (q α))

def add_W_to_mod_DH2 (h D : ι → ℕ) (local_index_type : saturation_set → ∀ α, ZMod (D α * h α ^ 2)) (W : saturation_set → ∀ α, ZMod (h α * D α)) :
    saturation_set → ∀ α, ZMod (D α * h α ^ 2) :=
  fun ω α => local_index_type ω α + (((W ω α).val : ℕ) : ZMod (D α * h α ^ 2))

theorem mul_add_lt_mul_mixed_radix_combining_and_crt {m D a b : ℕ} (ha : a < m) (hb : b < D) : a * D + b < D * m := by
  calc a * D + b < a * D + D := by omega
    _ = (a + 1) * D := by ring
    _ ≤ m * D := Nat.mul_le_mul_right _ ha
    _ = D * m := mul_comm _ _

theorem mixed_radix_uniqueness {D a a' b b' : ℕ} (hb : b < D) (hb' : b' < D) (h : a * D + b = a' * D + b') :
    a = a' ∧ b = b' := by
  have hD : 0 < D := by omega
  have e : b + D * a = b' + D * a' := by linarith
  have q_bracket_bound : (b + D * a) / D = a := by rw [Nat.add_mul_div_left _ _ hD, Nat.div_eq_of_lt hb, zero_add]
  have pm_identity : (b' + D * a') / D = a' := by rw [Nat.add_mul_div_left _ _ hD, Nat.div_eq_of_lt hb', zero_add]
  have r1 : (b + D * a) % D = b := by rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hb]
  have r2 : (b' + D * a') % D = b' := by rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hb']
  exact ⟨by rw [← q_bracket_bound, ← pm_identity, e], by rw [← r1, ← r2, e]⟩

theorem val_cast_ZMod_DM {m D : ℕ} [NeZero m] [NeZero D] (a : ZMod m) (b : ZMod D) :
    (((a.val * D + b.val : ℕ)) : ZMod (D * m)).val = a.val * D + b.val := by
  rw [ZMod.val_natCast, Nat.mod_eq_of_lt (mul_add_lt_mul_mixed_radix_combining_and_crt (ZMod.val_lt a) (ZMod.val_lt b))]

theorem val_cast_ZMod_mD {m D : ℕ} [NeZero m] [NeZero D] (a : ZMod m) (b : ZMod D) :
    (((a.val * D + b.val : ℕ)) : ZMod (m * D)).val = a.val * D + b.val := by
  rw [ZMod.val_natCast, Nat.mod_eq_of_lt (lt_of_lt_of_eq (mul_add_lt_mul_mixed_radix_combining_and_crt (ZMod.val_lt a) (ZMod.val_lt b)) (mul_comm D m))]

theorem zmod_crt_decomp_Dm {m D : ℕ} [NeZero m] [NeZero D] {a a' : ZMod m} {b b' : ZMod D}
    (h : (((a.val * D + b.val : ℕ)) : ZMod (D * m)) = (((a'.val * D + b'.val : ℕ)) : ZMod (D * m))) :
    a = a' ∧ b = b' := by
  have h' := congrArg ZMod.val h
  rw [val_cast_ZMod_DM, val_cast_ZMod_DM] at h'
  obtain ⟨h1, h2⟩ := mixed_radix_uniqueness (ZMod.val_lt b) (ZMod.val_lt b') h'
  exact ⟨ZMod.val_injective _ h1, ZMod.val_injective _ h2⟩

theorem zmod_crt_decomp_mD {m D : ℕ} [NeZero m] [NeZero D] {a a' : ZMod m} {b b' : ZMod D}
    (h : (((a.val * D + b.val : ℕ)) : ZMod (m * D)) = (((a'.val * D + b'.val : ℕ)) : ZMod (m * D))) :
    a = a' ∧ b = b' := by
  have h' := congrArg ZMod.val h
  rw [val_cast_ZMod_mD, val_cast_ZMod_mD] at h'
  obtain ⟨h1, h2⟩ := mixed_radix_uniqueness (ZMod.val_lt b) (ZMod.val_lt b') h'
  exact ⟨ZMod.val_injective _ h1, ZMod.val_injective _ h2⟩

omit [Fintype ι] [DecidableEq ι] in
theorem lift_val_eq_mul_add (h D : ι → ℕ) [∀ α, NeZero (h α)] [∀ α, NeZero (D α)] (V₀ : saturation_set → ∀ α, ZMod (h α ^ 2))
    (Y₀ : saturation_set → ∀ α, ZMod (D α)) (ω : saturation_set) (α : ι) :
    (combine_V0_Y0_mod_DH2 h D V₀ Y₀ ω α).val = (V₀ ω α).val * D α + (Y₀ ω α).val :=
  val_cast_ZMod_DM _ _

end mixed_radix_combining_and_crt

open mixed_radix_combining_and_crt in
theorem existence_of_Y_zero_main {ι : Type} [Fintype ι] [DecidableEq ι] (q exponent_bound h D v : ι → ℕ) [∀ α, NeZero (q α)]
    [∀ α, NeZero (exponent_bound α)] [∀ α, NeZero (h α)] [∀ α, NeZero (D α)] [∀ α, NeZero (v α)] (P : ℕ)
    (X : saturation_set → ∀ α, ZMod (q α)) (Rx : saturation_set → ∀ α, Fin (v α)) (U : saturation_set → ∀ α, ZMod (exponent_bound α))
    (V₀ : saturation_set → ∀ α, ZMod (h α ^ 2)) (H : saturation_set → ∀ α, ZMod (h α)) (L : saturation_set → ∀ α, ZMod (D α))
    (hU : proper_analytic_action_data (pair_height_add (pair_height_add X Rx) (pair_height_add U (pair_height_add V₀ (pair_height_add H L))))) :
    ∃ Y₀ : saturation_set → ∀ α, ZMod (D α),
      proper_analytic_action_data (pair_height_add (pair_height_add X Rx) (pair_height_add (pair_height_add U (pair_height_add V₀ (pair_height_add H L))) Y₀)) ∧
      proper_analytic_action_data (pair_height_add (adjust_X_mod_q q exponent_bound h D P X U (combine_V0_Y0_mod_DH2 h D V₀ Y₀)) (pair_height_add (pair_height_add U (pair_height_add V₀ (pair_height_add H L))) Y₀)) ∧
      proper_analytic_action_data (pair_height_add (adjust_X_mod_q q exponent_bound h D P X U (combine_V0_Y0_mod_DH2 h D V₀ Y₀))
        (pair_height_add U (pair_height_add (combine_V0_Y0_mod_DH2 h D V₀ Y₀) (combine_H_L_Y0_mod_HD h D H L Y₀)))) ∧
      measurable_wrt U (pair_height_add U (pair_height_add V₀ (pair_height_add H L))) ∧
      measurable_wrt (combine_V0_Y0_mod_DH2 h D V₀ Y₀) (pair_height_add (pair_height_add U (pair_height_add V₀ (pair_height_add H L))) Y₀) ∧
      measurable_wrt (combine_H_L_Y0_mod_HD h D H L Y₀) (pair_height_add (pair_height_add U (pair_height_add V₀ (pair_height_add H L))) Y₀) ∧
      (∀ ω α, X ω α = adjust_X_mod_q q exponent_bound h D P X U (combine_V0_Y0_mod_DH2 h D V₀ Y₀) ω α + (((U ω α).val : ℕ) : ZMod (q α)) -
        ((P * (combine_V0_Y0_mod_DH2 h D V₀ Y₀ ω α).val : ℕ) : ZMod (q α))) ∧
      (∀ ω α, X ω α = adjust_Z_mod_q q exponent_bound h D P (adjust_X_mod_q q exponent_bound h D P X U (combine_V0_Y0_mod_DH2 h D V₀ Y₀)) U V₀ ω α -
        ((P * (Y₀ ω α).val : ℕ) : ZMod (q α))) ∧
      proper_analytic_action_data (pair_height_add (fun ω α => ((adjust_Z_mod_q q exponent_bound h D P (adjust_X_mod_q q exponent_bound h D P X U (combine_V0_Y0_mod_DH2 h D V₀ Y₀)) U V₀ ω α,
        Y₀ ω α), Rx ω α)) (pair_height_add U (pair_height_add V₀ (pair_height_add H L)))) ∧
      ∃ σ : equiv_relabeling_as_monodromy_matrix, loc_action σ (adjust_X_mod_q q exponent_bound h D P X U (combine_V0_Y0_mod_DH2 h D V₀ Y₀)) = adjust_X_mod_q q exponent_bound h D P X U (combine_V0_Y0_mod_DH2 h D V₀ Y₀) ∧
        loc_action σ U = U ∧ loc_action σ (combine_H_L_Y0_mod_HD h D H L Y₀) = combine_H_L_Y0_mod_HD h D H L Y₀ ∧
        loc_action σ (combine_V0_Y0_mod_DH2 h D V₀ Y₀) = add_W_to_mod_DH2 h D (combine_V0_Y0_mod_DH2 h D V₀ Y₀) (combine_H_L_Y0_mod_HD h D H L Y₀) := by
  open entropy_decomposition_determinant.probabilistic_independence_bounds.independent_family_measure in
  set G := pair_height_add U (pair_height_add V₀ (pair_height_add H L)) with hG
  obtain ⟨Y₀, h_indep_8, iY⟩ := integer_module_rank_bound (∀ α, ZMod (D α)) hU.1
  have pi_pow_mem_A : proper_analytic_action_data (pair_height_add (pair_height_add (pair_height_add X Rx) G) Y₀) := indep_pair_iff_probabilistic_independence_bounds_3.mpr ⟨hU, h_indep_8, iY.symm⟩
  have u1 : proper_analytic_action_data (pair_height_add (pair_height_add X Rx) (pair_height_add G Y₀)) := equiv_preserves_valid_config pi_pow_mem_A (Equiv.prodAssoc _ _ _)
  obtain ⟨h_prob_indep_5, h_prob_indep_bound_5, h_indep_pair_4⟩ := indep_pair_iff_probabilistic_independence_bounds_3.mp u1
  have prob_indep_bound : proper_analytic_action_data X := joint_valid_implies_component_valid h_prob_indep_5
  have iX : Indep X (pair_height_add G Y₀) := h_indep_pair_4.mono (array_satisfies_property_with_shift X Rx) (Z_independent_of_itself _)
  set local_index_type := combine_V0_Y0_mod_DH2 h D V₀ Y₀ with h_aeval_eq_y
  set Z := adjust_X_mod_q q exponent_bound h D P X U local_index_type with one_point_weighted_sum_probabilistic_independence_bounds
  set W := combine_H_L_Y0_mod_HD h D H L Y₀ with hW
  let c : ((∀ α, ZMod (exponent_bound α)) × ((∀ α, ZMod (h α ^ 2)) × ((∀ α, ZMod (h α)) × (∀ α, ZMod (D α))))) ×
      (∀ α, ZMod (D α)) → ∀ α, ZMod (q α) := fun gy α =>
    ((P * ((((gy.1.2.1 α).val * D α + (gy.2 α).val : ℕ) : ZMod (D α * h α ^ 2))).val : ℕ) : ZMod (q α)) -
      (((gy.1.1 α).val : ℕ) : ZMod (q α))
  obtain ⟨h_upper_unipotent, h_upper_unipotent_2⟩ := Indep.apply_equiv_x prob_indep_bound iX (fun gy => Equiv.addRight (c gy))
  have eZ : (fun ω => Equiv.addRight (c (pair_height_add G Y₀ ω)) (X ω)) = Z := by
    funext ω α
    simp only [Equiv.coe_addRight, Pi.add_apply, c, one_point_weighted_sum_probabilistic_independence_bounds, adjust_X_mod_q, h_aeval_eq_y, combine_V0_Y0_mod_DH2, hG, pair_height_add]
    abel
  rw [eZ] at h_upper_unipotent h_upper_unipotent_2
  have double_submodule_via_product : proper_analytic_action_data (pair_height_add Z (pair_height_add G Y₀)) := indep_pair_iff_probabilistic_independence_bounds_3.mpr ⟨h_upper_unipotent, h_prob_indep_bound_5, h_upper_unipotent_2⟩
  let l_fixes_vector_c : (∀ α, ZMod (q α)) × (((∀ α, ZMod (exponent_bound α)) × ((∀ α, ZMod (h α ^ 2)) × ((∀ α, ZMod (h α)) ×
      (∀ α, ZMod (D α))))) × (∀ α, ZMod (D α))) →
      (∀ α, ZMod (q α)) × ((∀ α, ZMod (exponent_bound α)) × ((∀ α, ZMod (D α * h α ^ 2)) × (∀ α, ZMod (h α * D α)))) :=
    fun p => (p.1, (p.2.1.1, (fun α => (((p.2.1.2.1 α).val * D α + (p.2.2 α).val : ℕ) : ZMod (D α * h α ^ 2)),
      fun α => (((p.2.1.2.2.1 α).val * D α + (p.2.1.2.2.2 α).val : ℕ) : ZMod (h α * D α)) -
        (((p.2.2 α).val : ℕ) : ZMod (h α * D α)))))
  have sum_elim_reassoc_injective : Function.Injective l_fixes_vector_c := by
    rintro ⟨z, ⟨u, v, hh, l⟩, y⟩ ⟨z', ⟨u', v', hh', l'⟩, y'⟩ e
    simp only [l_fixes_vector_c, Prod.mk.injEq] at e
    obtain ⟨rfl, rfl, e1, e2⟩ := e
    have hvy : ∀ α, v α = v' α ∧ y α = y' α := fun α => zmod_crt_decomp_Dm (congrFun e1 α)
    have hy : y = y' := funext fun α => (hvy α).2
    subst hy
    have h_weighted_sum_eq : ∀ α, hh α = hh' α ∧ l α = l' α := fun α => zmod_crt_decomp_mD (sub_left_inj.mp (congrFun e2 α))
    have boolean_component_weight : v = v' := funext fun α => (hvy α).1
    have h_infimum : hh = hh' := funext fun α => (h_weighted_sum_eq α).1
    have hl : l = l' := funext fun α => (h_weighted_sum_eq α).2
    subst boolean_component_weight h_infimum hl
    rfl
  have h_bijective : Function.Bijective l_fixes_vector_c := (Fintype.bijective_iff_injective_and_card l_fixes_vector_c).mpr ⟨sum_elim_reassoc_injective, by
    simp only [Fintype.card_prod, Fintype.card_pi, ZMod.card, Finset.prod_mul_distrib, Finset.prod_pow]; ring⟩
  have triple_product_of_t_minus_one_is_zero : proper_analytic_action_data (pair_height_add Z (pair_height_add U (pair_height_add local_index_type W))) := double_submodule_via_product.comp (equiv_is_measurable (Equiv.ofBijective l_fixes_vector_c h_bijective))
  have h_x_eq_z_mod : ∀ ω α, X ω α = Z ω α + (((U ω α).val : ℕ) : ZMod (q α)) - ((P * (local_index_type ω α).val : ℕ) : ZMod (q α)) := by
    intro ω α
    simp only [one_point_weighted_sum_probabilistic_independence_bounds, adjust_X_mod_q]
    abel
  have x_eq_adjustment : ∀ ω α, X ω α = adjust_Z_mod_q q exponent_bound h D P Z U V₀ ω α - ((P * (Y₀ ω α).val : ℕ) : ZMod (q α)) := by
    intro ω α
    have boolean_component_weight : (local_index_type ω α).val = (V₀ ω α).val * D α + (Y₀ ω α).val := lift_val_eq_mul_add h D V₀ Y₀ ω α
    simp only [adjust_Z_mod_q, one_point_weighted_sum_probabilistic_independence_bounds, adjust_X_mod_q]
    rw [boolean_component_weight]
    push_cast
    ring
  let g_satisfies_property_9 : ((∀ α, ZMod (q α)) × (∀ α, Fin (v α))) × (((∀ α, ZMod (exponent_bound α)) × ((∀ α, ZMod (h α ^ 2)) ×
      ((∀ α, ZMod (h α)) × (∀ α, ZMod (D α))))) × (∀ α, ZMod (D α))) →
      (∀ α, (ZMod (q α) × ZMod (D α)) × Fin (v α)) ×
      ((∀ α, ZMod (exponent_bound α)) × ((∀ α, ZMod (h α ^ 2)) × ((∀ α, ZMod (h α)) × (∀ α, ZMod (D α))))) :=
    fun p => (fun α => ((p.1.1 α + ((P * (p.2.2 α).val : ℕ) : ZMod (q α)), p.2.2 α), p.1.2 α), p.2.1)
  have h_injective_11 : Function.Injective g_satisfies_property_9 := by
    rintro ⟨⟨x, r⟩, g, y⟩ ⟨⟨x', r'⟩, g', y'⟩ e
    simp only [g_satisfies_property_9, Prod.mk.injEq] at e
    obtain ⟨e1, rfl⟩ := e
    have e2 := fun α => congrFun e1 α
    simp only [Prod.mk.injEq] at e2
    have hy : y = y' := funext fun α => (e2 α).1.2
    subst hy
    have hr : r = r' := funext fun α => (e2 α).2
    have hx : x = x' := funext fun α => add_right_cancel (e2 α).1.1
    subst hr hx
    rfl
  have h_bijective_property : Function.Bijective g_satisfies_property_9 := (Fintype.bijective_iff_injective_and_card g_satisfies_property_9).mpr ⟨h_injective_11, by
    simp only [Fintype.card_prod, Fintype.card_pi, ZMod.card, Fintype.card_fin, Finset.prod_mul_distrib]; ring⟩
  have h_nonneg_product_40 := u1.comp (equiv_is_measurable (Equiv.ofBijective g_satisfies_property_9 h_bijective_property))
  have bilinear_vanishing_main_implication : (fun ω α => ((adjust_Z_mod_q q exponent_bound h D P Z U V₀ ω α, Y₀ ω α), Rx ω α)) =
      fun ω α => ((X ω α + ((P * (Y₀ ω α).val : ℕ) : ZMod (q α)), Y₀ ω α), Rx ω α) := by
    funext ω α
    rw [← eq_sub_iff_add_eq.mp (x_eq_adjustment ω α)]
  let frame_e1_minus_e0_nonzero_frame_lambda_nonzero_and_j_invariant : (∀ α, ZMod (q α)) × ((∀ α, ZMod (exponent_bound α)) × ((∀ α, ZMod (D α * h α ^ 2)) × (∀ α, ZMod (h α * D α)))) ≃
      (∀ α, ZMod (D α * h α ^ 2)) × ((∀ α, ZMod (q α)) × ((∀ α, ZMod (exponent_bound α)) × (∀ α, ZMod (h α * D α)))) :=
    { toFun := fun p => (p.2.2.1, (p.1, (p.2.1, p.2.2.2)))
      invFun := fun p => (p.2.1, (p.2.2.1, (p.1, p.2.2.2)))
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  have h_congr_eval : proper_analytic_action_data (pair_height_add local_index_type (pair_height_add Z (pair_height_add U W))) := equiv_preserves_valid_config triple_product_of_t_minus_one_is_zero frame_e1_minus_e0_nonzero_frame_lambda_nonzero_and_j_invariant
  obtain ⟨h_indep_pair_9, -, gamma2_upper_bound_by_two_pow_I2⟩ := indep_pair_iff_probabilistic_independence_bounds_3.mp h_congr_eval
  obtain ⟨σ, hσ1, hσ2⟩ := exists_adjusted_element h_indep_pair_9 gamma2_upper_bound_by_two_pow_I2
    (fun x_elem => Equiv.addRight (fun α => (((x_elem.2.2 α).val : ℕ) : ZMod (D α * h α ^ 2))))
  refine ⟨Y₀, u1, double_submodule_via_product, triple_product_of_t_minus_one_is_zero, array_satisfies_property_with_shift U _, ?_, ?_, h_x_eq_z_mod, x_eq_adjustment, ?_, σ, ?_, ?_, ?_, ?_⟩
  · exact measurable_function_is_renaming (pair_height_add G Y₀)
      (fun gy α => (((gy.1.2.1 α).val * D α + (gy.2 α).val : ℕ) : ZMod (D α * h α ^ 2)))
  · exact measurable_function_is_renaming (pair_height_add G Y₀)
      (fun gy α => (((gy.1.2.2.1 α).val * D α + (gy.1.2.2.2 α).val : ℕ) : ZMod (h α * D α)) -
        (((gy.2 α).val : ℕ) : ZMod (h α * D α)))
  · rw [bilinear_vanishing_main_implication]
    exact h_nonneg_product_40
  · funext ω
    exact congrArg Prod.fst (congrFun hσ2 ω)
  · funext ω
    exact congrArg (fun t => t.2.1) (congrFun hσ2 ω)
  · funext ω
    exact congrArg (fun t => t.2.2) (congrFun hσ2 ω)
  · funext ω
    rw [hσ1]
    rfl

end additive_combinatorics_sieve
