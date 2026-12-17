module

public import Proofs.mollifier_step_functions
public import Proofs.renaming_dependent_functions
public import Proofs.independent_rename_partition

@[expose] public section

noncomputable section
open scoped NNReal
namespace additive_combinatorics_sieve
open entropy_decomposition_determinant entropy_decomposition_determinant.probabilistic_independence_bounds

namespace mixed_radix_combining_and_crt

variable {ι : Type} [Fintype ι] [DecidableEq ι]

def combine_V0_Y0_mod_DH2 (h D : ι → ℕ) (V₀ : product_finite_type → ∀ α, ZMod (h α ^ 2)) (Y₀ : product_finite_type → ∀ α, ZMod (D α)) :
    product_finite_type → ∀ α, ZMod (D α * h α ^ 2) :=
  fun ω α => (((V₀ ω α).val * D α + (Y₀ ω α).val : ℕ) : ZMod (D α * h α ^ 2))

def combine_H_L_Y0_mod_HD (h D : ι → ℕ) (H : product_finite_type → ∀ α, ZMod (h α)) (L : product_finite_type → ∀ α, ZMod (D α)) (Y₀ : product_finite_type → ∀ α, ZMod (D α)) :
    product_finite_type → ∀ α, ZMod (h α * D α) :=
  fun ω α => (((H ω α).val * D α + (L ω α).val : ℕ) : ZMod (h α * D α)) - (((Y₀ ω α).val : ℕ) : ZMod (h α * D α))

def adjust_X_mod_q (q exponent_bound h D : ι → ℕ) (P : ℕ) (X : product_finite_type → ∀ α, ZMod (q α)) (U : product_finite_type → ∀ α, ZMod (exponent_bound α))
    (divisibility_witness : product_finite_type → ∀ α, ZMod (D α * h α ^ 2)) : product_finite_type → ∀ α, ZMod (q α) :=
  fun ω α => X ω α + ((P * (divisibility_witness ω α).val : ℕ) : ZMod (q α)) - (((U ω α).val : ℕ) : ZMod (q α))

def adjust_Z_mod_q (q exponent_bound h D : ι → ℕ) (P : ℕ) (Z : product_finite_type → ∀ α, ZMod (q α)) (U : product_finite_type → ∀ α, ZMod (exponent_bound α))
    (V₀ : product_finite_type → ∀ α, ZMod (h α ^ 2)) : product_finite_type → ∀ α, ZMod (q α) :=
  fun ω α => Z ω α + (((U ω α).val : ℕ) : ZMod (q α)) - ((P * D α * (V₀ ω α).val : ℕ) : ZMod (q α))

def add_W_to_mod_DH2 (h D : ι → ℕ) (divisibility_witness : product_finite_type → ∀ α, ZMod (D α * h α ^ 2)) (W : product_finite_type → ∀ α, ZMod (h α * D α)) :
    product_finite_type → ∀ α, ZMod (D α * h α ^ 2) :=
  fun ω α => divisibility_witness ω α + (((W ω α).val : ℕ) : ZMod (D α * h α ^ 2))

theorem mul_add_lt_mul_mixed_radix_combining_and_crt {m D a b : ℕ} (ha : a < m) (hb : b < D) : a * D + b < D * m := by
  calc a * D + b < a * D + D := by omega
    _ = (a + 1) * D := by ring
    _ ≤ m * D := Nat.mul_le_mul_right _ ha
    _ = D * m := mul_comm _ _

theorem nat_div_mod_unique {D a a' b b' : ℕ} (hb : b < D) (hb' : b' < D) (h : a * D + b = a' * D + b') :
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
  obtain ⟨h1, h2⟩ := nat_div_mod_unique (ZMod.val_lt b) (ZMod.val_lt b') h'
  exact ⟨ZMod.val_injective _ h1, ZMod.val_injective _ h2⟩

theorem zmod_crt_decomp_mD {m D : ℕ} [NeZero m] [NeZero D] {a a' : ZMod m} {b b' : ZMod D}
    (h : (((a.val * D + b.val : ℕ)) : ZMod (m * D)) = (((a'.val * D + b'.val : ℕ)) : ZMod (m * D))) :
    a = a' ∧ b = b' := by
  have h' := congrArg ZMod.val h
  rw [val_cast_ZMod_mD, val_cast_ZMod_mD] at h'
  obtain ⟨h1, h2⟩ := nat_div_mod_unique (ZMod.val_lt b) (ZMod.val_lt b') h'
  exact ⟨ZMod.val_injective _ h1, ZMod.val_injective _ h2⟩

omit [Fintype ι] [DecidableEq ι] in
theorem lift_val_eq_mul_add (h D : ι → ℕ) [∀ α, NeZero (h α)] [∀ α, NeZero (D α)] (V₀ : product_finite_type → ∀ α, ZMod (h α ^ 2))
    (Y₀ : product_finite_type → ∀ α, ZMod (D α)) (ω : product_finite_type) (α : ι) :
    (combine_V0_Y0_mod_DH2 h D V₀ Y₀ ω α).val = (V₀ ω α).val * D α + (Y₀ ω α).val :=
  val_cast_ZMod_DM _ _

end mixed_radix_combining_and_crt

open mixed_radix_combining_and_crt in
theorem existence_of_Y_zero_main {ι : Type} [Fintype ι] [DecidableEq ι] (q exponent_bound h D v : ι → ℕ) [∀ α, NeZero (q α)]
    [∀ α, NeZero (exponent_bound α)] [∀ α, NeZero (h α)] [∀ α, NeZero (D α)] [∀ α, NeZero (v α)] (P : ℕ)
    (X : product_finite_type → ∀ α, ZMod (q α)) (Rx : product_finite_type → ∀ α, Fin (v α)) (U : product_finite_type → ∀ α, ZMod (exponent_bound α))
    (V₀ : product_finite_type → ∀ α, ZMod (h α ^ 2)) (H : product_finite_type → ∀ α, ZMod (h α)) (L : product_finite_type → ∀ α, ZMod (D α))
    (hU : uniform_random_variable (shifted_pair (shifted_pair X Rx) (shifted_pair U (shifted_pair V₀ (shifted_pair H L))))) :
    ∃ Y₀ : product_finite_type → ∀ α, ZMod (D α),
      uniform_random_variable (shifted_pair (shifted_pair X Rx) (shifted_pair (shifted_pair U (shifted_pair V₀ (shifted_pair H L))) Y₀)) ∧
      uniform_random_variable (shifted_pair (adjust_X_mod_q q exponent_bound h D P X U (combine_V0_Y0_mod_DH2 h D V₀ Y₀)) (shifted_pair (shifted_pair U (shifted_pair V₀ (shifted_pair H L))) Y₀)) ∧
      uniform_random_variable (shifted_pair (adjust_X_mod_q q exponent_bound h D P X U (combine_V0_Y0_mod_DH2 h D V₀ Y₀))
        (shifted_pair U (shifted_pair (combine_V0_Y0_mod_DH2 h D V₀ Y₀) (combine_H_L_Y0_mod_HD h D H L Y₀)))) ∧
      measurable_wrt U (shifted_pair U (shifted_pair V₀ (shifted_pair H L))) ∧
      measurable_wrt (combine_V0_Y0_mod_DH2 h D V₀ Y₀) (shifted_pair (shifted_pair U (shifted_pair V₀ (shifted_pair H L))) Y₀) ∧
      measurable_wrt (combine_H_L_Y0_mod_HD h D H L Y₀) (shifted_pair (shifted_pair U (shifted_pair V₀ (shifted_pair H L))) Y₀) ∧
      (∀ ω α, X ω α = adjust_X_mod_q q exponent_bound h D P X U (combine_V0_Y0_mod_DH2 h D V₀ Y₀) ω α + (((U ω α).val : ℕ) : ZMod (q α)) -
        ((P * (combine_V0_Y0_mod_DH2 h D V₀ Y₀ ω α).val : ℕ) : ZMod (q α))) ∧
      (∀ ω α, X ω α = adjust_Z_mod_q q exponent_bound h D P (adjust_X_mod_q q exponent_bound h D P X U (combine_V0_Y0_mod_DH2 h D V₀ Y₀)) U V₀ ω α -
        ((P * (Y₀ ω α).val : ℕ) : ZMod (q α))) ∧
      uniform_random_variable (shifted_pair (fun ω α => ((adjust_Z_mod_q q exponent_bound h D P (adjust_X_mod_q q exponent_bound h D P X U (combine_V0_Y0_mod_DH2 h D V₀ Y₀)) U V₀ ω α,
        Y₀ ω α), Rx ω α)) (shifted_pair U (shifted_pair V₀ (shifted_pair H L)))) ∧
      ∃ σ : equiv_relabeling_as_monodromy_matrix, loc_action σ (adjust_X_mod_q q exponent_bound h D P X U (combine_V0_Y0_mod_DH2 h D V₀ Y₀)) = adjust_X_mod_q q exponent_bound h D P X U (combine_V0_Y0_mod_DH2 h D V₀ Y₀) ∧
        loc_action σ U = U ∧ loc_action σ (combine_H_L_Y0_mod_HD h D H L Y₀) = combine_H_L_Y0_mod_HD h D H L Y₀ ∧
        loc_action σ (combine_V0_Y0_mod_DH2 h D V₀ Y₀) = add_W_to_mod_DH2 h D (combine_V0_Y0_mod_DH2 h D V₀ Y₀) (combine_H_L_Y0_mod_HD h D H L Y₀) := by
  open entropy_decomposition_determinant.probabilistic_independence_bounds.independent_family_measure in
  set G := shifted_pair U (shifted_pair V₀ (shifted_pair H L)) with hG
  obtain ⟨Y₀, h_indep_19, iY⟩ := exists_independent_rename (∀ α, ZMod (D α)) hU.1
  have pi_pow_mem_A : uniform_random_variable (shifted_pair (shifted_pair (shifted_pair X Rx) G) Y₀) := indep_pair_iff_probabilistic_independence_bounds_3.mpr ⟨hU, h_indep_19, iY.symm⟩
  have u1 : uniform_random_variable (shifted_pair (shifted_pair X Rx) (shifted_pair G Y₀)) := indep_equiv_map pi_pow_mem_A (Equiv.prodAssoc _ _ _)
  obtain ⟨h_prob_indep_5, h_prob_indep_bound_9, h_indep_pair_6⟩ := indep_pair_iff_probabilistic_independence_bounds_3.mp u1
  have prob_indep_bound_2 : uniform_random_variable X := indep_fst h_prob_indep_5
  have iX : Indep X (shifted_pair G Y₀) := h_indep_pair_6.mono (indep_left X Rx) (indep_self _)
  set divisibility_witness := combine_V0_Y0_mod_DH2 h D V₀ Y₀ with h_aeval_eq_y
  set Z := adjust_X_mod_q q exponent_bound h D P X U divisibility_witness with one_point_weighted_sum_probabilistic_independence_bounds
  set W := combine_H_L_Y0_mod_HD h D H L Y₀ with hW
  let c : ((∀ α, ZMod (exponent_bound α)) × ((∀ α, ZMod (h α ^ 2)) × ((∀ α, ZMod (h α)) × (∀ α, ZMod (D α))))) ×
      (∀ α, ZMod (D α)) → ∀ α, ZMod (q α) := fun gy α =>
    ((P * ((((gy.1.2.1 α).val * D α + (gy.2 α).val : ℕ) : ZMod (D α * h α ^ 2))).val : ℕ) : ZMod (q α)) -
      (((gy.1.1 α).val : ℕ) : ZMod (q α))
  obtain ⟨h_upper_unipotent_3, h_upper_unipotent_6⟩ := Indep.rel_update prob_indep_bound_2 iX (fun gy => Equiv.addRight (c gy))
  have eZ : (fun ω => Equiv.addRight (c (shifted_pair G Y₀ ω)) (X ω)) = Z := by
    funext ω α
    simp only [Equiv.coe_addRight, Pi.add_apply, c, one_point_weighted_sum_probabilistic_independence_bounds, adjust_X_mod_q, h_aeval_eq_y, combine_V0_Y0_mod_DH2, hG, shifted_pair]
    abel
  rw [eZ] at h_upper_unipotent_3 h_upper_unipotent_6
  have primrec_snd_unpair : uniform_random_variable (shifted_pair Z (shifted_pair G Y₀)) := indep_pair_iff_probabilistic_independence_bounds_3.mpr ⟨h_upper_unipotent_3, h_prob_indep_bound_9, h_upper_unipotent_6⟩
  let swap_first_second_components : (∀ α, ZMod (q α)) × (((∀ α, ZMod (exponent_bound α)) × ((∀ α, ZMod (h α ^ 2)) × ((∀ α, ZMod (h α)) ×
      (∀ α, ZMod (D α))))) × (∀ α, ZMod (D α))) →
      (∀ α, ZMod (q α)) × ((∀ α, ZMod (exponent_bound α)) × ((∀ α, ZMod (D α * h α ^ 2)) × (∀ α, ZMod (h α * D α)))) :=
    fun p => (p.1, (p.2.1.1, (fun α => (((p.2.1.2.1 α).val * D α + (p.2.2 α).val : ℕ) : ZMod (D α * h α ^ 2)),
      fun α => (((p.2.1.2.2.1 α).val * D α + (p.2.1.2.2.2 α).val : ℕ) : ZMod (h α * D α)) -
        (((p.2.2 α).val : ℕ) : ZMod (h α * D α)))))
  have sum_elim_reassoc_injective : Function.Injective swap_first_second_components := by
    rintro ⟨z, ⟨u, v, hh, l⟩, y⟩ ⟨z', ⟨u', v', hh', l'⟩, y'⟩ e
    simp only [swap_first_second_components, Prod.mk.injEq] at e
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
  have h_bijective : Function.Bijective swap_first_second_components := (Fintype.bijective_iff_injective_and_card swap_first_second_components).mpr ⟨sum_elim_reassoc_injective, by
    simp only [Fintype.card_prod, Fintype.card_pi, ZMod.card, Finset.prod_mul_distrib, Finset.prod_pow]; ring⟩
  have witt_vector_generator_root_height_bounds_3_2 : uniform_random_variable (shifted_pair Z (shifted_pair U (shifted_pair divisibility_witness W))) := primrec_snd_unpair.comp (equiv_is_valid (Equiv.ofBijective swap_first_second_components h_bijective))
  have h_x_eq_z_mod : ∀ ω α, X ω α = Z ω α + (((U ω α).val : ℕ) : ZMod (q α)) - ((P * (divisibility_witness ω α).val : ℕ) : ZMod (q α)) := by
    intro ω α
    simp only [one_point_weighted_sum_probabilistic_independence_bounds, adjust_X_mod_q]
    abel
  have x_eq_adjustment : ∀ ω α, X ω α = adjust_Z_mod_q q exponent_bound h D P Z U V₀ ω α - ((P * (Y₀ ω α).val : ℕ) : ZMod (q α)) := by
    intro ω α
    have boolean_component_weight : (divisibility_witness ω α).val = (V₀ ω α).val * D α + (Y₀ ω α).val := lift_val_eq_mul_add h D V₀ Y₀ ω α
    simp only [adjust_Z_mod_q, one_point_weighted_sum_probabilistic_independence_bounds, adjust_X_mod_q]
    rw [boolean_component_weight]
    push_cast
    ring
  let g_satisfies_property_9 : ((∀ α, ZMod (q α)) × (∀ α, Fin (v α))) × (((∀ α, ZMod (exponent_bound α)) × ((∀ α, ZMod (h α ^ 2)) ×
      ((∀ α, ZMod (h α)) × (∀ α, ZMod (D α))))) × (∀ α, ZMod (D α))) →
      (∀ α, (ZMod (q α) × ZMod (D α)) × Fin (v α)) ×
      ((∀ α, ZMod (exponent_bound α)) × ((∀ α, ZMod (h α ^ 2)) × ((∀ α, ZMod (h α)) × (∀ α, ZMod (D α))))) :=
    fun p => (fun α => ((p.1.1 α + ((P * (p.2.2 α).val : ℕ) : ZMod (q α)), p.2.2 α), p.1.2 α), p.2.1)
  have h_injective_5 : Function.Injective g_satisfies_property_9 := by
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
  have h_bijective_property : Function.Bijective g_satisfies_property_9 := (Fintype.bijective_iff_injective_and_card g_satisfies_property_9).mpr ⟨h_injective_5, by
    simp only [Fintype.card_prod, Fintype.card_pi, ZMod.card, Fintype.card_fin, Finset.prod_mul_distrib]; ring⟩
  have h_nonneg_product_44 := u1.comp (equiv_is_valid (Equiv.ofBijective g_satisfies_property_9 h_bijective_property))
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
  have h_congr_eval : uniform_random_variable (shifted_pair divisibility_witness (shifted_pair Z (shifted_pair U W))) := indep_equiv_map witt_vector_generator_root_height_bounds_3_2 frame_e1_minus_e0_nonzero_frame_lambda_nonzero_and_j_invariant
  obtain ⟨h_indep_pair_10, -, gamma2_upper_bound_by_two_pow_I2⟩ := indep_pair_iff_probabilistic_independence_bounds_3.mp h_congr_eval
  obtain ⟨σ, hσ1, hσ2⟩ := exists_adjusted_element h_indep_pair_10 gamma2_upper_bound_by_two_pow_I2
    (fun x_elem => Equiv.addRight (fun α => (((x_elem.2.2 α).val : ℕ) : ZMod (D α * h α ^ 2))))
  refine ⟨Y₀, u1, primrec_snd_unpair, witt_vector_generator_root_height_bounds_3_2, indep_left U _, ?_, ?_, h_x_eq_z_mod, x_eq_adjustment, ?_, σ, ?_, ?_, ?_, ?_⟩
  · exact loc_composed_measurable (shifted_pair G Y₀)
      (fun gy α => (((gy.1.2.1 α).val * D α + (gy.2 α).val : ℕ) : ZMod (D α * h α ^ 2)))
  · exact loc_composed_measurable (shifted_pair G Y₀)
      (fun gy α => (((gy.1.2.2.1 α).val * D α + (gy.1.2.2.2 α).val : ℕ) : ZMod (h α * D α)) -
        (((gy.2 α).val : ℕ) : ZMod (h α * D α)))
  · rw [bilinear_vanishing_main_implication]
    exact h_nonneg_product_44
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
