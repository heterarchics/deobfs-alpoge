module

public import Proofs.newform_cusp_height_bounds

@[expose] public section

namespace valuation_height_bounds_4

open UpperHalfPlane CongruenceSubgroup Complex
open scoped MatrixGroups ModularForm

private lemma cusp_form_qparam_hasSum {M : ℕ} (f : CuspForm (Gamma0 M) 2) (a : ℕ → ℤ) (hf : coeffs_match_qexpansion f a)
    (τ : ℍ) : HasSum (fun n : ℕ ↦ (a n : ℂ) * Function.Periodic.qParam 1 τ ^ n) (f τ) := by
  have h1 : (1 : ℝ) ∈ (Gamma0 M : Subgroup (GL (Fin 2) ℝ)).strictPeriods := by simp
  have : Fact (IsCusp OnePoint.infty (Gamma0 M : Subgroup (GL (Fin 2) ℝ))) :=
    ⟨Subgroup.isCusp_of_mem_strictPeriods one_pos h1⟩
  have hs := ModularForm.hasSum_qExpansion (f := f) one_pos h1 τ
  convert hs using 3 with n
  exact (hf n).symm

private noncomputable def upper_half_plane_translate_shift (p : ℕ) (hp : 0 < p) (τ : ℍ) (j : ℕ) : ℍ :=
  UpperHalfPlane.mk ((τ + j) / p) (by
    have : (((τ : ℂ) + j) / p).im = τ.im / p := by simp [Complex.div_natCast_im]
    rw [this]; exact div_pos τ.im_pos (by exact_mod_cast hp))

private noncomputable def teichmuller_scaling (p : ℕ) (hp : 0 < p) (τ : ℍ) : ℍ :=
  UpperHalfPlane.mk (p * τ) (by
    have : ((p : ℂ) * τ).im = p * τ.im := by simp
    rw [this]; exact mul_pos (by exact_mod_cast hp) τ.im_pos)

private lemma qparam_shift_decomposition (p : ℕ) (hp : 0 < p) (τ : ℍ) (j n : ℕ) :
    Function.Periodic.qParam 1 (upper_half_plane_translate_shift p hp τ j) ^ n =
      Function.Periodic.qParam p τ ^ n * (cexp (2 * Real.pi * Complex.I / p) ^ n) ^ j := by
  simp only [Function.Periodic.qParam, upper_half_plane_translate_shift, coe_mk, ← Complex.exp_nat_mul, ← Complex.exp_add]
  congr 1
  push_cast
  field_simp

private lemma qparam_p_m_to_qparam_1_m (p : ℕ) (hp : 0 < p) (τ : ℍ) (m : ℕ) :
    Function.Periodic.qParam p τ ^ (p * m) = Function.Periodic.qParam 1 τ ^ m := by
  have hp' : (p : ℂ) ≠ 0 := by exact_mod_cast hp.ne'
  simp only [Function.Periodic.qParam, ← Complex.exp_nat_mul]
  congr 1
  push_cast
  field_simp

private lemma qparam_shift_power_identity (p : ℕ) (hp : 0 < p) (τ : ℍ) (k : ℕ) :
    Function.Periodic.qParam 1 (teichmuller_scaling p hp τ) ^ k = Function.Periodic.qParam 1 τ ^ (p * k) := by
  simp only [Function.Periodic.qParam, teichmuller_scaling, coe_mk, ← Complex.exp_nat_mul]
  congr 1
  push_cast
  ring

private lemma geometric_sum_root_of_unity (p : ℕ) (hp : 0 < p) (n : ℕ) :
    ∑ j ∈ Finset.range p, (cexp (2 * Real.pi * Complex.I / p) ^ n) ^ j =
      if p ∣ n then (p : ℂ) else 0 := by
  have hζ := Complex.isPrimitiveRoot_exp p hp.ne'
  split_ifs with h
  · rw [(hζ.pow_eq_one_iff_dvd n).mpr h]
    simp
  · have h1 : cexp (2 * Real.pi * Complex.I / p) ^ n ≠ 1 :=
      fun h' ↦ h ((hζ.pow_eq_one_iff_dvd n).mp h')
    rw [geom_sum_eq h1, ← pow_mul, mul_comm n p, pow_mul, hζ.pow_eq_one, one_pow, sub_self,
      zero_div]

private lemma multiplication_by_p_injective (p : ℕ) (hp : 0 < p) :
    Function.Injective (fun m : ℕ ↦ p * m) :=
  fun _ _ h ↦ Nat.eq_of_mul_eq_mul_left hp h

private lemma if_div_outside_range_zero (p : ℕ) (F : ℕ → ℂ) (x : ℕ)
    (hx : x ∉ Set.range (fun m : ℕ ↦ p * m)) :
    (if p ∣ x then F x else 0) = 0 := by
  rw [ite_eq_right_iff]
  rintro ⟨c, rfl⟩
  exact absurd ⟨c, rfl⟩ hx

private lemma hasSum_p_coefficients_shifted {M p : ℕ} (hp : 0 < p) (f : CuspForm (Gamma0 M) 2) (a : ℕ → ℤ)
    (hf : coeffs_match_qexpansion f a) (τ : ℍ) :
    HasSum (fun m : ℕ ↦ (p : ℂ) * a (p * m) * Function.Periodic.qParam 1 τ ^ m)
      (∑ j ∈ Finset.range p, f (upper_half_plane_translate_shift p hp τ j)) := by
  have hj : ∀ j ∈ Finset.range p, HasSum (fun n : ℕ ↦ (a n : ℂ) *
      (Function.Periodic.qParam p τ ^ n * (cexp (2 * Real.pi * Complex.I / p) ^ n) ^ j))
      (f (upper_half_plane_translate_shift p hp τ j)) := fun j _ ↦ by
    simpa [qparam_shift_decomposition] using cusp_form_qparam_hasSum f a hf (upper_half_plane_translate_shift p hp τ j)
  have hF : HasSum (fun n : ℕ ↦ if p ∣ n then (p : ℂ) * a n * Function.Periodic.qParam p τ ^ n
      else 0) (∑ j ∈ Finset.range p, f (upper_half_plane_translate_shift p hp τ j)) := by
    convert hasSum_sum hj using 1
    funext n
    rw [← Finset.mul_sum, ← Finset.mul_sum, geometric_sum_root_of_unity p hp n]
    split_ifs <;> ring
  rw [← (multiplication_by_p_injective p hp).hasSum_iff (if_div_outside_range_zero p _)] at hF
  convert hF using 1
  funext m
  simp [qparam_p_m_to_qparam_1_m p hp]

private lemma hasSum_divisible_coefficients_shift {M p : ℕ} (hp : 0 < p) (f : CuspForm (Gamma0 M) 2) (a : ℕ → ℤ)
    (hf : coeffs_match_qexpansion f a) (τ : ℍ) :
    HasSum (fun m : ℕ ↦ if p ∣ m then (a (m / p) : ℂ) * Function.Periodic.qParam 1 τ ^ m else 0)
      (f (teichmuller_scaling p hp τ)) := by
  rw [← (multiplication_by_p_injective p hp).hasSum_iff (if_div_outside_range_zero p _)]
  convert cusp_form_qparam_hasSum f a hf (teichmuller_scaling p hp τ) using 1
  funext k
  simp [qparam_shift_power_identity, Nat.mul_div_cancel_left k hp]

private lemma sum_shifts_recurrence_formula {M p : ℕ} (hp : 0 < p) (f : CuspForm (Gamma0 M) 2) (a : ℕ → ℤ)
    (hf : coeffs_match_qexpansion f a) (e : ℤ)
    (hrec : ∀ n, a (p * n) = e * a n - if p ∣ n then p * a (n / p) else 0) (τ : ℍ) :
    ∑ j ∈ Finset.range p, f (upper_half_plane_translate_shift p hp τ j) =
      p * (e * f τ - p * f (teichmuller_scaling p hp τ)) := by
  have h2 := (((cusp_form_qparam_hasSum f a hf τ).mul_left (e : ℂ)).sub
    ((hasSum_divisible_coefficients_shift hp f a hf τ).mul_left (p : ℂ))).mul_left (p : ℂ)
  refine (hasSum_p_coefficients_shifted hp f a hf τ).unique ?_
  convert h2 using 1
  funext m
  rw [hrec m]
  split_ifs <;> push_cast <;> ring

private lemma denom_of_U_matrix (N : ℕ) (τ : ℍ) :
    denom (lower_unipotent_matrix_valuation_height_bounds_5_3 N) τ = (N : ℂ) * τ + 1 := by
  rw [ModularGroup.denom_apply]
  simp [lower_unipotent_matrix_valuation_height_bounds_5_3]

private lemma U_matrix_in_Gamma0 (N : ℕ) : lower_unipotent_matrix_valuation_height_bounds_5_3 N ∈ Gamma0 N := by
  rw [Gamma0_mem]
  simp [lower_unipotent_matrix_valuation_height_bounds_5_3]

private lemma cusp_form_U_action_shift {p K : ℕ} (hp : 0 < p) (f : CuspForm (Gamma0 (p * K)) 2) (τ : ℍ)
    (j r : ℕ) (δ : SL(2, ℤ)) (hδ : δ ∈ Gamma0 (p * K))
    (h_matrix_def : !![1, (j : ℤ); 0, (p : ℤ) ^ 1] * (lower_unipotent_matrix_valuation_height_bounds_5_3 (p * K) : Matrix (Fin 2) (Fin 2) ℤ) =
      (δ : Matrix (Fin 2) (Fin 2) ℤ) * !![1, (r : ℤ); 0, (p : ℤ) ^ 1]) :
    f (upper_half_plane_translate_shift p hp (lower_unipotent_matrix_valuation_height_bounds_5_3 (p * K) • τ) j) =
      (((p * K : ℕ) : ℂ) * τ + 1) ^ 2 * f (upper_half_plane_translate_shift p hp τ r) := by
  have block_matrix_product_first_entry := congrFun (congrFun h_matrix_def 0) 0
  have h_upper_unipotent_apply := congrFun (congrFun h_matrix_def 0) 1
  have frame_e1_minus_e0_nonzero_frame_lambda_nonzero_and_j_invariant := congrFun (congrFun h_matrix_def 1) 0
  have h_block_one := congrFun (congrFun h_matrix_def 1) 1
  simp [lower_unipotent_matrix_valuation_height_bounds_5_3, Matrix.mul_apply, Fin.sum_univ_two] at block_matrix_product_first_entry h_upper_unipotent_apply frame_e1_minus_e0_nonzero_frame_lambda_nonzero_and_j_invariant h_block_one
  have hp' : (p : ℂ) ≠ 0 := by exact_mod_cast hp.ne'
  have hc : (((p * K : ℕ) : ℂ) * τ + 1) ≠ 0 := by
    rw [← denom_of_U_matrix]; exact denom_ne_zero _ _
  have hden : ((δ 1 0 : ℤ) : ℂ) * ((τ + r) / p) + ((δ 1 1 : ℤ) : ℂ) =
      ((p * K : ℕ) : ℂ) * τ + 1 := by
    field_simp
    have h_second_4 : ((δ 1 0 : ℤ) : ℂ) = p * (p * K) := by exact_mod_cast frame_e1_minus_e0_nonzero_frame_lambda_nonzero_and_j_invariant.symm
    have h_second_5 : (p : ℂ) = (δ 1 0 : ℤ) * r + (δ 1 1 : ℤ) * p := by exact_mod_cast h_block_one
    push_cast
    linear_combination τ * h_second_4 - h_second_5
  have h_entry_relations : ((δ 0 0 : ℤ) : ℂ) = 1 + j * (p * K) := by exact_mod_cast block_matrix_product_first_entry.symm
  have h_second_apply : (j : ℂ) = (δ 0 0 : ℤ) * r + (δ 0 1 : ℤ) * p := by exact_mod_cast h_upper_unipotent_apply
  have boolean_component_weight : ((lower_unipotent_matrix_valuation_height_bounds_5_3 (p * K) • τ : ℍ) : ℂ) = τ / (((p * K : ℕ) : ℂ) * τ + 1) := by
    rw [coe_specialLinearGroup_apply]
    simp [lower_unipotent_matrix_valuation_height_bounds_5_3]
  have existence_special_eigenvector : δ • upper_half_plane_translate_shift p hp τ r = upper_half_plane_translate_shift p hp (lower_unipotent_matrix_valuation_height_bounds_5_3 (p * K) • τ) j := by
    ext
    rw [coe_specialLinearGroup_apply]
    simp only [upper_half_plane_translate_shift, coe_mk, boolean_component_weight]
    simp only [algebraMap_int_eq, eq_intCast, Complex.ofReal_intCast]
    rw [hden]
    push_cast at hc ⊢
    field_simp
    have norm_inv_two_complex_le_one : (τ : ℂ) * p * K + 1 ≠ 0 := by convert hc using 1; ring
    rw [div_add' _ _ _ norm_inv_two_complex_le_one, div_left_inj' norm_inv_two_complex_le_one]
    linear_combination τ * h_entry_relations - h_second_apply
  rw [← existence_special_eigenvector, SlashInvariantForm.slash_action_eqn_SL'' f hδ, ModularGroup.denom_apply]
  simp only [upper_half_plane_translate_shift, coe_mk]
  rw [hden]
  norm_cast

private lemma sum_shifts_U_action {p K : ℕ} (hp : p.Prime) (f : CuspForm (Gamma0 (p * K)) 2)
    (hU : gamma0_conjugation_mod_pk) (τ : ℍ) :
    ∑ j ∈ Finset.range p, f (upper_half_plane_translate_shift p hp.pos (lower_unipotent_matrix_valuation_height_bounds_5_3 (p * K) • τ) j) =
      (((p * K : ℕ) : ℂ) * τ + 1) ^ 2 * ∑ j ∈ Finset.range p, f (upper_half_plane_translate_shift p hp.pos τ j) := by
  obtain ⟨ρ, δ, hδ⟩ :=
    hU (p * K) p 1 hp (dvd_mul_right p K) (lower_unipotent_matrix_valuation_height_bounds_5_3 (p * K)) (U_matrix_in_Gamma0 _)
  have delta_in_ideal : ∀ i, δ i ∈ Gamma0 (p * K) := fun i ↦ by
    simpa using mul_mem (Gamma1_in_Gamma0 _ (hδ i).1) (U_matrix_in_Gamma0 (p * K))
  have hr : Finset.range p = Finset.range (p ^ 1) := by rw [pow_one]
  rw [Finset.mul_sum, hr, Finset.sum_range, Finset.sum_range,
    ← Equiv.sum_comp ρ (fun i ↦ (((p * K : ℕ) : ℂ) * τ + 1) ^ 2 * f (upper_half_plane_translate_shift p hp.pos τ i))]
  exact Finset.sum_congr rfl fun i _ ↦ cusp_form_U_action_shift hp.pos f τ i (ρ i) (δ i) (delta_in_ideal i) (hδ i).2

private lemma shift_U_action_scaling {p K : ℕ} (hp : p.Prime) (f : CuspForm (Gamma0 (p * K)) 2)
    (a : ℕ → ℤ) (hf : coeffs_match_qexpansion f a) (e : ℤ)
    (hrec : ∀ n, a (p * n) = e * a n - if p ∣ n then p * a (n / p) else 0) (hU : gamma0_conjugation_mod_pk)
    (τ : ℍ) :
    f (teichmuller_scaling p hp.pos (lower_unipotent_matrix_valuation_height_bounds_5_3 (p * K) • τ)) =
      (((p * K : ℕ) : ℂ) * τ + 1) ^ 2 * f (teichmuller_scaling p hp.pos τ) := by
  have weighted_finsupp_sum_def := sum_shifts_recurrence_formula hp.pos f a hf e hrec (lower_unipotent_matrix_valuation_height_bounds_5_3 (p * K) • τ)
  have E2 := sum_shifts_recurrence_formula hp.pos f a hf e hrec τ
  have lie_adjugation_intertwining := sum_shifts_U_action hp f hU τ
  have weight_decomposition_proximity : f (lower_unipotent_matrix_valuation_height_bounds_5_3 (p * K) • τ) = (((p * K : ℕ) : ℂ) * τ + 1) ^ 2 * f τ := by
    rw [SlashInvariantForm.slash_action_eqn_SL'' f (U_matrix_in_Gamma0 _), denom_of_U_matrix]
    norm_cast
  have hp2 : (p : ℂ) ^ 2 ≠ 0 := pow_ne_zero 2 (by exact_mod_cast hp.ne_zero)
  apply mul_left_cancel₀ hp2
  linear_combination weighted_finsupp_sum_def - lie_adjugation_intertwining - (((p * K : ℕ) : ℂ) * τ + 1) ^ 2 * E2 + (p : ℂ) * e * weight_decomposition_proximity

private lemma cusp_form_divisible_by_U_K {p K : ℕ} (hp : p.Prime) (f : CuspForm (Gamma0 (p * K)) 2)
    (a : ℕ → ℤ) (hf : coeffs_match_qexpansion f a) (e : ℤ)
    (hrec : ∀ n, a (p * n) = e * a n - if p ∣ n then p * a (n / p) else 0) (hU : gamma0_conjugation_mod_pk) :
    (f : ℍ → ℂ) ∣[(2 : ℤ)] lower_unipotent_matrix_valuation_height_bounds_5_3 K = f := by
  funext σ
  have hp' : (p : ℂ) ≠ 0 := by exact_mod_cast hp.ne_zero
  have hd := denom_ne_zero (lower_unipotent_matrix_valuation_height_bounds_5_3 K) σ
  rw [denom_of_U_matrix] at hd
  have h1 : teichmuller_scaling p hp.pos (lower_unipotent_matrix_valuation_height_bounds_5_3 (p * K) • upper_half_plane_translate_shift p hp.pos σ 0) = lower_unipotent_matrix_valuation_height_bounds_5_3 K • σ := by
    ext
    simp only [teichmuller_scaling, upper_half_plane_translate_shift, coe_mk, coe_specialLinearGroup_apply]
    simp [lower_unipotent_matrix_valuation_height_bounds_5_3]
    field_simp
  have h2 : teichmuller_scaling p hp.pos (upper_half_plane_translate_shift p hp.pos σ 0) = σ := by
    ext
    simp only [teichmuller_scaling, upper_half_plane_translate_shift, coe_mk]
    field_simp
    simp
  have h3 : ((p * K : ℕ) : ℂ) * (upper_half_plane_translate_shift p hp.pos σ 0 : ℂ) + 1 = (K : ℂ) * σ + 1 := by
    simp only [upper_half_plane_translate_shift, coe_mk]
    push_cast
    field_simp
    simp
  have h := shift_U_action_scaling hp f a hf e hrec hU (upper_half_plane_translate_shift p hp.pos σ 0)
  rw [h1, h2, h3] at h
  rw [ModularForm.SL_slash_apply, h, denom_of_U_matrix, zpow_neg, zpow_two]
  field_simp

theorem hecke_property_main_theorem : hecke_property_implication := by
  intro h_transfer_2 h_degree_bound_11 hU a M p e hp hL hrec h_mem_filter_snd
  obtain ⟨K, rfl⟩ := h_mem_filter_snd
  obtain ⟨hM1, ⟨f, hf⟩, exists_orthogonal_nilpotent_element⟩ := hL
  have hK : 1 ≤ K := Nat.pos_of_ne_zero (by rintro rfl; simp at hM1)
  apply exists_orthogonal_nilpotent_element p hp (dvd_mul_right p K)
  rw [Nat.mul_div_cancel_left K hp.pos]
  refine h_transfer_2 (p * K) K f a hM1 hK hf ?_
  let S : Subgroup SL(2, ℤ) :=
    { carrier := {γ | (f : ℍ → ℂ) ∣[(2 : ℤ)] γ = f}
      one_mem' := SlashAction.slash_one _ _
      mul_mem' := fun {x y} hx hy ↦ by
        rw [Set.mem_ofPred_eq, SlashAction.slash_mul, hx, hy]
      inv_mem' := fun {x} hx ↦ by
        rw [Set.mem_ofPred_eq]
        conv_lhs => rw [← hx, ← SlashAction.slash_mul, mul_inv_cancel, SlashAction.slash_one] }
  have h0 : Gamma0 (p * K) ≤ S := fun γ hγ ↦ by
    show (f : ℍ → ℂ) ∣[(2 : ℤ)] γ = f
    rw [ModularForm.SL_slash]
    exact SlashInvariantForm.slash_action_eqn f _ (Subgroup.mem_map_of_mem _ hγ)
  have boolean_component_weight : lower_unipotent_matrix_valuation_height_bounds_5_3 K ∈ S := cusp_form_divisible_by_U_K hp f a hf e hrec hU
  have hle := sup_le h0 ((Subgroup.zpowers_le (H := S)).mpr boolean_component_weight)
  rw [h_degree_bound_11 K p hp] at hle
  exact fun γ hγ ↦ hle hγ

end valuation_height_bounds_4
