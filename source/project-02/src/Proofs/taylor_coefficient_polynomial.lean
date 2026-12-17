import Proofs.valuation_deriv_axioms

namespace bounded_height_framework.reduced_basis_valuation.lattice_reduction_core

open scoped Classical

namespace taylor_coefficients

variable {k F : Type} [Field k] [Field F] [Algebra k F] [alg_closed_char_zero_with_transcendental_ext k F]

theorem taylor_coeff_beyond_degree_is_zero (P : valuation_subring_data_reduced_basis_valuation k F) (z : F) {i : ℤ} {f : F} (h : i < P.to_fin_conversion f) : P.basis_enum z i f = 0 := by
  unfold valuation_subring_data_reduced_basis_valuation.basis_enum; rw [if_pos h]

theorem coeff_eq_x (P : valuation_subring_data_reduced_basis_valuation k F) (z f : F) (i : ℤ) : (P.transition_sum_vanishes z f).coeff i = P.basis_enum z i f := by
  have hb : BddBelow (Function.support fun i => P.basis_enum z i f) := by
    refine ⟨P.to_fin_conversion f, fun l hl => ?_⟩
    by_contra h
    exact hl (taylor_coeff_beyond_degree_is_zero P z (lt_of_not_ge h))
  unfold valuation_subring_data_reduced_basis_valuation.transition_sum_vanishes
  rw [dif_pos hb.isWF.isPWO]

theorem taylor_order_one_implies_nonzero (P : valuation_subring_data_reduced_basis_valuation k F) {z : F} (hz : P.to_fin_conversion z = 1) : z ≠ 0 := by
  rintro rfl; rw [P.valuation_alt_zero_maps_to_zero] at hz; exact absurd hz (by norm_num)

end taylor_coefficients

open taylor_coefficients in
theorem lattice_reduction_implies_valuation_axioms_lattice_reduction_core_2 : lattice_reduction_implies_valuation_axioms_lattice_reduction_core_3 := by
  intro hC k F _ _ _ _ X P z hz
  have hM := hC.valuation_log_index_multiplicative_height_valuation_decompositio; have hA := hC.multiplicative_to_additive_valuation; have hK := hC.trivial_on_base; have hV := hC.val_residue_approx
  obtain ⟨φ, hφ, h_phi_prop_3⟩ := hC.uniformizer_embedding_laurent_2 k F P z hz
  have hc : ∀ i f, P.basis_enum z i f = (φ f).coeff i := fun i f => by rw [hφ, coeff_eq_x]
  have z0 := taylor_order_one_implies_nonzero P hz
  have hA' : ∀ c : k, algebraMap k (LaurentSeries k) c = HahnSeries.single 0 c := fun c => by
    first
    | rw [LaurentSeries.algebraMap_apply, HahnSeries.C_apply]
    | rw [HahnSeries.algebraMap_apply, HahnSeries.C_apply]; rfl
    | simp [HahnSeries.C_apply]
  have c1 : ∀ i f g, P.basis_enum z i (f + g) = P.basis_enum z i f + P.basis_enum z i g := by
    intro i f g; simp only [hc, map_add, HahnSeries.coeff_add]
  have c2 : ∀ i (c : k) f, P.basis_enum z i (c • f) = c * P.basis_enum z i f := by
    intro i c f
    rw [hc, hc, Algebra.smul_def, map_mul, AlgHom.commutes, hA', HahnSeries.coeff_single_mul, sub_zero]
  have matrix_divisibility_implies_subspace_preservation : ∀ (i j : ℤ) f, P.basis_enum z i (z ^ j * f) = P.basis_enum z (i - j) f := by
    intro i j f
    rw [hc, hc, map_mul, map_zpow₀, h_phi_prop_3, ← RatFunc.single_zpow, HahnSeries.coeff_single_mul, one_mul]
  have four_element_fin_vector : ∀ i c, P.basis_enum z i (algebraMap k F c) = if i = 0 then c else 0 := by
    intro i c
    rw [hc, AlgHom.commutes]
    rw [hA', HahnSeries.coeff_single]
    by_cases h : i = 0 <;> simp [h]
  have shifted_cl_index : ∀ i f, P.upper_tail_sup i f ↔ ∀ l < i, P.basis_enum z l f = 0 := by
    intro i f
    by_cases hf : f = 0
    · subst hf
      simp only [P.zero_base_valuation_arithmetic_laurent_series, true_iff]
      intro l _
      rw [hc, map_zero, HahnSeries.coeff_zero]
    · rw [P.iff_le_valuation hf]
      obtain ⟨h1, h2⟩ := hC.coeff_nonvanishing k F P z f hz hf
      constructor
      · intro h l hl; exact h1 l (by omega)
      · intro h; by_contra h'; exact h2 (h _ (by omega))
  have main_classification_result : ∀ f, P.upper_tail_sup 0 f → P.val f = P.basis_enum z 0 f := by
    intro f hf
    have h1 := P.val_residue_exists hV hf
    have hg : P.upper_tail_sup 0 ((f - algebraMap k F (P.val f)) * z⁻¹) := by
      have hi : P.upper_tail_sup (-1) z⁻¹ := Or.inr (by rw [P.valuation_inv_negates hM z0, hz])
      simpa using P.field_valuation_mul hM h1 hi
    have he : f = (∑ i ∈ Finset.Ico (0 : ℤ) 1, algebraMap k F ((fun _ => P.val f) i) * z ^ i) +
        z ^ (1 : ℤ) * ((f - algebraMap k F (P.val f)) * z⁻¹) := by
      simp only [show Finset.Ico (0 : ℤ) 1 = {0} from rfl, Finset.sum_singleton, zpow_zero,
        mul_one, zpow_one]
      field_simp
      ring
    have := (hC.partial_sum_coeff_recovery k F P z f _ 0 1 _ hz hg (by norm_num) he).2 0 (by simp)
    exact this.symm
  refine ⟨c1, c2, matrix_divisibility_implies_subspace_preservation, four_element_fin_vector, shifted_cl_index, ?_, main_classification_result, ?_, ?_, ?_⟩
  · intro i f
    have hD := (X.frame_derivative_and_K_identity hK hC.exists_derivation_unit hC.derivation_scaling_value hC.frame_k_formula P hz).1
    let a : Derivation ℤ F F := node_image X (X.D z)⁻¹
    have ha : ∀ c : k, a (algebraMap k F c) = algebraMap k F ((0 : Derivation ℤ k k) c) := by
      intro c; simp [a, node_image]
    have h := (hC.h_derivation_coeff_formula k F P z a 0 hz ha).2 f i
    have h_z_prop : a z = 1 := by simp [a, node_image, hD]
    have haf : a f = X.D f / X.D z := by simp [a, node_image, div_eq_inv_mul]
    rw [haf, h_z_prop, P.height_one_valuation_one hM] at h
    rw [h]
    simp only [Derivation.zero_apply, zero_add]
    have h_step_submodule_eq : ∀ j : ℤ, P.basis_enum z j (1 : F) = if j = 0 then 1 else 0 := fun j => by
      simpa using four_element_fin_vector j 1
    simp only [h_step_submodule_eq, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_Icc]
    split_ifs with hh
    · simp
    · rw [taylor_coeff_beyond_degree_is_zero P z (show i + 1 < P.to_fin_conversion f by omega), mul_zero]
  · intro i j f g hf hg
    have hzi : ∀ m : ℤ, P.upper_tail_sup (-m) (z ^ (-m)) := fun m => Or.inr (by rw [P.valuation_int_pow_scales hM z0, hz]; ring_nf; rfl)
    have e1 : ∀ (m : ℤ) h, P.basis_enum z m h = P.basis_enum z 0 (z ^ (-m) * h) := fun m h => by
      rw [matrix_divisibility_implies_subspace_preservation]; ring_nf
    have hf' : P.upper_tail_sup 0 (z ^ (-i) * f) := by simpa using P.field_valuation_mul hM (hzi i) hf
    have hg' : P.upper_tail_sup 0 (z ^ (-j) * g) := by simpa using P.field_valuation_mul hM (hzi j) hg
    have hfg : z ^ (-(i + j)) * (f * g) = (z ^ (-i) * f) * (z ^ (-j) * g) := by
      rw [neg_add, zpow_add₀ z0]; ring
    rw [e1 (i + j), e1 i, e1 j, hfg, ← main_classification_result _ hf', ← main_classification_result _ hg', ← main_classification_result _ (by simpa using P.field_valuation_mul hM hf' hg'),
      P.valuation_val_mul hM hA hK hV hf' hg']
  · intro n i q
    obtain ⟨hD, hKP⟩ := X.frame_derivative_and_K_identity hK hC.exists_derivation_unit hC.derivation_scaling_value hC.frame_k_formula P hz
    by_cases hq : q = 0
    · subst hq; simp [P.zero_base_valuation_arithmetic_laurent_series]
    · have hq' : q / X.D z ^ n ≠ 0 := div_ne_zero hq (zpow_ne_zero _ hD)
      rw [P.iff_le_valuation hq, P.iff_le_valuation hq', P.valuation_div_subtracts hM hq (zpow_ne_zero _ hD), P.valuation_int_pow_scales hM hD, hKP]
      constructor <;> intro h <;> linarith
  · intro f
    exact hC.residue_independence k F X P P.frame_K_of_other_place z f (P.valuation_uniformizer_val hC.h_val_surjective) hz
