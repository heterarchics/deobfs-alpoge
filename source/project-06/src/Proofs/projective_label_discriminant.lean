module
public import Proofs.modular_form_fourier
import all Proofs.discriminant_infinite_product
import all Proofs.modular_form_coeff_zero
import all Proofs.modular_form_differentiability
import Proofs.modular_discriminant_transform
import Proofs.gauss_sum_series

@[expose] public section

open valuation_height_bounds_3 UpperHalfPlane Matrix Real Function.Periodic
open scoped MatrixGroups Manifold

namespace modular_forms_core.E

abbrev projective_label (p : ℕ) := Option (ZMod p)

variable {p : ℕ} [Fact p.Prime]

def projective_to_vector : projective_label p → Fin 2 → ZMod p
  | none => ![1, 0]
  | some κ => ![-κ, 1]

def vector_to_projective (v : Fin 2 → ZMod p) : projective_label p := if v 1 = 0 then none else some (-v 0 / v 1)

def matrix_act_on_label (G : mat2_zmod_p p) (l : projective_label p) : projective_label p := vector_to_projective (G *ᵥ projective_to_vector l)

noncomputable def discriminant_transform : projective_label p → ℍ → ℂ
  | none, τ => ModularForm.discriminant (ofComplex ((p : ℂ) * τ))
  | some κ, τ => ModularForm.discriminant (ofComplex (((τ : ℂ) + (κ.val : ℂ)) / p))

def label_weight (l : projective_label p) : ℕ := if l = none then p ^ 2 else 1

noncomputable def normalized_discriminant_ratio (l : projective_label p) (τ : ℍ) : ℂ :=
  (p : ℂ) ^ (if l = none then 12 else 0) * discriminant_transform l τ / ModularForm.discriminant τ

def label_to_matrix : projective_label p → mat2_zmod_p p
  | none => !![1, 0; 0, 1]
  | some κ => !![-κ, -1; 1, 0]

theorem projective_vector_nonzero (l : projective_label p) : projective_to_vector l ≠ 0 := by
  cases l with
  | none => exact fun h => by simpa [projective_to_vector] using congrFun h 0
  | some κ => exact fun h => by simpa [projective_to_vector] using congrFun h 1

@[simp] theorem projective_vector_roundtrip (l : projective_label p) : vector_to_projective (projective_to_vector l) = l := by
  cases l <;> simp [vector_to_projective, projective_to_vector]

theorem projective_scale_invariant {k : ZMod p} (hk : k ≠ 0) (v : Fin 2 → ZMod p) : vector_to_projective (k • v) = vector_to_projective v := by
  simp only [vector_to_projective, Pi.smul_apply, smul_eq_mul, mul_eq_zero, hk, false_or]
  split_ifs with h
  · rfl
  · congr 1
    field_simp

theorem nonzero_vector_is_scalar_of_projective {v : Fin 2 → ZMod p} (boolean_component_weight : v ≠ 0) : ∃ k : ZMod p, k ≠ 0 ∧ v = k • projective_to_vector (vector_to_projective v) := by
  unfold vector_to_projective
  split_ifs with h
  · refine ⟨v 0, fun h0 => boolean_component_weight ?_, ?_⟩ <;> ext i <;> fin_cases i <;> simp [projective_to_vector, *]
  · refine ⟨v 1, h, ?_⟩
    ext i
    fin_cases i
    · simp [projective_to_vector]
      field_simp
    · simp [projective_to_vector]

theorem matrix_projective_decomposition {G : mat2_zmod_p p} (hG : G.det ≠ 0) (l : projective_label p) :
    ∃ k : ZMod p, k ≠ 0 ∧ G *ᵥ projective_to_vector l = k • projective_to_vector (matrix_act_on_label G l) :=
  nonzero_vector_is_scalar_of_projective fun h => projective_vector_nonzero l (Matrix.eq_zero_of_mulVec_eq_zero hG h)

theorem matrix_action_composition (G : mat2_zmod_p p) {G' : mat2_zmod_p p} (hG : G'.det ≠ 0) (l : projective_label p) :
    matrix_act_on_label (G * G') l = matrix_act_on_label G (matrix_act_on_label G' l) := by
  obtain ⟨k, hk, e⟩ := matrix_projective_decomposition hG l
  rw [matrix_act_on_label, ← mulVec_mulVec, e, mulVec_smul, projective_scale_invariant hk]
  rfl

@[simp] theorem matrix_action_identity_eisenstein_series_modular_forms (l : projective_label p) : matrix_act_on_label 1 l = l := by simp [matrix_act_on_label]

theorem reduction_mod_p_bijective {G : mat2_zmod_p p} (hG : G.det ≠ 0) : Function.Bijective (matrix_act_on_label G) := by
  refine Finite.injective_iff_bijective.1 (Function.LeftInverse.injective (g := matrix_act_on_label G⁻¹) fun l => ?_)
  rw [← matrix_action_composition _ hG, nonsing_inv_mul _ hG.isUnit, matrix_action_identity_eisenstein_series_modular_forms]

theorem diag_scaling_action {s : ZMod p} (hs : s ≠ 0) (l : projective_label p) : matrix_act_on_label !![1, 0; 0, s⁻¹] l = l.map (s * ·) := by
  cases l <;> simp [matrix_act_on_label, vector_to_projective, projective_to_vector, hs, mul_comm]

theorem normalized_lattice_det_one (l : projective_label p) : (label_to_matrix l).det = 1 := by cases l <;> simp [label_to_matrix, det_fin_two]

theorem normalized_lattice_first_col (l : projective_label p) : (fun i => label_to_matrix l i 0) = projective_to_vector l := by
  cases l <;> ext i <;> fin_cases i <;> simp [label_to_matrix, projective_to_vector]

theorem projection_none_iff (v : Fin 2 → ZMod p) : vector_to_projective v = none ↔ v 1 = 0 := by simp [vector_to_projective]

theorem eisenstein_series_one_identity (ψ : mat2_zmod_p p) : discriminant_modular_form_valuation_height_bounds_5 1 ψ = discriminant_transform (vector_to_projective fun i => ψ i 0) := by
  funext τ
  unfold discriminant_modular_form_valuation_height_bounds_5 vector_to_projective
  split_ifs <;> first | rfl | contradiction

theorem weight_two_series_identity (ψ : mat2_zmod_p p) : level_factor ψ = label_weight (vector_to_projective fun i => ψ i 0) := by
  simp only [level_factor, label_weight, projection_none_iff]

theorem theta_series_via_eisenstein (l : projective_label p) : discriminant_transform l = discriminant_modular_form_valuation_height_bounds_5 1 (label_to_matrix l) := by
  rw [eisenstein_series_one_identity, normalized_lattice_first_col, projective_vector_roundtrip]

theorem sl2z_action_invariance_eisenstein_series_modular_forms (g : SL(2, ℤ)) (l : projective_label p) (τ : ℍ) : normalized_discriminant_ratio (matrix_act_on_label (subgroup_map p g.1) l) (g • τ) = normalized_discriminant_ratio l τ := by
  have h := modular_eta_ratio_SL2_invariant (ψ := label_to_matrix l) (by rw [normalized_lattice_det_one]; exact one_ne_zero) g τ
  have e : (fun i => (subgroup_map p g.1 * label_to_matrix l) i 0) = subgroup_map p g.1 *ᵥ projective_to_vector l := by
    rw [← normalized_lattice_first_col]; rfl
  have e1 : (subgroup_map p g.1 * label_to_matrix l) 1 0 = 0 ↔ matrix_act_on_label (subgroup_map p g.1) l = none := by
    rw [matrix_act_on_label, projection_none_iff, ← e]
  have e2 : label_to_matrix l 1 0 = 0 ↔ l = none := by cases l <;> simp [label_to_matrix]
  rw [eisenstein_series_one_identity, eisenstein_series_one_identity, e, normalized_lattice_first_col, projective_vector_roundtrip] at h
  simp only [e1, e2] at h
  exact h

omit [Fact p.Prime] in
theorem theta_series_nonzero_eisenstein_series_modular_forms (l : projective_label p) (τ : ℍ) : discriminant_transform l τ ≠ 0 := by
  cases l <;> exact ModularForm.discriminant_ne_zero _

theorem modular_form_nonzero (l : projective_label p) (τ : ℍ) : normalized_discriminant_ratio l τ ≠ 0 :=
  div_ne_zero (mul_ne_zero (pow_ne_zero _ (Nat.cast_ne_zero.2 (Fact.out : p.Prime).ne_zero)) (theta_series_nonzero_eisenstein_series_modular_forms l τ))
    (ModularForm.discriminant_ne_zero τ)

theorem theta_series_mdiff (l : projective_label p) : MDiff (discriminant_transform l) := theta_series_via_eisenstein l ▸ eisenstein_series_mdiff 1 _

theorem qexp_existence_and_galois_equivariance :
    ∃ V : projective_label p → PowerSeries (teichmuller_ring p),
      (∀ l, IsUnit (PowerSeries.constantCoeff (V l)) ∧ ∀ τ : ℍ,
        HasSum (fun n => ((PowerSeries.coeff n (V l) : teichmuller_ring p) : ℂ) * qParam p τ ^ n)
          (qParam p τ ^ ((p : ℤ) - label_weight l) * discriminant_transform l τ / ModularForm.discriminant τ)) ∧
      ∀ (σ : teichmuller_ring p ≃+* teichmuller_ring p) (s : ZMod p), s ≠ 0 →
        σ (std_add_char_instance p) = std_add_char_instance p ^ s.val → ∀ l, PowerSeries.map σ.toRingHom (V l) = V (l.map (s * ·)) := by
  obtain ⟨V, h1, h2⟩ := power_series_basis_existence (p := p)
  have d : ∀ l : projective_label p, (label_to_matrix l).det ≠ 0 := fun l => by rw [normalized_lattice_det_one]; exact one_ne_zero
  have k : ∀ l (τ : ℍ), HasSum (fun n => ((PowerSeries.coeff n (V (label_to_matrix l) 1) : teichmuller_ring p) : ℂ) * qParam p τ ^ n)
      (qParam p τ ^ ((p : ℤ) - label_weight l) * discriminant_transform l τ / ModularForm.discriminant τ) := fun l τ => by
    have := (h1 _ (d l) 1).2 τ
    rwa [eisenstein_series_one_identity, weight_two_series_identity, normalized_lattice_first_col, projective_vector_roundtrip] at this
  refine ⟨fun l => V (label_to_matrix l) 1, fun l => ⟨(h1 _ (d l) 1).1, k l⟩, fun σ s hs hσ l => ?_⟩
  rw [h2 σ s hs hσ _ (d l)]
  have e : (vector_to_projective fun i => (!![1, 0; 0, s⁻¹] * label_to_matrix l * !![1, 0; 0, s] : mat2_zmod_p p) i 0) = l.map (s * ·) := by
    cases l <;> simp [vector_to_projective, label_to_matrix, hs, mul_comm]
  have d' : (!![1, 0; 0, s⁻¹] * label_to_matrix l * !![1, 0; 0, s] : mat2_zmod_p p).det ≠ 0 := by
    rw [det_mul, det_mul, normalized_lattice_det_one]
    simp [det_fin_two_of, hs]
  ext n
  refine sub_eq_zero.1 (qparam_has_sum_zero_implies_coeff_zero_valuation_height_bounds_5_2 (h := p) (Nat.cast_pos.2 (Fact.out : p.Prime).pos)
    (d := fun n => ((PowerSeries.coeff n (V (!![1, 0; 0, s⁻¹] * label_to_matrix l * !![1, 0; 0, s]) 1) : teichmuller_ring p) : ℂ) -
      ((PowerSeries.coeff n (V (label_to_matrix (l.map (s * ·))) 1) : teichmuller_ring p) : ℂ)) (fun τ => ?_) n)
  have := ((h1 _ d' 1).2 τ).sub (k (l.map (s * ·)) τ)
  rw [eisenstein_series_one_identity, weight_two_series_identity, e, sub_self] at this
  simpa only [sub_mul] using this

theorem log_product_expansion_eisenstein_series_modular_forms (e : ℕ × ZMod p → ℤ) (w : projective_label p → ℤ) (c₀ : ℤ) (hw : ∀ l, (p : ℤ) ∣ w l)
    (he : ∀ x, e x = if (x.1 : ZMod p) + 1 = 0 ∧ x.2 = 0 then c₀ else w (vector_to_projective ![x.2, -((x.1 : ZMod p) + 1)])) (τ : ℍ) :
    Complex.exp (24 * ∑' x : ℕ × ZMod p, (e x : ℂ) * Complex.log (1 - ZMod.stdAddChar x.2 * qParam p τ ^ (x.1 + 1))) =
      (∏ l, (discriminant_transform l τ / qParam p τ ^ label_weight l) ^ w l) *
        (ModularForm.discriminant τ / qParam p τ ^ p) ^ (c₀ - ∑ l, w l) := by
  have hp0 : (0 : ℝ) < p := Nat.cast_pos.mpr (Fact.out : p.Prime).pos
  have hT : ‖qParam p (τ : ℂ)‖ < 1 := norm_qParam_lt_one hp0 τ.2
  have valuation_subring_integral_2 : qParam p (τ : ℂ) ≠ 0 := qParam_ne_zero _
  have hΔ : ModularForm.discriminant τ = qParam p (τ : ℂ) ^ p *
      (∏' n : ℕ, (1 - (qParam p (τ : ℂ) ^ p) ^ (n + 1))) ^ 24 := by
    rw [discriminant_product_formula_valuation_height_bounds_5_2, qparam_frobenius (p := p)]
  have hasFDeriv_im_of_hasDerivAt : 0 < ((p : ℂ) * τ).im := by simpa using mul_pos hp0 τ.im_pos
  have continuous_dom_restrict_2 : ∀ κ : ZMod p, 0 < (((τ : ℂ) + (κ.val : ℂ)) / p).im := fun κ => by
    rw [Complex.div_natCast_im, Complex.add_im, Complex.natCast_im, add_zero]
    exact div_pos τ.2 hp0
  rw [(div_eq_iff (pow_ne_zero p valuation_subring_integral_2)).2 (hΔ.trans (mul_comm _ _)), Fintype.prod_option, Fintype.sum_option]
  simp only [discriminant_transform, label_weight, ↓reduceIte, reduceCtorEq, discriminant_product_formula_complex hasFDeriv_im_of_hasDerivAt, discriminant_product_formula_complex (continuous_dom_restrict_2 _),
    qparam_mul_scalar, qparam_shift_by_zmod, pow_one]
  generalize qParam p (τ : ℂ) = T at hT valuation_subring_integral_2
  have hw1 : ∀ κ : ZMod p, ‖ZMod.stdAddChar κ * T‖ < 1 := fun κ => by
    rw [norm_mul, ZMod.stdAddChar_apply]
    simpa using hT
  have hw' : ‖T ^ p‖ < 1 := by
    rw [norm_pow]
    exact pow_lt_one₀ (norm_nonneg _) hT (Fact.out : p.Prime).ne_zero
  obtain ⟨S, hS, h_sum_exp_product⟩ := exists_sum_exp_product_T_p2 (p := p) hT
  have hs : HasSum (fun x : ℕ × ZMod p => (e x : ℂ) * Complex.log (1 - ZMod.stdAddChar x.2 * T ^ (x.1 + 1)))
      (w none * S + ∑ κ : ZMod p, w (some κ) * ∑' n : ℕ, Complex.log (1 - (ZMod.stdAddChar κ * T) ^ (n + 1)) +
        (c₀ - (w none + ∑ κ, w (some κ)) : ℤ) * ∑' n : ℕ, Complex.log (1 - (T ^ p) ^ (n + 1))) := by
    convert ((hS.mul_left (w none : ℂ)).add (hasSum_sum (s := Finset.univ) fun κ _ =>
      (has_sum_log_std_char_kappa hT κ).mul_left (w (some κ) : ℂ))).add
      ((valuation_height_bounds_3.has_sum_log_T_p_series (p := p) hT).mul_left ((c₀ - (w none + ∑ κ, w (some κ)) : ℤ) : ℂ)) using 1
    funext x
    simp only [← mul_assoc, ← Finset.sum_mul, ← add_mul]
    congr 1
    rw [he x]
    generalize (x.1 : ZMod p) + 1 = a
    generalize x.2 = b
    by_cases ha : a = 0
    · by_cases hb : b = 0 <;> simp [ha, hb, vector_to_projective]
    · have : ∀ κ, b = a * κ ↔ b / a = κ := fun κ => by rw [div_eq_iff ha, mul_comm]
      simp [ha, vector_to_projective, this]
  have hz : ∀ κ : ZMod p, (ZMod.stdAddChar κ : ℂ) ^ w (some κ) = 1 := fun κ => by
    obtain ⟨k, hk⟩ := hw (some κ)
    rw [hk, _root_.zpow_mul, zpow_natCast, ← AddChar.map_nsmul_eq_pow, nsmul_eq_mul, ZMod.natCast_self,
      zero_mul, AddChar.map_zero_eq_one, _root_.one_zpow]
  have h_sq_le_pow4 : ∀ (k : ℤ) (z : ℂ), Complex.exp (24 * (k * z)) = (Complex.exp z ^ 24) ^ k := fun k z => by
    rw [← Complex.exp_nat_mul, ← Complex.exp_int_mul]
    congr 1
    push_cast
    ring
  rw [hs.tsum_eq, mul_add, mul_add, Finset.mul_sum, Complex.exp_add, Complex.exp_add, Complex.exp_sum, h_sq_le_pow4, h_sq_le_pow4, h_sum_exp_product,
    exp_sum_log_eq_prod hw', mul_div_cancel_left₀ _ (pow_ne_zero _ valuation_subring_integral_2)]
  congr 2
  refine Finset.prod_congr rfl fun κ _ => ?_
  rw [h_sq_le_pow4, exp_sum_log_eq_prod (hw1 κ), mul_right_comm, mul_div_cancel_right₀ _ valuation_subring_integral_2, mul_zpow, hz, one_mul]

end modular_forms_core.E
