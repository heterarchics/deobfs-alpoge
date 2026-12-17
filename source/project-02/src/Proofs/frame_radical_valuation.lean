import Proofs.principal_divisor_class

namespace bounded_height_framework.reduced_basis_valuation

open scoped Classical

variable {k F : Type} [Field k] [Field F] [Algebra k F] [alg_closed_char_zero_with_transcendental_ext k F]

private theorem finitely_supported_in_module (S : Finset (valuation_subring_data_reduced_basis_valuation k F)) (α : valuation_subring_data_reduced_basis_valuation k F → F)
    (hα : ∀ P ∉ S, α P = 0) : α ∈ finite_support_valuations_span k F := by
  apply Submodule.subset_span
  refine (S.finite_toSet).subset fun P hP => ?_
  by_contra hS
  exact hP (by rw [hα P hS]; exact P.zero_base_valuation_arithmetic_laurent_series 0)

private theorem coefficient_negation_property (hM : valuation_multiplicative_reduced_basis_valuation) (hA : valuation_additive_reduced_basis_valuation) (hC : valuation_trivial_on_base_reduced_basis_valuation)
    {E : divisor_data k F} {α : valuation_subring_data_reduced_basis_valuation k F → F} (hα : α ∈ bounded_by_divisor_span E) (P : valuation_subring_data_reduced_basis_valuation k F) :
    P.upper_tail_sup (-(E P)) (α P) := by
  induction hα using Submodule.span_induction with
  | mem x hx => exact hx P
  | zero => exact P.zero_base_valuation_arithmetic_laurent_series _
  | add x y _ _ hx hy => exact hA k F P _ _ _ hx hy
  | smul c x _ hx =>
    have h := P.field_valuation_mul hM (P.zero_algebraMap hC c) hx
    rw [zero_add, ← Algebra.smul_def] at h
    exact h

private theorem frame_radical_characterization (hI : valuation_ring_membership_char) (Φ : Frame k F) (E : divisor_data k F) (q : F) :
    q ∈ Φ.R 1 (-E) ↔ ∀ P : valuation_subring_data_reduced_basis_valuation k F, P.upper_tail_sup (E P - Φ.K P) q := by
  unfold Frame.R
  rw [hI k F]
  refine forall_congr' fun P => ?_
  have : -(((1 : ℤ) • Φ.K + -E) P) = E P - Φ.K P := by
    simp only [one_smul, Finsupp.add_apply, Finsupp.neg_apply]
    ring
  rw [this]

private theorem exists_nonzero_denominator_reduced_basis_valuation (hM : valuation_multiplicative_reduced_basis_valuation) (hA : valuation_additive_reduced_basis_valuation) (hP : valuation_surjective_reduced_basis_valuation)
    (hV : valuation_residue_approximation) (Φ : Frame k F) (P : valuation_subring_data_reduced_basis_valuation k F) : ∃ z : F, P.to_fin_conversion z = 1 ∧ Φ.D z ≠ 0 := by
  by_cases h0 : Φ.D P.frame_K_of_other_place ≠ 0
  · exact ⟨P.frame_K_of_other_place, P.valuation_uniformizer_val hP, h0⟩
  push Not at h0
  obtain ⟨y, hy1, h_d_eq_eval⟩ : ∃ y : F, P.upper_tail_sup 1 y ∧ Φ.D y ≠ 0 := by
    by_cases hx : P.upper_tail_sup 0 Φ.x
    · refine ⟨Φ.x - algebraMap k F (P.val Φ.x), P.val_residue_exists hV hx, ?_⟩
      rw [map_sub, Derivation.map_algebraMap, Φ.hD, sub_zero]
      exact one_ne_zero
    · have hx0 : Φ.x ≠ 0 := fun h => hx (by rw [h]; exact P.zero_base_valuation_arithmetic_laurent_series 0)
      have add_order_eq_n : P.to_fin_conversion Φ.x < 0 := by
        by_contra hle
        exact hx (Or.inr (by omega))
      refine ⟨Φ.x⁻¹, Or.inr (by rw [P.valuation_inv_negates hM hx0]; omega), fun hD0 => ?_⟩
      have h1 := Φ.D.leibniz Φ.x Φ.x⁻¹
      rw [mul_inv_cancel₀ hx0, Derivation.map_one_eq_zero, hD0, Φ.hD, smul_zero, zero_add,
        smul_eq_mul, mul_one] at h1
      exact inv_ne_zero hx0 h1.symm
  have hy0 : y ≠ 0 := fun h => h_d_eq_eval (by rw [h, map_zero])
  have h_witness_40 : 1 ≤ P.to_fin_conversion y := (P.iff_le_valuation hy0).mp hy1
  have hu0 : (1 : F) + y ≠ 0 := by
    intro h
    have : y = -1 := by linear_combination h
    rw [this, P.valuation_neg_one_eq_zero hM] at h_witness_40
    omega
  have hu : P.to_fin_conversion (1 + y) = 0 := by
    have independent_on_Z : P.upper_tail_sup 0 (1 + y) :=
      hA k F P 0 1 y (Or.inr (by rw [P.height_one_valuation_one hM])) (P.val_mono_valuation_algebraic_properties_3 (by norm_num) hy1)
    have h_index_le_length : 0 ≤ P.to_fin_conversion (1 + y) := (P.iff_le_valuation hu0).mp independent_on_Z
    by_contra kernel_nonzero
    have h1 : P.upper_tail_sup 1 (1 + y) := Or.inr (by omega)
    have h2 := P.val_sub_valuation_algebraic_properties_3 hM hA h1 hy1
    rw [add_sub_cancel_right] at h2
    rcases h2 with h2 | h2
    · exact one_ne_zero h2
    · rw [P.height_one_valuation_one hM] at h2
      omega
  have norm_nonneg_z : P.frame_K_of_other_place ≠ 0 := P.valuation_uniformizer_is_nonzero hP
  refine ⟨P.frame_K_of_other_place * (1 + y), ?_, ?_⟩
  · rw [hM k F P _ _ norm_nonneg_z hu0, P.valuation_uniformizer_val hP, hu, add_zero]
  · rw [Derivation.leibniz, h0, smul_zero, add_zero, map_add, Derivation.map_one_eq_zero,
      zero_add, smul_eq_mul]
    exact mul_ne_zero norm_nonneg_z h_d_eq_eval

private theorem frame_value_nonzero (hM : valuation_multiplicative_reduced_basis_valuation) (hA : valuation_additive_reduced_basis_valuation) (hP : valuation_surjective_reduced_basis_valuation) (hV : valuation_residue_approximation)
    (hK : frame_K_formula) (hS : frame_evaluation_formula) (Φ : Frame k F) (P : valuation_subring_data_reduced_basis_valuation k F) {g : F} (hg : g ≠ 0)
    (add_order_eq_n : P.to_fin_conversion g = -(Φ.K P) - 1) : Φ.residue_map_abbrev P g ≠ 0 := by
  obtain ⟨z, hz, hDz⟩ := exists_nonzero_denominator_reduced_basis_valuation hM hA hP hV Φ P
  have norm_nonneg_z : z ≠ 0 := fun h => hDz (by rw [h, map_zero])
  rw [hS k F Φ P z g hz (Or.inr (by omega))]
  have hKP := hK k F Φ P z hz
  have ha0 : g * z / Φ.D z ≠ 0 := div_ne_zero (mul_ne_zero hg norm_nonneg_z) hDz
  have base_change_zero : P.to_fin_conversion (g * z / Φ.D z) = 0 := by
    rw [P.valuation_div_subtracts hM (mul_ne_zero hg norm_nonneg_z) hDz, hM k F P g z hg norm_nonneg_z, add_order_eq_n, hz]
    omega
  intro complex_sign_to_zmod2
  have h1 := P.val_residue_exists hV (Or.inr (by omega) : P.upper_tail_sup 0 (g * z / Φ.D z))
  rw [complex_sign_to_zmod2, map_zero, sub_zero] at h1
  rcases h1 with h1 | h1
  · exact ha0 h1
  · omega

private noncomputable def delta_function (P : valuation_subring_data_reduced_basis_valuation k F) (g : F) : valuation_subring_data_reduced_basis_valuation k F → F :=
  fun Q => if Q = P then g else 0

private theorem elementary_map_in_span (P : valuation_subring_data_reduced_basis_valuation k F) (g : F) : delta_function P g ∈ finite_support_valuations_span k F :=
  finitely_supported_in_module {P} _ fun Q hQ => by
    rw [Finset.mem_singleton] at hQ
    simp [delta_function, hQ]

private theorem linear_form_evaluates_elementary_map (Φ : Frame k F) (lam : (valuation_subring_data_reduced_basis_valuation k F → F) →ₗ[k] k)
    (is_homogeneous_2 : ∀ α ∈ finite_support_valuations_span k F, ∀ S : Finset (valuation_subring_data_reduced_basis_valuation k F), (∀ P ∉ S, P.upper_tail_sup (-(Φ.K P)) (α P)) →
      lam α = ∑ P ∈ S, Φ.residue_map_abbrev P (α P)) (P : valuation_subring_data_reduced_basis_valuation k F) (g : F) :
    lam (delta_function P g) = Φ.residue_map_abbrev P g := by
  rw [is_homogeneous_2 _ (elementary_map_in_span P g) {P} fun Q hQ => by
    rw [Finset.mem_singleton] at hQ
    simp only [delta_function, hQ, ↓reduceIte]
    exact Q.zero_base_valuation_arithmetic_laurent_series _]
  simp [delta_function]

theorem conj_prop_f_holds : conj_prop_e := by
  intro hW h_intro_var_34 _ hr_applied h_matrix_eq hRS hK hI _ _ hM hA hC _ hP hV k F _ _ _ _ Φ E S h
  obtain ⟨lam, is_homogeneous_2, hdiag⟩ := h_intro_var_34 k F Φ
  constructor
  · rintro ⟨f, bilinear_form_action_on_f_i, h_f_bound_2⟩ q hq
    rw [frame_radical_characterization hI] at hq
    have hfq : ∀ P ∉ S, P.upper_tail_sup (-(Φ.K P)) (f * q) := fun P h_weighted_homog_sum => by
      have := P.field_valuation_mul hM (h_f_bound_2 P h_weighted_homog_sum) (hq P)
      rwa [show -(E P) + (E P - Φ.K P) = -(Φ.K P) by ring] at this
    have hmem : (fun _ : valuation_subring_data_reduced_basis_valuation k F => f * q) ∈ finite_support_valuations_span k F := by
      apply Submodule.subset_span
      refine ((S ∪ Φ.K.support).finite_toSet).subset fun P hP => ?_
      by_contra h_weighted_homog_sum
      simp only [Finset.coe_union, Set.mem_union, Finset.mem_coe, not_or,
        Finsupp.mem_support_iff, not_not] at h_weighted_homog_sum
      have := hfq P h_weighted_homog_sum.1
      rw [h_weighted_homog_sum.2, neg_zero] at this
      exact hP this
    have hsum : ∑ P ∈ S, Φ.residue_map_abbrev P (f * q) = 0 := by
      rw [← is_homogeneous_2 _ hmem S hfq]
      exact hdiag _ ⟨f * q, rfl⟩
    rw [← hsum]
    refine Finset.sum_congr rfl fun P h_weighted_homog_sum => ?_
    have hsplit : h P * q = (h P - f) * q + f * q := by ring
    rw [hsplit, (hr_applied k F Φ P _ _ 1).1]
    have hreg : P.upper_tail_sup (-(Φ.K P)) ((h P - f) * q) := by
      have h1 : P.upper_tail_sup (-(E P)) (h P - f) := by
        have := P.val_neg_valuation_algebraic_properties_3 hM (bilinear_form_action_on_f_i P h_weighted_homog_sum)
        rwa [neg_sub] at this
      have := P.field_valuation_mul hM h1 (hq P)
      rwa [show -(E P) + (E P - Φ.K P) = -(Φ.K P) by ring] at this
    rw [h_matrix_eq k F Φ P _ hreg, zero_add]
  · intro h_lift_preserves_pair
    by_contra hno
    set β : valuation_subring_data_reduced_basis_valuation k F → F := fun P => if P ∈ S then h P else 0 with hβ
    set W := bounded_by_divisor_span E ⊔ const_map_witt_vector_valuation_filtration_2 k F with h_span
    have h_beta_mem : β ∉ W := by
      intro hmem
      obtain ⟨a, ha, d, hd, block_sign_matrix⟩ := Submodule.mem_sup.mp hmem
      obtain ⟨g, rfl⟩ := hd
      apply hno
      refine ⟨g, fun P h_weighted_homog_sum => ?_, fun P h_weighted_homog_sum => ?_⟩
      · have hPa := congrFun block_sign_matrix P
        simp only [hβ, h_weighted_homog_sum, ↓reduceIte, Pi.add_apply, LinearMap.pi_apply, LinearMap.id_apply] at hPa
        have : g - h P = -(a P) := by rw [← hPa]; ring
        rw [this]
        exact P.val_neg_valuation_algebraic_properties_3 hM (coefficient_negation_property hM hA hC ha P)
      · have hPa := congrFun block_sign_matrix P
        simp only [hβ, h_weighted_homog_sum, ↓reduceIte, Pi.add_apply, LinearMap.pi_apply, LinearMap.id_apply] at hPa
        have : g = -(a P) := by linear_combination hPa
        rw [this]
        exact P.val_neg_valuation_algebraic_properties_3 hM (coefficient_negation_property hM hA hC ha P)
    obtain ⟨μ, h_aeval_det, hμβ⟩ : ∃ μ : (valuation_subring_data_reduced_basis_valuation k F → F) →ₗ[k] k, (∀ α ∈ W, μ α = 0) ∧ μ β ≠ 0 := by
      have hq : W.mkQ β ≠ 0 := by
        rwa [Submodule.mkQ_apply, Ne, Submodule.Quotient.mk_eq_zero]
      have := mt (Module.forall_dual_apply_eq_zero_iff k (W.mkQ β)).mp hq
      push Not at this
      obtain ⟨φ, hφ⟩ := this
      refine ⟨φ ∘ₗ W.mkQ, fun α hα => ?_, hφ⟩
      simp [(Submodule.Quotient.mk_eq_zero W).mpr hα]
    have beta_ne_zero : β ≠ 0 := fun h0 => hμβ (by rw [h0, map_zero])
    obtain ⟨P0, -⟩ := Function.ne_iff.mp beta_ne_zero
    have h_lam_zero : ∀ α ∈ bounded_by_divisor_span Φ.K ⊔ const_map_witt_vector_valuation_filtration_2 k F, lam α = 0 := by
      intro α hα
      have hle : bounded_by_divisor_span Φ.K ⊔ const_map_witt_vector_valuation_filtration_2 k F ≤ LinearMap.ker lam := by
        refine sup_le (Submodule.span_le.mpr fun x hx => ?_) fun x hx => hdiag x hx
        have hxa : x ∈ finite_support_valuations_span k F := by
          apply Submodule.subset_span
          refine (Φ.K.support.finite_toSet).subset fun P hP => ?_
          by_contra hPK
          simp only [Finset.mem_coe, Finsupp.mem_support_iff, not_not] at hPK
          have := hx P
          rw [hPK, neg_zero] at this
          exact hP this
        change lam x = 0
        rw [is_homogeneous_2 x hxa ∅ fun P _ => hx P, Finset.sum_empty]
      exact hle hα
    have exists_nonzero_coeff : ∃ α ∈ finite_support_valuations_span k F, lam α ≠ 0 := by
      obtain ⟨z, hz, hDz⟩ := exists_nonzero_denominator_reduced_basis_valuation hM hA hP hV Φ P0
      have norm_nonneg_z : z ≠ 0 := fun h0 => hDz (by rw [h0, map_zero])
      refine ⟨delta_function P0 (z ^ (-(Φ.K P0) - 1)), elementary_map_in_span _ _, ?_⟩
      rw [linear_form_evaluates_elementary_map Φ lam is_homogeneous_2]
      refine frame_value_nonzero hM hA hP hV hK hRS Φ P0 (zpow_ne_zero _ norm_nonneg_z) ?_
      rw [P0.valuation_int_pow_scales hM norm_nonneg_z, hz, mul_one]
    obtain ⟨f, hf⟩ := hW k F lam μ Φ.K E h_lam_zero h_aeval_det exists_nonzero_coeff
    have hfR : f ∈ Φ.R 1 (-E) := by
      rw [frame_radical_characterization hI]
      intro P
      by_contra independent_on_Z
      have rational_in_zmultiples_implies_zero : f ≠ 0 := fun h0 => independent_on_Z (Or.inl h0)
      have hlt : P.to_fin_conversion f < E P - Φ.K P := by
        by_contra hle
        exact independent_on_Z (Or.inr (by omega))
      obtain ⟨z, hz, hDz⟩ := exists_nonzero_denominator_reduced_basis_valuation hM hA hP hV Φ P
      have norm_nonneg_z : z ≠ 0 := fun h0 => hDz (by rw [h0, map_zero])
      set v : F := z ^ (-(P.to_fin_conversion f) - Φ.K P - 1) with frame_derivative_formula
      have cons_le_sum_pairs : v ≠ 0 := zpow_ne_zero _ norm_nonneg_z
      have submodule_bound : P.to_fin_conversion v = -(P.to_fin_conversion f) - Φ.K P - 1 := by
        rw [frame_derivative_formula, P.valuation_int_pow_scales hM norm_nonneg_z, hz, mul_one]
      have h_delta_in_span : delta_function P v ∈ bounded_by_divisor_span E := by
        apply Submodule.subset_span
        intro Q
        by_cases hQ : Q = P
        · simp only [delta_function, hQ, ↓reduceIte]
          exact Or.inr (by omega)
        · simp only [delta_function, hQ, ↓reduceIte]
          exact Q.zero_base_valuation_arithmetic_laurent_series _
      have h1 : μ (delta_function P v) = 0 := h_aeval_det _ (Submodule.mem_sup_left h_delta_in_span)
      rw [hf _ (elementary_map_in_span P v)] at h1
      have hloc : (fun Q => f * delta_function P v Q) = delta_function P (f * v) := by
        funext Q
        simp only [delta_function]
        split_ifs <;> simp
      rw [hloc, linear_form_evaluates_elementary_map Φ lam is_homogeneous_2] at h1
      refine frame_value_nonzero hM hA hP hV hK hRS Φ P (mul_ne_zero rational_in_zmultiples_implies_zero cons_le_sum_pairs) ?_ h1
      rw [hM k F P f v rational_in_zmultiples_implies_zero cons_le_sum_pairs, submodule_bound]
      ring
    apply hμβ
    have inductive_bound_2 : β ∈ finite_support_valuations_span k F := finitely_supported_in_module S β fun P hP => by simp [hβ, hP]
    have finite_support_mem : (fun P => f * β P) ∈ finite_support_valuations_span k F :=
      finitely_supported_in_module S _ fun P hP => by simp [hβ, hP]
    rw [hf β inductive_bound_2, is_homogeneous_2 _ finite_support_mem S fun P hP => by
      simp only [hβ, hP, ↓reduceIte, mul_zero]
      exact P.zero_base_valuation_arithmetic_laurent_series _]
    rw [← h_lift_preserves_pair f hfR]
    refine Finset.sum_congr rfl fun P hP => ?_
    simp only [hβ, hP, ↓reduceIte, mul_comm]

end bounded_height_framework.reduced_basis_valuation
