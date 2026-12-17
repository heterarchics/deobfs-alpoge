import Proofs.localization_subalgebra
import Proofs.valuation_transfer_chains

noncomputable section

namespace bounded_height_framework.height_valuation_transfer

open bounded_height_framework.V.extended_scheme_height_properties

namespace valuation_comap_and_bounds

variable {L K : Type} [Field L] [Field K] [Algebra L K]

theorem exists_place_over_prime {E : IntermediateField L K} (D : ValuationSubring E) :
    ∃ O : ValuationSubring K, O.comap (algebraMap E K) = D := by
  obtain ⟨A, hA, hloc⟩ :=
    IsLocalRing.exists_factor_valuationRing ((algebraMap E K).comp D.subtype)
  refine ⟨A, le_antisymm (fun x hx => ?_) fun x hx => hA ⟨x, hx⟩⟩
  by_contra hxD
  have hx0 : x ≠ 0 := fun h => hxD (h ▸ D.zero_mem)
  have hinv : x⁻¹ ∈ D := (D.mem_or_inv_mem x).resolve_left hxD
  have hunit : IsUnit (((algebraMap E K).comp D.subtype).codRestrict A.toSubring hA
      ⟨x⁻¹, hinv⟩) := by
    refine IsUnit.of_mul_eq_one ⟨algebraMap E K x, hx⟩ (Subtype.ext ?_)
    simp [hx0]
  have := hloc
  obtain ⟨c, hc⟩ := (IsLocalHom.map_nonunit _ hunit).exists_right_inv
  have hc' : x⁻¹ * (c : E) = 1 := congrArg Subtype.val hc
  rw [inv_mul_eq_one₀ hx0] at hc'
  exact hxD (hc' ▸ c.2)

theorem comap_valuation_equivalence_valuation_comap_and_bounds {E : Type} [Field E] (φ : E →+* K) (O : ValuationSubring K) (a c : E) :
    (O.comap φ).valuation a = (O.comap φ).valuation c ↔ O.valuation (φ a) = O.valuation (φ c) := by
  rw [le_antisymm_iff, le_antisymm_iff, comap_valuation_order_comparison_height_valuation_transfer, comap_valuation_order_comparison_height_valuation_transfer]

theorem jacobian_of_up_G_h {p : ℕ} (D : Fin p → Derivation L K K) (u : Fin p → K) :
    wit_jacobian_determinant D u = (∏ i, (u i)⁻¹) * reindexed_matrix_det D u := by
  unfold wit_jacobian_determinant reindexed_matrix_det
  have h : (Matrix.of fun a i => D a (u i) / u i) =
      (Matrix.of fun a i => D a (u i)) * Matrix.diagonal fun i => (u i)⁻¹ := by
    ext a i
    simp [Matrix.mul_diagonal, div_eq_mul_inv]
  rw [h, Matrix.det_mul, Matrix.det_diagonal, mul_comm]

theorem tprod_scalar_pullout_valuation_comap_and_bounds {E : Type} [Field E] [Algebra L E] (p m : ℕ) (j : E) (τ : Fin p → E) :
    (PiTensorProduct.tprod E fun _ : Fin m => j • kaehler_differential_wedge L p τ : tensor_exterior_power L E p m) =
      j ^ m • (PiTensorProduct.tprod E fun _ : Fin m => kaehler_differential_wedge L p τ : tensor_exterior_power L E p m) := by
  rw [(PiTensorProduct.tprod E).map_smul_univ (fun _ => j) (fun _ => kaehler_differential_wedge L p τ)]
  simp [Finset.prod_const]

theorem bounding_inequality_chain {E : IntermediateField L K} (X : auxiliary_polynomial_system_height_bound_transcendence L K) (μ : ValuationSubring K → ENNReal)
    (D : ValuationSubring E) (m a : ℕ) (ha : a ≤ m)
    (h : ∀ O e, is_valuation_ring_of_chart X O → ramified_extension_of_valuation E O D e →
      (m : ENNReal) / (e * μ O) ≤ ((m - a : ℕ) : ENNReal)) :
    (a : ENNReal) + m / valuation_invariant_height_valuation_transfer X μ E D ≤ m := by
  have hle : (m : ENNReal) / valuation_invariant_height_valuation_transfer X μ E D ≤ ((m - a : ℕ) : ENNReal) := by
    unfold valuation_invariant_height_valuation_transfer
    rw [div_eq_mul_inv]
    simp_rw [ENNReal.inv_iInf, ENNReal.mul_iSup]
    refine iSup_le fun O => iSup_le fun e => iSup_le fun hO => ?_
    rw [← div_eq_mul_inv]
    exact h O e hO.1 hO.2
  calc (a : ENNReal) + m / valuation_invariant_height_valuation_transfer X μ E D ≤ a + ((m - a : ℕ) : ENNReal) :=
        by gcongr
    _ = m := by rw [← Nat.cast_add, Nat.add_sub_cancel' ha]

theorem valuation_exponent_bound_valuation_comap_and_bounds (h_extra_83 : dvr_residue_field_finite) (X : auxiliary_polynomial_system_height_bound_transcendence L K) (Δ : delta_structure X) (O : ValuationSubring K)
    (m e n' : ℕ) (G y x : K) (hP : is_valuation_ring_of_chart X O) (π : K) (hπ : is_uniformizer_height_valuation_transfer O π)
    (injective_power_product : O.valuation G = O.valuation π ^ (e * n')) (he0 : 0 < e) (hy0 : y ≠ 0)
    (integral_g_j : O.valuation G ^ Δ.level ≤ O.valuation y ^ m) (hx1 : O.valuation x < 1)
    (hyx : y = x ^ Δ.level ∨ ∃ j, Δ.dominates_at_j O j x ∧ y = x ^ Δ.weight j) :
    (m : ENNReal) / (e * valuation_bound_height_valuation_transfer Δ O) ≤ n' := by
  have h_pos_zero_two : Δ.level ≠ 0 := Δ.system_positive_at_index.ne'
  obtain ⟨-, π₀, hπ₀⟩ := h_extra_83 L K X O hP
  have h_diag_bound : 0 < O.valuation π₀ := zero_lt_iff.2 ((Valuation.ne_zero_iff _).2 hπ₀.1.1)
  have h_gamma_bound_6 : O.valuation π₀ < 1 := hπ₀.1.uniformizer_valuation_lt_one
  rw [hπ.eq hπ₀.1] at injective_power_product
  have level_pos : (0 : ℤ) < Δ.level := by exact_mod_cast Δ.system_positive_at_index
  have exp_nilpotent_intertiner : ∀ t : ℤ, O.valuation x = O.valuation π₀ ^ t → 0 < t := by
    intro t ht
    by_contra h
    rw [not_lt] at h
    have h' := (zpow_le_zpow_iff_right_of_lt_one₀ h_diag_bound h_gamma_bound_6).2 h
    rw [zpow_zero, ← ht] at h'
    exact absurd hx1 (not_lt.2 h')
  have e1 : O.valuation G ^ Δ.level = O.valuation π₀ ^ ((e * n' * Δ.level : ℕ) : ℤ) := by
    rw [injective_power_product, ← pow_mul, zpow_natCast]
  rcases hyx with rfl | ⟨pair_element, j_eq_j_prime, rfl⟩
  · have hx0 : x ≠ 0 := by
      rintro rfl
      exact hy0 (zero_pow h_pos_zero_two)
    obtain ⟨t, ht⟩ := hπ₀.2 x hx0
    have height_eq_one_when_in_ring := exp_nilpotent_intertiner t ht
    have e2 : O.valuation (x ^ Δ.level) ^ m = O.valuation π₀ ^ (t * ((Δ.level * m : ℕ) : ℤ)) := by
      rw [map_pow, ht, zpow_mul, zpow_natCast, pow_mul]
    have h0 := integral_g_j
    rw [e1, e2] at h0
    have h := (zpow_le_zpow_iff_right_of_lt_one₀ h_diag_bound h_gamma_bound_6).1 h0
    push_cast at h
    have hm : (m : ℤ) ≤ e * n' := by
      nlinarith [mul_le_mul_of_nonneg_right (show (1 : ℤ) ≤ t by omega)
        (show (0 : ℤ) ≤ Δ.level * m by positivity)]
    have hm' : m ≤ n' * e := by
      have : (m : ℤ) ≤ n' * e := by linarith
      exact_mod_cast this
    apply ENNReal.div_le_of_le_mul
    calc (m : ENNReal) ≤ ((n' * e : ℕ) : ENNReal) := by exact_mod_cast hm'
      _ = n' * (e * 1) := by push_cast; ring
      _ ≤ n' * (e * valuation_bound_height_valuation_transfer Δ O) := by
        gcongr
        unfold valuation_bound_height_valuation_transfer
        exact le_sup_left
  · have h_nonzero_conductor : (Δ.level : ENNReal) / Δ.weight pair_element ≤ valuation_bound_height_valuation_transfer Δ O := by
      obtain ⟨b, l, hb, hvx, hmax⟩ := j_eq_j_prime
      unfold valuation_bound_height_valuation_transfer
      refine le_sup_of_le_right (le_iSup₂_of_le pair_element ⟨b, hb, fun l' => ?_⟩ le_rfl)
      unfold eqn_poly
      calc O.valuation (MvPolynomial.aeval X.x (Δ.eqn pair_element l') / X.x b ^ Δ.deg pair_element)
          = O.valuation (MvPolynomial.aeval X.x (Δ.eqn pair_element l')) *
              (O.valuation (X.x b ^ Δ.deg pair_element))⁻¹ := by
            rw [map_div₀, div_eq_mul_inv]
        _ ≤ O.valuation (MvPolynomial.aeval X.x (Δ.eqn pair_element l)) *
              (O.valuation (X.x b ^ Δ.deg pair_element))⁻¹ :=
            mul_le_mul_left (hmax l') _
        _ = O.valuation x := by rw [hvx, map_div₀, div_eq_mul_inv]
        _ < 1 := hx1
    by_cases hw : Δ.weight pair_element = 0
    · have htop : valuation_bound_height_valuation_transfer Δ O = ⊤ := by
        rw [hw, Nat.cast_zero, ENNReal.div_zero (by exact_mod_cast h_pos_zero_two)] at h_nonzero_conductor
        exact top_le_iff.1 h_nonzero_conductor
      rw [htop, ENNReal.mul_top (by exact_mod_cast he0.ne'), ENNReal.div_top]
      exact zero_le
    have hx0 : x ≠ 0 := by
      rintro rfl
      exact hy0 (zero_pow hw)
    obtain ⟨t, ht⟩ := hπ₀.2 x hx0
    have height_eq_one_when_in_ring := exp_nilpotent_intertiner t ht
    have e2 : O.valuation (x ^ Δ.weight pair_element) ^ m =
        O.valuation π₀ ^ (t * ((Δ.weight pair_element * m : ℕ) : ℤ)) := by
      rw [map_pow, ht, zpow_mul, zpow_natCast, pow_mul]
    have h0 := integral_g_j
    rw [e1, e2] at h0
    have h := (zpow_le_zpow_iff_right_of_lt_one₀ h_diag_bound h_gamma_bound_6).1 h0
    push_cast at h
    have hmw : m * Δ.weight pair_element ≤ n' * e * Δ.level := by
      have : (m : ℤ) * Δ.weight pair_element ≤ n' * e * Δ.level := by
        nlinarith [mul_le_mul_of_nonneg_right (show (1 : ℤ) ≤ t by omega)
          (show (0 : ℤ) ≤ Δ.weight pair_element * m by positivity)]
      exact_mod_cast this
    apply ENNReal.div_le_of_le_mul
    calc (m : ENNReal) ≤ ((n' * e * Δ.level : ℕ) : ENNReal) / (Δ.weight pair_element : ENNReal) := by
          rw [ENNReal.le_div_iff_mul_le (Or.inl (by exact_mod_cast hw))
            (Or.inl (ENNReal.natCast_ne_top _))]
          exact_mod_cast hmw
      _ = n' * (e * (Δ.level / Δ.weight pair_element)) := by
          push_cast
          rw [mul_div_assoc, mul_assoc]
      _ ≤ n' * (e * valuation_bound_height_valuation_transfer Δ O) := by gcongr

theorem frame_K_nonzero [CharZero L] (h_extra_83 : dvr_residue_field_finite) (h_intro_105 : chain_of_boxes) (hLog : valuation_subring_existence_statement) (X : auxiliary_polynomial_system_height_bound_transcendence L K)
    (Δ : delta_structure X) (p m : ℕ) (E : IntermediateField L K) (τ : Fin p → E)
    (f : Fin (p + 1) → E) (i : Fin (p + 1)) (hτ : IsTranscendenceBasis L τ)
    (derivation_full_space_bound : Fin p → Derivation L K K) (h_theta_transform : ∀ a i, derivation_full_space_bound a (τ i : K) = if a = i then 1 else 0)
    (O : ValuationSubring K) (u : E) (hu : uniformizer_with_discrete_value_group (O.comap (algebraMap E K)) u)
    (hO : ∃ (w : Fin p → K) (y : K),
      (∀ i, w i ∈ IntermediateField.adjoin L
        (Set.range (fun a => (τ a : K)) ∪ Set.range fun i => (f i : K))) ∧
      wit_jacobian_determinant derivation_full_space_bound w ≠ 0 ∧ y ≠ 0 ∧
      (∀ i, ((f i : K) / wit_jacobian_determinant derivation_full_space_bound w ^ m) ^ Δ.level / y ^ m ∈ O) ∧
      (((∀ i, O.valuation (w i) = 1) ∧ y = 1) ∨
        ∃ x, O.valuation x < 1 ∧
          (y = x ^ Δ.level ∨ ∃ j, Δ.dominates_at_j O j x ∧ y = x ^ Δ.weight j))) :
    ∃ k ≤ m, is_expressible_over_set L p m (O.comap (algebraMap E K) : Set E)
        (u ^ (m - k) • omega_tprod L m τ (f i)) ∧
      ∀ e, is_valuation_ring_of_chart X O → ramified_extension_of_valuation E O (O.comap (algebraMap E K)) e →
        (m : ENNReal) / (e * valuation_bound_height_valuation_transfer Δ O) ≤ k := by
  set D := O.comap (algebraMap E K) with h_disc_eq
  have hu0 : u ≠ 0 := hu.1.1
  have hR1 : ∀ (w : Fin p → E) (c : E) (k : ℕ), (∀ a, w a ≠ 0) → k ≤ m →
      D.valuation c ≤ D.valuation u ^ k →
      is_expressible_over_set L p m (D : Set E) (u ^ (m - k) • omega_tprod L m w (c / (∏ a, w a) ^ m)) := by
    intro w c k hw hk hc
    have h := hLog L E p m D u (u ^ (m - k) * c) w hu hw (by
      rw [map_mul, map_pow]
      calc D.valuation u ^ (m - k) * D.valuation c
          ≤ D.valuation u ^ (m - k) * D.valuation u ^ k := mul_le_mul_right hc _
        _ = D.valuation u ^ m := by rw [← pow_add, Nat.sub_add_cancel hk])
    unfold omega_tprod at h ⊢
    rwa [smul_smul, ← mul_div_assoc]
  obtain ⟨w, y, h_mem_subfield_gen, det_ratio_eq, hy0, hg, p_j_eq_two_false⟩ := hO
  have pow_in_set : ∀ a, w a ∈ E := by
    have hle : IntermediateField.adjoin L
        (Set.range (fun a => (τ a : K)) ∪ Set.range fun i => (f i : K)) ≤ E := by
      rw [IntermediateField.adjoin_le_iff]
      rintro _ (⟨a, rfl⟩ | ⟨a, rfl⟩)
      · exact (τ a).2
      · exact (f a).2
    exact fun a => hle (h_mem_subfield_gen a)
  let epsilon_fn : Fin p → E := fun a => ⟨w a, pow_in_set a⟩
  obtain ⟨j, fin_n_property, h_det_formula⟩ := h_intro_105 L K E p τ epsilon_fn hτ
  have h_mul_le_2 : reindexed_matrix_det derivation_full_space_bound (fun a => (τ a : K)) = 1 := by
    unfold reindexed_matrix_det
    have h : (Matrix.of fun a b => derivation_full_space_bound a (τ b : K)) = 1 := by
      ext a b
      simp [h_theta_transform, Matrix.one_apply]
    rw [h, Matrix.det_one]
  have left_kernel_of_one_minus_eps : wit_jacobian_determinant derivation_full_space_bound w = (∏ a, (w a)⁻¹) * (j : K) := by
    have h := h_det_formula derivation_full_space_bound
    rw [h_mul_le_2, mul_one] at h
    rw [jacobian_of_up_G_h, ← h]
  have h_c_times_e_ne_zero : (∏ a, (w a)⁻¹) ≠ 0 ∧ (j : K) ≠ 0 := by
    rw [left_kernel_of_one_minus_eps] at det_ratio_eq
    exact mul_ne_zero_iff.1 det_ratio_eq
  have hw0 : ∀ a, w a ≠ 0 := fun a h =>
    Finset.prod_ne_zero_iff.1 h_c_times_e_ne_zero.1 a (Finset.mem_univ a) (by rw [h, inv_zero])
  have h_nonzero_24 : ∀ a, epsilon_fn a ≠ 0 := fun a h => hw0 a (by
    have h' := congrArg (fun t : E => (t : K)) h
    simpa [epsilon_fn] using h')
  have hj0 : j ≠ 0 := fun h => h_c_times_e_ne_zero.2 (by simp [h])
  have h_norm_product_eq : (∏ a, w a) ≠ 0 := Finset.prod_ne_zero_iff.2 fun a _ => hw0 a
  have h_prod_ne_zero_3 : (∏ a, epsilon_fn a) ≠ 0 := Finset.prod_ne_zero_iff.2 fun a _ => h_nonzero_24 a
  set g : E := f i * (∏ a, epsilon_fn a) ^ m / j ^ m with def_g_def
  have hcoe : (((∏ a, epsilon_fn a : E)) : K) = ∏ a, w a := by
    rw [← IntermediateField.algebraMap_apply, map_prod]
    rfl
  have h_le_add : ((g : E) : K) = (f i : K) / wit_jacobian_determinant derivation_full_space_bound w ^ m := by
    rw [left_kernel_of_one_minus_eps, Finset.prod_inv_distrib, def_g_def, IntermediateField.coe_div, IntermediateField.coe_mul,
      IntermediateField.coe_pow, IntermediateField.coe_pow, hcoe]
    have j_not_in_k : (j : K) ≠ 0 := h_c_times_e_ne_zero.2
    rw [inv_mul_eq_div, div_pow]
    field_simp
  have hη : omega_tprod L m τ (f i) = omega_tprod L m epsilon_fn (g / (∏ a, epsilon_fn a) ^ m) := by
    unfold omega_tprod
    rw [fin_n_property, tprod_scalar_pullout_valuation_comap_and_bounds, smul_smul]
    congr 1
    rw [def_g_def]
    field_simp
  have cons_le_sum_pairs : ∀ {z : K}, z ≠ 0 → O.valuation z ≠ 0 := fun h => (Valuation.ne_zero_iff _).2 h
  have integral_g_j : O.valuation (g : K) ^ Δ.level ≤ O.valuation y ^ m := by
    have h := (O.valuation_le_one_iff _).2 (hg i)
    rw [← h_le_add, map_div₀, map_pow, map_pow] at h
    exact (div_le_one₀ (zero_lt_iff.2 (pow_ne_zero _ (cons_le_sum_pairs hy0)))).1 h
  have h_pos_zero_two : Δ.level ≠ 0 := Δ.system_positive_at_index.ne'
  have hy1 : O.valuation y ≤ 1 := by
    rcases p_j_eq_two_false with ⟨-, rfl⟩ | ⟨x, hx1, rfl | ⟨pair_element, -, rfl⟩⟩
    · exact (map_one _).le
    · rw [map_pow]; exact pow_le_one' hx1.le _
    · rw [map_pow]; exact pow_le_one' hx1.le _
  have hg1 : O.valuation (g : K) ≤ 1 := (pow_le_one_iff h_pos_zero_two).1 (integral_g_j.trans (pow_le_one' hy1 m))
  have h_g_d_bound : (O.comap (algebraMap E K)).valuation g ≤ 1 := by
    rw [ValuationSubring.valuation_le_one_iff, ValuationSubring.mem_comap,
      ← O.valuation_le_one_iff]
    exact hg1
  have main_result_assembled_ultrametric_germ_davenport : ∀ e, is_valuation_ring_of_chart X O → ramified_extension_of_valuation E O (O.comap (algebraMap E K)) e →
      (m : ENNReal) / (e * valuation_bound_height_valuation_transfer Δ O) ≤ m := by
    intro e _ he
    apply ENNReal.div_le_of_le_mul
    have h1 : (1 : ENNReal) ≤ e * valuation_bound_height_valuation_transfer Δ O :=
      one_le_mul (by exact_mod_cast he.to_nat_primrec) (by unfold valuation_bound_height_valuation_transfer; exact le_sup_left)
    calc (m : ENNReal) = m * 1 := (mul_one _).symm
      _ ≤ m * (e * valuation_bound_height_valuation_transfer Δ O) := mul_le_mul_right h1 _
  rcases p_j_eq_two_false with ⟨hunit, -⟩ | ⟨x, hx1, hyx⟩
  · have h_val_eq_one_5 : O.valuation (algebraMap E K (∏ a, epsilon_fn a)) = 1 := by
      rw [IntermediateField.algebraMap_apply, hcoe, map_prod]
      simp [hunit]
    refine ⟨m, le_rfl, ?_, main_result_assembled_ultrametric_germ_davenport⟩
    rw [Nat.sub_self, pow_zero, one_smul, hη]
    refine ⟨1, fun _ => g / (∏ a, epsilon_fn a) ^ m, fun _ _ => epsilon_fn, fun _ => ?_, fun _ _ a => ?_, ?_⟩
    · rw [SetLike.mem_coe, ValuationSubring.mem_comap, ← O.valuation_le_one_iff]
      simp only [map_div₀, map_pow, h_val_eq_one_5, one_pow, div_one]
      rw [IntermediateField.algebraMap_apply]
      exact hg1
    · rw [SetLike.mem_coe, ValuationSubring.mem_comap, ← O.valuation_le_one_iff]
      exact (hunit a).le
    · simp [omega_tprod]
  · by_cases hg0 : g = 0
    · refine ⟨m, le_rfl, ?_, main_result_assembled_ultrametric_germ_davenport⟩
      rw [hη]
      exact hR1 epsilon_fn g m h_nonzero_24 le_rfl (by rw [hg0, map_zero]; exact zero_le)
    obtain ⟨n, hn⟩ := hu.2 g hg0
    have hu1 : D.valuation u < 1 := hu.1.uniformizer_valuation_lt_one
    have u_pos : 0 < D.valuation u := zero_lt_iff.2 ((Valuation.ne_zero_iff _).2 hu0)
    have quadratic_form_real_part_nonnegativity : 0 ≤ n := (zpow_le_one_iff_right_of_lt_one₀ u_pos hu1).1 (hn ▸ h_g_d_bound)
    obtain ⟨n', rfl⟩ := Int.eq_ofNat_of_zero_le quadratic_form_real_part_nonnegativity
    rw [zpow_natCast] at hn
    refine ⟨min m n', min_le_left _ _, ?_, ?_⟩
    · rw [hη]
      exact hR1 epsilon_fn g _ h_nonzero_24 (min_le_left _ _)
        (hn ▸ pow_le_pow_right_of_le_one' hu1.le (min_le_right _ _))
    intro e hP he
    have main_result_assembled := main_result_assembled_ultrametric_germ_davenport e hP he
    have he0 := he.to_nat_primrec
    obtain ⟨-, π, u', hπ, hu', h_valuation_bound_20⟩ := he
    have h1 : O.valuation (algebraMap E K g) = O.valuation (algebraMap E K (u' ^ n')) :=
      (comap_valuation_equivalence_valuation_comap_and_bounds _ O g (u' ^ n')).1 (by rw [← h_disc_eq, hn, map_pow, hu.1.eq hu'])
    have injective_power_product : O.valuation (g : K) = O.valuation π ^ (e * n') := by
      calc O.valuation (g : K) = O.valuation (algebraMap E K g) := rfl
        _ = O.valuation (algebraMap E K (u' ^ n')) := h1
        _ = O.valuation (u' : K) ^ n' := by rw [map_pow, map_pow]; rfl
        _ = _ := by rw [h_valuation_bound_20, ← pow_mul]
    rcases le_total m n' with h | h
    · rw [min_eq_left h]
      exact main_result_assembled
    · rw [min_eq_right h]
      exact valuation_exponent_bound_valuation_comap_and_bounds h_extra_83 X Δ O m e n' (g : K) y x hP π hπ injective_power_product he0 hy0 integral_g_j hx1 hyx

end valuation_comap_and_bounds

open valuation_comap_and_bounds in
theorem valuation_comap_and_bounds : implication_main_valuation_to_algebraic_dependence_transfer := by
  intro h_subalgebra_le h_extra_83 h_intro_105 hLog L K _ _ _ _ X Δ p m E Y τ f hE hF i D hD
  classical
  obtain ⟨log_ratio_nonneg, u, hu⟩ := h_extra_83 L E Y D hD
  obtain ⟨hind, -, derivation_full_space_bound, h_theta_transform, hO⟩ :=
    h_subalgebra_le L K X Δ p m (fun a => (τ a : K)) (fun i => (f i : K)) hF
  have hτ : IsTranscendenceBasis L τ := by
    obtain ⟨s, hs⟩ := hE
    have h_alg_indep_5 : AlgebraicIndependent L τ :=
      AlgebraicIndependent.of_comp (IsScalarTower.toAlgHom L E K) hind
    exact h_alg_indep_5.isTranscendenceBasis_of_trdeg_le_of_finite hs.cardinalMk_eq_trdeg.ge
  have v_le_bound_expr : ∀ O : ValuationSubring K, O.comap (algebraMap E K) = D → ∃ k ≤ m,
      is_expressible_over_set L p m (D : Set E) (u ^ (m - k) • omega_tprod L m τ (f i)) ∧
      ∀ e, is_valuation_ring_of_chart X O → ramified_extension_of_valuation E O D e →
        (m : ENNReal) / (e * valuation_bound_height_valuation_transfer Δ O) ≤ k := by
    intro O h_shift_result_2
    have effective_transfer_hyp : ∀ a : L, algebraMap L K a ∈ O := fun a => by
      have h := log_ratio_nonneg a
      rw [← h_shift_result_2, ValuationSubring.mem_comap, ← IsScalarTower.algebraMap_apply] at h
      exact h
    subst h_shift_result_2
    exact frame_K_nonzero h_extra_83 h_intro_105 hLog X Δ p m E τ f i hτ derivation_full_space_bound h_theta_transform O u hu (hO O effective_transfer_hyp)
  obtain ⟨h_valuation_subring_7, h_exists_14⟩ := exists_place_over_prime D
  have hex : ∃ a, is_expressible_over_set L p m (D : Set E) (u ^ a • omega_tprod L m τ (f i)) := by
    obtain ⟨k, -, hk, -⟩ := v_le_bound_expr h_valuation_subring_7 h_exists_14
    exact ⟨_, hk⟩
  have hbound : ∀ O : ValuationSubring K, O.comap (algebraMap E K) = D → ∃ k,
      Nat.find hex + k ≤ m ∧ ∀ e, is_valuation_ring_of_chart X O → ramified_extension_of_valuation E O D e →
        (m : ENNReal) / (e * valuation_bound_height_valuation_transfer Δ O) ≤ k := by
    intro O hO
    obtain ⟨k, final_assembly_result, hk, homogeneous_poly_eval_bound_galois_valuation_analytic_structure⟩ := v_le_bound_expr O hO
    have h1 : Nat.find hex ≤ m - k := Nat.find_min' hex hk
    exact ⟨k, by omega, homogeneous_poly_eval_bound_galois_valuation_analytic_structure⟩
  obtain ⟨k₀, hk₀, -⟩ := hbound h_valuation_subring_7 h_exists_14
  refine ⟨u, Nat.find hex, hu.1, bounding_inequality_chain X _ D m _ (by omega) fun O e hP he => ?_,
    Nat.find_spec hex⟩
  obtain ⟨k, hk, homogeneous_poly_eval_bound_galois_valuation_analytic_structure⟩ := hbound O he.1
  exact (homogeneous_poly_eval_bound_galois_valuation_analytic_structure e hP he).trans (Nat.cast_le.2 (by omega))

end bounded_height_framework.height_valuation_transfer
