module
public import Proofs.height_one_valuation_tower

@[expose] public section

noncomputable section
namespace bounded_height_framework_2.gaussian_theta_transformations.smooth_frame_approximation_height_bounds.valuation_height_one_bounds
open NumberField IsDedekindDomain Module

def valuation_subring_of_field_extension {L K : Type} [Field L] [NumberField L] [Field K] [Algebra L K] (O : Subalgebra (𝓞 L) K)
    (h : ∀ x : K, x ∈ O ∨ x⁻¹ ∈ O) : ValuationSubring K where
  toSubring := O.toSubring
  mem_or_inv_mem' := h

section l_function_analytic
variable {L : Type} [Field L] [NumberField L] (w : HeightOneSpectrum (𝓞 L))

theorem valuation_as_exp_of_negative_order {c : L} (hc : c ≠ 0) : w.valuation L c = WithZero.exp (-valuation_log_gaussian_theta_transformations w c) := by
  unfold valuation_log_gaussian_theta_transformations
  rw [neg_neg, WithZero.exp_log ((Valuation.ne_zero_iff _).2 hc)]

theorem valuation_le_one_iff_weight_nonneg {c : L} (hc : c ≠ 0) : w.valuation L c ≤ 1 ↔ 0 ≤ valuation_log_gaussian_theta_transformations w c := by
  rw [valuation_as_exp_of_negative_order w hc, WithZero.exp_le_one_iff, neg_nonpos]

theorem valuation_lt_one_iff_weight_pos {c : L} (hc : c ≠ 0) : w.valuation L c < 1 ↔ 0 < valuation_log_gaussian_theta_transformations w c := by
  rw [valuation_as_exp_of_negative_order w hc, WithZero.exp_lt_one_iff, neg_lt_zero]

theorem normalized_valuation_mul {x y : L} (hx : x ≠ 0) (hy : y ≠ 0) :
    valuation_log_gaussian_theta_transformations w (x * y) = valuation_log_gaussian_theta_transformations w x + valuation_log_gaussian_theta_transformations w y := by
  unfold valuation_log_gaussian_theta_transformations
  rw [map_mul, WithZero.log_mul ((Valuation.ne_zero_iff _).2 hx) ((Valuation.ne_zero_iff _).2 hy)]
  ring

theorem weight_inv (x : L) : valuation_log_gaussian_theta_transformations w x⁻¹ = -valuation_log_gaussian_theta_transformations w x := by
  unfold valuation_log_gaussian_theta_transformations
  rw [map_inv₀, WithZero.log_inv]

theorem weight_zpow (x : L) (k : ℤ) : valuation_log_gaussian_theta_transformations w (x ^ k) = k * valuation_log_gaussian_theta_transformations w x := by
  unfold valuation_log_gaussian_theta_transformations
  rw [map_zpow₀, WithZero.log_zpow, smul_eq_mul]
  ring

theorem abs_norm_ne_zero : (Ideal.absNorm w.asIdeal : L) ≠ 0 :=
  Nat.cast_ne_zero.2 fun h => w.ne_bot (Ideal.absNorm_eq_zero_iff.1 h)

theorem abs_norm_weight_positive : 0 < valuation_log_gaussian_theta_transformations w (Ideal.absNorm w.asIdeal : L) := by
  have h := (w.valuation_lt_one_iff_mem (K := L) _).2 (Ideal.absNorm_mem w.asIdeal)
  have h' : w.valuation L (Ideal.absNorm w.asIdeal : L) < 1 := by simpa using h
  exact (valuation_lt_one_iff_weight_pos w (abs_norm_ne_zero w)).1 h'

end l_function_analytic

section good_bound_structure_ackermann_iterate_bounds_3
variable {L L' : Type} [Field L] [NumberField L] [Field L'] [NumberField L'] [Algebra L L']
  {w : HeightOneSpectrum (𝓞 L)} {w' : HeightOneSpectrum (𝓞 L')}

theorem valuation_le_one_iff_compatible (h : compatible_valuations w w') (c : L) :
    w'.valuation L' (algebraMap L L' c) ≤ 1 ↔ w.valuation L c ≤ 1 := by
  rcases eq_or_ne c 0 with rfl | hc
  · simp
  have hc' : algebraMap L L' c ≠ 0 := (map_ne_zero _).2 hc
  have key := h c⁻¹
  rw [map_inv₀, valuation_lt_one_iff_weight_pos _ (inv_ne_zero hc'), valuation_lt_one_iff_weight_pos _ (inv_ne_zero hc),
    weight_inv, weight_inv] at key
  rw [valuation_le_one_iff_weight_nonneg _ hc', valuation_le_one_iff_weight_nonneg _ hc]
  constructor
  · intro h1; by_contra h2; push_neg at h2; have := key.2 (by omega); omega
  · intro h1; by_contra h2; push_neg at h2; have := key.1 (by omega); omega

theorem weight_scaling_under_compatible (h : compatible_valuations w w') :
    ∃ e : ℤ, 0 < e ∧ ∀ y : L, y ≠ 0 → valuation_log_gaussian_theta_transformations w' (algebraMap L L' y) = e * valuation_log_gaussian_theta_transformations w y := by
  obtain ⟨π, hπ⟩ := w.valuation_exists_uniformizer L
  have pi_ne_zero_2 : π ≠ 0 := by
    rintro rfl
    simp only [map_zero] at hπ
    exact WithZero.exp_ne_zero hπ.symm
  have hpo : valuation_log_gaussian_theta_transformations w π = 1 := by
    unfold valuation_log_gaussian_theta_transformations
    rw [hπ]
    rfl
  have hπ' : algebraMap L L' π ≠ 0 := (map_ne_zero _).2 pi_ne_zero_2
  refine ⟨valuation_log_gaussian_theta_transformations w' (algebraMap L L' π), ?_, fun y hy => ?_⟩
  · rw [← valuation_lt_one_iff_weight_pos _ hπ', h π, valuation_lt_one_iff_weight_pos _ pi_ne_zero_2, hpo]
    exact one_pos
  set k := valuation_log_gaussian_theta_transformations w y
  set u := y * π ^ (-k) with hu
  have hu0 : u ≠ 0 := mul_ne_zero hy (zpow_ne_zero _ pi_ne_zero_2)
  have hpu : valuation_log_gaussian_theta_transformations w u = 0 := by
    rw [hu, normalized_valuation_mul _ hy (zpow_ne_zero _ pi_ne_zero_2), weight_zpow, hpo]
    ring
  have hu' : algebraMap L L' u ≠ 0 := (map_ne_zero _).2 hu0
  have h1 := (valuation_le_one_iff_compatible h u).2 ((valuation_le_one_iff_weight_nonneg _ hu0).2 hpu.ge)
  have h2 := (valuation_le_one_iff_compatible h u⁻¹).2 ((valuation_le_one_iff_weight_nonneg _ (inv_ne_zero hu0)).2
    (by rw [weight_inv, hpu]; rfl))
  rw [valuation_le_one_iff_weight_nonneg _ hu'] at h1
  rw [map_inv₀, valuation_le_one_iff_weight_nonneg _ (inv_ne_zero hu'), weight_inv] at h2
  have h_y_le_u_sq : y = u * π ^ k := by
    rw [hu, mul_assoc, ← zpow_add₀ pi_ne_zero_2, neg_add_cancel, zpow_zero, mul_one]
  rw [h_y_le_u_sq, map_mul, map_zpow₀, normalized_valuation_mul _ hu' (zpow_ne_zero _ hπ'), weight_zpow,
    mul_comm (valuation_log_gaussian_theta_transformations w' (algebraMap L L' π)) k]
  omega

end good_bound_structure_ackermann_iterate_bounds_3

theorem exterior_power_matrix_det {R M : Type*} [CommRing R] [AddCommGroup M] [Module R M] {n : ℕ}
    (a : Fin n → Fin n → R) (v : Fin n → M) :
    exteriorPower.ιMulti R n (fun j => ∑ k, a j k • v k) = (Matrix.of a).det • exteriorPower.ιMulti R n v := by
  let e := Pi.basisFun R (Fin n)
  let F := (exteriorPower.ιMulti R n (M := M)).compLinearMap (Fintype.linearCombination R v)
  have hF : F = e.det.smulRight (F e) := by
    refine e.ext_alternating fun u hu => ?_
    let σ := Equiv.ofBijective u (Finite.injective_iff_bijective.1 hu)
    have hσ : (fun i => e (u i)) = e ∘ σ := rfl
    rw [hσ, AlternatingMap.smulRight_apply, F.map_perm, e.det.map_perm, e.det_self]
    simp
  have factorization_eq_2 : F e = exteriorPower.ιMulti R n v := by
    simp [F, e, Fintype.linearCombination_apply, Pi.single_apply]
  have := congrArg (fun G => G a) hF
  simp only [AlternatingMap.smulRight_apply, Pi.basisFun_det_apply, factorization_eq_2, e] at this
  rw [← this]
  simp [F, Fintype.linearCombination_apply]

theorem derivation_adjoin_decomposition {L K : Type} [Field L] [Field K] [Algebra L K] {g : ℕ} (O : Set K)
    (hO : ∀ x : K, x ∈ O ∨ x⁻¹ ∈ O) (T : Fin g → K)
    (h_deformation : ∀ f ∈ O, ∃ a : Fin g → K, (∀ i, a i ∈ O) ∧
      KaehlerDifferential.D L K f = ∑ i, a i • KaehlerDifferential.D L K (T i)) (y : K) :
    ∃ a : Fin g → K, KaehlerDifferential.D L K y = ∑ i, a i • KaehlerDifferential.D L K (T i) := by
  rcases hO y with h | h
  · obtain ⟨a, -, ha⟩ := h_deformation y h
    exact ⟨a, ha⟩
  · obtain ⟨a, -, ha⟩ := h_deformation _ h
    refine ⟨fun i => -y ^ 2 * a i, ?_⟩
    have hinv := (KaehlerDifferential.D L K).leibniz_inv y⁻¹
    rw [inv_inv] at hinv
    rw [hinv, ha, Finset.smul_sum]
    simp only [smul_smul]

theorem kaehler_differential_base_change_valuation_height_one_bounds {L₁ K₁ L₄ field_data_2 : Type} [Field L₁] [Field K₁] [Field L₄] [Field field_data_2]
    [Algebra L₁ K₁] [Algebra L₁ L₄] [Algebra L₄ field_data_2] [Algebra K₁ field_data_2] [Algebra L₁ field_data_2]
    [IsScalarTower L₁ K₁ field_data_2] [IsScalarTower L₁ L₄ field_data_2] {g : ℕ} (T : Fin g → K₁) (y : K₁) (a : Fin g → K₁)
    (h : KaehlerDifferential.D L₁ K₁ y = ∑ i, a i • KaehlerDifferential.D L₁ K₁ (T i)) :
    KaehlerDifferential.D L₄ field_data_2 (algebraMap K₁ field_data_2 y) =
      ∑ i, algebraMap K₁ field_data_2 (a i) • KaehlerDifferential.D L₄ field_data_2 (algebraMap K₁ field_data_2 (T i)) := by
  have := congrArg (KaehlerDifferential.map L₁ L₄ K₁ field_data_2) h
  rw [KaehlerDifferential.map_D, map_sum] at this
  simp only [map_smul, KaehlerDifferential.map_D] at this
  rw [this]
  exact Finset.sum_congr rfl fun i _ => (algebraMap_smul field_data_2 (a i) _).symm

theorem height_one_summable_bound_valuation_height_one_bounds_2 : height_one_summable_bound_valuation_height_one_bounds_3 := by
  intro g L K _ _ _ _ m ℓ hfin hle
  classical
  set s := hfin.toFinset
  have hs : ∀ w ∉ s, ℓ w = 0 := fun w hw => by simpa [s] using hw
  rw [finsum_eq_sum ℓ hfin]
  have e₁ : ∀ x : ℝ, ENNReal.ofReal x = ENNReal.ofReal (max x 0) := fun x => by
    rw [ENNReal.ofReal_max, ENNReal.ofReal_zero, max_eq_left zero_le]
  set P := ∑ w ∈ s, max (ℓ w) 0
  set Q := ∑ w ∈ s, max (-ℓ w) 0
  have hP0 : 0 ≤ P := Finset.sum_nonneg fun _ _ => le_max_right _ _
  have h_log_height_nonneg_2 : 0 ≤ Q := Finset.sum_nonneg fun _ _ => le_max_right _ _
  have hpos : ENNReal.ofReal P ≤ ∑' w, (m.global_height_at_place w).toENNReal := by
    rw [ENNReal.ofReal_sum_of_nonneg fun w _ => le_max_right _ _]
    refine le_trans (Finset.sum_le_sum fun w _ => ?_) (ENNReal.sum_le_tsum s)
    rw [← e₁, ← EReal.real_coe_toENNReal]
    exact EReal.toENNReal_le_toENNReal (hle w)
  have hneg : ∑' w, (-m.global_height_at_place w).toENNReal ≤ ENNReal.ofReal Q := by
    rw [ENNReal.ofReal_sum_of_nonneg fun w _ => le_max_right _ _]
    calc ∑' w, (-m.global_height_at_place w).toENNReal ≤ ∑' w, ENNReal.ofReal (-ℓ w) := ENNReal.tsum_le_tsum fun w => by
          rw [← EReal.real_coe_toENNReal, EReal.coe_neg]
          exact EReal.toENNReal_le_toENNReal (EReal.neg_le_neg_iff.2 (hle w))
      _ = ∑ w ∈ s, ENNReal.ofReal (-ℓ w) := tsum_eq_sum fun w hw => by
          rw [hs w hw, neg_zero, ENNReal.ofReal_zero]
      _ = _ := Finset.sum_congr rfl fun w _ => e₁ _
  unfold transcendence_basis_data_gaussian_theta_transformations.total_height_sum
  calc ((∑ w ∈ s, ℓ w : ℝ) : EReal) = (ENNReal.ofReal P : EReal) - (ENNReal.ofReal Q : EReal) := by
        rw [EReal.coe_ennreal_ofReal, EReal.coe_ennreal_ofReal, max_eq_left hP0, max_eq_left h_log_height_nonneg_2,
          ← EReal.coe_sub, ← Finset.sum_sub_distrib]
        exact congrArg _ (Finset.sum_congr rfl fun w _ => (max_zero_sub_max_neg_zero_eq_self (ℓ w)).symm)
    _ ≤ _ := EReal.sub_le_sub (EReal.coe_ennreal_le_coe_ennreal_iff.2 hpos)
        (EReal.coe_ennreal_le_coe_ennreal_iff.2 hneg)

end bounded_height_framework_2.gaussian_theta_transformations.smooth_frame_approximation_height_bounds.valuation_height_one_bounds
