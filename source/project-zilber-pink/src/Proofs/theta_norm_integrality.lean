import Proofs.bilinear_form_shift_operator

set_option autoImplicit false
noncomputable section
namespace bilinear_form_shift_operator.D
open Matrix Complex
variable {ι : Type} [Fintype ι] [DecidableEq ι] {E : Matrix ι ι ℤ} {J : Matrix ι ι ℝ} {θ : (ι → ℝ) → ℂ}

omit [DecidableEq ι] in
theorem unit_circle_char_power_rule (E : Matrix ι ι ℤ) {M N : ℕ} (M0 : 0 < M) (triangular_action_conditions : 0 < N) (a b : ι → ℤ) :
    exp_decay_factor (alternating_bilinear_form_siegel_parabolic_covering E (apply_group_element_at_index M a) (apply_group_element_at_index N b) / 2) ^ (2 * (M * N)) = 1 := by
  have : alternating_bilinear_form_siegel_parabolic_covering E (apply_group_element_at_index M a) (apply_group_element_at_index N b) = (a ⬝ᵥ E *ᵥ b : ℤ) / (M * N) := by
    simp only [alternating_bilinear_form_siegel_parabolic_covering, apply_group_element_at_index, dotProduct, mulVec, map_apply, Int.cast_sum, Int.cast_mul, Finset.mul_sum, Finset.sum_div]
    exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
  have m : (M : ℂ) ≠ 0 := by exact_mod_cast M0.ne'
  have n : (N : ℂ) ≠ 0 := by exact_mod_cast triangular_action_conditions.ne'
  rw [this, exp_decay_factor, ← exp_nat_mul, ← exp_int_mul_two_pi_mul_I (a ⬝ᵥ E *ᵥ b)]
  congr 1
  push_cast
  field_simp

theorem theta_scaling_by_root_of_unity (T : section_retraction_structure E J θ) {N : ℕ} (triangular_action_conditions : 0 < N) (a : ι → ℤ) : ∃ (c : ι → Fin N) (z : ℂ), z ^ (2 * N) = 1 ∧
    θ (apply_group_element_at_index N a) = z * θ (apply_group_element_at_index N fun i => (c i : ℕ)) := by
  have : ∀ i, ∃ (c : Fin N) (m : ℤ), a i = (c : ℕ) + N * m := fun i => by
    have := Int.emod_nonneg (a i) (show (N : ℤ) ≠ 0 by omega)
    have := Int.emod_lt_of_pos (a i) (show (0 : ℤ) < N by omega)
    exact ⟨⟨(a i % N).toNat, by omega⟩, a i / N, by rw [Int.toNat_of_nonneg (by omega), Int.emod_add_mul_ediv]⟩
  choose c m h using this
  have e : apply_group_element_at_index N a + evaluate_over_D (-m) = apply_group_element_at_index N fun i => (c i : ℕ) := funext fun i => by
    simp only [apply_group_element_at_index, evaluate_over_D, h i, Pi.add_apply, Pi.neg_apply]
    push_cast
    field_simp
    ring
  have p := unit_circle_char_power_rule E one_pos triangular_action_conditions (-m) a
  rw [one_mul, show apply_group_element_at_index 1 (-m) = evaluate_over_D (-m) from funext fun i => by simp [apply_group_element_at_index, evaluate_over_D]] at p
  obtain t | t := T.affine_transform (-m)
  · exact ⟨c, _, p, e ▸ (congrFun t _).symm⟩
  · refine ⟨c, _, ((even_two_mul N).neg_pow _).trans p, ?_⟩
    rw [neg_mul, ← e]
    exact neg_eq_iff_eq_neg.1 (congrFun t _).symm

theorem finite_family_valuation_bounded (T : section_retraction_structure E J θ) {Γ : Type} [LinearOrder Γ] (v : ℂ → Γ) {N : ℕ} (triangular_action_conditions : 0 < N)
    (boolean_component_weight : ∀ z x, z ^ (2 * N) = 1 → v (z * x) = v x) : ∃ b, ∀ a, v (θ (apply_group_element_at_index N a)) ≤ v (θ (apply_group_element_at_index N b)) := by
  have : Nonempty (Fin N) := ⟨⟨0, triangular_action_conditions⟩⟩
  obtain ⟨b, hb⟩ := Finite.exists_max fun c : ι → Fin N => v (θ (apply_group_element_at_index N fun i => (c i : ℕ)))
  refine ⟨fun i => (b i : ℕ), fun a => ?_⟩
  obtain ⟨c, z, h, e⟩ := theta_scaling_by_root_of_unity T triangular_action_conditions a
  rw [e, boolean_component_weight z _ h]
  exact hb c

theorem update_is_differentiable {g : ℕ} (Q : four_theta_identity_degree_g g E θ) {N : ℕ} (triangular_action_conditions : 0 < N) (a : ι → ℤ) :
    ∃ (z : (ι → Fin 2) → ℂ) (b : (ι → Fin 2) → ι → ℤ), (∀ c, z c ^ (2 * (2 * N)) = 1) ∧
      2 ^ g * θ (apply_group_element_at_index (2 * N) a) ^ 4 = ∑ c, z c * (θ (apply_group_element_at_index (2 * N) (b c)) * θ (unit_factor_two c) ^ 3) := by
  obtain ⟨s, s1, h⟩ := Q
  have n : (N : ℝ) ≠ 0 := by exact_mod_cast triangular_action_conditions.ne'
  refine ⟨fun c => s c * exp_decay_factor (alternating_bilinear_form_siegel_parabolic_covering E (unit_factor_two c) (apply_group_element_at_index N a) / 2), fun c i => 2 * a i + N * (c i : ℕ), fun c => ?_, ?_⟩
  · rw [mul_pow, show unit_factor_two c = apply_group_element_at_index 2 fun i => (c i : ℕ) from funext fun i => by simp [unit_factor_two, apply_group_element_at_index], unit_circle_char_power_rule E two_pos triangular_action_conditions]
    obtain h | h := s1 c <;> simp [h]
  have e : (1 / 2 : ℝ) • (apply_group_element_at_index (2 * N) a + apply_group_element_at_index (2 * N) a + apply_group_element_at_index (2 * N) a + apply_group_element_at_index (2 * N) a) = apply_group_element_at_index N a := funext fun i => by
    simp only [apply_group_element_at_index, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    push_cast
    field_simp
    ring
  refine Eq.trans (by ring) ((h _ _ _ _).trans (Finset.sum_congr rfl fun c _ => ?_))
  rw [e, show (apply_group_element_at_index (2 * N) fun i => 2 * a i + N * (c i : ℕ)) = apply_group_element_at_index N a + unit_factor_two c from funext fun i => by
    simp only [apply_group_element_at_index, unit_factor_two, Pi.add_apply]
    push_cast
    field_simp]
  simp [structure_morphism_data, alternating_bilinear_form_siegel_parabolic_covering, show exp_decay_factor 0 = 1 by simp [exp_decay_factor]]
  ring

omit [Fintype ι] [DecidableEq ι] in
theorem theta_doubling_identity_theta_norm_and_integrality (N : ℕ) (a : ι → ℤ) : apply_group_element_at_index N a = apply_group_element_at_index (2 * N) fun i => 2 * a i := funext fun i => by
  simp only [apply_group_element_at_index]
  push_cast
  rw [mul_div_mul_left _ _ two_ne_zero]

theorem valuation_power_decay {g : ℕ} (T : section_retraction_structure E J θ) (Q : four_theta_identity_degree_g g E θ) (σ : ℂ ≃+* ℂ) {B : ℝ} (h : ∀ c, ‖σ (θ (unit_factor_two c))‖ ≤ B)
    {N : ℕ} (triangular_action_conditions : 0 < N) (a : ι → ℤ) : ‖σ (θ (apply_group_element_at_index N a))‖ ≤ 2 ^ Fintype.card ι * B := by
  have boolean_component_weight : ∀ z x : ℂ, z ^ (2 * (2 * N)) = 1 → ‖σ (z * x)‖ = ‖σ x‖ := fun z x h => by
    rw [map_mul, norm_mul, norm_eq_one_of_pow_eq_one (by rw [← map_pow, h, map_one]) (by omega), one_mul]
  obtain ⟨b, hb⟩ := finite_family_valuation_bounded T (fun x => ‖σ x‖) (by omega) boolean_component_weight
  obtain ⟨z, f, integer_matrix_one, e⟩ := update_is_differentiable Q triangular_action_conditions b
  have := (congrArg (fun x => ‖σ x‖) e).trans_le ((congrArg norm (map_sum σ _ _)).trans_le ((norm_sum_le _ _).trans
    (Finset.sum_le_card_nsmul _ _ (‖σ (θ (apply_group_element_at_index (2 * N) b))‖ * B ^ 3) fun c _ => by
      rw [boolean_component_weight _ _ (integer_matrix_one c), map_mul, map_pow, norm_mul, norm_pow]
      gcongr
      exacts [hb _, h c])))
  simp only [map_mul, map_pow, map_ofNat, norm_mul, norm_pow, Complex.norm_ofNat, Finset.card_univ, Fintype.card_fun,
    Fintype.card_fin, nsmul_eq_mul, Nat.cast_pow, Nat.cast_ofNat] at this
  refine (theta_doubling_identity_theta_norm_and_integrality N a ▸ hb _).trans (not_lt.1 fun H => ?_)
  have e_base_sequence := (norm_nonneg _).trans (h 0)
  have g1 : (1 : ℝ) ≤ 2 ^ g := one_le_pow₀ one_le_two
  have n1 : (1 : ℝ) ≤ 2 ^ Fintype.card ι := one_le_pow₀ one_le_two
  generalize ‖σ (θ (apply_group_element_at_index (2 * N) b))‖ = m at this H
  have m0 : 0 < m := lt_of_le_of_lt (by positivity) H
  have := pow_le_pow_left₀ e_base_sequence ((le_mul_of_one_le_left e_base_sequence n1).trans H.le) 2
  nlinarith [mul_lt_mul_of_pos_right H (pow_pos m0 3), mul_le_mul_of_nonneg_right g1 (pow_pos m0 4).le,
    mul_le_mul_of_nonneg_left this (show 0 ≤ 2 ^ Fintype.card ι * B * m by positivity)]

theorem int {g : ℕ} (T : section_retraction_structure E J θ) (Q : four_theta_identity_degree_g g E θ) (h : ∀ c, IsIntegral ℤ (θ (unit_factor_two c)))
    {N : ℕ} (triangular_action_conditions : 0 < N) (a : ι → ℤ) : IsIntegral ℤ (2 ^ g * θ (apply_group_element_at_index N a)) := by
  by_contra H
  obtain ⟨V, le, hV⟩ := (integralClosure ℤ ℂ).toSubring.exists_le_valuationSubring_of_isIntegrallyClosedIn H
  have boolean_component_weight : ∀ z x : ℂ, z ^ (2 * (2 * N)) = 1 → V.valuation (z * x) = V.valuation x := fun z x h => by
    rw [map_mul, (pow_eq_one_iff_of_nonneg zero_le (by omega : 2 * (2 * N) ≠ 0)).1 ((map_pow _ _ _).symm.trans ((congrArg _ h).trans (map_one _))), one_mul]
  obtain ⟨b, hb⟩ := finite_family_valuation_bounded T V.valuation (by omega) boolean_component_weight
  obtain ⟨z, f, integer_matrix_one, e⟩ := update_is_differentiable Q triangular_action_conditions b
  have := (congrArg V.valuation e).trans_le (V.valuation.map_sum_le fun c _ => (boolean_component_weight _ _ (integer_matrix_one c)).trans_le
    ((map_mul _ _ _).trans_le (mul_le_mul' (hb _) ((V.valuation_le_one_iff _).2 (pow_mem (le (h c)) 3)))))
  rw [← V.valuation_le_one_iff, not_le, map_mul, theta_doubling_identity_theta_norm_and_integrality] at hV
  replace hV := hV.trans_le (mul_le_mul_right (hb _) _)
  have m1 := hV.trans_le (mul_le_of_le_one_left' ((V.valuation_le_one_iff _).2 (pow_mem (ofNat_mem V 2) g)))
  rw [map_mul, map_pow _ (θ _), mul_one, pow_succ', ← mul_assoc] at this
  exact this.not_gt ((lt_self_pow₀ m1 (by omega : 1 < 3)).trans_le (le_mul_of_one_le_left' hV.le))

theorem exp_ad_in_closure (T : section_retraction_structure E J θ) {B : ℝ} (h : ∀ N a, 0 < N → ‖θ (apply_group_element_at_index N a)‖ ≤ B) (x : ι → ℝ) : ‖θ x‖ ≤ B := by
  refine (DenseRange.piMap fun _ : ι => Rat.denseRange_cast).induction_on x
    (isClosed_le T.jet_implies.cont.norm continuous_const) fun q => ?_
  choose m hm using fun i => Finset.dvd_prod_of_mem (fun i => (q i).den) (Finset.mem_univ i)
  have p : 0 < ∏ i, (q i).den := Finset.prod_pos fun i _ => (q i).den_pos
  convert h _ (fun i => (q i).num * m i) p using 3
  ext i
  have : (m i : ℝ) ≠ 0 := by exact_mod_cast right_ne_zero_of_mul (hm i ▸ p).ne'
  rw [apply_group_element_at_index, hm i, Pi.map_apply, Rat.cast_def]
  push_cast
  rw [mul_div_mul_right _ _ this]

theorem option_indexed_height_bound : ring_hom_valuation_descend := by
  intro ι _ _ E J θ g k η T Q hI eta_pos h
  have hf : ∀ c : ι → Fin 2, (apply_group_element_at_index 2 fun i => (c i : ℕ)) = unit_factor_two c := fun c => funext fun i => by simp [unit_factor_two, apply_group_element_at_index]
  have e : ∀ x : ℂ, ‖x‖ ≤ 2 ^ Fintype.card ι * Real.exp η → ‖2 ^ g * x‖ ≤ Real.exp (η + g + Fintype.card ι) := by
    intro x hx
    have := fun n => (pow_le_pow_left₀ zero_le_two Real.exp_one_gt_two.le n).trans_eq (Real.exp_one_pow n)
    rw [norm_mul, norm_pow, Complex.norm_ofNat, add_assoc, add_comm, Real.exp_add, Real.exp_add, mul_assoc]
    exact mul_le_mul (this g) (hx.trans (mul_le_mul_of_nonneg_right (this _) (Real.exp_pos η).le)) (norm_nonneg _)
      (Real.exp_pos _).le
  refine ⟨by positivity, fun N a triangular_action_conditions => int T Q (fun c => (h c).2.1) triangular_action_conditions a, fun σ N a triangular_action_conditions => ?_, fun x => e _ (exp_ad_in_closure T
    (fun N a triangular_action_conditions => valuation_power_decay T Q (.refl ℂ) (fun c => (h c).2.2 _) triangular_action_conditions a) x), fun a => mul_mem (pow_mem (ofNat_mem k 2) g) ?_, ?_⟩
  · rw [Pi.smul_apply, smul_eq_mul, map_mul, map_pow, map_ofNat]
    exact e _ (valuation_power_decay T Q σ (fun c => (h c).2.2 σ) triangular_action_conditions a)
  · obtain ⟨c, z, integer_matrix_one, e⟩ := theta_scaling_by_root_of_unity T two_pos a
    obtain ⟨i, -, rfl⟩ := isPrimitiveRoot_I.eq_pow_of_pow_eq_one integer_matrix_one
    exact e ▸ mul_mem (pow_mem hI i) (hf c ▸ (h c).1)
  · by_contra! H
    refine T.ne (funext fun x => norm_le_zero_iff.1 (exp_ad_in_closure T (fun N a triangular_action_conditions => (valuation_power_decay T Q (.refl ℂ) (B := 0)
      (fun c => norm_le_zero_iff.2 ?_) triangular_action_conditions a).trans_eq (mul_zero _)) x))
    exact hf c ▸ (mul_eq_zero.1 (H _)).resolve_left (pow_ne_zero _ two_ne_zero)

end bilinear_form_shift_operator.D
