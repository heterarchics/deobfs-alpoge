module
public import Proofs.cusp_function_analyticity

@[expose] public section

namespace valuation_height_bounds_4

open diophantine_approximation_height_bounds IsDedekindDomain NumberField Real Module UpperHalfPlane Matrix CongruenceSubgroup
open valuation_height_bounds_4.modular_form_q_expansion_2
open scoped MatrixGroups ModularForm

theorem combined_hypotheses_for_nonvanishing_main : combined_hypotheses_for_nonvanishing := by
  classical
  intro hMod hInt h_eigenvalue computable_expression height_with_unity_prepended h_field_embedding gaussian_theta_chain h_prop_2 p n s k _ κ ρ S J a b c F _ _ φ j x y τ w hp hT
    hκ hρ hc ha hb haJ h_left_kernel_3 hlead hj hx hy degree_bound_eq_2 h_submodule_pow_le hxw hyw house_zero_eq_zero_house_function_and_theta_polynomials
  have hp1 : 1 < p := (Fact.out : p.Prime).one_lt
  have hp0 : 0 < p := by omega
  have hp' : (p : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hp0.ne'
  set M : ℕ := p ^ 8 with hM
  have omega1_relation : M ≠ 0 := by positivity
  obtain ⟨L, v, boolean_component_weight, h_phi_eq_i, boolean_component, hint, complex_sign_to_zmod2⟩ := h_field_embedding F φ w M (Nat.one_le_iff_ne_zero.mpr omega1_relation)
  set ζ : ℂ := Complex.exp (2 * π * Complex.I / M) with hζ
  have h_prim_root_4 : IsPrimitiveRoot ζ M := Complex.isPrimitiveRoot_exp M omega1_relation
  have h_mem_l : ζ ∈ L := boolean_component ζ h_prim_root_4.pow_eq_one
  set h_z_eq_kappa : L := ⟨ζ, h_mem_l⟩
  have h_prim_root : IsPrimitiveRoot h_z_eq_kappa M := IsPrimitiveRoot.coe_submonoidClass_iff.mp h_prim_root_4
  have valuation_is_one : v h_z_eq_kappa = 1 := root_of_unity_abs_value_one v omega1_relation h_prim_root.pow_eq_one
  have h_ne_zero_3 : h_z_eq_kappa ≠ 0 := h_prim_root.ne_zero omega1_relation
  have hvp : v (p : L) = 1 := (complex_sign_to_zmod2 (p : F) (p : L) (by simp)).2 h_submodule_pow_le
  have norm_bound_3 : v (M : L) = 1 := by simp [hM, hvp]
  have hpL : (p : L) ≠ 0 := fun h => by simp [h] at hvp
  have h_rank_bound_4 : (ZMod.stdAddChar (1 : ZMod p) : ℂ) ^ p = 1 := by
    rw [← AddChar.map_nsmul_eq_pow]
    simp
  have h_std_char_mem : (ZMod.stdAddChar (1 : ZMod p) : ℂ) ∈ L := by
    apply boolean_component
    rw [hM, pow_succ', pow_mul, h_rank_bound_4, one_pow]
  have cyclotomic_mem_l : ∀ b : cyclotomic_subring p, (b : ℂ) ∈ L := by
    have hle : cyclotomic_subring p ≤ L.toSubring := by
      unfold cyclotomic_subring
      exact Subring.closure_le.mpr (Set.singleton_subset_iff.mpr h_std_char_mem)
    exact fun b => hle b.2
  have h_is_integral_5 : ∀ b : cyclotomic_subring p, IsIntegral ℤ (b : ℂ) := by
    have hi : IsIntegral ℤ (ZMod.stdAddChar (1 : ZMod p) : ℂ) :=
      IsIntegral.of_pow hp0 (by rw [h_rank_bound_4]; exact isIntegral_one)
    have hle : cyclotomic_subring p ≤ (integralClosure ℤ ℂ).toSubring := by
      unfold cyclotomic_subring
      exact Subring.closure_le.mpr (Set.singleton_subset_iff.mpr hi)
    exact fun b => hle b.2
  set B := nonarchimedean_unit_subring v boolean_component_weight with hB
  have h_bound_3 : ∀ i : ℕ, ((p : L) ^ i)⁻¹ ∈ B := fun i => by
    change v _ ≤ 1
    rw [map_inv₀, map_pow, hvp, one_pow, inv_one]
  have cyclotomic_mem_b : ∀ b : cyclotomic_subring p, (⟨b, cyclotomic_mem_l b⟩ : L) ∈ B := fun b => hint _ (h_is_integral_5 b)
  have h_pow_in_b : ∀ i : ℕ, h_z_eq_kappa ^ i ∈ B := fun i => by
    change v _ ≤ 1
    rw [map_pow, valuation_is_one, one_pow]
  obtain ⟨K, _, χ, hχ⟩ := h_prop_2 p L v boolean_component_weight cyclotomic_mem_l hint
  have point_separation : χ (p : cyclotomic_subring p) ≠ 0 := by
    intro h
    rw [hχ (p : cyclotomic_subring p) (p : L) (by simp), hvp] at h
    exact lt_irrefl _ h
  choose tau_to_symplectic hc1 norm_inv_two_complex_le_one hc3 h_c_sq_bound using fun γ : SL(2, ZMod p) => computable_expression p n s k κ ρ S γ hMod hp hT hκ hρ
  set t : ℕ := (n + p * s) / 24 with ht
  let supported_by_K_only : SL(2, ZMod p) → ℕ → (Fin 3 → ZMod p) → L := fun γ m z =>
    ((p : L) ^ 6)⁻¹ * ⟨(p : ℂ) ^ 6 * tau_to_symplectic γ m z, cyclotomic_mem_l ⟨_, norm_inv_two_complex_le_one γ m z⟩⟩
  have supported_by_k : ∀ γ m z, ((supported_by_K_only γ m z : L) : ℂ) = tau_to_symplectic γ m z := by
    intro γ m z
    simp only [supported_by_K_only]
    push_cast
    field_simp
  have h_supported_in_b : ∀ γ m z, supported_by_K_only γ m z ∈ B := fun γ m z => B.mul_mem (h_bound_3 6) (cyclotomic_mem_b ⟨_, norm_inv_two_complex_le_one γ m z⟩)
  let meet_step_map := {γ : SL(2, ZMod p) // ((γ⁻¹ : SL(2, ZMod p)).1 * J * γ.1) 1 0 ≠ 0}
  have exists_supported_eq_one : ∀ i : meet_step_map, ∃ z, v (supported_by_K_only i.1 t z) = 1 := by
    intro i
    obtain ⟨z, hz⟩ := hlead i.1 i.2 K χ (fun z => ⟨(p : ℂ) ^ 6 * tau_to_symplectic i.1 t z, norm_inv_two_complex_le_one i.1 t z⟩) point_separation
      (fun z => by
        change (p : ℂ) ^ 6 * tau_to_symplectic i.1 t z = _
        rw [h_c_sq_bound i.1 z])
    refine ⟨z, ?_⟩
    have h1 : v ⟨(p : ℂ) ^ 6 * tau_to_symplectic i.1 t z, cyclotomic_mem_l ⟨_, norm_inv_two_complex_le_one i.1 t z⟩⟩ = 1 :=
      le_antisymm (hint _ (h_is_integral_5 ⟨_, norm_inv_two_complex_le_one i.1 t z⟩)) (not_lt.mp fun h => hz ((hχ _ _ rfl).mpr h))
    simp only [supported_by_K_only, map_mul, map_inv₀, map_pow, hvp, one_pow, inv_one, one_mul, h1]
  have h_card_sl2_bound : Fintype.card SL(2, ZMod p) ≤ p ^ 4 := by
    calc Fintype.card SL(2, ZMod p) ≤ Fintype.card (Fin 2 → Fin 2 → ZMod p) :=
          Fintype.card_le_of_injective (fun g : SL(2, ZMod p) => (g : Fin 2 → Fin 2 → ZMod p))
            Subtype.val_injective
      _ = p ^ 4 := by simp [ZMod.card]; ring
  have h_card_eq_degree : Fintype.card meet_step_map * Fintype.card (Fin 3 → ZMod p) < M := by
    have h2 : Fintype.card (Fin 3 → ZMod p) = p ^ 3 := by simp [ZMod.card]
    calc _ ≤ p ^ 4 * p ^ 3 := by
          rw [h2]; exact Nat.mul_le_mul_right _ ((Fintype.card_subtype_le _).trans h_card_sl2_bound)
      _ < p ^ 8 := by rw [← pow_add]; exact Nat.pow_lt_pow_right hp1 (by norm_num)
  obtain ⟨e, he⟩ := gaussian_theta_chain L v meet_step_map (Fin 3 → ZMod p) (fun i z => supported_by_K_only i.1 t z) M h_z_eq_kappa boolean_component_weight h_prim_root norm_bound_3
    h_card_eq_degree (fun i z => h_supported_in_b i.1 t z) exists_supported_eq_one
  let f_gamma_sum : SL(2, ZMod p) → L := fun γ => ∑ z, h_z_eq_kappa ^ e z * supported_by_K_only γ t z
  have gamma_in_bset : ∀ γ, f_gamma_sum γ ∈ B := fun γ =>
    B.sum_mem fun z _ => B.mul_mem (h_pow_in_b _) (h_supported_in_b γ t z)
  obtain ⟨q, hq⟩ : 24 ∣ n + p * s := by
    rcases hT with ⟨hn, z_sub_x_ne_zero, ⟨h3, rfl, rfl⟩ | ⟨h3, rfl, rfl⟩⟩ <;> omega
  have helper_prop_in_P : t = q := by rw [ht, hq]; omega
  set r : ℕ := (n + p * s) / 2 with hr
  have hrq : r = 12 * q := by rw [hr, hq]; omega
  have h_n_le_19 : n ≤ 19 := by rcases hT.1 with h | h | h | h <;> omega
  set m' : ℕ := (p - n) / 2 + 1 with hm'
  let shifted_weierstrass_p_weierstrass_curve_parametrization : L := ⟨φ x, h_phi_eq_i x⟩
  let j_invariant_from_period_pair : L := ⟨φ j, h_phi_eq_i j⟩
  have h_j_bound : 1 < v j_invariant_from_period_pair := (complex_sign_to_zmod2 j j_invariant_from_period_pair rfl).1 degree_bound_eq_2
  have h_j_invariant_ne_zero : j_invariant_from_period_pair ≠ 0 := fun h => by rw [h, map_zero] at h_j_bound; linarith
  have hvx : v shifted_weierstrass_p_weierstrass_curve_parametrization < 1 := by
    by_cases hx0 : x = 0
    · have : shifted_weierstrass_p_weierstrass_curve_parametrization = 0 := by ext; simp [shifted_weierstrass_p_weierstrass_curve_parametrization, hx0]
      rw [this, map_zero];      norm_num
    · have hinv : 1 < w.valuation F x⁻¹ := by
        rw [map_inv₀]
        exact (one_lt_inv₀ ((Valuation.pos_iff _).mpr hx0)).mpr hxw
      have h1 := (complex_sign_to_zmod2 x⁻¹ shifted_weierstrass_p_weierstrass_curve_parametrization⁻¹ (by simp [shifted_weierstrass_p_weierstrass_curve_parametrization])).1 hinv
      have h_param_ne_zero : shifted_weierstrass_p_weierstrass_curve_parametrization ≠ 0 := fun h => by rw [h, _root_.inv_zero, map_zero] at h1; linarith
      rw [map_inv₀] at h1
      exact (one_lt_inv₀ (v.pos h_param_ne_zero)).mp h1
  let antisymmetric_bilinear_form : L := shifted_weierstrass_p_weierstrass_curve_parametrization / j_invariant_from_period_pair ^ (p - 1)
  have hvs : v antisymmetric_bilinear_form < 1 := by
    have h1 : 1 ≤ v j_invariant_from_period_pair ^ (p - 1) := one_le_pow₀ h_j_bound.le
    calc v antisymmetric_bilinear_form = v shifted_weierstrass_p_weierstrass_curve_parametrization / v j_invariant_from_period_pair ^ (p - 1) := by simp [antisymmetric_bilinear_form, map_div₀, map_pow]
      _ ≤ v shifted_weierstrass_p_weierstrass_curve_parametrization := div_le_self (v.nonneg _) h1
      _ < 1 := hvx
  have h_antisym_form_in_b : antisymmetric_bilinear_form ∈ B := hvs.le
  let constL : SL(2, ZMod p) → L := fun γ =>
    (if (a ᵥ* γ.1) 0 = 0 then ((p : L) ^ 12)⁻¹ else 0) +
      (if (b ᵥ* γ.1) 0 = 0 then ((p : L) ^ 12)⁻¹ else 0)
  have const_in_b : ∀ γ, constL γ ∈ B := fun γ =>
    B.add_mem (by split_ifs; exacts [h_bound_3 12, B.zero_mem])
      (by split_ifs; exacts [h_bound_3 12, B.zero_mem])
  have h_eventually_nonzero : ∀ (γ : SL(2, ZMod p)) (u : Fin 2 → ZMod p), u ≠ 0 → u ᵥ* γ.1 ≠ 0 := by
    intro γ u hu h
    apply hu
    have hγ : γ.1 * (γ⁻¹ : SL(2, ZMod p)).1 = 1 := by
      rw [← Matrix.SpecialLinearGroup.coe_mul, mul_inv_cancel, Matrix.SpecialLinearGroup.coe_one]
    have : (u ᵥ* γ.1) ᵥ* (γ⁻¹ : SL(2, ZMod p)).1 = 0 ᵥ* (γ⁻¹ : SL(2, ZMod p)).1 := by rw [h]
    rwa [Matrix.vecMul_vecMul, hγ, Matrix.vecMul_one, Matrix.zero_vecMul] at this
  have ht_result : ∀ γ : SL(2, ZMod p), ((γ⁻¹ : SL(2, ZMod p)).1 * J * γ.1) 1 0 = 0 →
      constL γ = ((p : L) ^ 12)⁻¹ := by
    intro γ eval_sum_result
    have hγ : γ.1 * (γ⁻¹ : SL(2, ZMod p)).1 = 1 := by
      rw [← Matrix.SpecialLinearGroup.coe_mul, mul_inv_cancel, Matrix.SpecialLinearGroup.coe_one]
    have hγ' : (γ⁻¹ : SL(2, ZMod p)).1 * γ.1 = 1 := by
      rw [← Matrix.SpecialLinearGroup.coe_mul, inv_mul_cancel, Matrix.SpecialLinearGroup.coe_one]
    have eigenvalue_lower_bound : ∀ (u : Fin 2 → ZMod p) (d : ZMod p), u ᵥ* J = d • u →
        (u ᵥ* γ.1) ᵥ* ((γ⁻¹ : SL(2, ZMod p)).1 * J * γ.1) = d • (u ᵥ* γ.1) := by
      intro u d hu
      rw [Matrix.vecMul_vecMul, ← Matrix.mul_assoc, ← Matrix.mul_assoc, hγ, Matrix.one_mul,
        ← Matrix.vecMul_vecMul, hu, Matrix.smul_vecMul]
    have kernel_nonzero := h_eventually_nonzero γ
    obtain ⟨h1, h2⟩ := eigenvector_nonvanishing_2x2 (by omega) _ (a ᵥ* γ.1) (b ᵥ* γ.1) c hc (kernel_nonzero a ha)
      (kernel_nonzero b hb) (eigenvalue_lower_bound a c haJ) (eigenvalue_lower_bound b (-c) h_left_kernel_3)
    rcases h2 eval_sum_result with h | h
    · have h' : ¬ (b ᵥ* γ.1) 0 = 0 := fun h' => h1 ⟨h, h'⟩
      simp [constL, h, h']
    · have h' : ¬ (a ᵥ* γ.1) 0 = 0 := fun h' => h1 ⟨h', h⟩
      simp [constL, h, h']
  let sl2_map : SL(2, ZMod p) → Fin 2 → L := fun γ => ![f_gamma_sum γ ^ (12 * p), constL γ - antisymmetric_bilinear_form]
  have h_val_bound : ∀ γ i, v (sl2_map γ i) ≤ 1 := by
    intro γ i
    fin_cases i
    · exact B.pow_mem (gamma_in_bset γ) _
    · exact B.sub_mem (const_in_b γ) h_antisym_form_in_b
  have h_exists_unit : ∀ γ, ∃ i, v (sl2_map γ i) = 1 := by
    intro γ
    by_cases hg : ((γ⁻¹ : SL(2, ZMod p)).1 * J * γ.1) 1 0 ≠ 0
    · refine ⟨0, ?_⟩
      change v (f_gamma_sum γ ^ (12 * p)) = 1
      rw [map_pow, he ⟨γ, hg⟩, one_pow]
    · refine ⟨1, ?_⟩
      change v (constL γ - antisymmetric_bilinear_form) = 1
      have h_valuation_result : v ((p : L) ^ 12)⁻¹ = 1 := by rw [map_inv₀, map_pow, hvp, one_pow, inv_one]
      rw [ht_result γ (not_not.mp hg), nonarchimedean_strict_triangle v boolean_component_weight (by rw [h_valuation_result]; exact hvs), h_valuation_result]
  have card_ge_two : Fintype.card SL(2, ZMod p) * Fintype.card (Fin 2) < M := by
    calc _ ≤ p ^ 4 * 2 := by rw [Fintype.card_fin]; exact Nat.mul_le_mul_right _ h_card_sl2_bound
      _ < p ^ 4 * p ^ 4 := Nat.mul_lt_mul_of_pos_left (by
          calc 2 < p := by omega
            _ ≤ p ^ 4 := Nat.le_self_pow (by norm_num) p) (by positivity)
      _ ≤ p ^ 8 := by rw [← pow_add]
  obtain ⟨f2, hf2⟩ := gaussian_theta_chain L v SL(2, ZMod p) (Fin 2) sl2_map M h_z_eq_kappa boolean_component_weight h_prim_root norm_bound_3 card_ge_two h_val_bound h_exists_unit
  let ratio_element : L := h_z_eq_kappa ^ f2 1 * (h_z_eq_kappa ^ f2 0)⁻¹
  have h_mul_mem : ratio_element ∈ B := B.mul_mem (h_pow_in_b _) (by
    change v _ ≤ 1
    rw [map_inv₀, map_pow, valuation_is_one, one_pow, inv_one])
  have is_homogeneous_2 : ∀ γ, v (f_gamma_sum γ ^ (12 * p) + ratio_element * (constL γ - antisymmetric_bilinear_form)) = 1 := by
    intro γ
    have h := hf2 γ
    rw [Fin.sum_univ_two] at h
    have heq : f_gamma_sum γ ^ (12 * p) + ratio_element * (constL γ - antisymmetric_bilinear_form) =
        (h_z_eq_kappa ^ f2 0)⁻¹ * (h_z_eq_kappa ^ f2 0 * sl2_map γ 0 + h_z_eq_kappa ^ f2 1 * sl2_map γ 1) := by
      simp only [sl2_map, ratio_element, Matrix.cons_val_zero, Matrix.cons_val_one]
      field_simp
    rw [heq, map_mul, h, mul_one, map_inv₀, map_pow, valuation_is_one, one_pow, inv_one]
  let red : SL(2, ℤ) → SL(2, ZMod p) := fun γ =>
    SpecialLinearGroup.map (Int.castRingHom (ZMod p)) γ
  let f : SL(2, ℤ) → ℍ → ℂ := fun γ τ =>
    ∑ z, ζ ^ e z * ∑ h ∈ S, weil_tensor_action ρ (h * red γ) (eta_power_theta_series κ s τ) z
  let c' : SL(2, ℤ) → ℕ → ℂ := fun γ m => ∑ z, ζ ^ e z * tau_to_symplectic (red γ) m z
  have hsum : ∀ γ (τ : ℍ), HasSum (fun m => c' γ m * Function.Periodic.qParam p τ ^ m)
      (f γ τ) := by
    intro γ τ
    have := hasSum_sum (s := Finset.univ) fun z _ => (hc1 (red γ) τ z).mul_left (ζ ^ e z)
    convert this using 1
    funext m
    simp only [c', Finset.sum_mul]
    exact Finset.sum_congr rfl fun z _ => by ring
  have h_discriminant_div : ∀ γ δ : SL(2, ℤ), f γ ∣[(k : ℤ)] δ = f (γ * δ) := by
    intro γ δ
    funext τ
    rw [ModularForm.SL_slash_apply]
    have hθ : ∀ y, eta_power_theta_series κ s (δ • τ) y * denom δ τ ^ (-(k : ℤ)) =
        weil_tensor_action ρ (red δ) (eta_power_theta_series κ s τ) y := by
      intro y
      have := (hMod p n s k κ ρ hp hT hκ hρ).1 δ τ y
      simpa only [ModularForm.SL_slash_apply] using this
    simp only [f, Finset.sum_mul, mul_assoc]
    refine Finset.sum_congr rfl fun z _ => ?_
    congr 1
    refine Finset.sum_congr rfl fun h _ => ?_
    rw [← rep_commutes_scalar_mult]
    simp only [hθ]
    rw [sl2_action_composition]
    simp [red, map_mul, mul_assoc]
  have h_is_reduced : ∀ γ ∈ CongruenceSubgroup.Gamma p, f γ = f 1 := by
    intro γ hγ
    have h1 : red γ = 1 := CongruenceSubgroup.Gamma_mem'.mp hγ
    have h2 : red 1 = 1 := map_one _
    simp only [f, h1, h2]
  obtain ⟨g₀, hg₀, h_det_not_in_q⟩ := height_with_unity_prepended p (k : ℤ) f c' hp1.le hsum h_discriminant_div h_is_reduced
  obtain ⟨eval_shifted, h_eval_shifted_eq_one, h_fourth_component_8, h_tuple_2, h_last_result⟩ := h_eigenvalue p (by omega)
  obtain ⟨P, pair_integer_valuations, cardinality_bound, v_dvd_p, q_expansion_product⟩ := exists_modular_form_discriminant_E4_power height_with_unity_prepended p r (3 * m') hp1.le
  obtain ⟨Q, pair_of_rational_vectors, h_forall_x, h_pair_rational, h_rat_approx⟩ :=
    exists_modular_form_discriminant_E4_power height_with_unity_prepended p r (3 * (p - 1) + 3 * m') hp1.le
  have h_s_k_values : s = 1 ∧ k = 2 ∨ s = 17 ∧ k = 10 := by
    rcases hT.2.2 with ⟨_, h1, h2⟩ | ⟨_, h1, h2⟩
    · exact Or.inl ⟨h1, h2⟩
    · exact Or.inr ⟨h1, h2⟩
  have power_ineq_hy1 : ((12 * (p * k) : ℕ) : ℤ) = ((12 * p : ℕ) : ℤ) * (k : ℤ) := by push_cast; ring
  have h_arith_eq_2 : 12 * (p * k) = r * 12 + 3 * m' * 4 + 12 * (p - 1) := by
    rcases h_s_k_values with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> omega
  have h_arith_identity : 12 * (p * k) = r * 12 + (3 * (p - 1) + 3 * m') * 4 := by
    rcases h_s_k_values with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> omega
  have h_intro_param_2 : ((12 * (p * k) : ℕ) : ℤ) =
      ((r : ℤ) * 12 + ((3 * m' : ℕ) : ℤ) * 4) + ((12 * (p - 1) : ℕ) : ℤ) := by
    rw [h_arith_eq_2]; push_cast; ring
  have subgroup_le : ((12 * (p * k) : ℕ) : ℤ) = (r : ℤ) * 12 + ((3 * (p - 1) + 3 * m' : ℕ) : ℤ) * 4 := by
    rw [h_arith_identity]; push_cast; ring
  set lam : ℂ := (ratio_element : ℂ) with h_lam_exists
  set gaussian_sum : ℂ := (antisymmetric_bilinear_form : ℂ) with gauss_def
  let Φ : ModularForm (Gamma p) ((12 * (p * k) : ℕ) : ℤ) :=
    ModularForm.mcast power_ineq_hy1.symm (g₀.pow (12 * p)) +
      lam • ModularForm.mcast h_intro_param_2.symm (P.mul (eval_shifted a + eval_shifted b)) +
      (-(lam * gaussian_sum)) • ModularForm.mcast subgroup_le.symm Q
  have h_phi_decomposition : ⇑Φ = ⇑g₀ ^ (12 * p) + lam • (⇑P * (⇑(eval_shifted a) + ⇑(eval_shifted b))) +
      (-(lam * gaussian_sum)) • ⇑Q := by
    simp only [Int.natCast_mul, Nat.cast_ofNat, Int.natCast_add, _root_.neg_smul,
      FunLike.coe_add, ModularForm.coe_mcast, FunLike.coe_smul, ModularForm.coe_mul,
      FunLike.coe_neg, add_left_inj, Φ]
    exact ModularForm.coe_pow g₀ (12 * p)
  have h_sl2_action_eq : ∀ γ : SL(2, ℤ), ⇑Φ ∣[((12 * (p * k) : ℕ) : ℤ)] γ =
      (⇑g₀ ∣[(k : ℤ)] γ) ^ (12 * p) +
        lam • ((⇑P ∣[(r : ℤ) * 12 + ((3 * m' : ℕ) : ℤ) * 4] γ) *
          (⇑(eval_shifted (a ᵥ* (red γ).1)) + ⇑(eval_shifted (b ᵥ* (red γ).1)))) +
        (-(lam * gaussian_sum)) • (⇑Q ∣[(r : ℤ) * 12 + ((3 * (p - 1) + 3 * m' : ℕ) : ℤ) * 4] γ) := by
    intro γ
    have h1 : (⇑g₀ ^ (12 * p)) ∣[((12 * (p * k) : ℕ) : ℤ)] γ = (⇑g₀ ∣[(k : ℤ)] γ) ^ (12 * p) := by
      rw [power_ineq_hy1]
      exact slash_action_of_power _ _ _ _
    have h2 : (⇑P * (⇑(eval_shifted a) + ⇑(eval_shifted b))) ∣[((12 * (p * k) : ℕ) : ℤ)] γ =
        (⇑P ∣[(r : ℤ) * 12 + ((3 * m' : ℕ) : ℤ) * 4] γ) *
          (⇑(eval_shifted (a ᵥ* (red γ).1)) + ⇑(eval_shifted (b ᵥ* (red γ).1))) := by
      rw [h_intro_param_2, ModularForm.mul_slash_SL2, SlashAction.add_slash, h_fourth_component_8 a γ ha, h_fourth_component_8 b γ hb]
    have h3 : ⇑Q ∣[((12 * (p * k) : ℕ) : ℤ)] γ =
        ⇑Q ∣[(r : ℤ) * 12 + ((3 * (p - 1) + 3 * m' : ℕ) : ℤ) * 4] γ := by
      rw [subgroup_le]
    rw [h_phi_decomposition, SlashAction.add_slash, SlashAction.add_slash, ModularForm.SL_smul_slash,
      ModularForm.SL_smul_slash, h1, h2, h3]
  have hper : ∀ u, AnalyticAt ℂ (cuspFunction p ⇑(eval_shifted u)) 0 := fun u =>
    ModularFormClass.analyticAt_cuspFunction_zero (eval_shifted u) (by exact_mod_cast hp0) (by simp)
  have h_mem_9 : ∀ γ : SL(2, ℤ), qExpansion p (⇑Φ ∣[((12 * (p * k) : ℕ) : ℤ)] γ) =
      PowerSeries.mk (c' γ) ^ (12 * p) +
        lam • (PowerSeries.map (Int.castRingHom ℂ) (PowerSeries.X ^ (p * r) * pair_integer_valuations) *
          (qExpansion p ⇑(eval_shifted (a ᵥ* (red γ).1)) + qExpansion p ⇑(eval_shifted (b ᵥ* (red γ).1)))) +
        (-(lam * gaussian_sum)) • PowerSeries.map (Int.castRingHom ℂ) (PowerSeries.X ^ (p * r) * pair_of_rational_vectors) := by
    intro γ
    obtain ⟨w_analytic_at, h_g_bound⟩ := h_det_not_in_q γ
    obtain ⟨hPa, h_pow_bound_2⟩ := q_expansion_product γ
    obtain ⟨hQa, hQq⟩ := h_rat_approx γ
    have house_pow_le_pow_house := cusp_function_power_analytic p _ w_analytic_at (12 * p - 1)
    rw [show 12 * p - 1 + 1 = 12 * p by omega] at house_pow_le_pow_house
    have alpha_is_integral := cusp_function_sum_analytic (hper (a ᵥ* (red γ).1)) (hper (b ᵥ* (red γ).1))
    have h_one_le_prod := cusp_function_product_analytic hPa alpha_is_integral
    rw [h_sl2_action_eq, qExpansion_add (cusp_function_sum_analytic house_pow_le_pow_house.1
        (cusp_function_scalar_analytic _ h_one_le_prod)) (cusp_function_scalar_analytic _ hQa),
      qExpansion_add house_pow_le_pow_house.1 (cusp_function_scalar_analytic _ h_one_le_prod), qExpansion_smul h_one_le_prod,
      qExpansion_smul hQa, qExpansion_mul hPa alpha_is_integral, qExpansion_add (hper _) (hper _), house_pow_le_pow_house.2, h_g_bound,
      h_pow_bound_2, hQq]
  let R : Subring ℂ := B.map L.subtype
  have hr_applied : ∀ u : L, u ∈ B → (u : ℂ) ∈ R := fun u hu => ⟨u, hu, rfl⟩
  have hSC : ∀ z ∈ R, PowerSeries.C z ∈ (PowerSeries.map R.subtype).range := by
    intro z hz
    refine (power_series_map_range_membership R _).mpr fun m => ?_
    rw [PowerSeries.coeff_C]
    split_ifs
    exacts [hz, R.zero_mem]
  have h_weight_bound : ∀ T : PowerSeries ℤ,
      PowerSeries.map (Int.castRingHom ℂ) T ∈ (PowerSeries.map R.subtype).range := by
    intro T
    refine (power_series_map_range_membership R _).mpr fun m => ?_
    rw [PowerSeries.coeff_map]
    simp
  have c_prime_formula : ∀ γ m, c' γ m = ((∑ z, h_z_eq_kappa ^ e z * supported_by_K_only (red γ) m z : L) : ℂ) := by
    intro γ m
    push_cast
    simp only [c', supported_by_k]
    rfl
  have c_in_r : ∀ γ m, c' γ m ∈ R := fun γ m => by
    rw [c_prime_formula]
    exact hr_applied _ (B.sum_mem fun z _ => B.mul_mem (h_pow_in_b _) (h_supported_in_b _ _ _))
  have h_sigma_5 : ∀ (u : Fin 2 → ZMod p) (i : ℕ), u ≠ 0 → (qExpansion p ⇑(eval_shifted u)).coeff i ∈ R := by
    intro u i hu
    have h := hr_applied (((p : L) ^ 12)⁻¹ * ⟨_, cyclotomic_mem_l ⟨_, h_tuple_2 u i hu⟩⟩)
      (B.mul_mem (h_bound_3 12) (cyclotomic_mem_b ⟨_, h_tuple_2 u i hu⟩))
    convert h using 1
    push_cast
    field_simp
  have h_lam_eq : lam ∈ R := hr_applied _ h_mul_mem
  have h_rs_bound : gaussian_sum ∈ R := hr_applied _ h_antisym_form_in_b
  have hmem : ∀ γ : SL(2, ℤ), qExpansion p (⇑Φ ∣[((12 * (p * k) : ℕ) : ℤ)] γ) ∈
      (PowerSeries.map R.subtype).range := by
    intro γ
    rw [h_mem_9 γ, PowerSeries.smul_eq_C_mul, PowerSeries.smul_eq_C_mul]
    refine Subring.add_mem _ (Subring.add_mem _ (Subring.pow_mem _
      ((power_series_map_range_membership R _).mpr fun m => by rw [PowerSeries.coeff_mk]; exact c_in_r γ m) _)
      (Subring.mul_mem _ (hSC _ h_lam_eq) (Subring.mul_mem _ (h_weight_bound _) (Subring.add_mem _
        ((power_series_map_range_membership R _).mpr fun m => h_sigma_5 _ m (h_eventually_nonzero _ a ha))
        ((power_series_map_range_membership R _).mpr fun m => h_sigma_5 _ m (h_eventually_nonzero _ b hb)))))) ?_
    exact Subring.mul_mem _ (hSC _ (R.neg_mem (R.mul_mem h_lam_eq h_rs_bound))) (h_weight_bound _)
  have h_deg : ∀ (γ : SL(2, ℤ)) (i : ℕ), ∃ u : L,
      (qExpansion p (⇑Φ ∣[((12 * (p * k) : ℕ) : ℤ)] γ)).coeff i = u ∧ v u ≤ 1 := by
    intro γ i
    obtain ⟨u, hu, h_u_fourth_bound⟩ := Subring.mem_map.mp ((power_series_map_range_membership R _).mp (hmem γ) i)
    exact ⟨u, h_u_fourth_bound.symm, hu⟩
  have c_prime_eq_zero : ∀ γ, ∀ m < t, c' γ m = 0 := by
    intro γ m hm
    simp [c', hc3 (red γ) m _ hm]
  have hidx : 12 * p * t = p * r := by rw [helper_prop_in_P, hrq]; ring
  have sl2_property : ∀ γ : SL(2, ℤ),
      (qExpansion p (⇑Φ ∣[((12 * (p * k) : ℕ) : ℤ)] γ)).coeff (p * r) =
        ((f_gamma_sum (red γ) ^ (12 * p) + ratio_element * (constL (red γ) - antisymmetric_bilinear_form) : L) : ℂ) ∧
      ∀ i < p * r, (qExpansion p (⇑Φ ∣[((12 * (p * k) : ℕ) : ℤ)] γ)).coeff i = 0 := by
    intro γ
    obtain ⟨reduction_coordinate_height_dichotomy, ideal_restriction_norm_bound⟩ := power_series_pow_coeff_at_Nr (c' γ) t (12 * p) (c_prime_eq_zero γ)
    rw [hidx] at reduction_coordinate_height_dichotomy ideal_restriction_norm_bound
    have h_const_eq : ((constL (red γ) : L) : ℂ) = (qExpansion p ⇑(eval_shifted (a ᵥ* (red γ).1))).coeff 0 +
        (qExpansion p ⇑(eval_shifted (b ᵥ* (red γ).1))).coeff 0 := by
      rw [h_last_result _ (h_eventually_nonzero _ a ha), h_last_result _ (h_eventually_nonzero _ b hb)]
      simp only [constL]
      split_ifs <;> push_cast <;> simp
    have coeff_zero_eq_one : pair_integer_valuations.coeff 0 = 1 := by rw [PowerSeries.coeff_zero_eq_constantCoeff_apply, v_dvd_p]
    have coeff_zero_eq_one_2 : pair_of_rational_vectors.coeff 0 = 1 := by rw [PowerSeries.coeff_zero_eq_constantCoeff_apply, h_pair_rational]
    have z_val_nonzero : c' γ t = ((f_gamma_sum (red γ) : L) : ℂ) := c_prime_formula γ t
    rw [h_mem_9 γ]
    simp only [map_mul, map_pow, PowerSeries.map_X, mul_assoc]
    refine ⟨?_, fun i hi => ?_⟩
    · rw [map_add, map_add, PowerSeries.coeff_smul, PowerSeries.coeff_smul, reduction_coordinate_height_dichotomy,
        PowerSeries.coeff_X_pow_mul', PowerSeries.coeff_X_pow_mul', ite_eq_left le_rfl,
        ite_eq_left le_rfl,
        Nat.sub_self, map_mul_coeff_zero, PowerSeries.coeff_map, map_add, coeff_zero_eq_one, coeff_zero_eq_one_2, ← h_const_eq,
        z_val_nonzero]
      simp only [map_one, Int.cast_one, smul_eq_mul, one_mul, mul_one]
      rw [h_lam_exists, gauss_def]
      push_cast
      ring
    · rw [map_add, map_add, PowerSeries.coeff_smul, PowerSeries.coeff_smul, ideal_restriction_norm_bound i hi,
        PowerSeries.coeff_X_pow_mul', PowerSeries.coeff_X_pow_mul', ite_eq_right (not_le.mpr hi),
        ite_eq_right (not_le.mpr hi)]
      ring
  have h_sl2_exists : ∀ γ : SL(2, ℤ), ∃ (r' : ℕ) (u : L), v u = 1 ∧
      (qExpansion p (⇑Φ ∣[((12 * (p * k) : ℕ) : ℤ)] γ)).coeff r' = u ∧
      ∀ i < r', (qExpansion p (⇑Φ ∣[((12 * (p * k) : ℕ) : ℤ)] γ)).coeff i = 0 := fun γ =>
    ⟨p * r, _, is_homogeneous_2 (red γ), (sl2_property γ).1, (sl2_property γ).2⟩
  have hθ : eta_power_theta_series κ s τ =
      (fun y : Fin 3 → ZMod p => theta_series_mod_p κ τ y * ModularForm.eta τ ^ s) := rfl
  have hf1 : f 1 τ = 0 := by
    refine Finset.sum_eq_zero fun z _ => ?_
    have h0 := congrFun house_zero_eq_zero_house_function_and_theta_polynomials z
    rw [Finset.sum_apply] at h0
    have h2 : red 1 = 1 := map_one _
    have : ∑ h ∈ S, weil_tensor_action ρ (h * red 1) (eta_power_theta_series κ s τ) z = 0 := by
      simp only [h2, mul_one, hθ, rep_commutes_scalar_mult]
      rw [← Finset.sum_mul, h0, Pi.zero_apply, zero_mul]
    rw [this, mul_zero]
  have hg0 : g₀ τ = 0 := by rw [hg₀]; exact hf1
  have h_ne_zero_10 : φ j ≠ 0 := fun h => h_j_invariant_ne_zero (by ext; simp [j_invariant_from_period_pair, h])
  have v_le_bound_expr : gaussian_sum * ModularForm.E₄ τ ^ (3 * (p - 1)) =
      φ x * ModularForm.discriminant τ ^ (p - 1) := by
    have hs : gaussian_sum = φ x / φ j ^ (p - 1) := by simp [gaussian_sum, antisymmetric_bilinear_form, shifted_weierstrass_p_weierstrass_curve_parametrization, j_invariant_from_period_pair]
    rw [hs, pow_mul, ← hj, mul_pow]
    field_simp
  have h_phi_zero : Φ τ = 0 := by
    have h := congrFun h_phi_decomposition τ
    simp only [Pi.add_apply, Pi.smul_apply, Pi.mul_apply, Pi.pow_apply, smul_eq_mul] at h
    rw [h, hg0, cardinality_bound, h_forall_x, h_eval_shifted_eq_one a τ ha, h_eval_shifted_eq_one b τ hb, zero_pow (by positivity), pow_add]
    linear_combination
      (-lam * ModularForm.discriminant τ ^ r * ModularForm.E₄ τ ^ (3 * m')) * v_le_bound_expr +
        (-lam * ModularForm.discriminant τ ^ r * ModularForm.E₄ τ ^ (3 * m') *
          ModularForm.discriminant τ ^ (p - 1)) * hx
  have hΔ : ModularForm.discriminant τ ≠ 0 := ModularForm.discriminant_ne_zero τ
  set μ : ℂ := (ModularForm.discriminant τ)⁻¹ ^ ((12 : ℕ) : ℂ)⁻¹ with hμ
  have h_mu_pow_12 : μ ^ 12 = (ModularForm.discriminant τ)⁻¹ := Complex.cpow_nat_inv_pow _ (by norm_num)
  have hμ0 : μ ≠ 0 := by
    intro h0
    rw [h0, zero_pow (by norm_num)] at h_mu_pow_12
    exact (inv_ne_zero hΔ) h_mu_pow_12.symm
  have hjc : (j_invariant_from_period_pair : ℂ) = μ ^ 12 * ModularForm.E₄ τ ^ 3 := by
    rw [h_mu_pow_12, ← hj]
    change φ j = _
    field_simp
  have hDL : ((1 : L) : ℂ) = μ ^ 12 * ModularForm.discriminant τ := by
    rw [h_mu_pow_12, inv_mul_cancel₀ hΔ]
    simp
  exact (hInt p (p * k) Φ L v τ μ j_invariant_from_period_pair 1 hp1.le boolean_component_weight hμ0 hjc hDL h_deg).2
    (by rw [AbsoluteValue.map_one]; exact h_j_bound) h_sl2_exists h_phi_zero

end valuation_height_bounds_4
