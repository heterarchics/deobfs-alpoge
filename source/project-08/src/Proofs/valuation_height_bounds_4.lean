module
public import Proofs.torsion_x_shift_bound

@[expose] public section

namespace valuation_height_bounds_4

open IsDedekindDomain NumberField Module WeierstrassCurve

private lemma exists_height_one_spectrum_small_valuation (F : Type) [Field F] [NumberField F] {p : ℕ}
    (hp : p.Prime) : ∃ w : HeightOneSpectrum (𝓞 F), w.valuation F (p : F) < 1 := by
  have hmax : (Ideal.span {(p : ℤ)}).IsMaximal :=
    PrincipalIdealRing.isMaximal_of_irreducible
      (Nat.prime_iff_prime_int.mp hp).irreducible
  obtain ⟨Q, h_witness_exists_2, hQ⟩ :=
    Ideal.exists_maximal_ideal_liesOver_of_isIntegral (S := 𝓞 F) (Ideal.span {(p : ℤ)})
  have h_deformation : Ideal.span {(p : ℤ)} ≠ ⊥ := by
    rw [Ne, Ideal.span_singleton_eq_bot]
    exact_mod_cast hp.ne_zero
  have hQb : Q ≠ ⊥ := Ideal.ne_bot_of_liesOver_of_ne_bot h_deformation Q
  refine ⟨⟨Q, h_witness_exists_2.isPrime, hQb⟩, ?_⟩
  have hmem : ((p : ℤ) : ℤ) ∈ Q.under ℤ := by
    rw [← hQ.over]
    exact Ideal.subset_span rfl
  rw [Ideal.under, Ideal.mem_comap] at hmem
  have hcast : (p : F) = algebraMap (𝓞 F) F (p : 𝓞 F) := (map_natCast _ p).symm
  rw [hcast, HeightOneSpectrum.valuation_lt_one_iff_mem]
  simpa using hmem

private lemma height_one_spectrum_abs_norm_gt_one {F : Type} [Field F] [NumberField F]
    (w : HeightOneSpectrum (𝓞 F)) : (1 : ℝ) < (Ideal.absNorm w.asIdeal : ℝ) := by
  have h0 : Ideal.absNorm w.asIdeal ≠ 0 := by
    rw [Ne, Ideal.absNorm_eq_zero_iff]
    exact w.ne_bot
  have h1 : Ideal.absNorm w.asIdeal ≠ 1 := by
    rw [Ne, Ideal.absNorm_eq_one_iff]
    exact w.isPrime.ne_top
  exact_mod_cast (by omega : 1 < Ideal.absNorm w.asIdeal)

private lemma valuation_transfer_under_embedding {F : Type} [Field F] [NumberField F] {w : HeightOneSpectrum (𝓞 F)}
    {v : AbsoluteValue (AlgebraicClosure F) ℝ}
    {D : Set (AlgebraicClosure F ≃ₐ[F] AlgebraicClosure F)} (boolean_component_weight : compatible_absolute_value_data w v D)
    {x : F} (hx : x ≠ 0) (hw : w.valuation F x < 1) : v (algebraMap F _ x) < 1 := by
  rw [boolean_component_weight.2.2.1 x hx]
  have h0 : w.valuation F x ≠ 0 := (Valuation.ne_zero_iff _).mpr hx
  have hpos : 0 < local_deficiency w x := by
    rw [local_deficiency, neg_pos, WithZero.log_lt_iff_lt_exp h0, WithZero.exp_zero]
    exact hw
  exact zpow_lt_one_of_neg₀ (height_one_spectrum_abs_norm_gt_one w) (by omega)

private lemma valuation_bound_preservation_valuation_height_bounds_5 {F : Type} [Field F] [NumberField F] {w : HeightOneSpectrum (𝓞 F)}
    {v : AbsoluteValue (AlgebraicClosure F) ℝ}
    {D : Set (AlgebraicClosure F ≃ₐ[F] AlgebraicClosure F)} (boolean_component_weight : compatible_absolute_value_data w v D)
    (x : F) (hw : w.valuation F x ≤ 1) : v (algebraMap F _ x) ≤ 1 := by
  rcases eq_or_ne x 0 with rfl | hx
  · simp
  rw [boolean_component_weight.2.2.1 x hx]
  have h0 : w.valuation F x ≠ 0 := (Valuation.ne_zero_iff _).mpr hx
  have hnn : 0 ≤ local_deficiency w x := by
    rw [local_deficiency, neg_nonneg, WithZero.log_le_iff_le_exp h0, WithZero.exp_zero]
    exact hw
  exact zpow_le_one_of_nonpos₀ (height_one_spectrum_abs_norm_gt_one w).le (by omega)

private lemma product_lower_bound_one {s : Finset ℕ} {f : ℕ → ℝ} (h : ∀ i ∈ s, 1 ≤ f i) :
    1 ≤ ∏ i ∈ s, f i := by
  revert h
  refine Finset.induction_on s (fun _ => by simp) ?_
  intro a s ha ih h
  rw [Finset.prod_insert ha]
  have h1 := h a (Finset.mem_insert_self a s)
  have h2 := ih fun i hi => h i (Finset.mem_insert_of_mem hi)
  nlinarith

private lemma product_eq_one_implies_each_eq_one {s : Finset ℕ} {f : ℕ → ℝ} (h : ∀ i ∈ s, 1 ≤ f i)
    (H_product_rule : ∏ i ∈ s, f i = 1) {k : ℕ} (hk : k ∈ s) : f k ≤ 1 := by
  have h_prod_bound : 1 ≤ ∏ i ∈ s.erase k, f i :=
    product_lower_bound_one fun i hi => h i (Finset.mem_of_mem_erase hi)
  have hsplit := Finset.mul_prod_erase s f hk
  rw [H_product_rule] at hsplit
  nlinarith [h k hk]

theorem main_theorem_part_three_proof : main_theorem_part_three := by
  classical
  intro h_theta_diff_2 h_intro_var_33 h_last_2 intro_hypothesis_4 h_galois_factorization h_intro_27 h_phi_2 F _ _ W p K hΔ hp hp_lower_bound hK hj algebra_map_eq_c
  have : Fact p.Prime := ⟨hp⟩
  have : FiniteDimensional F K := hK
  by_contra hle
  have hlt : 12 * finrank F K * finrank ℚ F < p := by omega
  obtain ⟨w, hw⟩ := exists_height_one_spectrum_small_valuation F hp
  obtain ⟨v, D, h_denominator_one⟩ := h_intro_27 F w
  have v_none_eq_x : IsNonarchimedean v := h_denominator_one.1
  have hp0 : (p : F) ≠ 0 := by exact_mod_cast hp.ne_zero
  have hvp : v (p : AlgebraicClosure F) < 1 := by
    simpa using valuation_transfer_under_embedding h_denominator_one hp0 hw
  have delta_ne_zero_5 : (W.baseChange (AlgebraicClosure F)).Δ ≠ 0 := by
    simpa [WeierstrassCurve.baseChange, WeierstrassCurve.map_Δ] using hΔ
  have h_c_sq_bound : v (W.baseChange (AlgebraicClosure F)).c₄ ^ 3 ≤
      v (W.baseChange (AlgebraicClosure F)).Δ := by
    have index_bound := valuation_bound_preservation_valuation_height_bounds_5 h_denominator_one (j_invariant_variant W) (hj w hw)
    have hpos : 0 < v (W.baseChange (AlgebraicClosure F)).Δ := v.pos delta_ne_zero_5
    simp only [j_invariant_variant, map_div₀, map_pow] at index_bound
    simp only [WeierstrassCurve.baseChange, WeierstrassCurve.map_c₄, WeierstrassCurve.map_Δ]
      at hpos ⊢
    rwa [div_le_one hpos] at index_bound
  obtain ⟨δ, hδ⟩ := IsAlgClosed.exists_pow_nat_eq (W.baseChange (AlgebraicClosure F)).Δ
    (by norm_num : 0 < 12)
  have p_ge_five : 5 ≤ p := by omega
  have house_one_le_one_house_function_and_theta_polynomials : ∀ T : weierstrass_points_algebraic_closure W, addOrderOf T = p →
      1 ≤ v (division_polynomial_product (W.baseChange (AlgebraicClosure F)) p T) := by
    intro T hT
    rw [h_theta_diff_2 _ v _ δ p T v_none_eq_x delta_ne_zero_5 hp p_ge_five hvp h_c_sq_bound hδ hT]
    exact product_lower_bound_one fun k _ => one_le_pow₀ (le_max_left _ _)
  obtain ⟨e, he, H_product_rule⟩ := h_phi_2 F W p hΔ (by omega)
  obtain ⟨T₀, hT₀, hρ⟩ := h_intro_var_33 F W p K w v D e hΔ p_ge_five hK hw h_denominator_one he H_product_rule algebra_map_eq_c house_one_le_one_house_function_and_theta_polynomials hlt
  have hint : ∀ k ∈ Finset.Ico 1 p,
      v (x_shift_by_delta (W.baseChange (AlgebraicClosure F)) δ (k • T₀)) ≤ 1 := by
    have rho_cont_diff := le_antisymm hρ (house_one_le_one_house_function_and_theta_polynomials T₀ hT₀)
    rw [h_theta_diff_2 _ v _ δ p T₀ v_none_eq_x delta_ne_zero_5 hp p_ge_five hvp h_c_sq_bound hδ hT₀] at rho_cont_diff
    intro k hk
    have from_membership := product_eq_one_implies_each_eq_one (fun i _ => one_le_pow₀ (le_max_left _ _)) rho_cont_diff hk
    have hmax : max 1 (v (x_shift_by_delta (W.baseChange (AlgebraicClosure F)) δ (k • T₀))) ≤ 1 :=
      (pow_le_one_iff_of_nonneg (zero_le_one.trans (le_max_left _ _)) (by norm_num)).mp from_membership
    exact (le_max_right _ _).trans hmax
  have v_le_bound_expr : ∀ n : ℤ, n • T₀ = 0 → (p : ℤ) ∣ n := fun n hn => by
    rw [← hT₀]
    exact addOrderOf_dvd_iff_zsmul_eq_zero.mpr hn
  have valuation_subring_integral_2 : T₀ ≠ 0 := by
    rintro rfl
    rw [addOrderOf_zero] at hT₀
    exact hp.one_lt.ne hT₀
  have log_lower_bound : (1 : ℤ) • T₀ ≠ 0 := by rwa [one_zsmul]
  have hcyc := h_galois_factorization F W p K w v D T₀ hΔ hp hp_lower_bound hK hw h_denominator_one algebra_map_eq_c hT₀ (by
    intro σ hσ
    have hpT : p • T₀ = 0 := by rw [← hT₀]; exact addOrderOf_nsmul_eq_zero T₀
    obtain ⟨c, hc⟩ := AddSubgroup.mem_zmultiples_iff.mp (algebra_map_eq_c σ hσ.1 T₀ hpT)
    refine ⟨c, hc.symm, ?_⟩
    have h_log_height_nonneg_2 : v (x_shift_by_delta (W.baseChange (AlgebraicClosure F)) δ T₀) ≤ 1 := by
      simpa using hint 1 (Finset.mem_Ico.mpr ⟨le_rfl, by omega⟩)
    have hcong := intro_hypothesis_4 F W v δ p σ T₀ c v_none_eq_x hΔ hp p_ge_five hvp hδ hσ.2 hc.symm h_log_height_nonneg_2
    have hinj : Function.Injective (galois_action_on_weierstrass_points W σ) := by
      unfold galois_action_on_weierstrass_points
      exact WeierstrassCurve.Affine.Point.map_injective _
    have h_c6_eq : (c ^ 6) • T₀ ≠ 0 := by
      intro h0
      have hpc : (p : ℤ) ∣ c := Int.Prime.dvd_pow' hp (v_le_bound_expr _ h0)
      have h_case : c • T₀ = 0 := by
        rw [← addOrderOf_dvd_iff_zsmul_eq_zero, hT₀]
        exact hpc
      apply valuation_subring_integral_2
      apply hinj
      rw [← hc, h_case, map_zero]
    have hsep := h_last_2 _ v _ δ p T₀ v_none_eq_x delta_ne_zero_5 hp p_ge_five hvp h_c_sq_bound hδ hT₀ hint (c ^ 6) 1 h_c6_eq log_lower_bound
      (by rwa [one_zsmul])
    rw [one_zsmul] at hsep
    rcases hsep with h | h
    · have hz : (c ^ 6 - 1) • T₀ = 0 := by rw [sub_zsmul, h, one_zsmul]; abel
      have hd : ((c ^ 6 - 1 : ℤ) : ZMod p) = 0 :=
        (ZMod.intCast_zmod_eq_zero_iff_dvd _ p).mpr (v_le_bound_expr _ hz)
      push_cast at hd
      have reduction_coordinate_height_dichotomy : (c : ZMod p) ^ 6 = 1 := sub_eq_zero.mp hd
      calc (c : ZMod p) ^ 12 = ((c : ZMod p) ^ 6) ^ 2 := by ring
        _ = 1 := by rw [reduction_coordinate_height_dichotomy, one_pow]
    · have hz : (c ^ 6 + 1) • T₀ = 0 := by rw [add_zsmul, h, one_zsmul]; abel
      have hd : ((c ^ 6 + 1 : ℤ) : ZMod p) = 0 :=
        (ZMod.intCast_zmod_eq_zero_iff_dvd _ p).mpr (v_le_bound_expr _ hz)
      push_cast at hd
      have reduction_coordinate_height_dichotomy : (c : ZMod p) ^ 6 = -1 := eq_neg_of_add_eq_zero_left hd
      calc (c : ZMod p) ^ 12 = ((c : ZMod p) ^ 6) ^ 2 := by ring
        _ = 1 := by rw [reduction_coordinate_height_dichotomy]; ring)
  have hpos : 0 < finrank F K * finrank ℚ F :=
    Nat.mul_pos Module.finrank_pos Module.finrank_pos
  rw [Nat.mul_assoc] at hcyc hlt
  generalize finrank F K * finrank ℚ F = n at hcyc hlt hpos
  omega

end valuation_height_bounds_4
