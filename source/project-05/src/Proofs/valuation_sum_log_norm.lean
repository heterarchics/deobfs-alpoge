module

public import Proofs.sextic_lift_chain
public import Proofs.valuation_log_inequalities
public import Proofs.valuation_log_height_bound
public import Proofs.height_one_spectrum_norm
public import Proofs.height_valuation_lower_bound
public import Proofs.height_galois_invariance

public section

namespace valuation_height_bounds_4.algebraic_height_bounds

open NumberField IsDedekindDomain Module Polynomial diophantine_approximation_height_bounds bounded_height_framework.V.algebraic_independence_bounding valuation_log_height_conjectures

variable {F : Type} [Field F] [NumberField F]

private theorem finite_large_valuations (y : F) :
    {v : HeightOneSpectrum (𝓞 F) | 1 < v.valuation F y}.Finite :=
  HeightOneSpectrum.Support.finite (𝓞 F) y

private theorem finite_small_valuations {y : F} (hy : y ≠ 0) :
    {v : HeightOneSpectrum (𝓞 F) | v.valuation F y < 1}.Finite :=
  (finite_large_valuations y⁻¹).subset fun v boolean_component_weight => by
    simp only [Set.mem_ofPred_eq, map_inv₀] at boolean_component_weight ⊢
    exact one_lt_inv₀ ((Valuation.pos_iff _).2 hy) |>.2 boolean_component_weight

private theorem tsum_to_finsum {α : Type*} {P : α → Prop}
    [DecidablePred P] {T : Finset α} (hT : ∀ v, P v → v ∈ T) (g : α → ℝ) :
    ∑ᶠ (v) (_ : P v), g v = ∑ v ∈ T, if P v then g v else 0 := by
  rw [← Finset.sum_filter]
  exact finsum_cond_eq_sum_of_cond_iff _ fun {v} _ => by simpa using hT v

private theorem valuation_sum_equals_log_norm {y : F} {T : Finset (HeightOneSpectrum (𝓞 F))}
    (hT : ∀ v, 1 < v.valuation F y → v ∈ T) :
    ∑ v ∈ T, (if 1 < v.valuation F y then 1 else 0 : ℝ) * Real.log (Ideal.absNorm v.asIdeal) =
      finrank ℚ F * large_valuation_log_sum y := by
  rw [large_valuation_log_sum, mul_div_cancel₀ _ (Nat.cast_ne_zero.2 finrank_pos.ne'),
    tsum_to_finsum hT]
  simp only [ite_mul, one_mul, zero_mul]

private theorem small_valuation_sum_equals_log_norm {y : F} {T : Finset (HeightOneSpectrum (𝓞 F))}
    (hT : ∀ v, v.valuation F y < 1 → v ∈ T) :
    ∑ v ∈ T, (if v.valuation F y < 1 then 1 else 0 : ℝ) * Real.log (Ideal.absNorm v.asIdeal) =
      finrank ℚ F * aux_h_list_length_sum y := by
  rw [aux_h_list_length_sum, mul_div_cancel₀ _ (Nat.cast_ne_zero.2 finrank_pos.ne'),
    tsum_to_finsum hT]
  simp only [ite_mul, one_mul, zero_mul]

private theorem valuation_lt_one_of_nonzero {v : HeightOneSpectrum (𝓞 F)} {y : F}
    (h : valuation_log_neg_valuation_log_height_conjectures v y ≠ 0) : v.valuation F y < 1 := by
  have hy : v.valuation F y ≠ 0 := fun hy => h (by simp [valuation_log_neg_valuation_log_height_conjectures, hy])
  rw [← WithZero.exp_log hy, ← WithZero.exp_zero, WithZero.exp_lt_exp]
  unfold valuation_log_neg_valuation_log_height_conjectures at h
  omega

private theorem sum_valuation_log_equals_degree {y : F} {T : Finset (HeightOneSpectrum (𝓞 F))}
    (hT : ∀ v, v.valuation F y < 1 → v ∈ T) :
    ∑ v ∈ T, (valuation_log_neg_valuation_log_height_conjectures v y : ℝ) * Real.log (Ideal.absNorm v.asIdeal) =
      finrank ℚ F * neg_valuation_log_contrib y := by
  rw [neg_valuation_log_contrib, mul_div_cancel₀ _ (Nat.cast_ne_zero.2 finrank_pos.ne')]
  refine (finsum_eq_sum_of_support_subset _ fun v boolean_component_weight => hT v ?_).symm
  exact valuation_lt_one_of_nonzero (Nat.cast_ne_zero.1 (left_ne_zero_of_mul boolean_component_weight))

open scoped Classical in
private noncomputable def counting_function_algebraic_height_bounds_2 (τ : F ≃ₐ[ℚ] F) {M : ℕ} (p : Fin M → F)
    (A B : F[X]) (v : HeightOneSpectrum (𝓞 F)) (z : F) : ℝ :=
  (if 1 < v.valuation F z then 1 else 0) + (if 1 < v.valuation F (τ z) then 1 else 0) +
    ((∑ i, (valuation_log_neg_valuation_log_height_conjectures v (z - p i) : ℝ)) + valuation_log_neg_valuation_log_height_conjectures v (bilinear_eval_form A B z (τ z))) / 2 +
      ∑ ρ ∈ orbit_union_finset τ p \ Finset.univ.image p, (if v.valuation F (z - ρ) < 1 then 1 else 0)

private theorem counting_function_nonneg_algebraic_height_bounds_2 (τ : F ≃ₐ[ℚ] F) {M : ℕ} (p : Fin M → F) (A B : F[X])
    (v : HeightOneSpectrum (𝓞 F)) (z : F) : 0 ≤ counting_function_algebraic_height_bounds_2 τ p A B v z := by
  unfold counting_function_algebraic_height_bounds_2
  positivity

private theorem lift_iterate_bound_algebraic_height_bounds_2 {G G' : ℕ → ℕ} (hG : Lift G G') (g : ℕ) :
    2 * (4 * g ^ 2 + 4 * g + 2) * (2 * g + 1) ≤ G' g := by
  have h₁ : g + 1000 ≤ G^[2 + 1] g := hG.1.c_plus_8_le_C (hG.1.le_iterate_self 2 g) (hG.1.thousand_le_double_iterate g)
  have h₂ : 4 ≤ G^[2 + 1] g := hG.1.up ((by norm_num : 4 ≤ 1000).trans (hG.1.thousand_le_double_iterate g))
    (by norm_num)
  refine hG.le (le_trans ?_ (hG.1.two_pow_q_le_C h₁ h₂)) (by norm_num)
  ring_nf
  nlinarith [Nat.zero_le g, Nat.zero_le (g ^ 2), Nat.zero_le (g ^ 3), Nat.zero_le (g ^ 4)]

open scoped Classical in
theorem galois_height_lift_chain_main : galois_height_lift_chain := by
  intro G G' hG volume_zero g F _ _ τ M p A B hM hp hA hB hpL z hsq hz ps_eq_z
  have h_approx_prop_2 : ∀ ρ ∈ orbit_union_finset τ p, ht ρ ≤ g := by
    intro ρ hρ
    rcases Finset.mem_union.1 hρ with h | h <;> obtain ⟨i, -, rfl⟩ := Finset.mem_image.1 h
    · exact hp i
    · exact (height_galois_invariance_theorem F τ (p i)).le.trans (hp i)
  have card_le_d : (orbit_union_finset τ p).card ≤ 2 * g := by
    refine (Finset.card_union_le _ _).trans ?_
    have h₁ := Finset.card_image_le (s := Finset.univ) (f := p)
    have h₂ := Finset.card_image_le (s := Finset.univ) (f := fun i => τ (p i))
    simp only [Finset.card_univ, Fintype.card_fin] at h₁ h₂
    omega
  set Y : Finset F := orbit_union_finset τ p ∪
    (orbit_union_finset τ p ×ˢ orbit_union_finset τ p).image (fun x => x.1 - x.2) ∪
      (Finset.range (g + 1)).image A.coeff ∪ (Finset.range (g + 1)).image B.coeff with hY
  have card_bound_8 : Y.card ≤ 4 * g ^ 2 + 4 * g + 2 := by
    have hD : ((orbit_union_finset τ p ×ˢ orbit_union_finset τ p).image fun x : F × F => x.1 - x.2).card ≤
        2 * g * (2 * g) :=
      Finset.card_image_le.trans (Finset.card_product _ _ ▸ Nat.mul_le_mul card_le_d card_le_d)
    have hC (P : F[X]) : ((Finset.range (g + 1)).image P.coeff).card ≤ g + 1 :=
      Finset.card_image_le.trans (Finset.card_range _).le
    calc Y.card ≤ 2 * g + 2 * g * (2 * g) + (g + 1) + (g + 1) :=
          (Finset.card_union_le _ _).trans (Nat.add_le_add ((Finset.card_union_le _ _).trans
            (Nat.add_le_add ((Finset.card_union_le _ _).trans (Nat.add_le_add card_le_d hD))
              (hC A))) (hC B))
      _ = 4 * g ^ 2 + 4 * g + 2 := by ring
  have ht_bound_2 : ∀ y ∈ Y, ht y ≤ 2 * g + 1 := by
    have nonvanishing_log_representation : Real.log 2 < 1 := by linarith [Real.log_two_lt_d9]
    intro y hy
    rcases Finset.mem_union.1 hy with hy | hy
    · rcases Finset.mem_union.1 hy with hy | hy
      · rcases Finset.mem_union.1 hy with hy | hy
        · linarith [h_approx_prop_2 y hy]
        · obtain ⟨⟨ρ, ρ'⟩, rho_le_rho_prime, rfl⟩ := Finset.mem_image.1 hy
          obtain ⟨hρ, h_one_le_rho⟩ := Finset.mem_product.1 rho_le_rho_prime
          linarith [ht_sub_le ρ ρ', h_approx_prop_2 ρ hρ, h_approx_prop_2 ρ' h_one_le_rho]
      · obtain ⟨k, -, rfl⟩ := Finset.mem_image.1 hy
        linarith [hA.2 k]
    · obtain ⟨k, -, rfl⟩ := Finset.mem_image.1 hy
      linarith [hB.2 k]
  obtain ⟨S, w_omega_bound, h_cb_result⟩ := volume_zero F Y (2 * g + 1) ht_bound_2
  have cone_satisfaction (v : HeightOneSpectrum (𝓞 F)) (boolean_component_weight : v ∉ S) :
      (∀ ρ ∈ orbit_union_finset τ p, v.valuation F ρ ≤ 1) ∧
      (∀ ρ ∈ orbit_union_finset τ p, ∀ ρ' ∈ orbit_union_finset τ p, ρ ≠ ρ' → v.valuation F (ρ - ρ') = 1) ∧
      (∀ k, v.valuation F (A.coeff k) ≤ 1) ∧ ∀ k, v.valuation F (B.coeff k) ≤ 1 := by
    have hunit (y : F) (hy : y ∈ Y) : v.valuation F y ≤ 1 := by
      by_cases h0 : y = 0
      · simp [h0]
      · exact (h_cb_result v boolean_component_weight y hy h0).le
    have hcoeff (P : F[X]) (hP : poly_height_bounded_by g P)
        (hmem : ∀ k ≤ g, P.coeff k ∈ Y) (k : ℕ) : v.valuation F (P.coeff k) ≤ 1 := by
      by_cases hk : k ≤ g
      · exact hunit _ (hmem k hk)
      · rw [coeff_eq_zero_of_natDegree_lt (by have := hP.1; omega)]
        simp
    refine ⟨fun ρ hρ => hunit ρ (by rw [hY]; simp [hρ]), fun ρ hρ ρ' h_one_le_rho kernel_nonzero => ?_,
      hcoeff A hA fun k hk => ?_, hcoeff B hB fun k hk => ?_⟩
    · refine h_cb_result v boolean_component_weight _ ?_ (sub_ne_zero.2 kernel_nonzero)
      rw [hY]
      exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_right _
        (Finset.mem_image_of_mem (fun x : F × F => x.1 - x.2) (Finset.mk_mem_product hρ h_one_le_rho))))
    · rw [hY]
      exact Finset.mem_union_left _ (Finset.mem_union_right _
        (Finset.mem_image_of_mem _ (Finset.mem_range.2 (by omega))))
    · rw [hY]
      exact Finset.mem_union_right _ (Finset.mem_image_of_mem _ (Finset.mem_range.2 (by omega)))
  have hzρ (ρ : F) (hρ : ρ ∈ orbit_union_finset τ p) : z - ρ ≠ 0 :=
    fun h => hz (sub_eq_zero.1 h ▸ hρ)
  have h_z_pow_eq (i : Fin M) : z - p i ≠ 0 :=
    hzρ _ (Finset.mem_union_left _ (Finset.mem_image_of_mem p (Finset.mem_univ i)))
  have hL (v : HeightOneSpectrum (𝓞 F)) : 0 ≤ Real.log (Ideal.absNorm v.asIdeal) :=
    Real.log_natCast_nonneg _
  have finrank_pos_3 : (0 : ℝ) < finrank ℚ F := Nat.cast_pos.2 finrank_pos
  have hT : {v : HeightOneSpectrum (𝓞 F) | 1 < v.valuation F z ∨ 1 < v.valuation F (τ z) ∨
      (∃ ρ ∈ orbit_union_finset τ p, v.valuation F (z - ρ) < 1) ∨
        v.valuation F (bilinear_eval_form A B z (τ z)) < 1}.Finite := by
    simp only [Set.ofPred_or]
    exact (finite_large_valuations z).union ((finite_large_valuations _).union
      ((((orbit_union_finset τ p).finite_toSet.biUnion fun ρ hρ =>
        finite_small_valuations (hzρ ρ hρ)).subset fun v boolean_component_weight => by
          obtain ⟨ρ, hρ, h⟩ := boolean_component_weight
          exact Set.mem_biUnion hρ h).union (finite_small_valuations ps_eq_z)))
  set T := hT.toFinset
  have opaque_proposition_trivial_proof : {v : HeightOneSpectrum (𝓞 F) |
      1 < v.valuation F z ∨ ∃ ρ ∈ orbit_union_finset τ p, v.valuation F (z - ρ) < 1} ⊆
      {v | 1 < v.valuation F z ∨ 1 < v.valuation F (τ z) ∨
        (∃ ρ ∈ orbit_union_finset τ p, v.valuation F (z - ρ) < 1) ∨
          v.valuation F (bilinear_eval_form A B z (τ z)) < 1} := by
    rintro v (h | h)
    exacts [Or.inl h, Or.inr (Or.inr (Or.inl h))]
  have hK := hT.subset opaque_proposition_trivial_proof
  have hlocal : ∀ v ∈ hK.toFinset, v ∉ S → Real.log (Ideal.absNorm v.asIdeal) ≤
      counting_function_algebraic_height_bounds_2 τ p A B v z * Real.log (Ideal.absNorm v.asIdeal) := by
    intro v nat_abs_bound h_mem_set_4
    obtain ⟨h1, h2, h3, h4⟩ := cone_satisfaction v h_mem_set_4
    exact le_mul_of_one_le_left (hL v) (valuation_height_bound_result F τ M p A B v z h1 h2 h3 h4
      hpL hsq hz ps_eq_z (hK.mem_toFinset.1 nat_abs_bound))
  have h_factorization_7 : ∑ v ∈ hK.toFinset, Real.log (Ideal.absNorm v.asIdeal) ≤
      ∑ v ∈ S, Real.log (Ideal.absNorm v.asIdeal) +
        ∑ v ∈ T, counting_function_algebraic_height_bounds_2 τ p A B v z * Real.log (Ideal.absNorm v.asIdeal) := by
    rw [← Finset.sum_filter_add_sum_filter_not hK.toFinset (· ∈ S)]
    refine add_le_add (Finset.sum_le_sum_of_subset_of_nonneg
      (fun v boolean_component_weight => (Finset.mem_filter.1 boolean_component_weight).2) fun v _ _ => hL v) ?_
    refine (Finset.sum_le_sum fun v boolean_component_weight => hlocal v (Finset.mem_filter.1 boolean_component_weight).1
      (Finset.mem_filter.1 boolean_component_weight).2).trans (Finset.sum_le_sum_of_subset_of_nonneg ?_
        fun v _ _ => mul_nonneg (counting_function_nonneg_algebraic_height_bounds_2 ..) (hL v))
    intro v boolean_component_weight
    exact hT.mem_toFinset.2 (opaque_proposition_trivial_proof (hK.mem_toFinset.1 (Finset.mem_filter.1 boolean_component_weight).1))
  have hsplit : ∑ v ∈ T, counting_function_algebraic_height_bounds_2 τ p A B v z * Real.log (Ideal.absNorm v.asIdeal) =
      finrank ℚ F * (large_valuation_log_sum z + large_valuation_log_sum (τ z) +
        (∑ i, neg_valuation_log_contrib (z - p i) + neg_valuation_log_contrib (bilinear_eval_form A B z (τ z))) / 2 +
          ∑ ρ ∈ orbit_union_finset τ p \ Finset.univ.image p, aux_h_list_length_sum (z - ρ)) := by
    simp only [counting_function_algebraic_height_bounds_2, add_mul, div_mul_eq_mul_div, Finset.sum_mul,
      Finset.sum_add_distrib, ← Finset.sum_div]
    rw [Finset.sum_comm (s := T), Finset.sum_comm (s := T),
      valuation_sum_equals_log_norm fun v h => hT.mem_toFinset.2 (Or.inl h),
      valuation_sum_equals_log_norm fun v h => hT.mem_toFinset.2 (Or.inr (Or.inl h)),
      sum_valuation_log_equals_degree fun v h => hT.mem_toFinset.2 (Or.inr (Or.inr (Or.inr h))),
      Finset.sum_congr rfl fun i _ => sum_valuation_log_equals_degree fun v h =>
        hT.mem_toFinset.2 (Or.inr (Or.inr (Or.inl ⟨p i, ?_, h⟩))),
      Finset.sum_congr rfl fun ρ hρ => small_valuation_sum_equals_log_norm fun v h =>
        hT.mem_toFinset.2 (Or.inr (Or.inr (Or.inl ⟨ρ, (Finset.mem_sdiff.1 hρ).1, h⟩)))]
    · rw [← Finset.mul_sum, ← Finset.mul_sum]
      ring
    exact Finset.mem_union_left _ (Finset.mem_image_of_mem p (Finset.mem_univ i))
  have h_log_height_sum : large_valuation_log_sum z + large_valuation_log_sum (τ z) +
      (∑ i, neg_valuation_log_contrib (z - p i) + neg_valuation_log_contrib (bilinear_eval_form A B z (τ z))) / 2 +
        ∑ ρ ∈ orbit_union_finset τ p \ Finset.univ.image p, aux_h_list_length_sum (z - ρ) ≤
      ht z + ht (τ z) + ((∑ i, ht (z - p i)) + ht (bilinear_eval_form A B z (τ z))) / 2 +
        ∑ ρ ∈ orbit_union_finset τ p \ Finset.univ.image p, ht (z - ρ) := by
    gcongr with i _ ρ hρ
    exacts [height_lower_bound_valuation_height_bounds_5_2 F z, height_lower_bound_valuation_height_bounds_5_2 F (τ z),
      (height_bound_conjecture_valuation_log_height_conjectures_3 F _).2 (h_z_pow_eq i), (height_bound_conjecture_valuation_log_height_conjectures_3 F _).2 ps_eq_z,
      height_one_spectrum_instance F _ (hzρ ρ (Finset.mem_sdiff.1 hρ).1)]
  have h_s_upper_bound : sum_log_abs_norm_valuation_height_bounds_5 S ≤ G' g := by
    have hN : ((2 * (4 * g ^ 2 + 4 * g + 2) * (2 * g + 1) : ℕ) : ℝ) ≤ G' g :=
      by exact_mod_cast lift_iterate_bound_algebraic_height_bounds_2 hG g
    have h_continuous_ext : (Y.card : ℝ) ≤ 4 * g ^ 2 + 4 * g + 2 := by exact_mod_cast card_bound_8
    push_cast at hN
    nlinarith [w_omega_bound, (Nat.cast_nonneg g : (0 : ℝ) ≤ g)]
  calc normalized_log_height_avoiding (orbit_union_finset τ p) z
      = (∑ v ∈ hK.toFinset, Real.log (Ideal.absNorm v.asIdeal)) / finrank ℚ F := by
        rw [← finsum_mem_eq_finite_toFinset_sum]
        rfl
    _ ≤ (∑ v ∈ S, Real.log (Ideal.absNorm v.asIdeal) +
          finrank ℚ F * (ht z + ht (τ z) + ((∑ i, ht (z - p i)) +
            ht (bilinear_eval_form A B z (τ z))) / 2 +
              ∑ ρ ∈ orbit_union_finset τ p \ Finset.univ.image p, ht (z - ρ))) / finrank ℚ F := by
        gcongr
        exact h_factorization_7.trans (by rw [hsplit]; gcongr)
    _ = sum_log_abs_norm_valuation_height_bounds_5 S + (ht z + ht (τ z) + ((∑ i, ht (z - p i)) +
            ht (bilinear_eval_form A B z (τ z))) / 2 +
              ∑ ρ ∈ orbit_union_finset τ p \ Finset.univ.image p, ht (z - ρ)) := by
        rw [add_div, mul_div_cancel_left₀ _ finrank_pos_3.ne', sum_log_abs_norm_valuation_height_bounds_5]
    _ ≤ _ := by linarith

end valuation_height_bounds_4.algebraic_height_bounds
