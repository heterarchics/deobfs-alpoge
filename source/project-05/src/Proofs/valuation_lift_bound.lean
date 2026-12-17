module
public import Proofs.orbit_prime_divisors
public import Proofs.iterate_homogeneous_eval
public import Proofs.iterated_map_evaluation

@[expose] public section

noncomputable section

namespace valuation_height_bounds_4.algebraic_height_bounds

open NumberField IsDedekindDomain Polynomial diophantine_approximation_height_bounds bounded_height_framework.V.algebraic_independence_bounding rigid_pair

variable {F : Type} [Field F] [NumberField F]

private lemma valuation_polynomial_eval_bounded_computable_height_bounds_2 {v : HeightOneSpectrum (𝓞 F)} {p : F[X]} {a : F}
    (hp : ∀ k, v.valuation F (p.coeff k) ≤ 1) (ha : v.valuation F a ≤ 1) :
    v.valuation F (p.eval a) ≤ 1 := by
  rw [Polynomial.eval_eq_sum_range]
  refine Valuation.map_sum_le _ fun k _ => ?_
  rw [map_mul, map_pow]
  exact mul_le_one' (hp k) (pow_le_one' ha k)

private lemma valuation_of_poly_expr_eq_one {v : HeightOneSpectrum (𝓞 F)} {A B u w : F[X]} {a : F}
    (h_bezout : u * A + w * B = 1) (hu : ∀ k, v.valuation F (u.coeff k) ≤ 1)
    (hw : ∀ k, v.valuation F (w.coeff k) ≤ 1) (hB : ∀ k, v.valuation F (B.coeff k) ≤ 1)
    (ha : v.valuation F a ≤ 1) (hA : v.valuation F (A.eval a) < 1) :
    v.valuation F (B.eval a) = 1 := by
  have h₁ : u.eval a * A.eval a + w.eval a * B.eval a = 1 := by
    simpa using congrArg (Polynomial.eval a) h_bezout
  have hlt : v.valuation F (u.eval a * A.eval a) < 1 := by
    rw [map_mul]
    exact (mul_le_of_le_one_left' (valuation_polynomial_eval_bounded_computable_height_bounds_2 hu ha)).trans_lt hA
  have h₂ : v.valuation F (w.eval a * B.eval a) = 1 := by
    rw [← Valuation.map_one_sub_of_lt _ hlt, ← h₁, add_sub_cancel_left]
  rw [map_mul] at h₂
  exact le_antisymm (valuation_polynomial_eval_bounded_computable_height_bounds_2 hB ha)
    (h₂.symm.le.trans (mul_le_of_le_one_left' (valuation_polynomial_eval_bounded_computable_height_bounds_2 hw ha)))

private lemma lift_iterate_bound_algebraic_height_bounds_2 {G G' : ℕ → ℕ} (hL : Lift G G') (g : ℕ) :
    2 * (6 * (G^[4] g + 1)) * G^[4] g ≤ G' g := by
  have hG := hL.1
  have h₆ : 6 ≤ G^[4] g := hG.up (le_trans (by norm_num) (hG.thousand_le_double_iterate g)) (by norm_num)
  have h₁ : G^[4] g + 1 ≤ G^[5] g := hG.c_plus_8_le_C le_rfl (by omega)
  have h₂ : 6 * (G^[4] g + 1) ≤ G^[6] g := hG.entropy_subadditive (hG.up h₆ (by norm_num)) h₁
  have h₃ : 2 * (6 * (G^[4] g + 1)) ≤ G^[7] g :=
    hG.entropy_subadditive (hG.up (show 2 ≤ G^[4] g by omega) (by norm_num)) h₂
  exact hL.le (hG.entropy_subadditive h₃ (hG.up le_rfl (by norm_num))) (by norm_num)

theorem lift_preserves_minimal_valuation_algebraic_height_bounds_2_2 : lift_preserves_minimal_valuation_algebraic_height_bounds_2_3 := by
  classical
  intro G G' hL volume_zero hNe h_intro_ctx_2 hDiv h_intro_var_21 h_conditional_b g F _ _ d f β i P Q hd hf hβ hi p_eq_maximal_ideal hPQ hcop
  have hG := hL.1
  set T := specialized_aeval (f.difference_polynomial_resultant_iteration β i) with newton_map
  set B := specialized_aeval (f.iterated_polynomial_substitution_resultant_iteration i 1) with filter_set
  obtain ⟨h_t_upper, h_extra_bound_4⟩ := h_intro_ctx_2 g F d f β i hf hβ hi
  have hPb : poly_height_bounded_by (G (G g)) P := hDiv (G g) F T P (hNe F d f β i hd) h_t_upper p_eq_maximal_ideal ⟨Q, hPQ⟩
  have hQb : poly_height_bounded_by (G (G (G g))) Q :=
    h_conditional_b (G (G g)) F P Q p_eq_maximal_ideal.ne_zero hPb (hPQ ▸ h_t_upper.mono (hG.le_iterate_self 1 (G g)))
  obtain ⟨u₁, w₁, hu₁, hw₁, hb₁⟩ :=
    h_intro_var_21 (G (G (G g))) F P Q (hPb.mono (hG.le_iterate_self 1 _)) hQb hcop
  obtain ⟨sum_problem_instance_parameters, w₂, hu₂, hw₂, hb₂⟩ := h_intro_var_21 (G g) F T B h_t_upper h_extra_bound_4 (coprime_dehomogenized_factors f β i)
  set K := G^[4] g with hK
  have hle (j : ℕ) (hj : j ≤ 4) : G^[j] g ≤ K := hG.lift_iterate_monotone hj le_rfl
  let p : Fin 6 → F[X] := ![Q, B, u₁, w₁, sum_problem_instance_parameters, w₂]
  have hp : ∀ j, poly_height_bounded_by K (p j) := by
    intro j
    fin_cases j
    · exact hQb.mono (hle 3 (by norm_num))
    · exact h_extra_bound_4.mono (hle 1 (by norm_num))
    · exact hu₁
    · exact hw₁
    · exact hu₂.mono (hle 2 (by norm_num))
    · exact hw₂.mono (hle 2 (by norm_num))
  let Y : Finset F := (Finset.univ ×ˢ Finset.range (K + 1)).image fun product_weight => (p product_weight.1).coeff product_weight.2
  have card_bound_8 : Y.card ≤ 6 * (K + 1) :=
    Finset.card_image_le.trans (by simp [Finset.card_product])
  have ht_bound_2 : ∀ y ∈ Y, ht y ≤ (K : ℝ) := by
    intro y hy
    obtain ⟨⟨j, k⟩, -, rfl⟩ := Finset.mem_image.1 hy
    exact (hp j).2 k
  obtain ⟨S, hS, h_cb_result⟩ := volume_zero F Y K ht_bound_2
  refine ⟨S, ?_, fun v boolean_component_weight a ha hPa weight_hypothesis => ?_⟩
  · calc sum_log_abs_norm_valuation_height_bounds_5 S ≤ 2 * Y.card * (K : ℝ) := hS
      _ ≤ 2 * ((6 * (K + 1) : ℕ) : ℝ) * K := by gcongr
      _ = ((2 * (6 * (K + 1)) * K : ℕ) : ℝ) := by push_cast; ring
      _ ≤ G' g := by exact_mod_cast lift_iterate_bound_algebraic_height_bounds_2 hL g
  have hint (j : Fin 6) (k : ℕ) : v.valuation F ((p j).coeff k) ≤ 1 := by
    by_cases h0 : (p j).coeff k = 0
    · simp [h0]
    refine (h_cb_result v boolean_component_weight _ (Finset.mem_image.2 ⟨(j, k), ?_, rfl⟩) h0).le
    exact Finset.mem_product.2 ⟨Finset.mem_univ _, Finset.mem_range.2
      (Nat.lt_succ_of_le ((le_natDegree_of_ne_zero h0).trans (hp j).1))⟩
  have hQa : v.valuation F (Q.eval a) = 1 :=
    valuation_of_poly_expr_eq_one hb₁ (hint 2) (hint 3) (hint 0) ha hPa
  have last_component_3 : v.valuation F (T.eval a) = v.valuation F (P.eval a) := by
    rw [hPQ, eval_mul, map_mul, hQa, mul_one]
  have h_sq_eq : v.valuation F (B.eval a) = 1 :=
    valuation_of_poly_expr_eq_one hb₂ (hint 4) (hint 5) (hint 1) ha (last_component_3 ▸ hPa)
  have hx := iterated_map_eval_property_main F d f i ![a, 1]
  have h₁ : (f.apply^[i] ![a, 1]) 1 = B.eval a := by
    rw [hx, filter_set, dehomogenize_eval_eq_eval]
  have h₀ : (f.apply^[i] ![a, 1]) 0 - β * (f.apply^[i] ![a, 1]) 1 = T.eval a := by
    rw [hx, newton_map, dehomogenize_eval_eq_eval]
    simp [difference_polynomial_resultant_iteration]
  have hx₁ : (f.apply^[i] ![a, 1]) 1 ≠ 0 := fun h => by simp [h₁ ▸ h] at h_sq_eq
  refine ⟨by rw [ideal_supported_on_set, h₀, h₁, h_sq_eq, last_component_3]; exact hPa, fun y hy => ?_⟩
  rw [← mul_div_cancel_right₀ β hx₁, ← sub_div, map_div₀, h₀, h₁, h_sq_eq, div_one, last_component_3]
  exact weight_hypothesis y hy

end valuation_height_bounds_4.algebraic_height_bounds
