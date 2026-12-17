module
public import Proofs.algebraic_height_bounds_4
public import Proofs.height_one_spectrum_norm

@[expose] public section

noncomputable section

namespace valuation_height_bounds_4.algebraic_height_bounds

open NumberField IsDedekindDomain Real Module Polynomial diophantine_approximation_height_bounds bounded_height_framework.V.algebraic_independence_bounding

variable {F : Type} [Field F] [NumberField F]

private lemma eval_product_height_subadditivity {f : ℚ[X]} {P q : F[X]} {x : F}
    (hf : aeval x f = P.eval x * q.eval x) (hP : P.eval x ≠ 0) (hq : q.eval x ≠ 0) :
    defect_sum f x ≤ normalized_log_height_at P x + aux_h_list_length_sum (q.eval x) := by
  classical
  let A : HeightOneSpectrum (𝓞 F) → ℝ := fun v => log (Ideal.absNorm v.asIdeal)
  have hA (v : HeightOneSpectrum (𝓞 F)) : 0 ≤ A v := log_natCast_nonneg _
  let s := support_finset x ∪ support_finset (P.eval x) ∪ support_finset (q.eval x)
  have degree_bound_eq_2 (v : HeightOneSpectrum (𝓞 F)) (h : 1 < v.valuation F x) : v ∈ s := by
    have hx0 : x ≠ 0 := by
      rintro rfl
      simp at h
    simp [s, (mem_support_iff_valuation_ne_one hx0).2 h.ne']
  have house_zero_eq_zero_house_function_and_theta_polynomials (v : HeightOneSpectrum (𝓞 F)) (h : v.valuation F (P.eval x) < 1) : v ∈ s := by
    simp [s, (mem_support_iff_valuation_ne_one hP).2 h.ne]
  have hzero' (v : HeightOneSpectrum (𝓞 F)) (h : v.valuation F (q.eval x) < 1) : v ∈ s := by
    simp [s, (mem_support_iff_valuation_ne_one hq).2 h.ne]
  have hfin (Q : HeightOneSpectrum (𝓞 F) → Prop) (hQ : ∀ v, Q v → v ∈ s) :
      Function.HasFiniteSupport fun v => ∑ᶠ (_ : Q v), A v := by
    refine s.finite_toSet.subset fun v boolean_component_weight => ?_
    by_contra h
    have : IsEmpty (Q v) := ⟨fun hv' => h (hQ v hv')⟩
    exact boolean_component_weight (finsum_of_isEmpty _)
  have key (v : HeightOneSpectrum (𝓞 F))
      (h : 1 < v.valuation F x ∨ v.valuation F (aeval x f) < 1) :
      (1 < v.valuation F x ∨ v.valuation F (P.eval x) < 1) ∨ v.valuation F (q.eval x) < 1 := by
    rw [hf, map_mul] at h
    by_contra hc
    push Not at hc
    obtain ⟨⟨h₁, h₂⟩, h₃⟩ := hc
    rcases h with h | h
    · exact absurd h (not_lt.2 h₁)
    · exact absurd h (not_lt.2 (one_le_mul h₂ h₃))
  have hT := hfin (fun v => 1 < v.valuation F x ∨ v.valuation F (aeval x f) < 1)
    fun v h => (key v h).elim (fun h' => h'.elim (degree_bound_eq_2 v) (house_zero_eq_zero_house_function_and_theta_polynomials v)) (hzero' v)
  have hD := hfin (fun v => 1 < v.valuation F x ∨ v.valuation F (P.eval x) < 1)
    fun v h => h.elim (degree_bound_eq_2 v) (house_zero_eq_zero_house_function_and_theta_polynomials v)
  have morphism_evaluation_at_points := hfin (fun v => v.valuation F (q.eval x) < 1) hzero'
  have existence_special_eigenvector (v : HeightOneSpectrum (𝓞 F)) :
      ∑ᶠ (_ : 1 < v.valuation F x ∨ v.valuation F (aeval x f) < 1), A v ≤
        ∑ᶠ (_ : 1 < v.valuation F x ∨ v.valuation F (P.eval x) < 1), A v +
          ∑ᶠ (_ : v.valuation F (q.eval x) < 1), A v := by
    simp only [finsum_eq_if]
    split_ifs <;> first
      | linarith [hA v]
      | (rcases key v ‹_› with h | h <;> contradiction)
  rw [defect_sum, normalized_log_height_at, aux_h_list_length_sum, ← add_div]
  refine div_le_div_of_nonneg_right ?_ (Nat.cast_nonneg _)
  rw [← finsum_add_distrib hD morphism_evaluation_at_points]
  exact finsum_le_finsum hT (hD.add morphism_evaluation_at_points) existence_special_eigenvector

private lemma lift_growth_bounds_algebraic_height_bounds_2 {G G' : ℕ → ℕ} (hG : Lift G G') (g : ℕ) :
    (G (G g) + 1) ^ 2 + G (G g) ≤ G' g ∧
      G (G g) * (2 * (G (G g) + 1) * G (G g) + 1) ≤ G' g := by
  have hh : G (G g) ≤ G^[2] g := le_rfl
  have h₀ := hG.1.iterate_growth_bound_growing_function_iteration_bounds 2 g
  have h₁ : 1 ≤ G^[2] g := by omega
  have h₂ : 2 ≤ G^[2] g := by omega
  have h₃ : G (G g) + 1 ≤ G^[3] g := hG.1.c_plus_8_le_C hh h₁
  have h₄ : (G (G g) + 1) ^ 2 ≤ G^[4] g := hG.1.two_pow_q_le_C h₃ (hG.1.up h₂ (by norm_num))
  have h₅ : (G (G g) + 1) ^ 2 + G (G g) ≤ G^[5] g := hG.1.c_plus_8_le_C h₄ (hG.1.up hh (by norm_num))
  have h₆ : 2 * (G (G g) + 1) ≤ G^[4] g := hG.1.entropy_subadditive (hG.1.up h₂ (by norm_num)) h₃
  have h₇ : 2 * (G (G g) + 1) * G (G g) ≤ G^[5] g := hG.1.entropy_subadditive h₆ (hG.1.up hh (by norm_num))
  have h₈ : 2 * (G (G g) + 1) * G (G g) + 1 ≤ G^[6] g :=
    hG.1.c_plus_8_le_C h₇ (hG.1.up h₁ (by norm_num))
  have h₉ : G (G g) * (2 * (G (G g) + 1) * G (G g) + 1) ≤ G^[7] g :=
    hG.1.entropy_subadditive (hG.1.up hh (by norm_num)) h₈
  exact ⟨hG.le h₅ (by norm_num), hG.le h₉ (by norm_num)⟩

theorem main_result_lift_preserves_univariate_bound : lift_preserves_univariate_bound := by
  intro G G' hG complex_sign_to_zmod2 bounded_integral_power_and_root hint h_product_bound F _ _ g₀ hF has_deriv_at_smul_single g P hg hP hsep x hx
  have h_g_dominates : g ≤ G g := (hG.1.lower_tail_sup g).le
  have h_iso : G g ≤ G (G g) := (hG.1.lower_tail_sup (G g)).le
  have hinj : Function.Injective (Int.castRingHom F) := RingHom.injective_int _
  obtain ⟨f, hf, bilinear_form_sub_left, q, hfq⟩ := hint g F P (hF.trans hg) hP hsep
  have zero_character_bounded_denominator : q ≠ 0 := by
    rintro rfl
    rw [mul_zero, Polynomial.map_eq_zero_iff hinj] at hfq
    exact bilinear_form_sub_left.ne_zero (by rw [hfq, Polynomial.map_zero])
  have total_coeff_degree : (f.map (Int.castRingHom ℚ)).natDegree = P.natDegree + q.natDegree := by
    rw [natDegree_map_eq_of_injective (RingHom.injective_int _),
      ← natDegree_map_eq_of_injective hinj f, hfq, natDegree_mul hsep.ne_zero zero_character_bounded_denominator]
  have heval (y : F) : aeval y (f.map (Int.castRingHom ℚ)) = P.eval y * q.eval y := by
    rw [← eval_mul, ← hfq, eval_map, aeval_def, eval₂_map,
      RingHom.ext_int ((algebraMap ℚ F).comp (Int.castRingHom ℚ)) (Int.castRingHom F)]
  have h_pow_bound_3 : poly_height_bounded_by (G g) (P * q) := by
    rw [← hfq]
    refine ⟨natDegree_map_le.trans hf.1, fun k => ?_⟩
    rw [coeff_map, eq_intCast, height_int_le_natAbs_mul_log2]
    have h₁ : |((f.coeff k : ℤ) : ℝ)| ≤ G g := by exact_mod_cast hf.2 k
    have h₂ : (1 : ℝ) ≤ G g := by
      have := hG.1.grows_at_least_b_plus_two g
      exact_mod_cast (by omega : 1 ≤ G g)
    exact (Real.log_le_self (by positivity)).trans (max_le h₁ h₂)
  have hq := h_product_bound (G g) F P q hsep.ne_zero (hP.mono h_g_dominates) h_pow_bound_3
  have hx0 := height_elem_nonneg x
  have hε : 1 / ((G g : ℝ) + 1) ≤ 1 / ((g : ℝ) + 1) := by
    gcongr
  have hε₀ : 0 ≤ 1 / ((g : ℝ) + 1) := by positivity
  have log_height_division_bound : 0 ≤ normalized_log_height_at P x :=
    div_nonneg (finsum_nonneg fun _ => finsum_nonneg fun _ => log_natCast_nonneg _)
      (Nat.cast_nonneg _)
  have hC₁ : ((G (G g) : ℝ) + 1) ^ 2 + G (G g) ≤ G' g := by
    exact_mod_cast (lift_growth_bounds_algebraic_height_bounds_2 hG g).1
  have hC₂ : (G (G g) : ℝ) * (2 * (G (G g) + 1) * G (G g) + 1) ≤ G' g := by
    exact_mod_cast (lift_growth_bounds_algebraic_height_bounds_2 hG g).2
  by_cases q_pair : q.eval x = 0
  · have hxh := bounded_integral_power_and_root F F q (G (G g)) (G (G g)) x zero_character_bounded_denominator hq.1 hq.2 (by simpa using q_pair)
    have hdP : (P.natDegree : ℝ) ≤ G (G g) := by exact_mod_cast hP.1.trans (h_g_dominates.trans h_iso)
    calc ((P.natDegree : ℝ) - 1 - 1 / ((g : ℝ) + 1)) * ht x ≤ P.natDegree * ht x :=
          mul_le_mul_of_nonneg_right (by linarith) hx0
      _ ≤ G (G g) * (2 * (G (G g) + 1) * G (G g) + 1) := by
          refine mul_le_mul hdP (by exact_mod_cast hxh) hx0 (Nat.cast_nonneg _)
      _ ≤ normalized_log_height_at P x + G' g := by linarith
  have h₁ := has_deriv_at_smul_single (G g) f (hg.trans h_g_dominates) hf bilinear_form_sub_left x (by rw [heval]; exact mul_ne_zero hx q_pair)
  rw [total_coeff_degree, Nat.cast_add] at h₁
  have h₂ := eval_product_height_subadditivity (heval x) hx q_pair
  have h₃ := height_one_spectrum_instance F (q.eval x) q_pair
  have h₄ := complex_sign_to_zmod2 F q q.natDegree (G (G g)) x le_rfl hq.2
  have h_q_in_omega_set : (q.natDegree : ℝ) ≤ G (G g) := by exact_mod_cast hq.1
  have h₅ : ((q.natDegree : ℝ) + 1) * ((G (G g) : ℝ) + 1) ≤ ((G (G g) : ℝ) + 1) ^ 2 := by
    rw [sq]
    gcongr
  have h₆ := mul_le_mul_of_nonneg_right hε hx0
  linarith

end valuation_height_bounds_4.algebraic_height_bounds
