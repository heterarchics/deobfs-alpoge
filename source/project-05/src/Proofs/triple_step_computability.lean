module
public import Proofs.height_bound_predicates
public import Proofs.valuation_height_bounds_7
import Proofs.fractional_ideal_valuation
import Proofs.height_discriminant_bounds_2

@[expose] public section

namespace computable_height_bounds_2

open diophantine_approximation_height_bounds valuation_height_bounds_4 Polynomial
open NumberField IsDedekindDomain Module

def triple_step_composition (c : ℕ → ℕ) (d : ℕ) : ℕ :=
  let step : (ℕ → ℕ) → ℕ → ℕ := fun b n => (b n + b (2 * n)) * (3 + 16 * n * (n + 1))
  37 * step (step (step c)) d + 1

private def step_function_computable_height_bounds_2 (b : ℕ → ℕ) (n : ℕ) : ℕ := (b n + b (2 * n)) * (3 + 16 * n * (n + 1))

private lemma triple_step_unfold_computable_height_bounds_2 (c : ℕ → ℕ) (d : ℕ) :
    triple_step_composition c d = 37 * step_function_computable_height_bounds_2 (step_function_computable_height_bounds_2 (step_function_computable_height_bounds_2 c)) d + 1 := rfl

private lemma step_monotone {b b' : ℕ → ℕ} (h : ∀ n, b n ≤ b' n) (n : ℕ) :
    step_function_computable_height_bounds_2 b n ≤ step_function_computable_height_bounds_2 b' n :=
  Nat.mul_le_mul_right _ (Nat.add_le_add (h n) (h (2 * n)))

theorem triple_step_monotone {c c' : ℕ → ℕ} (h : ∀ d, c d ≤ c' d) (d : ℕ) :
    triple_step_composition c d ≤ triple_step_composition c' d := by
  rw [triple_step_unfold_computable_height_bounds_2, triple_step_unfold_computable_height_bounds_2]
  have h3 := step_monotone (step_monotone (step_monotone h)) d
  omega

private lemma step_preserves_computability {b : ℕ → ℕ} (hb : Computable b) :
    Computable (step_function_computable_height_bounds_2 b) := by
  have bound_add_diophantine_approximation_bounds_7 : Computable₂ (fun a b : ℕ => a + b) := Primrec.nat_add.to_comp
  have hmul : Computable₂ (fun a b : ℕ => a * b) := Primrec.nat_mul.to_comp
  have h2 : Computable fun n : ℕ => 2 * n := hmul.comp (Computable.const 2) Computable.id
  exact hmul.comp (bound_add_diophantine_approximation_bounds_7.comp hb (hb.comp h2))
    (bound_add_diophantine_approximation_bounds_7.comp (Computable.const 3)
      (hmul.comp (hmul.comp (Computable.const 16) Computable.id)
        (bound_add_diophantine_approximation_bounds_7.comp Computable.id (Computable.const 1))))

theorem triple_step_preserves_computability {c : ℕ → ℕ} (hc : Computable c) :
    Computable (triple_step_composition c) := by
  have h := step_preserves_computability (step_preserves_computability (step_preserves_computability hc))
  have e : triple_step_composition c = fun d => 37 * step_function_computable_height_bounds_2 (step_function_computable_height_bounds_2 (step_function_computable_height_bounds_2 c)) d + 1 :=
    funext (triple_step_unfold_computable_height_bounds_2 c)
  rw [e]
  exact Primrec.nat_add.to_comp.comp
    (Primrec.nat_mul.to_comp.comp (Computable.const 37) h) (Computable.const 1)

section Helpers

variable {F : Type} [Field F] [NumberField F]

private lemma valuation_integral_element_bounded (v : HeightOneSpectrum (𝓞 F)) {e : F}
    (he : IsIntegral ℤ e) : v.valuation F e ≤ 1 :=
  v.valuation_le_one (K := F) (⟨e, he⟩ : 𝓞 F)

private lemma height_one_spectrum_sub_integral {S : Finset (HeightOneSpectrum (𝓞 F))} {x e : F}
    (hx : integral_outside_set S x) (he : IsIntegral ℤ e) : integral_outside_set S (x - e) := fun v boolean_component_weight =>
  ((v.valuation F).map_sub x e).trans (max_le (hx v boolean_component_weight) (valuation_integral_element_bounded v he))

private lemma discriminant_log_nonneg_valuation_height_bounds_5 (K : Type) [Field K] [NumberField K] :
    0 ≤ Real.log |(discr K : ℝ)| :=
  Real.log_nonneg (by exact_mod_cast Int.one_le_abs (discr_ne_zero K))

private lemma valuation_triangle_equality_computable_height_bounds_2 {v : HeightOneSpectrum (𝓞 F)} {x e e' : F}
    (h : v.valuation F (e - e') = 1) (h1 : v.valuation F (x - e) < 1) :
    1 ≤ v.valuation F (x - e') := by
  by_contra h2
  have hle := (v.valuation F).map_sub (x - e') (x - e)
  rw [show x - e' - (x - e) = e - e' by ring, h] at hle
  exact absurd hle (not_le.mpr (max_lt (not_le.mp h2) h1))

private lemma valuation_product_factor_bound {T : Finset (HeightOneSpectrum (𝓞 F))}
    {a y z₁ z₂ z₃ : F} (hy : y ≠ 0) (heq : y ^ 2 = a * (z₁ * z₂ * z₃))
    (h : ∀ v ∉ T, v.valuation F a = 1 ∧ v.valuation F z₁ ≤ 1 ∧ v.valuation F z₂ ≤ 1 ∧
      v.valuation F z₃ ≤ 1 ∧
        (v.valuation F z₁ < 1 → 1 ≤ v.valuation F z₂ ∧ 1 ≤ v.valuation F z₃)) :
    rth_power_unit_outside_set T 2 z₁ := by
  intro v boolean_component_weight
  obtain ⟨ha, h1, h2, h3, hc⟩ := h v boolean_component_weight
  by_cases hz : v.valuation F z₁ < 1
  · obtain ⟨h2', h_g3_fixed⟩ := hc hz
    refine ⟨y, hy, ?_⟩
    have hyv : v.valuation F (y ^ 2) = v.valuation F z₁ := by
      rw [heq, map_mul, map_mul, map_mul, ha, le_antisymm h2 h2', le_antisymm h3 h_g3_fixed]
      simp
    have hy0 : v.valuation F (y ^ 2) ≠ 0 := by simp [hy]
    rw [map_div₀, ← hyv, div_self hy0]
  · refine ⟨1, one_ne_zero, ?_⟩
    rw [one_pow, div_one]
    exact le_antisymm h1 (not_lt.mp hz)

end Helpers

private def height_bound_predicate_computable_height_bounds_2 (j n : ℕ) (c : ℝ) : Prop :=
  ∀ (K : Type) [Field K] [NumberField K], finrank ℚ K = n →
    ∀ (T : Finset (HeightOneSpectrum (𝓞 K))) (x : K) (e k β : Fin 3 → K),
      (∀ i, IsIntegral ℤ (e i)) → Function.Injective e → integral_outside_set T x →
      (∀ i, x - e i = k i * β i ^ 2) → {i | k i ≠ 1}.ncard ≤ j →
      ht x ≤ c * (1 + ∑ i, ht (e i) + Real.log |(discr K : ℝ)| + sum_log_abs_norm_valuation_height_bounds_5 T + ∑ i, ht (k i))

private lemma base_case_valuation_height_bounds_5 {c : ℕ → ℕ} (hS : uniform_bound_predicate_alt c) (n : ℕ) :
    height_bound_predicate_computable_height_bounds_2 0 n (c n) := by
  intro K _ _ hn T x e k β he hinj hx hk hj
  have from_membership : ∀ i, k i = 1 := by
    intro i
    by_contra h
    have h0 : {i | k i ≠ 1}.ncard = 0 := by omega
    rw [Set.ncard_eq_zero] at h0
    exact (Set.eq_empty_iff_forall_notMem.mp h0 i) h
  have hβ : ∀ i, β i ^ 2 = x - e i := fun i => by rw [hk i, from_membership i, one_mul]
  have beta_in_t : ∀ i, integral_outside_set T (β i) := fun i =>
    integral_outside_set.support_power_descends two_pos (by rw [hβ i]; exact height_one_spectrum_sub_integral hx (he i))
  have h := hS n K hn T (e 0) (e 1) (e 2) x (β 0) (β 1) (β 2) (he 0) (he 1) (he 2)
    (hinj.ne (by decide)) (hinj.ne (by decide)) (hinj.ne (by decide)) (beta_in_t 0) (beta_in_t 1) (beta_in_t 2)
    (hβ 0) (hβ 1) (hβ 2)
  have hD := discriminant_log_nonneg_valuation_height_bounds_5 K
  have hT := nonneg_valuation_height_bounds_5_2 T
  have coroot_commutes_with_other_e : ∀ i, 0 ≤ ht (e i) := fun i => height_elem_nonneg _
  have hk' : 0 ≤ ∑ i, ht (k i) := Finset.sum_nonneg fun i _ => height_elem_nonneg _
  simp only [Fin.sum_univ_three] at hk' ⊢
  calc ht x ≤ c n * (1 + ht (e 0) + ht (e 1) + ht (e 2) + Real.log |(discr K : ℝ)| +
        sum_log_abs_norm_valuation_height_bounds_5 T) := h
    _ ≤ _ := mul_le_mul_of_nonneg_left (by linarith) (Nat.cast_nonneg _)

private lemma inductive_step_valuation_height_bounds_5 {j : ℕ} {b : ℕ → ℕ} (hj : ∀ n, height_bound_predicate_computable_height_bounds_2 j n (b n)) (n : ℕ) :
    height_bound_predicate_computable_height_bounds_2 (j + 1) n (step_function_computable_height_bounds_2 b n) := by
  have hD := discriminant_bound_for_field_adjoin
  have hcast : (step_function_computable_height_bounds_2 b n : ℝ) = ((b n : ℝ) + b (2 * n)) * (3 + 16 * n * (n + 1)) := by
    simp only [step_function_computable_height_bounds_2]
    push_cast
    ring
  rw [hcast]
  have h₁ := hj n
  have h₂ := hj (2 * n)
  have hc₁ : (0 : ℝ) ≤ b n := Nat.cast_nonneg _
  have hc₂ : (0 : ℝ) ≤ b (2 * n) := Nat.cast_nonneg _
  set c₁ : ℝ := (b n : ℝ)
  set c₂ : ℝ := (b (2 * n) : ℝ)
  have quadratic_form_real_part_nonnegativity : (0 : ℝ) ≤ n := n.cast_nonneg
  have hM : (1 : ℝ) ≤ 3 + 16 * n * (n + 1) := by nlinarith
  intro K _ _ hn T x e k β he hinj hx hk hcard
  have prod_ne_zero_2 := discriminant_log_nonneg_valuation_height_bounds_5 K
  have hT := nonneg_valuation_height_bounds_5_2 T
  have hE : 0 ≤ ∑ i, ht (e i) := Finset.sum_nonneg fun i _ => height_elem_nonneg _
  have hKs : 0 ≤ ∑ i, ht (k i) := Finset.sum_nonneg fun i _ => height_elem_nonneg _
  by_cases cubic_diophantine_bound_for_helper_fn : ∀ i, k i = 1
  · have hc0 : {i | k i ≠ 1}.ncard ≤ j := by
      have h0 : {i | k i ≠ 1} = ∅ := Set.eq_empty_iff_forall_notMem.mpr fun i hi => hi (cubic_diophantine_bound_for_helper_fn i)
      simp [h0]
    calc ht x ≤ c₁ * (1 + ∑ i, ht (e i) + Real.log |(discr K : ℝ)| + sum_log_abs_norm_valuation_height_bounds_5 T +
          ∑ i, ht (k i)) := h₁ K hn T x e k β he hinj hx hk hc0
      _ ≤ _ := by
        apply mul_le_mul_of_nonneg_right _ (by linarith)
        nlinarith
  push Not at cubic_diophantine_bound_for_helper_fn
  obtain ⟨i₀, hi₀⟩ := cubic_diophantine_bound_for_helper_fn
  obtain ⟨L, _, _, _, ρ, hρ, hadj, total_coeff_degree⟩ :=
    root_in_number_field_extension (f := X ^ 2 - C (k i₀)) (by rw [natDegree_X_pow_sub_C]; norm_num)
  rw [natDegree_X_pow_sub_C] at total_coeff_degree
  have h_pow_bound_4 : ρ ^ 2 = algebraMap K L (k i₀) := by
    simpa [sub_eq_zero] using hρ
  have : Module.Finite K L := Module.Finite.of_restrictScalars_finite ℚ K L
  have hm1 : 1 ≤ finrank K L := Module.finrank_pos
  have scaled_bound_lower : finrank ℚ L = n * finrank K L := by rw [← Module.finrank_mul_finrank ℚ K L, hn]
  let k' : Fin 3 → L := Function.update (fun i => algebraMap K L (k i)) i₀ 1
  let β' : Fin 3 → L :=
    Function.update (fun i => algebraMap K L (β i)) i₀ (ρ * algebraMap K L (β i₀))
  have hk' : ∀ i, algebraMap K L x - algebraMap K L (e i) = k' i * β' i ^ 2 := by
    intro i
    by_cases hi : i = i₀
    · rw [hi]
      simp only [k', β', Function.update_self]
      rw [← map_sub, hk i₀, map_mul, map_pow, mul_pow, h_pow_bound_4]
      ring
    · simp only [k', β', Function.update_of_ne hi]
      rw [← map_sub, hk i, map_mul, map_pow]
  have h_antidiag_card_bound : {i | k' i ≠ 1}.ncard ≤ j := by
    have hsub : {i | k' i ≠ 1} ⊆ {i | k i ≠ 1} \ {i₀} := by
      intro i hi
      by_cases h : i = i₀
      · rw [h] at hi
        simp [k'] at hi
      · simp only [k', Function.update_of_ne h, ne_eq, Set.mem_ofPred_eq] at hi
        refine ⟨fun h' => hi (by rw [h', map_one]), h⟩
    calc _ ≤ ({i | k i ≠ 1} \ {i₀}).ncard := Set.ncard_le_ncard hsub
      _ = _ := Set.ncard_sdiff_singleton_of_mem hi₀
      _ ≤ j := by omega
  have hfe : ∀ i, IsIntegral ℤ (algebraMap K L (e i)) := fun i =>
    (he i).map (algebraMap K L).toIntAlgHom
  have coeff_zero_injective : Function.Injective (fun i => algebraMap K L (e i)) :=
    (algebraMap K L).injective.comp hinj
  have hx' : integral_outside_set (primes_over_finite_set_valuation_height_bounds_5 L T) (algebraMap K L x) := hx.preserved_under_extension_valuation_height_bounds_5_4
  have h_tl_upper_bound := nonneg_valuation_height_bounds_5_2 (primes_over_finite_set_valuation_height_bounds_5 L T)
  have hDL := discriminant_log_nonneg_valuation_height_bounds_5 L
  have h_k_exists : ∑ i, ht (algebraMap K L (e i)) = ∑ i, ht (e i) := by simp only [height_invariant_under_extension]
  have ht_sum_le : ∑ i, ht (k' i) ≤ ∑ i, ht (k i) := by
    refine Finset.sum_le_sum fun i _ => ?_
    by_cases hi : i = i₀
    · rw [hi]
      simp only [k', Function.update_self, height_one_height_bound_algebraic_independence]
      exact height_elem_nonneg _
    · simp only [k', Function.update_of_ne hi, height_invariant_under_extension, le_refl]
  have sum_nonneg_6 : 0 ≤ ∑ i, ht (k' i) := Finset.sum_nonneg fun i _ => height_elem_nonneg _
  have hL : ht (algebraMap K L x) ≤ (c₁ + c₂) * (1 + ∑ i, ht (algebraMap K L (e i)) +
      Real.log |(discr L : ℝ)| + sum_log_abs_norm_valuation_height_bounds_5 (primes_over_finite_set_valuation_height_bounds_5 L T) + ∑ i, ht (k' i)) := by
    have h_alg_indep_basis : 0 ≤ 1 + ∑ i, ht (algebraMap K L (e i)) + Real.log |(discr L : ℝ)| +
        sum_log_abs_norm_valuation_height_bounds_5 (primes_over_finite_set_valuation_height_bounds_5 L T) + ∑ i, ht (k' i) := by linarith
    rcases (show finrank K L = 1 ∨ finrank K L = 2 by omega) with hm | hm
    · refine (h₁ L (by rw [scaled_bound_lower, hm, mul_one]) (primes_over_finite_set_valuation_height_bounds_5 L T) (algebraMap K L x)
        (fun i => algebraMap K L (e i)) k' β' hfe coeff_zero_injective hx' hk' h_antidiag_card_bound).trans ?_
      exact mul_le_mul_of_nonneg_right (by linarith) h_alg_indep_basis
    · refine (h₂ L (by rw [scaled_bound_lower, hm, mul_comm]) (primes_over_finite_set_valuation_height_bounds_5 L T) (algebraMap K L x)
        (fun i => algebraMap K L (e i)) k' β' hfe coeff_zero_injective hx' hk' h_antidiag_card_bound).trans ?_
      exact mul_le_mul_of_nonneg_right (by linarith) h_alg_indep_basis
  have h_main_hyp : ht ρ ≤ ∑ i, ht (k i) := by
    have h2 := ht_pow ρ 2
    rw [h_pow_bound_4, height_invariant_under_extension] at h2
    have := height_elem_nonneg ρ
    have := Finset.single_le_sum (f := fun i => ht (k i)) (fun i _ => height_elem_nonneg _)
      (Finset.mem_univ i₀)
    push_cast at h2
    linarith
  have h_delta_bound_4 := height_elem_nonneg ρ
  have hdisc : Real.log |(discr L : ℝ)| ≤
      2 * Real.log |(discr K : ℝ)| + 8 * n * ((2 * n + 1) * ht ρ + 1) := by
    have h := hD K L ρ hadj
    rw [hn] at h
    rcases (show finrank K L = 1 ∨ finrank K L = 2 by omega) with hm | hm
    · rw [hm] at h
      push_cast at h
      nlinarith [mul_nonneg quadratic_form_real_part_nonnegativity h_delta_bound_4, mul_nonneg (mul_nonneg quadratic_form_real_part_nonnegativity quadratic_form_real_part_nonnegativity) h_delta_bound_4]
    · rw [hm] at h
      push_cast at h
      nlinarith
  rw [height_invariant_under_extension, h_k_exists] at hL
  have h_card_primes := card_primes_over_le_card_S (L := L) T
  set B := 1 + ∑ i, ht (e i) + Real.log |(discr K : ℝ)| + sum_log_abs_norm_valuation_height_bounds_5 T + ∑ i, ht (k i) with hB
  have hB1 : 1 ≤ B := by linarith
  have z_sub_x_ne_zero : 8 * n * ((2 * n + 1) * ht ρ) ≤ 8 * n * ((2 * n + 1) * B) :=
    mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (by linarith) (by positivity))
      (by positivity)
  have h_m_bound_2 : 8 * (n : ℝ) ≤ 8 * n * B := by nlinarith
  have h_alg_indep_basis : 1 + ∑ i, ht (e i) + Real.log |(discr L : ℝ)| + sum_log_abs_norm_valuation_height_bounds_5 (primes_over_finite_set_valuation_height_bounds_5 L T) +
      ∑ i, ht (k' i) ≤ (3 + 16 * n * (n + 1)) * B := by nlinarith
  calc ht x ≤ _ := hL
    _ ≤ (c₁ + c₂) * ((3 + 16 * n * (n + 1)) * B) :=
      mul_le_mul_of_nonneg_left h_alg_indep_basis (by linarith)
    _ = _ := by ring


theorem height_bound_main_theorem_computable_height_bounds_2 {c : ℕ → ℕ} (hc : uniform_bound_predicate_alt c) :
    uniform_bound_property_a_def (triple_step_composition c) := by
  intro d
  have hR := number_field_main_wrapper
  have h_quotient_prop : height_bound_predicate_computable_height_bounds_2 3 d (step_function_computable_height_bounds_2 (step_function_computable_height_bounds_2 (step_function_computable_height_bounds_2 c)) d) :=
    inductive_step_valuation_height_bounds_5 (inductive_step_valuation_height_bounds_5 (inductive_step_valuation_height_bounds_5 (base_case_valuation_height_bounds_5 hc))) d
  obtain ⟨c, hc, hQ, hcs⟩ : ∃ c' : ℝ, 0 ≤ c' ∧ height_bound_predicate_computable_height_bounds_2 3 d c' ∧
      ((triple_step_composition c d : ℕ) : ℝ) = 37 * c' + 1 :=
    ⟨_, Nat.cast_nonneg _, h_quotient_prop, by rw [triple_step_unfold_computable_height_bounds_2]; push_cast; ring⟩
  rw [hcs]
  intro F _ _ hd S a e₁ e₂ e₃ x y ha he₁ he₂ h_e_def h12 h13 h23 hx hy heq
  have hD0 := discriminant_log_nonneg_valuation_height_bounds_5 F
  have hS0 := nonneg_valuation_height_bounds_5_2 S
  have ha0 := height_elem_nonneg a
  have h_e1_nonneg := height_elem_nonneg e₁
  have h_height_degree_bounds := height_elem_nonneg e₂
  have h_height_degree := height_elem_nonneg e₃
  set B := 1 + ht a + ht e₁ + ht e₂ + ht e₃ + Real.log |(discr F : ℝ)| + sum_log_abs_norm_valuation_height_bounds_5 S with hB
  have hB1 : 1 ≤ B := by linarith
  have h_nonvanishing_11 : 0 ≤ c * B := mul_nonneg hc (by linarith)
  by_cases hx1 : x = e₁
  · rw [hx1]; nlinarith
  by_cases hx2 : x = e₂
  · rw [hx2]; nlinarith
  by_cases hx3 : x = e₃
  · rw [hx3]; nlinarith
  classical
  set T := S ∪ support_finset a ∪ support_finset (e₁ - e₂) ∪ support_finset (e₁ - e₃) ∪
    support_finset (e₂ - e₃) with ht_def
  have hy0 : y ≠ 0 := by
    have kernel_nonzero : a * ((x - e₁) * (x - e₂) * (x - e₃)) ≠ 0 := by
      simp [ha, sub_ne_zero, hx1, hx2, hx3]
    rintro rfl
    exact kernel_nonzero (by rw [← heq]; ring)
  have hloc : ∀ v ∉ T, v.valuation F a = 1 ∧ v.valuation F (x - e₁) ≤ 1 ∧
      v.valuation F (x - e₂) ≤ 1 ∧ v.valuation F (x - e₃) ≤ 1 ∧
      v.valuation F (e₁ - e₂) = 1 ∧ v.valuation F (e₁ - e₃) = 1 ∧
      v.valuation F (e₂ - e₃) = 1 := by
    intro v boolean_component_weight
    simp only [ht_def, Finset.mem_union, not_or] at boolean_component_weight
    obtain ⟨⟨⟨⟨h_mem_set_4, hva⟩, h_val_eq_one_2⟩, h_bool_component⟩, component_weight⟩ := boolean_component_weight
    exact ⟨not_not.mp ((mem_support_iff_valuation_ne_one ha).not.mp hva), height_one_spectrum_sub_integral hx he₁ v h_mem_set_4,
      height_one_spectrum_sub_integral hx he₂ v h_mem_set_4, height_one_spectrum_sub_integral hx h_e_def v h_mem_set_4,
      not_not.mp ((mem_support_iff_valuation_ne_one (sub_ne_zero.mpr h12)).not.mp h_val_eq_one_2),
      not_not.mp ((mem_support_iff_valuation_ne_one (sub_ne_zero.mpr h13)).not.mp h_bool_component),
      not_not.mp ((mem_support_iff_valuation_ne_one (sub_ne_zero.mpr h23)).not.mp component_weight)⟩
  have h_vardi : rth_power_unit_outside_set T 2 (x - e₁) := valuation_product_factor_bound hy0 heq fun v boolean_component_weight => by
    obtain ⟨hva, h1, h2, h3, measurable_pair_projections, h_measurable_proj, -⟩ := hloc v boolean_component_weight
    exact ⟨hva, h1, h2, h3, fun hl => ⟨valuation_triangle_equality_computable_height_bounds_2 measurable_pair_projections hl, valuation_triangle_equality_computable_height_bounds_2 h_measurable_proj hl⟩⟩
  have rth_power_outside : rth_power_unit_outside_set T 2 (x - e₂) :=
    valuation_product_factor_bound (z₂ := x - e₁) (z₃ := x - e₃) hy0 (by rw [heq]; ring)
      fun v boolean_component_weight => by
        obtain ⟨hva, h1, h2, h3, measurable_pair_projections, -, not_in_lattice⟩ := hloc v boolean_component_weight
        rw [Valuation.map_sub_swap] at measurable_pair_projections
        exact ⟨hva, h2, h1, h3, fun hl =>
          ⟨valuation_triangle_equality_computable_height_bounds_2 measurable_pair_projections hl, valuation_triangle_equality_computable_height_bounds_2 not_in_lattice hl⟩⟩
  have h_power_unit_outside : rth_power_unit_outside_set T 2 (x - e₃) :=
    valuation_product_factor_bound (z₂ := x - e₁) (z₃ := x - e₂) hy0 (by rw [heq]; ring)
      fun v boolean_component_weight => by
        obtain ⟨hva, h1, h2, h3, -, h_measurable_proj, not_in_lattice⟩ := hloc v boolean_component_weight
        rw [Valuation.map_sub_swap] at h_measurable_proj not_in_lattice
        exact ⟨hva, h3, h1, h2, fun hl =>
          ⟨valuation_triangle_equality_computable_height_bounds_2 h_measurable_proj hl, valuation_triangle_equality_computable_height_bounds_2 not_in_lattice hl⟩⟩
  obtain ⟨k₁, β₁, -, hk₁, -, hr_remainder⟩ := hR F T 2 (x - e₁) (by norm_num) (sub_ne_zero.mpr hx1) h_vardi
  obtain ⟨k₂, β₂, -, hk₂, -, h_remainder_10⟩ := hR F T 2 (x - e₂) (by norm_num) (sub_ne_zero.mpr hx2) rth_power_outside
  obtain ⟨k₃, β₃, -, hk₃, -, h_remainder_8⟩ := hR F T 2 (x - e₃) (by norm_num) (sub_ne_zero.mpr hx3) h_power_unit_outside
  norm_num at hr_remainder h_remainder_10 h_remainder_8
  have h_prod_ne_zero_2 : integral_outside_set T x := fun v boolean_component_weight => hx v fun h => boolean_component_weight (by simp [ht_def, h])
  have hinj : Function.Injective ![e₁, e₂, e₃] := by
    intro i j hij
    fin_cases i <;> fin_cases j <;> simp at hij ⊢ <;>
      first
      | exact h12 hij | exact h13 hij | exact h23 hij
      | exact h12 hij.symm | exact h13 hij.symm | exact h23 hij.symm
  have hcard : {i | ![k₁, k₂, k₃] i ≠ 1}.ncard ≤ 3 :=
    (Set.ncard_le_ncard (Set.subset_univ _)).trans (by simp [Set.ncard_univ])
  have h := hQ F hd T x ![e₁, e₂, e₃] ![k₁, k₂, k₃] ![β₁, β₂, β₃]
    (by intro i; fin_cases i <;> assumption) hinj h_prod_ne_zero_2
    (by intro i; fin_cases i <;> simpa) hcard
  simp only [Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons] at h
  have hT : sum_log_abs_norm_valuation_height_bounds_5 T ≤ sum_log_abs_norm_valuation_height_bounds_5 S + 2 * ht a + 2 * ht (e₁ - e₂) + 2 * ht (e₁ - e₃) +
      2 * ht (e₂ - e₃) := by
    have u1 := union_le_x (S ∪ support_finset a ∪ support_finset (e₁ - e₂) ∪
      support_finset (e₁ - e₃)) (support_finset (e₂ - e₃))
    have primrec_snd_unpair := union_le_x (S ∪ support_finset a ∪ support_finset (e₁ - e₂))
      (support_finset (e₁ - e₃))
    have witt_vector_generator_root_height_bounds_3_2 := union_le_x (S ∪ support_finset a) (support_finset (e₁ - e₂))
    have u4 := union_le_x S (support_finset a)
    have p1 := support_sum_le_two_height a
    have p2 := support_sum_le_two_height (e₁ - e₂)
    have two_pow_le_ack_three := support_sum_le_two_height (e₁ - e₃)
    have pow_four_le_two_pow := support_sum_le_two_height (e₂ - e₃)
    linarith
  have t_symm_ij := ht_sub_le e₁ e₂
  have h_iterate_bound_product := ht_sub_le e₁ e₃
  have t_symmetric := ht_sub_le e₂ e₃
  have h_log_two_nonneg := Real.log_two_lt_d9
  have h_log_discr_abs : Real.log |(discr F : ℝ)| = Real.log (discr F : ℝ) := Real.log_abs _
  have valuation_subring_integral_2 := nonneg_valuation_height_bounds_5_2 T
  have h_common_denom_5 : 1 + (ht e₁ + ht e₂ + ht e₃) + Real.log |(discr F : ℝ)| + sum_log_abs_norm_valuation_height_bounds_5 T +
      (ht k₁ + ht k₂ + ht k₃) ≤ 37 * B := by linarith
  calc ht x ≤ _ := h
    _ ≤ c * (37 * B) := mul_le_mul_of_nonneg_left h_common_denom_5 hc
    _ ≤ (37 * c + 1) * B := by nlinarith

end computable_height_bounds_2
