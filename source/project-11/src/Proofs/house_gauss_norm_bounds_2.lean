import Proofs.bivariate_poly_homogenization
import Proofs.coefficient_sum_house_bound
import Mathlib.Analysis.Polynomial.MahlerMeasure
import Mathlib.RingTheory.Polynomial.Radical

noncomputable section
namespace multivariate_polynomial_homogeneous.house_gauss_norm_bounds
open bounded_height_framework bounded_height_framework.height_bound_transcendence
open NumberField Polynomial IntermediateField Module bounded_height_framework.D

variable {K : Type} [Field K] [NumberField K]

private theorem root_leading_coeff_bound_house_gauss_norm_bounds {p : ℂ[X]} {n : ℕ} {H : ℝ} (hH : 0 ≤ H)
    (hn : p.natDegree ≤ n) (hc : ∀ i, ‖p.coeff i‖ ≤ H) {b : ℂ} (hb : p.eval b = 0) :
    ‖p.leadingCoeff * b‖ ≤ (n + 1) * H := by
  have hn1 : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  rcases le_or_gt ‖b‖ 1 with h1 | h1
  · have hlc : ‖p.leadingCoeff‖ ≤ H := hc _
    rw [norm_mul]
    nlinarith [norm_nonneg b, norm_nonneg p.leadingCoeff, mul_le_mul hlc h1 (norm_nonneg b) hH]
  set d := p.natDegree with hd
  have hsum : p.leadingCoeff * b ^ d = -∑ i ∈ Finset.range d, p.coeff i * b ^ i := by
    rw [eval_eq_sum_range, Finset.sum_range_succ] at hb
    rw [leadingCoeff]
    linear_combination hb
  have hle : ‖p.leadingCoeff‖ * ‖b‖ ^ d ≤ d * (H * ‖b‖ ^ (d - 1)) := by
    rw [← norm_pow, ← norm_mul, hsum, norm_neg]
    calc ‖∑ i ∈ Finset.range d, p.coeff i * b ^ i‖
        ≤ ∑ i ∈ Finset.range d, ‖p.coeff i * b ^ i‖ := norm_sum_le _ _
      _ ≤ ∑ i ∈ Finset.range d, H * ‖b‖ ^ (d - 1) := Finset.sum_le_sum fun i hi => by
          rw [norm_mul, norm_pow]
          exact mul_le_mul (hc i) (pow_le_pow_right₀ h1.le
              (by have := Finset.mem_range.mp hi; omega))
            (by positivity) hH
      _ = d * (H * ‖b‖ ^ (d - 1)) := by simp
  rcases Nat.eq_zero_or_pos d with moller_character_formula | moller_character_formula
  · rw [moller_character_formula] at hle
    simp only [pow_zero, mul_one, CharP.cast_eq_zero, zero_mul] at hle
    rw [norm_mul, le_antisymm hle (norm_nonneg _), zero_mul]
    positivity
  · have house_pow_le_pow_house : ‖b‖ ^ d = ‖b‖ * ‖b‖ ^ (d - 1) := by rw [← pow_succ']; congr 1; omega
    have h_exponent_pos : 0 < ‖b‖ ^ (d - 1) := by positivity
    rw [house_pow_le_pow_house, ← mul_assoc, ← mul_assoc, mul_comm (d : ℝ) H] at hle
    have h2 := le_of_mul_le_mul_right (by linarith [hle] : ‖p.leadingCoeff‖ * ‖b‖ * ‖b‖ ^ (d - 1) ≤
      H * d * ‖b‖ ^ (d - 1)) h_exponent_pos
    have hdn : (d : ℝ) ≤ n + 1 := by exact_mod_cast hn.trans (Nat.le_succ n)
    rw [norm_mul]
    nlinarith

omit [NumberField K] in
private theorem integral_element_from_ring_poly_root (φ : 𝓞 K →+* ℂ) (Δ : (𝓞 K)[X]) {b : ℂ}
    (hb : (Δ.map φ).eval b = 0) : IsIntegral ℤ (φ Δ.leadingCoeff * b) := by
  let _ : Algebra (𝓞 K) ℂ := φ.toAlgebra
  have h : aeval b Δ = 0 := by rwa [aeval_def, eval₂_eq_eval_map]
  have h2 := isIntegral_leadingCoeff_smul (h := h)
  rw [Algebra.smul_def] at h2
  exact isIntegral_trans _ h2

private theorem multiset_product_bound {s : Multiset ℂ} {f : ℂ → ℝ} {B : ℝ} (h0 : ∀ x ∈ s, 0 ≤ f x)
    (h : ∀ x ∈ s, f x ≤ B) : (s.map f).prod ≤ B ^ Multiset.card s := by
  calc (s.map f).prod ≤ (s.map fun _ => B).prod := Multiset.prod_map_le_prod_map₀ _ _ h0 h
    _ = B ^ Multiset.card s := by rw [Multiset.map_const', Multiset.prod_replicate]

theorem separable_polynomial_factorization_house_gauss_norm_bounds (Δ : (𝓞 K)[X]) (n : ℕ) (Λ : ℝ) (hΛ : 0 ≤ Λ) (hΔ : Δ ≠ 0)
    (log_height_upper_bound_height_bounds_and_monotonicity : poly_bounded_predicate (C Δ) n Λ) :
    ∃ R : (𝓞 K)[X], (R.map (algebraMap (𝓞 K) K)).Separable ∧
      (∃ k, Δ.map (algebraMap (𝓞 K) K) ∣ R.map (algebraMap (𝓞 K) K) ^ k) ∧
      poly_bounded_predicate (C R) n (n * (Λ + Real.log (4 * n + 4))) := by
  classical
  have hinj : Function.Injective (algebraMap (𝓞 K) K) := RingOfIntegers.coe_injective
  set P := Δ.map (algebraMap (𝓞 K) K) with hP
  have hP0 : P ≠ 0 := (Polynomial.map_ne_zero_iff hinj).mpr hΔ
  have hPdeg : P.natDegree = Δ.natDegree := natDegree_map_eq_of_injective hinj _
  have bezout_size : Δ.natDegree ≤ n ∧ ∀ j, Real.log (max 1 (house ((Δ.coeff j : 𝓞 K) : K))) ≤ Λ := by
    simpa using log_height_upper_bound_height_bounds_and_monotonicity.2 0
  have h_coeff_bound_2 : ∀ j, house ((Δ.coeff j : 𝓞 K) : K) ≤ Real.exp Λ := fun j =>
    (le_max_right _ _).trans ((Real.log_le_iff_le_exp (by positivity)).mp (bezout_size.2 j))
  set Q := UniqueFactorizationMonoid.radical P with hQ
  have h_log_height_nonneg_2 : Q ≠ 0 := UniqueFactorizationMonoid.radical_ne_zero
  have hQP : Q ∣ P := UniqueFactorizationMonoid.radical_dvd_self
  obtain ⟨k, hk⟩ := UniqueFactorizationMonoid.exists_dvd_radical_self_pow hP0
  have h_separable : Q.Separable := PerfectField.separable_iff_squarefree.mpr
      UniqueFactorizationMonoid.squarefree_radical
  set r := Q.natDegree with h_r_def
  have hr : r ≤ n := natDegree_radical_le.trans (hPdeg.le.trans bezout_size.1)
  set c : K := algebraMap (𝓞 K) K Δ.leadingCoeff with h_c_def
  have hc : c ≠ 0 := (map_ne_zero_iff _ hinj).mpr (leadingCoeff_ne_zero.mpr hΔ)
  have hq : Q.leadingCoeff ≠ 0 := leadingCoeff_ne_zero.mpr h_log_height_nonneg_2
  set u : K := c ^ r / Q.leadingCoeff with h_u_exists
  have hu : u ≠ 0 := div_ne_zero (pow_ne_zero _ hc) hq
  obtain ⟨rational_function_construction_period_pair_lattice_structure, hRK⟩ : ∃ rational_function_construction_period_pair_lattice_structure : K[X], rational_function_construction_period_pair_lattice_structure = C u * Q := ⟨_, rfl⟩
  have h_nat_degree : rational_function_construction_period_pair_lattice_structure.natDegree = r := by rw [hRK, natDegree_C_mul hu]
  have key : ∀ σ : K →+* ℂ, rational_function_construction_period_pair_lattice_structure.map σ = ((Q.map σ).roots.map fun b =>
      C (σ c) * X - C (σ c * b)).prod ∧
      ∀ b ∈ (Q.map σ).roots, (Δ.map (σ.comp (algebraMap (𝓞 K) K))).eval b = 0 := by
    intro σ
    refine ⟨?_, fun b hb => ?_⟩
    · have hcard : Multiset.card (Q.map σ).roots = r := by
        rw [IsAlgClosed.card_roots_eq_natDegree, natDegree_map]
      have hsplit := C_leadingCoeff_mul_prod_multiset_X_sub_C
        (IsAlgClosed.card_roots_eq_natDegree (p := Q.map σ))
      have h_exists_u : u * Q.leadingCoeff = c ^ r := div_mul_cancel₀ _ hq
      rw [hRK, Polynomial.map_mul, map_C]
      conv_lhs => rw [← hsplit, leadingCoeff_map]
      rw [← mul_assoc, ← C_mul, ← map_mul, h_exists_u,
        map_pow, C_pow, ← hcard, ← Multiset.prod_replicate, ← Multiset.map_const',
            ← Multiset.prod_map_mul]
      exact congrArg _ (Multiset.map_congr rfl fun b _ => by rw [mul_sub, ← C_mul])
    · have h1 : (Q.map σ).IsRoot b := isRoot_of_mem_roots hb
      have h2 : Q.map σ ∣ Δ.map (σ.comp (algebraMap (𝓞 K) K)) := by
        rw [← Polynomial.map_map]
        exact Polynomial.map_dvd σ hQP
      exact eval_eq_zero_of_dvd_of_eval_eq_zero h2 h1
  have hint : ∀ j, IsIntegral ℤ (rational_function_construction_period_pair_lattice_structure.coeff j) := by
    intro j
    obtain ⟨σ⟩ := (inferInstance : Nonempty (K →+* ℂ))
    obtain ⟨is_unit_preserved_under_ring_map, hroots⟩ := key σ
    have ha : IsIntegral ℤ (σ c) := (RingOfIntegers.isIntegral_coe Δ.leadingCoeff).map σ.toIntAlgHom
    have hmem : rational_function_construction_period_pair_lattice_structure.map σ ∈ lifts (algebraMap (integralClosure ℤ ℂ) ℂ) := by
      rw [is_unit_preserved_under_ring_map]
      refine Subsemiring.multiset_prod_mem _ _ fun f hf => ?_
      obtain ⟨b, hb, rfl⟩ := Multiset.mem_map.mp hf
      have hab : IsIntegral ℤ (σ c * b) :=
        integral_element_from_ring_poly_root (σ.comp (algebraMap (𝓞 K) K)) Δ (hroots b hb)
      exact (mem_lifts _).mpr ⟨C ⟨_, ha⟩ * X - C ⟨_, hab⟩, by simp⟩
    obtain ⟨x, hx⟩ := (lifts_iff_coeff_lifts _).mp hmem j
    have hσ : IsIntegral ℤ (σ (rational_function_construction_period_pair_lattice_structure.coeff j)) := by
      rw [← coeff_map, ← hx]
      exact x.2
    exact (isIntegral_algHom_iff σ.toIntAlgHom σ.injective).mp hσ
  set B : ℝ := 2 * (n + 1) * Real.exp Λ with hB
  have hB1 : 1 ≤ B := by
    have := Real.one_le_exp hΛ
    have quadratic_form_real_part_nonnegativity : (0 : ℝ) ≤ n := Nat.cast_nonneg n
    nlinarith
  have h_coeff_house_bound : ∀ j, house (rational_function_construction_period_pair_lattice_structure.coeff j) ≤ B ^ r := by
    intro j
    refine (canonicalEmbedding.norm_le_iff _ _).mpr fun σ => ?_
    obtain ⟨is_unit_preserved_under_ring_map, hroots⟩ := key σ
    set φ := σ.comp (algebraMap (𝓞 K) K) with hφ
    have h_integral_inj_hom : Function.Injective φ := σ.injective.comp hinj
    have h_derivation_in : σ c ≠ 0 := (map_ne_zero_iff _ σ.injective).mpr hc
    have h_deg : ∀ i, ‖(Δ.map φ).coeff i‖ ≤ Real.exp Λ := fun i => by
      rw [coeff_map]
      exact ((canonicalEmbedding.norm_le_iff _ _).mp le_rfl σ).trans (h_coeff_bound_2 i)
    have bounded_integral_power_and_root : ∀ b ∈ (Q.map σ).roots, max ‖σ c‖ ‖-(σ c * b)‖ ≤ (n + 1) * Real.exp Λ := by
      intro b hb
      have h1 := root_leading_coeff_bound_house_gauss_norm_bounds (Real.exp_pos Λ).le
        ((natDegree_map_eq_of_injective h_integral_inj_hom _).le.trans bezout_size.1) h_deg (hroots b hb)
      rw [leadingCoeff_map_of_injective h_integral_inj_hom] at h1
      have h2 : ‖σ c‖ ≤ Real.exp Λ := by
        have h3 := h_deg Δ.natDegree
        rw [coeff_map] at h3
        exact h3
      have quadratic_form_real_part_nonnegativity : (0 : ℝ) ≤ n := Nat.cast_nonneg n
      rw [norm_neg]
      refine max_le ?_ h1
      nlinarith [Real.exp_pos Λ]
    have hM : (rational_function_construction_period_pair_lattice_structure.map σ).mahlerMeasure ≤ ((n + 1) * Real.exp Λ) ^ r := by
      rw [is_unit_preserved_under_ring_map, prod_mahlerMeasure_eq_mahlerMeasure_prod, Multiset.map_map]
      have hcard : Multiset.card (Q.map σ).roots = r := by
        rw [IsAlgClosed.card_roots_eq_natDegree, natDegree_map]
      rw [← hcard]
      refine multiset_product_bound (fun b _ => mahlerMeasure_nonneg _) fun b hb => ?_
      simp only [Function.comp_apply, sub_eq_add_neg, ← C_neg]
      rw [mahlerMeasure_C_mul_X_add_C h_derivation_in]
      exact bounded_integral_power_and_root b hb
    have total_coeff_degree : (rational_function_construction_period_pair_lattice_structure.map σ).natDegree = r := by rw [natDegree_map, h_nat_degree]
    calc ‖σ (rational_function_construction_period_pair_lattice_structure.coeff j)‖ = ‖(rational_function_construction_period_pair_lattice_structure.map σ).coeff j‖ := by rw [coeff_map]
      _ ≤ (rational_function_construction_period_pair_lattice_structure.map σ).natDegree.choose j * (rational_function_construction_period_pair_lattice_structure.map σ).mahlerMeasure :=
          norm_coeff_le_choose_mul_mahlerMeasure j _
      _ ≤ 2 ^ r * ((n + 1) * Real.exp Λ) ^ r := by
          rw [total_coeff_degree]
          refine mul_le_mul ?_ hM (mahlerMeasure_nonneg           _) (by positivity)
          exact_mod_cast Nat.choose_le_two_pow r j
      _ = B ^ r := by rw [hB, ← mul_pow, mul_assoc]
  have hlift : rational_function_construction_period_pair_lattice_structure ∈ lifts (algebraMap (𝓞 K) K) :=
    (lifts_iff_coeff_lifts _).mpr fun j => (IsIntegralClosure.isIntegral_iff (A := 𝓞 K)).mp (hint j)
  obtain ⟨R, hR⟩ := (mem_lifts _).mp hlift
  have h_coeff_eq_5 : ∀ j, ((R.coeff j : 𝓞 K) : K) = rational_function_construction_period_pair_lattice_structure.coeff j := fun j => by rw [← hR, coeff_map]
  have h_sign_order_bounds : R.natDegree = r := by rw [← natDegree_map_eq_of_injective hinj R, hR, h_nat_degree]
  have hL : 0 ≤ (n : ℝ) * (Λ + Real.log (4 * n + 4)) := by
    have : 0 ≤ Real.log (4 * n + 4) := Real.log_nonneg
        (by have := Nat.cast_nonneg (α := ℝ) n; linarith)
    positivity
  have hbound : ∀ j, Real.log (max 1 (house ((R.coeff j : 𝓞 K) : K))) ≤
      n * (Λ + Real.log (4 * n + 4)) := by
    intro j
    rw [h_coeff_eq_5]
    have hB0 : 0 < B := by linarith
    calc Real.log (max 1 (house (rational_function_construction_period_pair_lattice_structure.coeff j))) ≤ Real.log (B ^ r) :=
          Real.log_le_log (by positivity) (max_le (one_le_pow₀ hB1) (h_coeff_house_bound j))
      _ = r * (Λ + Real.log (2 * (n + 1))) := by
          rw [Real.log_pow, hB, Real.log_mul (by positivity) (Real.exp_pos Λ).ne', Real.log_exp,
              add_comm]
      _ ≤ n * (Λ + Real.log (4 * n + 4)) := by
          have quadratic_form_real_part_nonnegativity : (0 : ℝ) ≤ n := Nat.cast_nonneg n
          have h1 : Real.log (2 * (n + 1)) ≤ Real.log (4 * n + 4) :=
            Real.log_le_log (by positivity) (by linarith)
          have h2 : 0 ≤ Real.log (2 * (n + 1)) := Real.log_nonneg (by linarith)
          have hrn : (r : ℝ) ≤ n := by exact_mod_cast hr
          exact mul_le_mul hrn (by linarith) (by positivity) quadratic_form_real_part_nonnegativity
  refine ⟨R, ?_, ⟨k, ?_⟩, ?_⟩
  · rw [hR]
    refine h_separable.of_dvd ⟨C u⁻¹, ?_⟩
    rw [hRK, mul_right_comm, ← C_mul, mul_inv_cancel₀ hu, C_1, one_mul]
  · rw [hR]
    exact hk.trans (pow_dvd_pow_of_dvd (Dvd.intro_left _ hRK.symm) k)
  · refine ⟨by simp, fun i => ?_⟩
    rcases eq_or_ne i 0 with rfl | hi
    · rw [coeff_C_zero]
      exact ⟨h_sign_order_bounds ▸ hr, hbound⟩
    · rw [coeff_C_of_ne_zero hi]
      refine ⟨by simp, fun j => ?_⟩
      simpa [house] using hL

end multivariate_polynomial_homogeneous.house_gauss_norm_bounds
