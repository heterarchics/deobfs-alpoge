module
public import Proofs.uniform_height_bound_3
public import Proofs.frame_coefficient_bounds
public import Proofs.good_basis_height_bounds

@[expose] public section

noncomputable section

open Polynomial IntermediateField Module NumberField IsDedekindDomain diophantine_approximation_height_bounds
open scoped Polynomial.Bivariate

namespace bounded_height_framework.linear_recurrence_and_polynomial_bounds

variable {F K : Type} [Field F] [NumberField F] [Field K] [Algebra F K] {Φ : Type}

private def auxiliary_bound_product_linear_recurrence_and_polynomial_bounds (m n D B : ℕ) : ℕ :=
  n.factorial ^ (n + 1) * ((m + 1) * (⌈lagrange_coeff_norm_sum B⌉₊ + 1) * (n + 1) * (n ^ 2 * 2 ^ n * (n * D + 1) + 1) ^ (n + 1))

private theorem factorial_power_divides_auxiliary_bound {m n D B j : ℕ} (hj : j ≤ n + 1) :
    n.factorial ^ j ∣ auxiliary_bound_product_linear_recurrence_and_polynomial_bounds m n D B :=
  (pow_dvd_pow _ hj).mul_right _

private theorem valuation_of_nat_coe_le_one (l : HeightOneSpectrum (𝓞 F)) (q : ℕ) : l.valuation F (q : F) ≤ 1 := by
  simpa using l.valuation_le_one (q : 𝓞 F)

private theorem auxiliary_bound_lower_bounds (m n D B N₁ N₂ : ℕ) (hN₁ : 0 < N₁) (hN₂ : 0 < N₂) :
    max 1 ((n : ℝ) ^ 2 * 2 ^ n * ((n * D + 1) * N₁)) ≤ ((auxiliary_bound_product_linear_recurrence_and_polynomial_bounds m n D B * N₁ ^ (n + 1) * N₂ : ℕ) : ℝ) ∧
      (m : ℝ) * ((N₂ : ℝ) * (lagrange_coeff_norm_sum B * n * max 1 ((n : ℝ) ^ 2 * 2 ^ n * ((n * D + 1) * N₁)) ^ (n - 1))) ≤
        ((auxiliary_bound_product_linear_recurrence_and_polynomial_bounds m n D B * N₁ ^ (n + 1) * N₂ : ℕ) : ℝ) := by
  set A : ℝ := max 1 ((n : ℝ) ^ 2 * 2 ^ n * ((n * D + 1) * N₁))
  set Q : ℕ := n ^ 2 * 2 ^ n * (n * D + 1) + 1
  set R : ℕ := (m + 1) * (⌈lagrange_coeff_norm_sum B⌉₊ + 1) * (n + 1) * Q ^ (n + 1)
  have hQ : 1 ≤ Q := Nat.le_add_left _ _
  have hR : Q ^ (n + 1) ≤ R := Nat.le_mul_of_pos_left _ (by positivity)
  have hRs : R ≤ auxiliary_bound_product_linear_recurrence_and_polynomial_bounds m n D B := Nat.le_mul_of_pos_left _ (by positivity)
  have hN₁' : (1 : ℝ) ≤ N₁ := by exact_mod_cast hN₁
  have hA : A ≤ (Q * N₁ : ℕ) := by
    refine max_le (by exact_mod_cast Nat.one_le_iff_ne_zero.2 (by positivity)) ?_
    simp only [Q]; push_cast; nlinarith [show (0 : ℝ) ≤ (n : ℝ) ^ 2 * 2 ^ n * (n * D + 1) by positivity]
  have h_sign_map : Q * N₁ ≤ Q ^ (n + 1) * N₁ ^ (n + 1) :=
    Nat.mul_le_mul (Nat.le_self_pow (by omega) _) (Nat.le_self_pow (by omega) _)
  have le_maximal : Q * N₁ ≤ auxiliary_bound_product_linear_recurrence_and_polynomial_bounds m n D B * N₁ ^ (n + 1) * N₂ :=
    (h_sign_map.trans (Nat.mul_le_mul_right _ (hR.trans hRs))).trans (Nat.le_mul_of_pos_right _ hN₂)
  refine ⟨hA.trans (by exact_mod_cast le_maximal), ?_⟩
  have a_pow_n_minus_one_bound : A ^ (n - 1) ≤ (Q : ℝ) ^ (n + 1) * (N₁ : ℝ) ^ (n + 1) := by
    refine (pow_le_pow_left₀ (zero_le_one.trans (le_max_left _ _)) hA _).trans ?_
    rw [← mul_pow]
    exact_mod_cast Nat.pow_le_pow_right (Nat.mul_pos (by omega) hN₁) (by omega)
  have hν : lagrange_coeff_norm_sum B ≤ ⌈lagrange_coeff_norm_sum B⌉₊ + 1 := by linarith [Nat.le_ceil (lagrange_coeff_norm_sum B)]
  have h0 : 0 ≤ lagrange_coeff_norm_sum B := zero_le_one.trans (lagrange_coeff_norm_sum_ge_one B)
  calc (m : ℝ) * (N₂ * (lagrange_coeff_norm_sum B * n * A ^ (n - 1)))
      ≤ ((m : ℝ) + 1) * (N₂ * (((⌈lagrange_coeff_norm_sum B⌉₊ : ℝ) + 1) * ((n : ℝ) + 1) * ((Q : ℝ) ^ (n + 1) * (N₁ : ℝ) ^ (n + 1)))) := by
        gcongr <;> first | assumption | linarith
    _ = (R * N₁ ^ (n + 1) * N₂ : ℕ) := by simp only [R]; push_cast; ring
    _ ≤ (auxiliary_bound_product_linear_recurrence_and_polynomial_bounds m n D B * N₁ ^ (n + 1) * N₂ : ℕ) := by gcongr

private theorem main_height_estimate_linear_recurrence_and_polynomial_bounds [Finite Φ] {S : frame_indexing_data F K Φ} {E : Submodule F K}
    {m n D B k : ℕ} {b : Fin m → K} (hB : n * D ≤ B) (hE : S.bounded_degree_condition_schneider_lakserman_estimate E k n D) (hli : LinearIndependent F b)
    (h_deformation : Submodule.span F (Set.range b) = E) {γ : Φ → Fin m → Fin m → ℕ} {I : Φ → Fin m → ℕ}
    {P : Φ → Matrix (Fin m) (Fin m) F} (hγ : ∀ c r, ∑ a, γ c r a < n)
    (hx : ∀ c (x : Fin m → F) a,
      x a = ∑ r, P c a r * (S.frame c).frame_coefficient_extraction_linear_recurrence_and_polynomial_bounds k b (γ c r) (I c r) (∑ e, x e • b e))
    {N₁ N₂ : ℕ} (hN₁ : 0 < N₁) (hN₂ : 0 < N₂)
    (h₁ : ∀ (l : HeightOneSpectrum (𝓞 F)) c a (j i : ℕ), j < n →
      l.valuation F (N₁ * ((S.frame c).trace_polynomial ((S.frame c).triv k (b a) ^ (j + 1))).coeff i) ≤ 1)
    (h₁' : ∀ (v : InfinitePlace F) c a (j i : ℕ), j < n →
      v (((S.frame c).trace_polynomial ((S.frame c).triv k (b a) ^ (j + 1))).coeff i) ≤ N₁)
    (h₂ : ∀ (l : HeightOneSpectrum (𝓞 F)) c a r, l.valuation F (N₂ * P c a r) ≤ 1)
    (h₂' : ∀ (v : InfinitePlace F) c a r, v (P c a r) ≤ N₂) :
    good_basis_structure_linear_recurrence_and_polynomial_bounds E (S.closure_system_sublattice E k) (S.norm B k) (auxiliary_bound_product_linear_recurrence_and_polynomial_bounds m n D B * N₁ ^ (n + 1) * N₂) b := by
  have h_b_le_e : ∀ a, b a ∈ E := fun a => h_deformation ▸ Submodule.subset_span (Set.mem_range_self a)
  obtain ⟨valuation_compat_expansion, r_ge_four⟩ := auxiliary_bound_lower_bounds m n D B N₁ N₂ hN₁ hN₂
  set M := auxiliary_bound_product_linear_recurrence_and_polynomial_bounds m n D B * N₁ ^ (n + 1) * N₂ with hM
  have hball : ∀ l a, ((n.factorial * N₁ : ℕ) : F) • b a ∈ S.valuation_ideal_span E k l := fun l a =>
    frame_indexing_data.scaled_element_in_lattice_schneider_lakserman_estimate hE (h_b_le_e a) fun c j i hj => h₁ l c a j i hj
  obtain ⟨q₁, hq₁⟩ : n.factorial * N₁ ∣ M :=
    (mul_dvd_mul (by simpa using factorial_power_divides_auxiliary_bound (m := m) (D := D) (B := B) (j := 1) (by omega))
      (dvd_pow_self N₁ (Nat.succ_ne_zero n))).mul_right _
  obtain ⟨q₂, hq₂⟩ : N₂ * (n.factorial * N₁) ^ (n - 1) ∣ M := by
    rw [mul_pow, mul_comm N₂, hM]
    exact mul_dvd_mul (mul_dvd_mul (factorial_power_divides_auxiliary_bound (by omega)) (pow_dvd_pow _ (by omega))) dvd_rfl
  have hnorm : ∀ v a, S.norm B k v (b a) ≤ max 1 ((n : ℝ) ^ 2 * 2 ^ n * ((n * D + 1) * N₁)) := fun v a =>
    frame_indexing_data.norm_bound_by_coefficients hE (h_b_le_e a) fun c j i hj => h₁' v c a j i hj
  have approximation_bound_transfer : 0 < auxiliary_bound_product_linear_recurrence_and_polynomial_bounds m n D B := by unfold auxiliary_bound_product_linear_recurrence_and_polynomial_bounds; positivity
  refine ⟨Nat.mul_pos (Nat.mul_pos approximation_bound_transfer (pow_pos hN₁ _)) hN₂, hli, h_deformation, fun s hs => frame_indexing_data.mem_spectrum_implies_mem_E hs, fun a => ?_, fun x hxs a => ?_,
    fun v a => (hnorm v a).trans valuation_compat_expansion, fun v x a => ?_⟩
  · refine frame_indexing_data.mem_spectrum_iff_forall_levels.2 fun l => ?_
    have : (M : F) • b a = (q₁ : F) • ((n.factorial * N₁ : ℕ) : F) • b a := by
      rw [smul_smul, hq₁]; push_cast; ring_nf
    rw [this]
    exact frame_indexing_data.scalar_mul_preserves_level_set_schneider_lakserman_estimate (valuation_of_nat_coe_le_one l q₁) (hball l a)
  · have hs := frame_indexing_data.mem_spectrum_iff_forall_levels.1 hxs
    suffices complex_sign_to_zmod2 : ∀ l : HeightOneSpectrum (𝓞 F), l.valuation F ((M : F) * x a) ≤ 1 by
      obtain ⟨z, hz⟩ := HeightOneSpectrum.mem_integers_of_valuation_le_one (R := 𝓞 F) F _ complex_sign_to_zmod2
      exact ⟨z, hz⟩
    intro l
    obtain ⟨c, hc⟩ := S.indexing_nonempty l
    have hsum : l.valuation F ((N₂ : F) * ((n.factorial * N₁ : ℕ) : F) ^ (n - 1) * x a) ≤ 1 := by
      rw [hx c x a, Finset.mul_sum]
      refine Valuation.map_sum_le _ fun r _ => ?_
      have := frame_indexing_data.valuation_of_frame_product_le_one (hball l) hc (hs l) (by positivity) (hγ c r) (I c r)
      calc _ = l.valuation F (N₂ * P c a r) * l.valuation F (((n.factorial * N₁ : ℕ) : F) ^ (n - 1) *
            (S.frame c).frame_coefficient_extraction_linear_recurrence_and_polynomial_bounds k b (γ c r) (I c r) (∑ e, x e • b e)) := by rw [← map_mul]; ring_nf
        _ ≤ 1 := mul_le_one' (h₂ l c a r) this
    have : (M : F) * x a = q₂ * ((N₂ : F) * ((n.factorial * N₁ : ℕ) : F) ^ (n - 1) * x a) := by
      rw [hq₂]; push_cast; ring
    rw [this, map_mul]
    exact mul_le_one' (valuation_of_nat_coe_le_one l q₂) hsum
  · obtain ⟨c, hc⟩ := S.h_nonempty_4 v
    have h_witness_2 : ∑ i, x i • b i ∈ E := Submodule.sum_mem _ fun i _ => E.smul_mem _ (h_b_le_e i)
    have hns := frame_indexing_data.norm_nonneg_schneider_lakserman_estimate (S := S) (B := B) (k := k) (v := v) (∑ i, x i • b i)
    rw [hx c x a]
    calc v (∑ r, P c a r * _) ≤ ∑ r, v (P c a r * (S.frame c).frame_coefficient_extraction_linear_recurrence_and_polynomial_bounds k b (γ c r) (I c r) (∑ e, x e • b e)) :=
          v.1.sum_le _ _
      _ ≤ ∑ _r : Fin m, (N₂ : ℝ) * (lagrange_coeff_norm_sum B * n * max 1 ((n : ℝ) ^ 2 * 2 ^ n * ((n * D + 1) * N₁)) ^ (n - 1) *
            S.norm B k v (∑ i, x i • b i)) := Finset.sum_le_sum fun r _ => by
          rw [map_mul]
          exact mul_le_mul (h₂' v c a r) (frame_indexing_data.frame_coefficient_norm_bound hE hB h_b_le_e (le_max_left _ _) (hnorm v) hc h_witness_2
            (hγ c r) (I c r)) (apply_nonneg _ _) (by positivity)
      _ = m * (N₂ * (lagrange_coeff_norm_sum B * n * max 1 ((n : ℝ) ^ 2 * 2 ^ n * ((n * D + 1) * N₁)) ^ (n - 1))) *
            S.norm B k v (∑ i, x i • b i) := by simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; ring
      _ ≤ M * S.norm B k v (∑ i, x i • b i) := mul_le_mul_of_nonneg_right r_ge_four hns

theorem frame_indexing_data.exists_log_bounded_natural (Φ : Type) [Finite Φ] (m n D B d : ℕ) (hB : n * D ≤ B) : ∃ C : ℝ, 0 ≤ C ∧
    ∀ (F K : Type) [Field F] [NumberField F] [Field K] [Algebra F K] (S : frame_indexing_data F K Φ) (E : Submodule F K)
      (k : ℕ) (b : Fin m → K) (H : ℝ), finrank ℚ F = d → 0 ≤ H → S.bounded_degree_condition_schneider_lakserman_estimate E k n D → LinearIndependent F b →
      Submodule.span F (Set.range b) = E →
      (∀ c (γ : Fin m → ℕ), ∑ a, γ a ≤ n → ∀ i,
        ht (((S.frame c).trace_polynomial (∏ a, (S.frame c).triv k (b a) ^ γ a)).coeff i) ≤ H) →
      ∃ M : ℕ, Real.log M ≤ C * (H + 1) ∧ good_basis_structure_linear_recurrence_and_polynomial_bounds E (S.closure_system_sublattice E k) (S.norm B k) M b := by
  classical
  have := Fintype.ofFinite Φ
  obtain ⟨C₁, hC₁, hypothesis_name⟩ := uniform_height_bound_matrix m
  have hL := Real.log_natCast_nonneg (auxiliary_bound_product_linear_recurrence_and_polynomial_bounds m n D B)
  refine ⟨Real.log (auxiliary_bound_product_linear_recurrence_and_polynomial_bounds m n D B) +
    (n + 1) * (d * (Fintype.card (Φ × Fin m × Fin n × Fin (n * D + 1)) + 1) + 1) +
    (d * (Fintype.card (Φ × Fin m × Fin m) + 1) * C₁ + 1), by positivity, ?_⟩
  intro F K _ _ _ _ S E k b H hd hH hE hli h_deformation h_approx_bound_11
  have h_b_le_e : ∀ a, b a ∈ E := fun a => h_deformation ▸ Submodule.subset_span (Set.mem_range_self a)
  have hex : ∀ c, ∃ (γ : Fin m → Fin m → ℕ) (i : Fin m → ℕ) (P : Matrix (Fin m) (Fin m) F),
      (∀ r, ∑ a, γ r a < n) ∧ (∀ a r, ht (P a r) ≤ C₁ * (H + 1)) ∧
        ∀ (x : Fin m → F) a, x a = ∑ r, P a r * (S.frame c).frame_coefficient_extraction_linear_recurrence_and_polynomial_bounds k b (γ r) (i r) (∑ e, x e • b e) :=
    fun c => hypothesis_name F K (S.frame c) k n D b H hH (hE.degree_le c) hli (fun a => hE.isBounded c _ (h_b_le_e a)) (h_approx_bound_11 c)
  choose γ I P hγ hP hx using hex
  have house_pow_le_pow_house : ∀ c a (j : ℕ), (∏ a', (S.frame c).triv k (b a') ^ (Pi.single a j : Fin m → ℕ) a') =
      (S.frame c).triv k (b a) ^ j := fun c a j => by
    rw [Fintype.prod_eq_single a fun a' h => by simp [h]]; simp
  have house_zero_eq_zero_house_function_and_theta_polynomials : ∀ c a j i, j < n → n * D < i →
      ((S.frame c).trace_polynomial ((S.frame c).triv k (b a) ^ (j + 1))).coeff i = 0 := fun c a j i hj hi =>
    Polynomial.coeff_eq_zero_of_natDegree_lt ((((hE.isBounded c _ (h_b_le_e a)).pow (j + 1)).poly_degree_bound_Frame).trans_lt
      ((Nat.mul_le_mul_right D hj).trans_lt hi))
  obtain ⟨N₁, hN₁, last_component_5, hval₁, log_bound_5⟩ := clear_denominators_with_log_bound
    (fun q : Φ × Fin m × Fin n × Fin (n * D + 1) =>
      ((S.frame q.1).trace_polynomial ((S.frame q.1).triv k (b q.2.1) ^ ((q.2.2.1 : ℕ) + 1))).coeff q.2.2.2) hH fun q => by
    have := h_approx_bound_11 q.1 (Pi.single q.2.1 ((q.2.2.1 : ℕ) + 1))
      (by rw [Fintype.sum_eq_single q.2.1 fun a h => by simp [h]]; simp) q.2.2.2
    rwa [house_pow_le_pow_house] at this
  obtain ⟨N₂, hN₂, h_clear_denom, hval₂, log_bound_result_3⟩ := clear_denominators_with_log_bound
    (fun q : Φ × Fin m × Fin m => P q.1 q.2.1 q.2.2) (by positivity) fun q => hP q.1 q.2.1 q.2.2
  refine ⟨auxiliary_bound_product_linear_recurrence_and_polynomial_bounds m n D B * N₁ ^ (n + 1) * N₂, ?_, main_height_estimate_linear_recurrence_and_polynomial_bounds hB hE hli h_deformation hγ hx hN₁ hN₂
    (fun l c a j i hj => ?_) (fun v c a j i hj => ?_) (fun l c a r => hval₂ l (c, a, r)) fun v c a r => log_bound_result_3 v (c, a, r)⟩
  · rw [hd] at last_component_5 h_clear_denom
    have hn₁ : (0 : ℝ) < N₁ := by exact_mod_cast hN₁
    have hn₂ : (0 : ℝ) < N₂ := by exact_mod_cast hN₂
    have hs : (0 : ℝ) < auxiliary_bound_product_linear_recurrence_and_polynomial_bounds m n D B := by
      exact_mod_cast Nat.mul_pos (by positivity) (by positivity)
    push_cast
    rw [Real.log_mul (by positivity) hn₂.ne', Real.log_mul hs.ne' (by positivity), Real.log_pow]
    push_cast
    have h1 := mul_le_mul_of_nonneg_left last_component_5 (by positivity : (0 : ℝ) ≤ (n : ℝ) + 1)
    nlinarith [mul_nonneg hL hH, (by positivity : (0 : ℝ) ≤ (n + 1) * (d * (Fintype.card (Φ × Fin m × Fin n × Fin (n * D + 1)) + 1))), mul_nonneg (by positivity : (0 : ℝ) ≤ n + 1) hH,
      mul_nonneg (by positivity : (0 : ℝ) ≤ (n + 1) * (d * (Fintype.card (Φ × Fin m × Fin n × Fin (n * D + 1)) + 1))) hH]
  · by_cases hi : i ≤ n * D
    · exact hval₁ l (c, a, ⟨j, hj⟩, ⟨i, by omega⟩)
    · rw [house_zero_eq_zero_house_function_and_theta_polynomials c a j i hj (by omega), mul_zero, map_zero]; exact zero_le
  · by_cases hi : i ≤ n * D
    · exact log_bound_5 v (c, a, ⟨j, hj⟩, ⟨i, by omega⟩)
    · rw [house_zero_eq_zero_house_function_and_theta_polynomials c a j i hj (by omega), map_zero]; positivity

end bounded_height_framework.linear_recurrence_and_polynomial_bounds
