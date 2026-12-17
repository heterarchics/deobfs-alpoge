module
public import Proofs.valuation_structure_heights
public import Mathlib.RingTheory.PowerSeries.Trunc

@[expose] public section

noncomputable section
namespace valuation_height_bounds_4.heights_valuations_kahler

open Polynomial

variable {k : Type} [Field k]

private def linear_map_from_sequence (b : ℕ → k) : k[X] →ₗ[k] k := Polynomial.lsum fun n => b n • LinearMap.id

private theorem linear_map_on_monomial_scaled (b : ℕ → k) (c : k) (n : ℕ) :
    linear_map_from_sequence b (C c * X ^ n) = c * b n := by
  rw [C_mul_X_pow_eq_monomial]
  simp [linear_map_from_sequence, mul_comm]

private theorem linear_map_on_monomial_heights_valuations_kahler (b : ℕ → k) (n : ℕ) : linear_map_from_sequence b (X ^ n) = b n := by
  simpa using linear_map_on_monomial_scaled b 1 n

private def hankel_matrix_from_sequence (b : ℕ → k) (D : ℕ) : Matrix (Fin D) (Fin D) k :=
  Matrix.of fun i j => b (i + j)

private def coeffs_to_poly_heights_valuations_kahler {D : ℕ} (v : Fin D → k) : k[X] := ∑ i : Fin D, C (v i) * X ^ (i : ℕ)

private theorem coeffs_to_poly_degree_lt {D : ℕ} (v : Fin D → k) : (coeffs_to_poly_heights_valuations_kahler v).degree < D :=
  degree_sum_fin_lt v

private theorem coeffs_to_poly_coeff_heights_valuations_kahler {D : ℕ} (v : Fin D → k) (i : Fin D) :
    (coeffs_to_poly_heights_valuations_kahler v).coeff i = v i := by
  classical
  simp only [coeffs_to_poly_heights_valuations_kahler, finsetSum_coeff, coeff_C_mul_X_pow]
  rw [Finset.sum_eq_single i]
  · simp
  · intro j _ hj
    exact ite_eq_right_iff.mpr fun h => absurd (Fin.ext h.symm) hj
  · simp

private theorem poly_to_coeffs_roundtrip {m : ℕ} {r : k[X]} (hr : r.degree < m) :
    coeffs_to_poly_heights_valuations_kahler (fun i : Fin m => r.coeff i) = r := by
  ext n
  by_cases hn : n < m
  · exact coeffs_to_poly_coeff_heights_valuations_kahler (fun i : Fin m => r.coeff i) ⟨n, hn⟩
  · rw [coeff_eq_zero_of_degree_lt (lt_of_lt_of_le hr (by exact_mod_cast not_lt.mp hn))]
    exact coeff_eq_zero_of_degree_lt
      (lt_of_lt_of_le (coeffs_to_poly_degree_lt _) (by exact_mod_cast not_lt.mp hn))

private theorem hankel_mulVec_eq_bilinear_form (b : ℕ → k) {D : ℕ} (v : Fin D → k) (j : Fin D) :
    (hankel_matrix_from_sequence b D).mulVec v j = linear_map_from_sequence b (coeffs_to_poly_heights_valuations_kahler v * X ^ (j : ℕ)) := by
  simp only [Matrix.mulVec, dotProduct, hankel_matrix_from_sequence, Matrix.of_apply, coeffs_to_poly_heights_valuations_kahler, Finset.sum_mul,
    map_sum, mul_assoc, ← pow_add, linear_map_on_monomial_scaled]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [mul_comm, add_comm]

private theorem hankel_det_zero_exists_nontrivial_kernel_poly {b : ℕ → k} {D : ℕ} (h : (hankel_matrix_from_sequence b D).det = 0) :
    ∃ v : k[X], v ≠ 0 ∧ v.degree < D ∧ ∀ j < D, linear_map_from_sequence b (v * X ^ j) = 0 := by
  classical
  obtain ⟨w, hw0, hw⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr h
  refine ⟨coeffs_to_poly_heights_valuations_kahler w, fun h0 => hw0 ?_, coeffs_to_poly_degree_lt w, fun j hj => ?_⟩
  · funext i
    simpa [coeffs_to_poly_coeff_heights_valuations_kahler] using congrArg (fun p => p.coeff i) h0
  · have := congrFun hw ⟨j, hj⟩
    rwa [hankel_mulVec_eq_bilinear_form] at this

private theorem hankel_det_nonzero_kernel_trivial {b : ℕ → k} {m : ℕ} (h : (hankel_matrix_from_sequence b m).det ≠ 0)
    {r : k[X]} (hr : r.degree < m) (hz : ∀ j < m, linear_map_from_sequence b (r * X ^ j) = 0) : r = 0 := by
  classical
  by_contra hr0
  refine h (Matrix.exists_mulVec_eq_zero_iff.mp ⟨fun i : Fin m => r.coeff i, fun h0 => hr0 ?_, ?_⟩)
  · rw [← poly_to_coeffs_roundtrip hr, h0]
    simp [coeffs_to_poly_heights_valuations_kahler]
  · funext j
    rw [hankel_mulVec_eq_bilinear_form, poly_to_coeffs_roundtrip hr]
    exact hz j j.2

private theorem hankel_det_nonzero_exists_monic_annihilator {b : ℕ → k} {m : ℕ} (h : (hankel_matrix_from_sequence b m).det ≠ 0) :
    ∃ g : k[X], g.Monic ∧ g.natDegree = m ∧ ∀ j < m, linear_map_from_sequence b (g * X ^ j) = 0 := by
  classical
  set H := hankel_matrix_from_sequence b m
  set w : Fin m → k := fun j => -b (m + j)
  have hc : H.mulVec (H⁻¹.mulVec w) = w := by
    rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr h),
      Matrix.one_mulVec]
  refine ⟨X ^ m + coeffs_to_poly_heights_valuations_kahler (H⁻¹.mulVec w), monic_X_pow_add (coeffs_to_poly_degree_lt _), ?_,
    fun j hj => ?_⟩
  · rw [natDegree_add_eq_left_of_degree_lt (by rw [degree_X_pow]; exact coeffs_to_poly_degree_lt _),
      natDegree_X_pow]
  · have := congrFun hc ⟨j, hj⟩
    rw [hankel_mulVec_eq_bilinear_form] at this
    rw [add_mul, map_add, this, ← pow_add, linear_map_on_monomial_heights_valuations_kahler]
    simp [w]

private theorem linear_map_vanishes_on_poly (ψ : k[X] →ₗ[k] k) (h : k[X])
    (hψ : ∀ n ≤ h.natDegree, ψ (X ^ n) = 0) : ψ h = 0 := by
  rw [as_sum_range_C_mul_X_pow h, map_sum]
  refine Finset.sum_eq_zero fun n hn => ?_
  rw [C_mul', map_smul, hψ n (Nat.lt_succ_iff.mp (Finset.mem_range.mp hn)), smul_zero]

private theorem linear_map_eval_leading_coeff (ψ : k[X] →ₗ[k] k) (h : k[X])
    (hψ : ∀ n < h.natDegree, ψ (X ^ n) = 0) :
    ψ h = h.leadingCoeff * ψ (X ^ h.natDegree) := by
  conv_lhs => rw [as_sum_range_C_mul_X_pow h]
  rw [map_sum, Finset.sum_range_succ, Finset.sum_eq_zero, zero_add, C_mul', map_smul, smul_eq_mul]
  · rfl
  · intro n hn
    rw [C_mul', map_smul, hψ n (Finset.mem_range.mp hn), smul_zero]

private theorem hankel_annihilator_extension {b : ℕ → k} {m N : ℕ} {g : k[X]} (hg : g.Monic)
    (hgm : g.natDegree = m)
    (hm : ∀ r : k[X], r.degree < m → (∀ j < m, linear_map_from_sequence b (r * X ^ j) = 0) → r = 0)
    (h_extra_16 : ∀ D, m < D → D ≤ N →
      ∃ v : k[X], v ≠ 0 ∧ v.degree < D ∧ ∀ j < D, linear_map_from_sequence b (v * X ^ j) = 0)
    (ideal_restriction_norm_bound : ∀ j < m, linear_map_from_sequence b (g * X ^ j) = 0) : ∀ j < N, linear_map_from_sequence b (g * X ^ j) = 0 := by
  classical
  by_contra hne'
  have kernel_nonzero : ∃ j, j < N ∧ linear_map_from_sequence b (g * X ^ j) ≠ 0 := by
    push Not at hne'
    exact hne'
  set p := Nat.find kernel_nonzero
  have h_prime_contains : p < N := (Nat.find_spec kernel_nonzero).1
  have hp : linear_map_from_sequence b (g * X ^ p) ≠ 0 := (Nat.find_spec kernel_nonzero).2
  have hbelow : ∀ n < p, linear_map_from_sequence b (g * X ^ n) = 0 := fun n hn => by
    have := Nat.find_min kernel_nonzero hn
    push Not at this
    exact this (by omega)
  have hmp : m ≤ p := by
    by_contra hlt
    exact hp (ideal_restriction_norm_bound p (not_le.mp hlt))
  obtain ⟨v, cons_le_sum_pairs, h_denominator_one, boolean_component_weight⟩ := h_extra_16 (p + 1) (by omega) (by omega)
  set ψ : k[X] →ₗ[k] k := (linear_map_from_sequence b).comp (LinearMap.mulLeft k g)
  have hψ : ∀ h, ψ h = linear_map_from_sequence b (g * h) := fun h => rfl
  have h_embed_prop : ∀ n < p, ψ (X ^ n) = 0 := fun n hn => by rw [hψ]; exact hbelow n hn
  have total_degree_bound : v.natDegree ≤ p :=
    Nat.lt_succ_iff.mp ((natDegree_lt_iff_degree_lt cons_le_sum_pairs).mpr (by exact_mod_cast h_denominator_one))
  have h_mod_div_eq : v %ₘ g + g * (v /ₘ g) = v := modByMonic_add_div v g
  have hq : (v /ₘ g).natDegree ≤ p - m := by
    rw [natDegree_divByMonic v hg, hgm]
    omega
  have hr : v %ₘ g = 0 := by
    refine hm _ ?_ fun j hj => ?_
    · have := degree_modByMonic_lt v hg
      rwa [degree_eq_natDegree hg.ne_zero, hgm] at this
    · have h1 := boolean_component_weight j (by omega)
      have h2 : ψ (v /ₘ g * X ^ j) = 0 := by
        refine linear_map_vanishes_on_poly ψ _ fun n hn => h_embed_prop n ?_
        have := (natDegree_mul_le (p := v /ₘ g) (q := X ^ j)).trans
          (add_le_add hq (natDegree_X_pow_le j))
        omega
      rw [hψ] at h2
      rw [← h_mod_div_eq, add_mul, map_add, mul_assoc, h2, add_zero] at h1
      exact h1
  have zero_character_bounded_denominator : v /ₘ g ≠ 0 := by
    intro h0
    apply cons_le_sum_pairs
    rw [← h_mod_div_eq, hr, h0, mul_zero, add_zero]
  set s := (v /ₘ g).natDegree
  have total_coeff_degree : (v /ₘ g * X ^ (p - s)).natDegree = p := by
    rw [natDegree_mul_X_pow (p - s) zero_character_bounded_denominator]
    omega
  have h1 := boolean_component_weight (p - s) (by omega)
  rw [← h_mod_div_eq, hr, zero_add, mul_assoc, ← hψ,
    linear_map_eval_leading_coeff ψ _ fun n hn => h_embed_prop n (total_coeff_degree ▸ hn), total_coeff_degree, leadingCoeff_mul_X_pow, hψ] at h1
  exact mul_ne_zero (leadingCoeff_ne_zero.mpr zero_character_bounded_denominator) hp h1

private theorem bilinear_form_expansion_heights_valuations_kahler (b : ℕ → k) (g : k[X]) (j : ℕ) :
    linear_map_from_sequence b (g * X ^ j) = ∑ i ∈ Finset.range (g.natDegree + 1), g.coeff i * b (i + j) := by
  conv_lhs => rw [as_sum_range_C_mul_X_pow g]
  simp only [Finset.sum_mul, map_sum, mul_assoc, ← pow_add, linear_map_on_monomial_scaled]

private theorem bilinear_form_as_power_series_coeff (b : ℕ → k) (g : k[X]) (j : ℕ) :
    PowerSeries.coeff (g.natDegree + j) ((g.reverse : PowerSeries k) * PowerSeries.mk b) =
      linear_map_from_sequence b (g * X ^ j) := by
  rw [PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk, bilinear_form_expansion_heights_valuations_kahler]
  simp only [Polynomial.coeff_coe, PowerSeries.coeff_mk]
  rw [← Finset.sum_subset
    (Finset.range_subset_range.mpr (by omega : g.natDegree + 1 ≤ g.natDegree + j + 1))]
  · rw [← Finset.sum_range_reflect]
    refine Finset.sum_congr rfl fun i hi => ?_
    have hi' := Finset.mem_range.mp hi
    rw [coeff_reverse, revAt_le (by omega)]
    congr 2 <;> omega
  · intro i _ hi
    rw [coeff_eq_zero_of_natDegree_lt (lt_of_le_of_lt (reverse_natDegree_le g)
      (by simpa using hi)), zero_mul]

theorem hankel_determinant_rational_approximation_result : hankel_determinant_rational_approximation := by
  intro k _ f D₀ D₁ hD det_bound_divisibility
  classical
  set b : ℕ → k := fun n => PowerSeries.coeff (n + 1) f
  set m := Nat.findGreatest (fun D => (hankel_matrix_from_sequence b D).det ≠ 0) D₀
  have hm : (hankel_matrix_from_sequence b m).det ≠ 0 :=
    Nat.findGreatest_spec (P := fun D => (hankel_matrix_from_sequence b D).det ≠ 0) (Nat.zero_le _) (by simp)
  have h_mul_bound : m ≤ D₀ := Nat.findGreatest_le D₀
  have h_extra_16 : ∀ D, m < D → D ≤ D₁ → (hankel_matrix_from_sequence b D).det = 0 := fun D hD' obtain_extra => by
    by_cases h : D ≤ D₀
    · exact not_not.mp (Nat.findGreatest_is_greatest hD' h)
    · exact det_bound_divisibility D (by omega) obtain_extra
  obtain ⟨g, hg, hgm, ideal_restriction_norm_bound⟩ := hankel_det_nonzero_exists_monic_annihilator hm
  have cubic_diophantine_bound_for_helper_fn := hankel_annihilator_extension hg hgm (fun r hr hz => hankel_det_nonzero_kernel_trivial hm hr hz)
    (fun D hD' obtain_extra => hankel_det_zero_exists_nontrivial_kernel_poly (h_extra_16 D hD' obtain_extra)) ideal_restriction_norm_bound
  set B := PowerSeries.mk b
  set Q := g.reverse
  have h_aeval_bound : Q.natDegree ≤ m := hgm ▸ reverse_natDegree_le g
  have main_conjunction_third_group_holds : f = ((C (PowerSeries.coeff 0 f) : k[X]) : PowerSeries k) + PowerSeries.X * B := by
    ext n
    cases n with
    | zero => simp [B]
    | succ n => simp [PowerSeries.coeff_succ_X_mul, B, b]
  set T := PowerSeries.trunc m ((Q : PowerSeries k) * B)
  have hT : T.natDegree < m ∨ T = 0 := by
    by_cases valuation_subring_integral_2 : T = 0
    · exact Or.inr valuation_subring_integral_2
    · left
      exact (natDegree_lt_iff_degree_lt valuation_subring_integral_2).mpr (PowerSeries.degree_trunc_lt _ _)
  generalize PowerSeries.coeff 0 f = c₀ at main_conjunction_third_group_holds ⊢
  refine ⟨C c₀ * Q + X * T, Q, ?_, ?_, h_aeval_bound.trans h_mul_bound, ?_⟩
  · rw [coeff_zero_reverse, hg.leadingCoeff]
  · refine (natDegree_add_le _ _).trans (max_le ?_ ?_)
    · exact (natDegree_C_mul_le _ _).trans (h_aeval_bound.trans h_mul_bound)
    · rcases hT with hT | hT
      · refine (natDegree_mul_le).trans ?_
        have := natDegree_X_le (R := k)
        omega
      · simp [hT]
  · rw [PowerSeries.X_pow_dvd_iff]
    intro n hn
    have key : (Q : PowerSeries k) * f - ((C c₀ * Q + X * T : k[X]) : PowerSeries k) =
        PowerSeries.X * ((Q : PowerSeries k) * B - (T : PowerSeries k)) := by
      rw [main_conjunction_third_group_holds]
      push_cast
      ring
    rw [key]
    cases n with
    | zero => simp
    | succ n =>
      rw [PowerSeries.coeff_succ_X_mul, map_sub, Polynomial.coeff_coe, PowerSeries.coeff_trunc]
      split_ifs with hnm
      · exact sub_self _
      · obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le (not_lt.mp hnm)
        rw [← hgm, bilinear_form_as_power_series_coeff, cubic_diophantine_bound_for_helper_fn j (by omega), sub_zero]

end valuation_height_bounds_4.heights_valuations_kahler
