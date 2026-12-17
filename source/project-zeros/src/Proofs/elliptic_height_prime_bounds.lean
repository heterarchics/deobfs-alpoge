module
public import Proofs.sieve_mass_height_bound
public import Proofs.height_sublattice_bounds
import Proofs.telescoped_step_bound
import Proofs.padic_log_valuation_bounds
import Proofs.projection_orth_decomp

@[expose] public section

open MeasureTheory Filter Topology
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace entropy_decomposition_determinant
open normed_smul_metric_space katet_metric_space
namespace entropy_structure
open matroid_structure_entropy_decomposition_determinant_3
variable {A : matroid_structure_entropy_decomposition_determinant_3} (d : entropy_structure A) (C : ℝ)

def _root_.entropy_decomposition_determinant.weighted_prime_log_sum_height_and_prime_bounds (s : Finset Nat.Primes) (u : ℤ) : ℝ := ∑ ℓ ∈ s, padicValInt ℓ u * Real.log ℓ

def main_inequality_property_height_and_prime_bounds : Prop :=
  ∀ {k} (E : bounded_matrix_family A k) (p : ℤ × ℤ) (ν : geometric_data A) (𝔓 : Fin k → Finset Nat.Primes), IsCoprime p.1 p.2 →
    E.twisted_all_steps_in_complement (int_pair_to_rat_pair p) → (Pairwise fun v w => Disjoint (𝔓 v) (𝔓 w)) → (∀ v, Disjoint (𝔓 v) ν.supp) →
    (d.degree_plus_weighted_log ν (E.step_infimum_submodule (2 * E.total_rank_sum)) + ht p * (norm_from_origin (E.support_pair (int_pair_to_rat_pair p)) ^ 2 - E.total_rank_sum ^ 2) +
        (E.total_rank_sum + (E.support_pair (int_pair_to_rat_pair p)).step_mean) * ∑ v, (E.R v - (E.z v).step_mean) * weighted_prime_log_sum_height_and_prime_bounds (𝔓 v) (E.u v p) -
        C * E.total_rank_sum ^ 2 * Real.log (2 * E.total_rank_sum) ≤
      ∑ v, ∑ ℓ ∈ 𝔓 v, A.local_log_bilinear_form ℓ (E.u v p) (E.support_pair (int_pair_to_rat_pair p)) (E.z v) - d.corrected_integral_def ν (E.support_pair (int_pair_to_rat_pair p))) ∧
    ∀ v₀, E.parameterized_level_map v₀ = 1 → p.1.natAbs < p.2.natAbs →
      d.degree_plus_weighted_log ν (E.step_infimum_submodule (2 * E.total_rank_sum)) + ht p * (norm_from_origin (E.support_pair (int_pair_to_rat_pair p)) ^ 2 - E.total_rank_sum ^ 2) +
        (E.total_rank_sum + (E.support_pair (int_pair_to_rat_pair p)).step_mean) * (∑ v, (E.R v - (E.z v).step_mean) * weighted_prime_log_sum_height_and_prime_bounds (𝔓 v) (E.u v p) +
          (E.R v₀ - (E.z v₀).step_mean) * Real.log |((p.2 / p.1 : ℚ) : ℝ)|) - C * E.total_rank_sum ^ 2 * Real.log (2 * E.total_rank_sum) ≤
      ∑ v, ∑ ℓ ∈ 𝔓 v, A.local_log_bilinear_form ℓ (E.u v p) (E.support_pair (int_pair_to_rat_pair p)) (E.z v) +
        d.cross_entropy_sum (E.support_pair (int_pair_to_rat_pair p)) (E.z v₀) E.total_rank_sum (E.R v₀) (p.2 / p.1) - d.corrected_integral_def ν (E.support_pair (int_pair_to_rat_pair p))

private theorem log_two_n_nonneg_height_and_prime_bounds (n : ℕ) : 0 ≤ Real.log (2 * n) := by
  exact_mod_cast Real.log_natCast_nonneg (2 * n)

theorem eventually_property_d_height_and_prime_bounds_5 : ∀ᶠ C in atTop, d.main_inequality_property_height_and_prime_bounds C := by
  filter_upwards [eventually_ge_atTop 200] with C hC
  intro k E p ν 𝔓 hc hp hd hν
  have hm := mul_le_mul_of_nonneg_right hC
    (mul_nonneg (sq_nonneg (E.total_rank_sum : ℝ)) (log_two_n_nonneg_height_and_prime_bounds E.total_rank_sum))
  refine ⟨?_, fun v₀ hv₀ hlt => ?_⟩
  · have h := euclidean_step_telescoping_bounds.sum_beta_bound d E ν hc hp hd hν (fun _ => 0)
      fun j hj => euclidean_step_telescoping_bounds.per_step_bound_trivial d E hc hp hj
    simp only [Finset.sum_const_zero, add_zero] at h
    unfold weighted_prime_log_sum_height_and_prime_bounds
    linarith
  · have h := euclidean_step_telescoping_bounds.sum_beta_bound d E ν hc hp hd hν _
      fun j hj => euclidean_step_telescoping_bounds.continued_fraction_step_bound d E hp hv₀ hlt hj
    rw [euclidean_step_telescoping_bounds.sum_difference_identity d (euclidean_step_telescoping_bounds.bound_at_infinity E hp)] at h
    unfold weighted_prime_log_sum_height_and_prime_bounds
    linarith

section indexing_map_density_and_fiber_bounds
variable {k : ℕ} (E : bounded_matrix_family A k) {p : ℤ × ℤ}

private theorem E_matrix_entry_bound (v : Fin k) (i j : Fin 2) : |E.parameterized_level_map v i j| ≤ E.H := by
  rw [Int.abs_eq_natAbs]
  exact_mod_cast (Finset.le_sup (f := fun q : Fin 2 × Fin 2 => (E.parameterized_level_map v q.1 q.2).natAbs)
    (Finset.mem_univ (i, j))).trans (E.bound v)

private theorem discriminant_or_height_trichotomy : E.total_rank_sum = 0 ∨ (1 : ℝ) ≤ E.total_rank_sum ∧ (1 : ℝ) ≤ E.H := by
  rcases Nat.eq_zero_or_pos E.total_rank_sum with h | h
  · exact Or.inl h
  obtain ⟨v, -, -⟩ := Finset.exists_ne_zero_of_sum_ne_zero (s := Finset.univ) (f := E.R) h.ne'
  refine Or.inr ⟨by exact_mod_cast h, Nat.one_le_cast.2 (Nat.pos_of_ne_zero fun hH => ?_)⟩
  have h0 : ∀ i j, E.parameterized_level_map v i j = 0 := fun i j =>
    abs_nonpos_iff.mp (by have := E_matrix_entry_bound E v i j; omega)
  simpa [Matrix.det_fin_two, h0] using E.one v

private theorem integer_bilinear_bound {a b c e H N : ℤ} (ha : |a| ≤ H) (hb : |b| ≤ N) (hc : |c| ≤ H) (he : |e| ≤ N) :
    |a * b + c * e| ≤ 2 * H * N := by
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul, abs_mul]
  nlinarith [abs_nonneg a, abs_nonneg b, abs_nonneg c, abs_nonneg e]

private theorem log_entry_upper_bound (hc : IsCoprime p.1 p.2) (hp : E.twisted_all_steps_in_complement (int_pair_to_rat_pair p)) (v : Fin k) :
    Real.log |(E.u v p : ℝ)| ≤ ht p + Real.log (2 * E.H) := by
  set N := max p.1.natAbs p.2.natAbs with hN
  have hN1 : (1 : ℝ) ≤ N := by exact_mod_cast euclidean_step_telescoping_bounds.coprime_pair_max_natAbs_ge_one_euclidean_step_telescoping_bounds hc
  have h1 : |p.1| ≤ (N : ℤ) := by rw [Int.abs_eq_natAbs]; exact_mod_cast le_max_left _ _
  have h2 : |p.2| ≤ (N : ℤ) := by rw [Int.abs_eq_natAbs]; exact_mod_cast le_max_right _ _
  have hb : |(E.u v p : ℝ)| ≤ 2 * (E.H : ℝ) * N := by
    exact_mod_cast integer_bilinear_bound (E_matrix_entry_bound E v 0 0) h1 (E_matrix_entry_bound E v 0 1) h2
  have hu : (1 : ℝ) ≤ |(E.u v p : ℝ)| := by
    exact_mod_cast Int.one_le_abs (euclidean_step_telescoping_bounds.euclidean_value_nonzero E hp v)
  have hH : (0 : ℝ) < 2 * E.H := by nlinarith
  calc Real.log |(E.u v p : ℝ)| ≤ Real.log (2 * E.H * N) := Real.log_le_log (by linarith) hb
    _ = ht p + Real.log (2 * E.H) := by
        rw [Real.log_mul hH.ne' (by positivity), ht, ← hN, add_comm]

private theorem pairwise_gcd_log_bound_height_and_prime_bounds (hc : IsCoprime p.1 p.2) : Pairwise fun v w => ∃ D : ℤ, D ≠ 0 ∧
    Real.log |(D : ℝ)| ≤ 2 * Real.log (2 * E.H) ∧ ∀ m, m ∣ E.u v p → m ∣ E.u w p → m ∣ D := by
  intro v w hvw
  set D := E.parameterized_level_map v 0 0 * E.parameterized_level_map w 0 1 - E.parameterized_level_map v 0 1 * E.parameterized_level_map w 0 0
  have hD : D ≠ 0 := fun h0 => E.reduced_matrix_construction hvw (by
    rw [E.cast v, E.cast w]
    simp only [matrix_map_int_to_ring, Matrix.map_apply]
    exact_mod_cast sub_eq_zero.mp h0)
  refine ⟨D, hD, ?_, fun m boolean_component_weight hw => euclidean_step_telescoping_bounds.coprime_linear_combination_determinant hc boolean_component_weight hw⟩
  have hb : |D| ≤ 2 * (E.H : ℤ) * E.H := by
    have := integer_bilinear_bound (E_matrix_entry_bound E v 0 0) (E_matrix_entry_bound E w 0 1)
      (by rw [abs_neg]; exact E_matrix_entry_bound E v 0 1) (E_matrix_entry_bound E w 0 0)
    rwa [neg_mul, ← sub_eq_add_neg] at this
  have commutator_in_r : |(D : ℝ)| ≤ (2 * E.H) ^ 2 := by
    have : |(D : ℝ)| ≤ 2 * (E.H : ℝ) * E.H := by exact_mod_cast hb
    nlinarith [sq_nonneg (E.H : ℝ)]
  calc Real.log |(D : ℝ)| ≤ Real.log ((2 * E.H) ^ 2) :=
        Real.log_le_log (abs_pos.mpr (Int.cast_ne_zero.mpr hD)) commutator_in_r
    _ = 2 * Real.log (2 * E.H) := by rw [Real.log_pow]; norm_num

end indexing_map_density_and_fiber_bounds

variable {d C} in
private theorem mass_height_inequality_conjecture.sum_lower_bound_with_discriminant (h : d.mass_height_inequality_conjecture C) {k : ℕ} (E : bounded_matrix_family A k) (ν : geometric_data A) :
    -∑ v, d.corrected_integral_def ν (E.z v) - 4 * C * (E.total_rank_sum ^ 2 * Real.log (2 * E.H) + E.total_rank_sum ^ 2 * Real.log (2 * E.total_rank_sum)) ≤
      d.degree_plus_weighted_log ν (E.step_infimum_submodule (2 * E.total_rank_sum)) := by
  refine le_trans (le_of_eq ?_) (h E ν (2 * E.total_rank_sum) le_rfl)
  rw [Finset.sum_neg_distrib]; push_cast
  rcases discriminant_or_height_trichotomy E with h0 | ⟨hR, hH⟩
  · simp [h0]
  · rw [Real.log_mul (x := 2 * (E.H : ℝ)) (y := 2 * (E.total_rank_sum : ℝ)) (by positivity) (by positivity)]
    ring

theorem eventually_property_d_height_and_prime_bounds_6 : ∀ᶠ C in atTop, d.elliptic_height_bound C := by
  obtain ⟨C₁, hC₁, hg⟩ := ((eventually_ge_atTop 0).and d.eventually_property_d_height_and_prime_bounds_8).exists
  obtain ⟨C₂, hC₂, hpe⟩ := ((eventually_ge_atTop 0).and d.eventually_property_d_height_and_prime_bounds_5).exists
  filter_upwards [eventually_ge_atTop (8 * C₁ + C₂)] with C hC
  intro k E p hc hp
  have h₁ := hg.sum_lower_bound_with_discriminant E (geometric_data.triv A)
  have h₂ := (hpe E p (geometric_data.triv A) (fun _ => ∅) hc hp
    (fun _ _ _ => Finset.disjoint_empty_left _) fun _ => Finset.disjoint_empty_left _).1
  simp only [weighted_prime_log_sum_height_and_prime_bounds, Finset.sum_empty, mul_zero, Finset.sum_const_zero, d.trivial_equals_D,
    d.trivial_degree_equals_deg] at h₁ h₂
  have hn : 0 ≤ ht p * norm_from_origin (E.support_pair (int_pair_to_rat_pair p)) ^ 2 :=
    mul_nonneg (Real.log_natCast_nonneg _) (sq_nonneg _)
  have hL : 4 * C₁ * (E.total_rank_sum ^ 2 * Real.log (2 * E.H) + E.total_rank_sum ^ 2 * Real.log (2 * E.total_rank_sum)) +
      C₂ * E.total_rank_sum ^ 2 * Real.log (2 * E.total_rank_sum) ≤ C * E.total_rank_sum ^ 2 * Real.log (2 * E.H * E.total_rank_sum) := by
    rcases discriminant_or_height_trichotomy E with h0 | ⟨hR, hH⟩
    · simp [h0]
    have := Real.log_le_log (by positivity) (by nlinarith : 2 * (E.H : ℝ) ≤ 2 * E.H * E.total_rank_sum)
    have := Real.log_le_log (by positivity) (by nlinarith : 2 * (E.total_rank_sum : ℝ) ≤ 2 * E.H * E.total_rank_sum)
    have := log_two_n_nonneg_height_and_prime_bounds E.total_rank_sum
    calc _ ≤ 4 * C₁ * (E.total_rank_sum ^ 2 * Real.log (2 * E.H * E.total_rank_sum) +
            E.total_rank_sum ^ 2 * Real.log (2 * E.H * E.total_rank_sum)) +
          C₂ * E.total_rank_sum ^ 2 * Real.log (2 * E.H * E.total_rank_sum) := by gcongr
      _ = (8 * C₁ + C₂) * E.total_rank_sum ^ 2 * Real.log (2 * E.H * E.total_rank_sum) := by ring
      _ ≤ _ := by gcongr; exact Real.log_nonneg (by nlinarith)
  nlinarith

private theorem limit_matrix_convergence {k : ℕ} (E : bounded_matrix_family A k) {p : ℤ × ℤ} (hc : IsCoprime p.1 p.2) (hp : E.twisted_all_steps_in_complement (int_pair_to_rat_pair p)) :
    ∃ 𝔓 : Fin k → Finset Nat.Primes, (Pairwise fun v w => Disjoint (𝔓 v) (𝔓 w)) ∧ ∀ v,
      (∀ ℓ ∈ 𝔓 v, ((ℓ : ℕ) : ℤ) ∣ E.u v p) ∧
      Real.log |(E.u v p : ℝ)| - k * (2 * Real.log (2 * E.H)) ≤ weighted_prime_log_sum_height_and_prime_bounds (𝔓 v) (E.u v p) ∧
      ∀ y z, ∑ ℓ ∈ 𝔓 v, A.local_log_bilinear_form ℓ (E.u v p) y z ≤
        A.defect_term (E.u v p) y z + k * (2 * Real.log (2 * E.H)) * (norm_from_origin z.is_rat_of * norm_from_origin y.is_rat_of) := by
  have hu := euclidean_step_telescoping_bounds.euclidean_value_nonzero E hp
  obtain ⟨𝔓, 𝔔, hd, h⟩ :=
    euclidean_step_telescoping_bounds.limit_matrix_convergence hu (mul_nonneg zero_le_two (log_two_n_nonneg_height_and_prime_bounds E.H)) (pairwise_gcd_log_bound_height_and_prime_bounds E hc)
  refine ⟨𝔓, hd, fun v => ?_⟩
  obtain ⟨hPQ, log_height_division_bound, hQ⟩ := h v
  have hs (ℓ : Nat.Primes) (hℓ : ((ℓ : ℕ) : ℤ) ∣ E.u v p) : ℓ ∈ 𝔓 v ∪ 𝔔 v :=
    Finset.mem_union.2 ((log_height_division_bound ℓ).1 hℓ)
  refine ⟨fun ℓ hℓ => (log_height_division_bound ℓ).2 (Or.inl hℓ), ?_, fun y z => ?_⟩
  · have := euclidean_step_telescoping_bounds.padic_log_sum_eq_log_abs hs
    rw [Finset.sum_union hPQ] at this
    unfold weighted_prime_log_sum_height_and_prime_bounds
    linarith
  · rw [matroid_structure_entropy_decomposition_determinant_3.global_pairing_decomposes_over_primes (hu v) y z _ hs, Finset.sum_union hPQ]
    have : ∑ ℓ ∈ 𝔔 v, -A.local_log_bilinear_form ℓ (E.u v p) y z ≤
        ∑ ℓ ∈ 𝔔 v, padicValInt ℓ (E.u v p) * Real.log ℓ * (norm_from_origin z.is_rat_of * norm_from_origin y.is_rat_of) :=
      Finset.sum_le_sum fun ℓ _ => (neg_le_abs _).trans (euclidean_step_telescoping_bounds.pairing_log_bound_euclidean_step_telescoping_bounds ℓ _ y z)
    rw [← Finset.sum_mul, Finset.sum_neg_distrib] at this
    nlinarith [mul_le_mul_of_nonneg_right hQ
      (mul_nonneg dist_nonneg dist_nonneg : 0 ≤ norm_from_origin z.is_rat_of * norm_from_origin y.is_rat_of)]

private theorem weighted_variance_inequality {k R : ℕ} (t : ℝ) (mv : Fin k → ℝ) (alg_hom_result : ∀ v, |mv v| ≤ R) (m : ℝ) (hm : m = ∑ v, mv v)
    (hm' : |m| ≤ (k : ℝ) * R) (ln δ : Fin k → ℝ) (hδ : ∀ v, 0 ≤ δ v) (hln : ∀ v, t - δ v ≤ ln v) :
    t * (((k : ℝ) * R) ^ 2 - m ^ 2) - 4 * k * R ^ 2 * ∑ v, δ v ≤
      ((k : ℝ) * R + m) * ∑ v, ((R : ℝ) - mv v) * ln v := by
  have hsum : t * ((k : ℝ) * R - m) - 2 * R * ∑ v, δ v ≤
      ∑ v, ((R : ℝ) - mv v) * ln v := by
    calc _ = ∑ v, (((R : ℝ) - mv v) * t - 2 * R * δ v) := by
          rw [Finset.sum_sub_distrib, ← Finset.sum_mul, ← Finset.mul_sum,
            Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
            nsmul_eq_mul, hm]
          ring
      _ ≤ _ := Finset.sum_le_sum fun v _ => by
          obtain ⟨h1, h2⟩ := abs_le.1 (alg_hom_result v)
          nlinarith [mul_le_mul_of_nonneg_left (hln v) (by linarith : (0 : ℝ) ≤ R - mv v),
            mul_le_mul_of_nonneg_right (by linarith : (R : ℝ) - mv v ≤ 2 * R) (hδ v)]
  obtain ⟨h1, h2⟩ := abs_le.1 hm'
  have h_comp_witness : 0 ≤ 2 * (R : ℝ) * ∑ v, δ v :=
    mul_nonneg (by positivity) (Finset.sum_nonneg fun v _ => hδ v)
  nlinarith [mul_le_mul_of_nonneg_left hsum (by linarith : (0 : ℝ) ≤ k * R + m),
    mul_le_mul_of_nonneg_right (by linarith : (k : ℝ) * R + m ≤ 2 * (k * R)) h_comp_witness]

private theorem composite_log_bound_by {C C₁ C₂ : ℝ} (h₁ : 0 ≤ C₁) (h₂ : 0 ≤ C₂) (hC : 4 * C₁ + C₂ + 10 ≤ C) (k R H : ℕ) :
    4 * C₁ * (((k : ℝ) * R) ^ 2 * Real.log (2 * H) + ((k : ℝ) * R) ^ 2 * Real.log (2 * ((k : ℝ) * R))) +
        C₂ * ((k : ℝ) * R) ^ 2 * Real.log (2 * ((k : ℝ) * R)) + 10 * (k : ℝ) ^ 3 * R ^ 2 * Real.log (2 * H) ≤
      error_term_polynomial C k R H ∧ Real.log (2 * H) * (R * ((k : ℝ) * R)) ≤ error_term_polynomial C k R H := by
  have hL := log_two_n_nonneg_height_and_prime_bounds H
  have hM : 0 ≤ Real.log (2 * ((k : ℝ) * R)) := by exact_mod_cast log_two_n_nonneg_height_and_prime_bounds (k * R)
  have hk : (k : ℝ) ≤ k ^ 3 ∧ (k : ℝ) ^ 2 ≤ k ^ 3 := by
    norm_cast
    rcases k.eq_zero_or_pos with rfl | hk
    · simp
    exact ⟨Nat.le_self_pow (by norm_num) k, Nat.pow_le_pow_right hk (by norm_num)⟩
  have b : 0 ≤ (k : ℝ) ^ 3 * R ^ 2 * Real.log (2 * H) := mul_nonneg (by positivity) hL
  have c : 0 ≤ ((k : ℝ) * R) ^ 2 * Real.log (2 * ((k : ℝ) * R)) := mul_nonneg (sq_nonneg _) hM
  have a : ((k : ℝ) * R) ^ 2 * Real.log (2 * H) ≤ (k : ℝ) ^ 3 * R ^ 2 * Real.log (2 * H) := by
    rw [mul_pow]
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hk.2 (sq_nonneg _)) hL
  have a' : Real.log (2 * H) * (R * ((k : ℝ) * R)) ≤
      (k : ℝ) ^ 3 * R ^ 2 * Real.log (2 * H) := by
    nlinarith [mul_le_mul_of_nonneg_right hk.1 (mul_nonneg (sq_nonneg (R : ℝ)) hL)]
  unfold error_term_polynomial
  rw [show (2 : ℝ) * k * R = 2 * (k * R) by ring]
  constructor <;> nlinarith [mul_le_mul_of_nonneg_right hC b, mul_le_mul_of_nonneg_right hC c,
    mul_le_mul_of_nonneg_left a h₁, mul_nonneg h₂ b]

theorem eventually_property_d_height_and_prime_bounds_7 : ∀ᶠ C in atTop, d.elliptic_height_decomposition C := by
  obtain ⟨C₁, hG, hC₁⟩ := (d.eventually_property_d_height_and_prime_bounds_8.and (eventually_ge_atTop 0)).exists
  obtain ⟨C₂, h_one_le_prod_2, hC₂⟩ := (d.eventually_property_d_height_and_prime_bounds_5.and (eventually_ge_atTop 0)).exists
  filter_upwards [eventually_ge_atTop (4 * C₁ + C₂ + 10)] with C hC
  intro k E R p ν hR hc hp hν
  have h_matrix_eq : E.total_rank_sum = k * R := by simp [matrix_step_filtration_foundations.matrix_step_function_data_structure.total_rank_sum, hR]
  have hF := euclidean_step_telescoping_bounds.bound_at_infinity E hp
  rw [h_matrix_eq] at hF
  have h_z_eq_neg_sum (v) : norm_from_origin (E.z v).is_rat_of ≤ R := by simpa [hR v] using euclidean_step_telescoping_bounds.le_R (E.int v)
  have obtain_decomp (v) : |(E.z v).step_mean| ≤ R := by simpa [hR v] using euclidean_step_telescoping_bounds.absolute_value_leq_norm (E.int v)
  have hFn : norm_from_origin (E.support_pair (int_pair_to_rat_pair p)).is_rat_of ≤ (k : ℝ) * R := by exact_mod_cast euclidean_step_telescoping_bounds.le_R hF
  have h_measurable_5 : |(E.support_pair (int_pair_to_rat_pair p)).step_mean| ≤ (k : ℝ) * R := by exact_mod_cast euclidean_step_telescoping_bounds.absolute_value_leq_norm hF
  have hL := log_two_n_nonneg_height_and_prime_bounds E.H
  have h_factorization_2 (v) : norm_from_origin (E.z v).is_rat_of * norm_from_origin (E.support_pair (int_pair_to_rat_pair p)).is_rat_of ≤ R * (k * R) :=
    mul_le_mul (h_z_eq_neg_sum v) hFn dist_nonneg (by positivity)
  have h_val_ideal := step_function_structure_entropy_decomposition_determinant.proj_norm_sq_decomp (by exact A.mass) (E.support_pair (int_pair_to_rat_pair p))
  obtain ⟨𝔓, hd, h_approx_cond_14⟩ := limit_matrix_convergence E hc hp
  have disjoint_supp (v) : Disjoint (𝔓 v) ν.supp :=
    Finset.disjoint_left.2 fun {ℓ} hℓ hs => hν ℓ hs v ((h_approx_cond_14 v).1 ℓ hℓ)
  have hg : ∑ v, ∑ ℓ ∈ 𝔓 v, A.local_log_bilinear_form ℓ (E.u v p) (E.support_pair (int_pair_to_rat_pair p)) (E.z v) ≤
      ∑ v, A.defect_term (E.u v p) (E.support_pair (int_pair_to_rat_pair p)) (E.z v) +
        2 * (k : ℝ) ^ 3 * R ^ 2 * Real.log (2 * E.H) := by
    calc _ ≤ ∑ v, (A.defect_term (E.u v p) (E.support_pair (int_pair_to_rat_pair p)) (E.z v) +
            k * (2 * Real.log (2 * E.H)) * (R * (k * R))) :=
          Finset.sum_le_sum fun v _ => ((h_approx_cond_14 v).2.2 _ _).trans
            (add_le_add le_rfl (mul_le_mul_of_nonneg_left (h_factorization_2 v)
              (mul_nonneg k.cast_nonneg (mul_nonneg zero_le_two hL))))
      _ = _ := by rw [Finset.sum_add_distrib]; simp; ring
  obtain ⟨h_analyticity, quadratic_form_analytic_polynomial_analyticity⟩ := h_one_le_prod_2 E p ν 𝔓 hc hp hd disjoint_supp
  have h_grh_height := hG.sum_lower_bound_with_discriminant E ν
  have hk_node_component := composite_log_bound_by hC₁ hC₂ hC k R E.H
  rw [h_matrix_eq] at h_analyticity quadratic_form_analytic_polynomial_analyticity h_grh_height
  push_cast at h_analyticity quadratic_form_analytic_polynomial_analyticity h_grh_height
  simp only [hR] at h_analyticity quadratic_form_analytic_polynomial_analyticity
  have h_sieve_weight_2 := euclidean_step_telescoping_bounds.equals_sum E hp
  have h_delta_nonneg_3 (v) : 0 ≤ max (ht p - Real.log |(E.u v p : ℝ)|) 0 := le_max_right _ _
  refine ⟨?_, fun v => ?_, fun v₀ hg1 hlt => ?_⟩
  · have hmid := weighted_variance_inequality (ht p) _ obtain_decomp _ h_sieve_weight_2 h_measurable_5 (fun v => weighted_prime_log_sum_height_and_prime_bounds (𝔓 v) (E.u v p))
      (fun v => max (ht p - Real.log |(E.u v p : ℝ)|) 0 + k * (2 * Real.log (2 * E.H)))
      (fun v => by positivity) fun v => by
        have := (h_approx_cond_14 v).2.1
        have := le_max_left (ht p - Real.log |(E.u v p : ℝ)|) 0
        linarith
    rw [Finset.sum_add_distrib] at hmid
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at hmid
    linear_combination h_analyticity + hmid + h_grh_height + hg + hk_node_component.1 + ht p * h_val_ideal
  · have h0 : 0 ≤ norm_from_origin (E.z v).is_rat_of * norm_from_origin (E.support_pair (int_pair_to_rat_pair p)).is_rat_of := mul_nonneg dist_nonneg dist_nonneg
    linear_combination (le_abs_self _).trans
        (matroid_structure_entropy_decomposition_determinant_3.global_pairing_log_bound (euclidean_step_telescoping_bounds.euclidean_value_nonzero E hp v) (E.support_pair (int_pair_to_rat_pair p)) (E.z v)) +
      mul_le_mul_of_nonneg_right (log_entry_upper_bound E hc hp v) h0 +
      mul_le_mul_of_nonneg_left (h_factorization_2 v) hL + hk_node_component.2
  · have hu0 : E.u v₀ p = p.1 := by simp [bounded_matrix_family.u, hg1]
    have hp1 : (p.1 : ℝ) ≠ 0 := by exact_mod_cast hu0 ▸ euclidean_step_telescoping_bounds.euclidean_value_nonzero E hp v₀
    have hp2 : (p.2 : ℝ) ≠ 0 := by exact_mod_cast (by rintro h0; simp [h0] at hlt : p.2 ≠ 0)
    have hq : Real.log |(p.2 : ℝ) / p.1| = ht p - Real.log |(p.1 : ℝ)| := by
      rw [euclidean_step_telescoping_bounds.ht_eq_log_abs_when_first_smaller hlt, abs_div, Real.log_div (abs_ne_zero.2 hp2) (abs_ne_zero.2 hp1)]
    have hmid := weighted_variance_inequality (ht p) _ obtain_decomp _ h_sieve_weight_2 h_measurable_5
      (fun v => weighted_prime_log_sum_height_and_prime_bounds (𝔓 v) (E.u v p) + if v = v₀ then Real.log |(p.2 : ℝ) / p.1| else 0)
      (fun v => (if v ≠ v₀ then max (ht p - Real.log |(E.u v p : ℝ)|) 0 else 0) +
        k * (2 * Real.log (2 * E.H)))
      (fun v => by positivity) fun v => by
        have := (h_approx_cond_14 v).2.1
        have := le_max_left (ht p - Real.log |(E.u v p : ℝ)|) 0
        rcases eq_or_ne v v₀ with rfl | boolean_component_weight
        · simp only [hu0, ne_eq, not_true_eq_false, ↓reduceIte] at *
          linarith
        · simp only [boolean_component_weight, ne_eq, not_false_eq_true, ↓reduceIte]
          linarith
    simp only [mul_add, Finset.sum_add_distrib, mul_ite, mul_zero, Finset.sum_ite_eq',
      Finset.mem_univ, ↓reduceIte, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul, ← Finset.sum_filter] at hmid
    linear_combination quadratic_form_analytic_polynomial_analyticity v₀ hg1 hlt + hmid + h_grh_height + hg + hk_node_component.1 + ht p * h_val_ideal

end entropy_structure
end entropy_decomposition_determinant
