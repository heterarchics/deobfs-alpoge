import Proofs.hahn_series_algebra_map
import Proofs.laurent_pole_approximation

noncomputable section

namespace bounded_height_framework.height_bound_conjectures_2.diophantine_approximation_main_3

open MeasureTheory Set Filter Topology Metric Polynomial
open scoped LaurentSeries ENNReal ComplexOrder
open integral_covering_and_lifting discriminant_fiber_algebra
open main_multivariable_approximation (lifting_data_valuation_ring_axioms squared_norm_sum_main_multivariable_approximation)
open integral_covering_and_lifting discriminant_fiber_algebra
open main_multivariable_approximation (lifting_data_valuation_ring_axioms squared_norm_sum_main_multivariable_approximation)

namespace laurent_leading_term

def monic_of_neg_degree (y : ℂ⸨X⸩) (p : ℤ) (α : ℂ) : Prop := y.coeff p = α ∧ ∀ n < p, y.coeff n = 0

theorem product_coeff_at_sum_of_orders {y z : ℂ⸨X⸩} {p q : ℤ} {α β : ℂ} (hy : monic_of_neg_degree y p α) (hz : monic_of_neg_degree z q β) :
    monic_of_neg_degree (y * z) (p + q) (α * β) := by
  obtain ⟨hyp, opaque_theorem_in_namespace_Y⟩ := hy
  obtain ⟨h_witness_140, h_eval_vanishes⟩ := hz
  rcases eq_or_ne y 0 with rfl | hy0
  · subst hyp; simp [monic_of_neg_degree]
  rcases eq_or_ne z 0 with rfl | norm_nonneg_z
  · subst h_witness_140; simp [monic_of_neg_degree]
  have hpo : p ≤ y.order := by
    by_contra h; rw [not_le] at h
    exact hy0 (HahnSeries.coeff_order_eq_zero.mp (opaque_theorem_in_namespace_Y _ h))
  have h_valuation_nonneg_2 : q ≤ z.order := by
    by_contra h; rw [not_le] at h
    exact norm_nonneg_z (HahnSeries.coeff_order_eq_zero.mp (h_eval_vanishes _ h))
  have hlc : y.leadingCoeff * z.leadingCoeff ≠ 0 := mul_ne_zero
    (HahnSeries.leadingCoeff_ne_zero.mpr hy0) (HahnSeries.leadingCoeff_ne_zero.mpr norm_nonneg_z)
  have add_order_eq_n := HahnSeries.order_mul_of_ne_zero hlc
  refine ⟨?_, fun n hn => HahnSeries.coeff_eq_zero_of_lt_order (by rw [add_order_eq_n]; linarith)⟩
  rcases hpo.lt_or_eq with hp | hp
  · rw [← hyp, HahnSeries.coeff_eq_zero_of_lt_order hp, zero_mul]
    exact HahnSeries.coeff_eq_zero_of_lt_order (by rw [add_order_eq_n]; linarith)
  rcases h_valuation_nonneg_2.lt_or_eq with hq | hq
  · rw [← h_witness_140, HahnSeries.coeff_eq_zero_of_lt_order hq, mul_zero]
    exact HahnSeries.coeff_eq_zero_of_lt_order (by rw [add_order_eq_n]; linarith)
  subst hp hq hyp h_witness_140
  rw [HahnSeries.coeff_mul_order_add_order, HahnSeries.leadingCoeff_eq,
    HahnSeries.leadingCoeff_eq]

theorem pow_diff_in_filtration {y : ℂ⸨X⸩} {p : ℤ} {α : ℂ} (h : monic_of_neg_degree y p α) (j : ℕ) :
    monic_of_neg_degree (y ^ j) (j * p) (α ^ j) := by
  induction j with
  | zero =>
    refine ⟨by simp, fun n hn => ?_⟩
    simp only [Nat.cast_zero, zero_mul] at hn
    simp [HahnSeries.coeff_one, hn.ne]
  | succ j ih =>
    have := product_coeff_at_sum_of_orders ih h
    rw [pow_succ, pow_succ]
    convert this using 2
    push_cast; ring

theorem nonneg_laurent_in_subalgebra_is_zero {A : Subalgebra ℂ ℂ⸨X⸩} {γ : ℕ} (hA : order_gap_property A γ) {y : ℂ⸨X⸩}
    (hy : y ∈ A) (h : ∀ n ≤ (0 : ℤ), y.coeff n = 0) : y = 0 := by
  by_contra hy0
  exact hy0 (HahnSeries.coeff_order_eq_zero.mp (h _ (hA.1 y hy)))

theorem leading_term_sub {y z : ℂ⸨X⸩} {p : ℤ} {α β : ℂ} (hy : monic_of_neg_degree y p α) (hz : monic_of_neg_degree z p β) :
    monic_of_neg_degree (y - z) p (α - β) :=
  ⟨by rw [HahnSeries.coeff_sub, hy.1, hz.1],
    fun n hn => by rw [HahnSeries.coeff_sub, hy.2 n hn, hz.2 n hn, sub_zero]⟩

theorem constant_has_leading_term (c : ℂ) : monic_of_neg_degree (algebraMap ℂ ℂ⸨X⸩ c) 0 c := by
  have h : ∀ n : ℤ, (algebraMap ℂ ℂ⸨X⸩ c).coeff n = if n = 0 then c else 0 := fun n => by
    rw [HahnSeries.algebraMap_apply']
    simp [HahnSeries.coeff_single]
  exact ⟨by rw [h]; simp, fun n hn => by rw [h]; simp [hn.ne]⟩

def cross_term_type (A : Subalgebra ℂ ℂ⸨X⸩) (p : ℕ) : Prop := ∃ y ∈ A, ∃ α ≠ (0 : ℂ), monic_of_neg_degree y (-(p : ℤ)) α

theorem torsion_point_exponential {A : Subalgebra ℂ ℂ⸨X⸩} {γ k : ℕ} (hA : order_gap_property A γ) (hk : 0 < k)
    (r : Fin k) : ∃ p, p % k = r ∧ cross_term_type A p := by
  obtain ⟨B, hB⟩ := (Set.finite_of_encard_eq_coe hA.2).bddAbove
  refine ⟨r + k * (B + 1), ?_, ?_⟩
  · rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt r.2]
  have hnot : r + k * (B + 1) ∉ {j : ℕ | ∀ y ∈ A, y.order ≠ -j} := fun h => by
    have := hB h
    nlinarith
  simp only [Set.mem_ofPred_eq, not_forall, not_not] at hnot
  obtain ⟨y, hyA, hy⟩ := hnot
  have hy0 : y ≠ 0 := by
    rintro rfl
    rw [HahnSeries.order_zero] at hy
    push_cast at hy
    have : (0 : ℤ) < k * (B + 1) := by exact_mod_cast Nat.mul_pos hk (Nat.succ_pos B)
    omega
  refine ⟨y, hyA, y.coeff y.order, fun h => hy0 (HahnSeries.coeff_order_eq_zero.mp h), ?_, ?_⟩
  · rw [hy]
  · intro n hn
    exact HahnSeries.coeff_eq_zero_of_lt_order (by rw [hy]; exact hn)

theorem minimal_neg_leading_terms_per_residue {A : Subalgebra ℂ ℂ⸨X⸩} {γ k : ℕ} (hA : order_gap_property A γ) (hk : 0 < k) :
    ∃ (m : Fin k → ℕ) (b : Fin k → A) (ℓ : Fin k → ℂ), ∀ r, m r % k = r ∧ ℓ r ≠ 0 ∧
      monic_of_neg_degree (b r).1 (-(m r : ℤ)) (ℓ r) ∧ ∀ p, cross_term_type A p → p % k = r → m r ≤ p := by
  classical
  have h : ∀ r : Fin k, ∃ p, p % k = r ∧ cross_term_type A p := torsion_point_exponential hA hk
  have key : ∀ r : Fin k, ∃ p, (p % k = r ∧ cross_term_type A p) ∧ ∀ p', p' % k = r ∧ cross_term_type A p' → p ≤ p' :=
    fun r => ⟨Nat.find (h r), Nat.find_spec (h r), fun p' hp' => Nat.find_min' (h r) hp'⟩
  choose m hm using key
  choose b bound_le_t ℓ hℓ hb using fun r => (hm r).1.2
  exact ⟨m, fun r => ⟨b r, bound_le_t r⟩, ℓ,
    fun r => ⟨(hm r).1.1, hℓ r, hb r, fun p hp hpk => (hm r).2 p ⟨hpk, hp⟩⟩⟩

end laurent_leading_term

namespace laurent_leading_term

section
variable {A : Subalgebra ℂ ℂ⸨X⸩} {γ k : ℕ} (hA : order_gap_property A γ) (hk : 0 < k) (φ : A)
  (hφ : monic_of_neg_degree φ.1 (-(k : ℤ)) 1) (m : Fin k → ℕ) (b : Fin k → A) (ℓ : Fin k → ℂ)
  (hb : ∀ r, m r % k = r ∧ ℓ r ≠ 0 ∧ monic_of_neg_degree (b r).1 (-(m r : ℤ)) (ℓ r) ∧
    ∀ p, cross_term_type A p → p % k = r → m r ≤ p)
include hA hk hφ hb

omit hA in
theorem polynomial_expansion_bound (N : ℕ) (hQ : ∀ y : A, (∀ n ≤ -(N : ℤ), y.1.coeff n = 0) →
      ∃ q : Fin k → ℂ[X], y = ∑ r, aeval φ (q r) * b r ∧ ∀ r i, (q r).coeff i ≠ 0 → k * i + m r < N)
    (y : A) (hy : ∀ n < -(N : ℤ), y.1.coeff n = 0) :
    ∃ q : Fin k → ℂ[X], y = ∑ r, aeval φ (q r) * b r ∧
      ∀ r i, (q r).coeff i ≠ 0 → k * i + m r ≤ N := by
  classical
  by_cases hc : y.1.coeff (-(N : ℤ)) = 0
  · obtain ⟨q, hq, hw⟩ := hQ y (fun n hn => (hn.lt_or_eq).elim (hy n) (fun h => h ▸ hc))
    exact ⟨q, hq, fun r i h => (hw r i h).le⟩
  set r : Fin k := ⟨N % k, Nat.mod_lt _ hk⟩ with hr
  obtain ⟨h_m_le_n, hℓ, hbl, exists_orthogonal_nilpotent_element⟩ := hb r
  have hle : m r ≤ N := exists_orthogonal_nilpotent_element N ⟨y, y.2, _, hc, rfl, hy⟩ rfl
  obtain ⟨j, hj⟩ : ∃ j, N = m r + k * j := by
    have h1 : m r % k = N % k := by rw [h_m_le_n]
    refine ⟨(N - m r) / k, ?_⟩
    have h2 : k ∣ N - m r := (Nat.modEq_iff_dvd' hle).mp h1
    have := Nat.div_mul_cancel h2
    rw [mul_comm] at this
    omega
  have hlead : monic_of_neg_degree (φ ^ j * b r).1 (-(N : ℤ)) (ℓ r) := by
    have := product_coeff_at_sum_of_orders (pow_diff_in_filtration hφ j) hbl
    rw [one_pow, one_mul] at this
    simp only [Subalgebra.coe_mul, Subalgebra.coe_pow]
    convert this using 2
    rw [hj]; push_cast; ring
  set c := y.1.coeff (-(N : ℤ)) / ℓ r with h_c_def_4
  have hy' : monic_of_neg_degree (y - algebraMap ℂ A c * (φ ^ j * b r)).1 (-(N : ℤ)) 0 := by
    have h0 := product_coeff_at_sum_of_orders (constant_has_leading_term c) hlead
    rw [zero_add] at h0
    have h1 := leading_term_sub ⟨rfl, hy⟩ h0
    have h2 : c * ℓ r = y.1.coeff (-(N : ℤ)) := div_mul_cancel₀ _ hℓ
    rw [h2, sub_self] at h1
    simpa only [Subalgebra.coe_sub, Subalgebra.coe_mul, Subalgebra.coe_algebraMap] using h1
  obtain ⟨q, hq, hw⟩ := hQ (y - algebraMap ℂ A c * (φ ^ j * b r)) (fun n hn => by
    rcases hn.lt_or_eq with hn | rfl
    · exact hy'.2 n hn
    · exact hy'.1)
  refine ⟨fun s => q s + if s = r then Polynomial.C c * X ^ j else 0, ?_, ?_⟩
  · have h_eval_pair : y = (y - algebraMap ℂ A c * (φ ^ j * b r)) + algebraMap ℂ A c * (φ ^ j * b r) := by
      abel
    rw [h_eval_pair, hq]
    simp only [map_add, add_mul, Finset.sum_add_distrib, apply_ite (aeval φ), map_zero,
      ite_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, ite_true, map_mul, aeval_C,
      map_pow, aeval_X, mul_assoc]
  · intro s i h
    rw [Polynomial.coeff_add] at h
    by_cases h1 : (q s).coeff i = 0
    · rw [h1, zero_add] at h
      split_ifs at h with hs
      · subst hs
        rw [Polynomial.coeff_C_mul_X_pow] at h
        split_ifs at h with hi
        · subst hi; omega
        · exact absurd rfl h
      · exact absurd rfl h
    · exact (hw s i h1).le

theorem rep (N : ℕ) (y : A) (hy : ∀ n < -(N : ℤ), y.1.coeff n = 0) :
    ∃ q : Fin k → ℂ[X], y = ∑ r, aeval φ (q r) * b r ∧
      ∀ r i, (q r).coeff i ≠ 0 → k * i + m r ≤ N := by
  induction N generalizing y with
  | zero =>
    refine polynomial_expansion_bound hk φ hφ m b ℓ hb 0 (fun y' hy' => ⟨0, ?_, by simp⟩) y hy
    have : y'.1 = 0 := nonneg_laurent_in_subalgebra_is_zero hA y'.2 (by simpa using hy')
    simp [Subtype.ext_iff, this]
  | succ N ih =>
    refine polynomial_expansion_bound hk φ hφ m b ℓ hb (N + 1) (fun y' hy' => ?_) y hy
    obtain ⟨q, hq, hw⟩ := ih y' (fun n hn => hy' n (by push_cast; omega))
    exact ⟨q, hq, fun r i h => Nat.lt_succ_of_le (hw r i h)⟩

theorem digit_value (M : ℕ) (z : A) (hz : ∀ n < -(M : ℤ), z.1.coeff n = 0) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ x : A →ₐ[ℂ] ℂ, 1 ≤ ‖x φ‖ →
      ‖x z‖ ≤ K * (‖x φ‖ ^ ((k : ℝ)⁻¹)) ^ M := by
  have hzb : ∀ r, ∀ n < -((M + m r : ℕ) : ℤ), (z * b r).1.coeff n = 0 := fun r n hn => by
    have := (product_coeff_at_sum_of_orders (⟨rfl, hz⟩ : monic_of_neg_degree z.1 (-(M : ℤ)) _) (hb r).2.2.1).2 n
      (by push_cast at hn; linarith)
    simpa only [Subalgebra.coe_mul] using this
  choose Q hQ hw using fun r => rep hA hk φ hφ m b ℓ hb (M + m r) (z * b r) (hzb r)
  obtain ⟨q_bracket_bound, integral_valued_implies_bounded_denominator, -⟩ := rep hA hk φ hφ m b ℓ hb 0 1 (fun n hn => by
    have hn' : n ≠ 0 := by omega
    simp [HahnSeries.coeff_one, hn'])
  set K : ℝ := ∑ r, ∑ s, ∑ i ∈ Finset.range ((Q r s).natDegree + 1), ‖(Q r s).coeff i‖
    with h_k_def_2
  refine ⟨K, by positivity, fun x hx => ?_⟩
  set T := x φ with hT
  set L := ‖T‖ ^ ((k : ℝ)⁻¹) with hL
  have complexification_tensor_lift : 1 ≤ L := Real.one_le_rpow hx (by positivity)
  have l_pos : 0 < L := by linarith
  have cardinality_bound_5 : L ^ k = ‖T‖ := Real.rpow_inv_natCast_pow (norm_nonneg _) hk.ne'
  have homogeneous_form_eval_diophantine_approximation_main_2 : ∀ p : ℂ[X], x (aeval φ p) = p.eval T := fun p => by
    rw [← Polynomial.aeval_algHom_apply, Polynomial.coe_aeval_eq_eval]
  have kernel_nonzero : ∃ s, x (b s) ≠ 0 := by
    by_contra h
    simp only [not_exists, not_not] at h
    have := congrArg x integral_valued_implies_bounded_denominator
    simp [map_sum, map_mul, homogeneous_form_eval_diophantine_approximation_main_2, h] at this
  have : Nonempty (Fin k) := ⟨⟨0, hk⟩⟩
  obtain ⟨s0, hs0⟩ := Finite.exists_max fun s => ‖x (b s)‖ / L ^ m s
  have hpos : 0 < ‖x (b s0)‖ := by
    obtain ⟨s, hs⟩ := kernel_nonzero
    have h2 : 0 < ‖x (b s)‖ / L ^ m s := div_pos (norm_pos_iff.mpr hs) (pow_pos l_pos _)
    exact (div_pos_iff_of_pos_right (pow_pos l_pos _)).mp (lt_of_lt_of_le h2 (hs0 s))
  have h_shift_degree_eq : ∀ s, ‖x (b s)‖ * L ^ m s0 ≤ ‖x (b s0)‖ * L ^ m s := fun s => by
    have := hs0 s
    rwa [div_le_div_iff₀ (pow_pos l_pos _) (pow_pos l_pos _)] at this
  have heq : x z * x (b s0) = ∑ s, (Q s0 s).eval T * x (b s) := by
    have := congrArg x (hQ s0)
    simpa [map_sum, map_mul, homogeneous_form_eval_diophantine_approximation_main_2] using this
  have log_height_bound : ∀ s, ‖(Q s0 s).eval T‖ * ‖x (b s)‖ * L ^ m s0 ≤
      (∑ i ∈ Finset.range ((Q s0 s).natDegree + 1), ‖(Q s0 s).coeff i‖) * L ^ (M + m s0) *
        ‖x (b s0)‖ := fun s => by
    have eval_diophantine_fn : ‖(Q s0 s).eval T‖ ≤
        ∑ i ∈ Finset.range ((Q s0 s).natDegree + 1), ‖(Q s0 s).coeff i‖ * ‖T‖ ^ i := by
      rw [Polynomial.eval_eq_sum_range]
      exact (norm_sum_le _ _).trans
        (le_of_eq (Finset.sum_congr rfl fun i _ => by rw [norm_mul, norm_pow]))
    calc ‖(Q s0 s).eval T‖ * ‖x (b s)‖ * L ^ m s0
        = ‖(Q s0 s).eval T‖ * (‖x (b s)‖ * L ^ m s0) := by ring
      _ ≤ (∑ i ∈ Finset.range ((Q s0 s).natDegree + 1), ‖(Q s0 s).coeff i‖ * ‖T‖ ^ i) *
            (‖x (b s0)‖ * L ^ m s) :=
          mul_le_mul eval_diophantine_fn (h_shift_degree_eq s) (by positivity) (by positivity)
      _ = ∑ i ∈ Finset.range ((Q s0 s).natDegree + 1),
            ‖(Q s0 s).coeff i‖ * (‖T‖ ^ i * L ^ m s) * ‖x (b s0)‖ := by
          rw [Finset.sum_mul]
          exact Finset.sum_congr rfl fun i _ => by ring
      _ ≤ ∑ i ∈ Finset.range ((Q s0 s).natDegree + 1),
            ‖(Q s0 s).coeff i‖ * L ^ (M + m s0) * ‖x (b s0)‖ := by
          refine Finset.sum_le_sum fun i _ => ?_
          by_cases hc : (Q s0 s).coeff i = 0
          · simp [hc]
          · have hwi := hw s0 s i hc
            have h3 : ‖T‖ ^ i * L ^ m s ≤ L ^ (M + m s0) := by
              rw [← cardinality_bound_5, ← pow_mul, ← pow_add]
              exact pow_le_pow_right₀ complexification_tensor_lift hwi
            gcongr
      _ = _ := by rw [Finset.sum_mul, Finset.sum_mul]
  have hsum : ‖x z‖ * ‖x (b s0)‖ * L ^ m s0 ≤ K * L ^ (M + m s0) * ‖x (b s0)‖ := by
    calc ‖x z‖ * ‖x (b s0)‖ * L ^ m s0 = ‖∑ s, (Q s0 s).eval T * x (b s)‖ * L ^ m s0 := by
          rw [← heq, norm_mul]
      _ ≤ (∑ s, ‖(Q s0 s).eval T‖ * ‖x (b s)‖) * L ^ m s0 := by
          gcongr
          exact (norm_sum_le _ _).trans (le_of_eq (Finset.sum_congr rfl fun s _ => norm_mul _ _))
      _ = ∑ s, ‖(Q s0 s).eval T‖ * ‖x (b s)‖ * L ^ m s0 := by rw [Finset.sum_mul]
      _ ≤ ∑ s, (∑ i ∈ Finset.range ((Q s0 s).natDegree + 1), ‖(Q s0 s).coeff i‖) *
            L ^ (M + m s0) * ‖x (b s0)‖ := Finset.sum_le_sum fun s _ => log_height_bound s
      _ = (∑ s, ∑ i ∈ Finset.range ((Q s0 s).natDegree + 1), ‖(Q s0 s).coeff i‖) *
            L ^ (M + m s0) * ‖x (b s0)‖ := by rw [Finset.sum_mul, Finset.sum_mul]
      _ ≤ K * L ^ (M + m s0) * ‖x (b s0)‖ := by
          gcongr
          exact Finset.single_le_sum
            (f := fun r => ∑ s, ∑ i ∈ Finset.range ((Q r s).natDegree + 1), ‖(Q r s).coeff i‖)
            (fun r _ => by positivity) (Finset.mem_univ s0)
  have hfin : ‖x z‖ * (‖x (b s0)‖ * L ^ m s0) ≤ K * L ^ M * (‖x (b s0)‖ * L ^ m s0) := by
    calc ‖x z‖ * (‖x (b s0)‖ * L ^ m s0) = ‖x z‖ * ‖x (b s0)‖ * L ^ m s0 := by ring
      _ ≤ K * L ^ (M + m s0) * ‖x (b s0)‖ := hsum
      _ = K * L ^ M * (‖x (b s0)‖ * L ^ m s0) := by rw [pow_add]; ring
  exact le_of_mul_le_mul_right hfin (by positivity)

end

end laurent_leading_term

namespace laurent_leading_term

theorem h_vanishes_on_U : hydra_step_closure_properties := by
  intro A γ k n φ a hA hk hφ ha hn
  have h_phi_eq_5 : monic_of_neg_degree φ.1 (-(k : ℤ)) 1 := ⟨hφ.1, hφ.2⟩
  obtain ⟨m, b, ℓ, hb⟩ := minimal_neg_leading_terms_per_residue hA hk
  have ha0 : a.1 ≠ 0 := fun h => ha (Subtype.ext h)
  set α := a.1.coeff (-(n : ℤ)) with h_alpha_def
  have implies_hecke_eigenvec_and_sl2_triple_3 : monic_of_neg_degree a.1 (-(n : ℤ)) α :=
    ⟨rfl, fun n' hn' => HahnSeries.coeff_eq_zero_of_lt_order (by rw [hn]; exact hn')⟩
  have hα : α ≠ 0 := by
    rw [h_alpha_def, ← hn]
    exact fun h => ha0 (HahnSeries.coeff_order_eq_zero.mp h)
  have alpha_n_bound : 0 < ‖α‖ := norm_pos_iff.mpr hα
  obtain ⟨unitary_condition, h_truncated, h_pow_le_12⟩ := digit_value hA hk φ h_phi_eq_5 m b ℓ hb n a implies_hecke_eigenvec_and_sl2_triple_3.2
  set z : A := a ^ k - algebraMap ℂ A (α ^ k) * φ ^ n with z_def
  obtain ⟨N, hN⟩ : ∃ N, n * k = N := ⟨_, rfl⟩
  have h_eval_vanishes : monic_of_neg_degree z.1 (-(N : ℤ)) 0 := by
    have h1 := pow_diff_in_filtration implies_hecke_eigenvec_and_sl2_triple_3 k
    have h2 := product_coeff_at_sum_of_orders (constant_has_leading_term (α ^ k)) (pow_diff_in_filtration h_phi_eq_5 n)
    rw [one_pow, mul_one, zero_add] at h2
    have e1 : ((k : ℤ) * -(n : ℤ)) = -(N : ℤ) := by rw [← hN]; push_cast; ring
    have e2 : ((n : ℤ) * -(k : ℤ)) = -(N : ℤ) := by rw [← hN]; push_cast; ring
    rw [e1] at h1
    rw [e2] at h2
    have h3 := leading_term_sub h1 h2
    rw [sub_self] at h3
    simpa only [z_def, Subalgebra.coe_sub, Subalgebra.coe_mul, Subalgebra.coe_pow,
      Subalgebra.coe_algebraMap] using h3
  obtain ⟨henselian_fiber_existence, h_nonneg_5, h_valuation_power⟩ : ∃ henselian_fiber_existence : ℝ, 0 ≤ henselian_fiber_existence ∧ ∀ x : A →ₐ[ℂ] ℂ, 1 ≤ ‖x φ‖ →
      ‖x z‖ * ‖x φ‖ ^ ((k : ℝ)⁻¹) ≤ henselian_fiber_existence * (‖x φ‖ ^ ((k : ℝ)⁻¹)) ^ N := by
    rcases Nat.eq_zero_or_pos N with h0 | h0
    · refine ⟨0, le_rfl, fun x _ => ?_⟩
      have norm_nonneg_z : z = 0 := Subtype.ext (nonneg_laurent_in_subalgebra_is_zero hA z.2 (fun i hi => by
        rcases hi.lt_or_eq with hi | hi
        · exact h_eval_vanishes.2 i (by rw [h0]; simpa using hi)
        · rw [hi, ← h_eval_vanishes.1, h0]; simp))
      rw [norm_nonneg_z, map_zero, norm_zero]
      simp
    · obtain ⟨K, hK0, hK⟩ := digit_value hA hk φ h_phi_eq_5 m b ℓ hb (N - 1) z (fun i hi => by
        rcases (show i < -(N : ℤ) ∨ i = -(N : ℤ) by omega) with h | h
        · exact h_eval_vanishes.2 i h
        · rw [h]; exact h_eval_vanishes.1)
      refine ⟨K, hK0, fun x hx => ?_⟩
      have complexification_tensor_lift : 0 ≤ ‖x φ‖ ^ ((k : ℝ)⁻¹) := by positivity
      calc ‖x z‖ * ‖x φ‖ ^ ((k : ℝ)⁻¹)
          ≤ K * (‖x φ‖ ^ ((k : ℝ)⁻¹)) ^ (N - 1) * ‖x φ‖ ^ ((k : ℝ)⁻¹) :=
            mul_le_mul_of_nonneg_right (hK x hx) complexification_tensor_lift
        _ = K * (‖x φ‖ ^ ((k : ℝ)⁻¹)) ^ N := by
            rw [mul_assoc, ← pow_succ, Nat.sub_add_cancel h0]
  set c : ℝ := min (1 / (unitary_condition + 1) ^ k) (‖α‖ ^ k / 2) with h_c_def_4
  have hc : 0 < c := lt_min (by positivity) (by positivity)
  set h_zero_smul : ℝ := max 1 (2 * henselian_fiber_existence / ‖α‖ ^ k) with set_max_bound
  refine ⟨c, hc, h_zero_smul ^ k, fun x hx => ?_⟩
  have l_pos : 1 ≤ h_zero_smul := le_max_left _ _
  have hR : 1 ≤ ‖x φ‖ := le_trans (one_le_pow₀ l_pos) hx.le
  set L := ‖x φ‖ ^ ((k : ℝ)⁻¹) with hL
  have cardinality_bound_5 : L ^ k = ‖x φ‖ := Real.rpow_inv_natCast_pow (norm_nonneg _) hk.ne'
  have lattice_eq : h_zero_smul < L := by
    by_contra h
    rw [not_lt] at h
    have : L ^ k ≤ h_zero_smul ^ k := pow_le_pow_left₀ (by positivity) h k
    linarith
  have h_pow_pos_4 : 0 < L := by linarith
  have h_pow_eq_norm : L ^ N = ‖x φ‖ ^ n := by rw [← hN, mul_comm, pow_mul, cardinality_bound_5]
  have bound_monotone_exponent : ‖x a‖ ^ k ≤ (unitary_condition + 1) ^ k * ‖x φ‖ ^ n := by
    have h2 : ‖x a‖ ≤ (unitary_condition + 1) * L ^ n :=
      (h_pow_le_12 x hR).trans (by gcongr; linarith)
    calc ‖x a‖ ^ k ≤ ((unitary_condition + 1) * L ^ n) ^ k := pow_le_pow_left₀ (norm_nonneg _) h2 k
      _ = (unitary_condition + 1) ^ k * ‖x φ‖ ^ n := by rw [mul_pow, ← pow_mul, ← h_pow_eq_norm, ← hN]
  have hz := h_valuation_power x hR
  have hxz : x z = x a ^ k - α ^ k * x φ ^ n := by simp [z_def]
  rw [hxz, h_pow_eq_norm] at hz
  have hz2 : ‖x a ^ k - α ^ k * x φ ^ n‖ ≤ ‖α‖ ^ k / 2 * ‖x φ‖ ^ n := by
    have hypothesis_le_norm : henselian_fiber_existence ≤ ‖α‖ ^ k / 2 * L := by
      have h4 : 2 * henselian_fiber_existence / ‖α‖ ^ k < L := lt_of_le_of_lt (le_max_right _ _) lattice_eq
      rw [div_lt_iff₀ (by positivity)] at h4
      linarith
    have h5 : ‖x a ^ k - α ^ k * x φ ^ n‖ * L ≤ (‖α‖ ^ k / 2 * ‖x φ‖ ^ n) * L := by
      calc _ ≤ henselian_fiber_existence * ‖x φ‖ ^ n := hz
        _ ≤ (‖α‖ ^ k / 2 * L) * ‖x φ‖ ^ n := by gcongr
        _ = _ := by ring
    exact le_of_mul_le_mul_right h5 h_pow_pos_4
  have ideal_restriction_norm_bound : ‖α‖ ^ k / 2 * ‖x φ‖ ^ n ≤ ‖x a‖ ^ k := by
    have h1 : ‖α ^ k * x φ ^ n‖ ≤ ‖x a ^ k‖ + ‖x a ^ k - α ^ k * x φ ^ n‖ := by
      calc ‖α ^ k * x φ ^ n‖ = ‖x a ^ k - (x a ^ k - α ^ k * x φ ^ n)‖ := by
            congr 1; ring
        _ ≤ _ := norm_sub_le _ _
    rw [norm_mul, norm_pow, norm_pow, norm_pow] at h1
    linarith
  refine ⟨?_, ?_⟩
  · calc c * ‖x φ‖ ^ n ≤ ‖α‖ ^ k / 2 * ‖x φ‖ ^ n :=
          mul_le_mul_of_nonneg_right (min_le_right _ _) (by positivity)
      _ ≤ _ := ideal_restriction_norm_bound
  · calc c * ‖x a‖ ^ k ≤ 1 / (unitary_condition + 1) ^ k * ((unitary_condition + 1) ^ k * ‖x φ‖ ^ n) :=
          mul_le_mul (min_le_left _ _) bound_monotone_exponent (by positivity) (by positivity)
      _ = ‖x φ‖ ^ n := by field_simp

end laurent_leading_term

theorem laurent_leading_term : final_conclusion_statement := by
  exact fun _ => _root_.bounded_height_framework.height_bound_conjectures_2.diophantine_approximation_main_3.laurent_leading_term.h_vanishes_on_U

end bounded_height_framework.height_bound_conjectures_2.diophantine_approximation_main_3
