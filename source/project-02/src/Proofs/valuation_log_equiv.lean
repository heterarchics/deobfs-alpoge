import Proofs.main_approximation_frame

noncomputable section

namespace bounded_height_framework.scheme_height_bounds.main_approximation_theorem

open Module reduced_basis_valuation NumberField special_subvariety_dynamical_conjectures Polynomial Val
open scoped NNReal Classical

section valuation_transfer_main

variable {F : Type} [Field F] [NumberField F] [Algebra F dual_algebraic_closure_Q] {v : AbsoluteValue dual_algebraic_closure_Q ℝ} {l : FinitePlace F}

theorem weighted_homogeneous_support_condition.instance_size_le_iff (h : weighted_homogeneous_support_condition v l) (a a' : F) : v (up a) ≤ v (up a') ↔ l a ≤ l a' := by
  obtain ⟨_, t, ht, e⟩ := h
  rw [e, e, Real.rpow_le_rpow_iff (apply_nonneg _ _) (apply_nonneg _ _) ht]

theorem weighted_homogeneous_support_condition.entry_le_one (h : weighted_homogeneous_support_condition v l) (a : F) : v (up a) ≤ 1 ↔ l a ≤ 1 := by
  simpa using h.instance_size_le_iff a 1

theorem weighted_homogeneous_support_condition.uniformizer_valuation_lt_one (h : weighted_homogeneous_support_condition v l) (a : F) : v (up a) < 1 ↔ l a < 1 := by
  simpa using (h.instance_size_le_iff 1 a).not

theorem weighted_homogeneous_support_condition.val_lt_one_of_val_lt_one (h : weighted_homogeneous_support_condition v l) {n : ℕ} (hn : l n < 1) : v n < 1 := by
  simpa using (h.uniformizer_valuation_lt_one n).2 hn

theorem weighted_homogeneous_support_condition.val_eq_one_of_val_eq_one (h : weighted_homogeneous_support_condition v l) {n : ℕ} (hn : l n = 1) : v n = 1 := by
  obtain ⟨_, t, _, e⟩ := h
  simpa [hn] using e n

theorem nonarchimedean_absval_nat_le_one (frame_derivative_formula : IsNonarchimedean v) (n : ℕ) : v n ≤ 1 := frame_derivative_formula.apply_natCast_le_one (by simp) (by simp)

omit [Algebra F dual_algebraic_closure_Q]

theorem minkowski_data.finite_place_val_positive (P : minkowski_data F) (l : FinitePlace F) : 0 < index_shift_fn l :=
  (Real.log_pos (by exact_mod_cast (P.prime l).one_lt)).trans_le (P.le l)

theorem minkowski_data.to_nat_primrec (P : minkowski_data F) (l : FinitePlace F) : 0 < l (P.π l) := P.size l ▸ Real.exp_pos _

theorem minkowski_data.pi_at_finite_place_lt_one (P : minkowski_data F) (l : FinitePlace F) : l (P.π l) < 1 := by
  rw [P.size, ← Real.exp_zero]; exact Real.exp_lt_exp.2 (neg_neg_of_pos (P.finite_place_val_positive l))

theorem minkowski_data.prime_pos (P : minkowski_data F) (l : FinitePlace F) : 0 < l (P.p l) :=
  FinitePlace.pos_iff.2 (Nat.cast_ne_zero.2 (P.prime l).ne_zero)

theorem minkowski_data.valuation_ratio_of_places (P : minkowski_data F) (l : FinitePlace F) : P.restricted_degree l = -index_shift_fn l - Real.log (l (P.p l)) := by
  rw [minkowski_data.restricted_degree, map_div₀, Real.log_div (P.to_nat_primrec l).ne' (P.prime_pos l).ne', P.size, Real.log_exp]

theorem minkowski_data.weight_nonneg_at_finite_place (P : minkowski_data F) (l : FinitePlace F) : 0 ≤ P.restricted_degree l := by
  rw [minkowski_data.restricted_degree, map_div₀]
  exact Real.log_nonneg ((one_le_div (P.prime_pos l)).2 (P.top l _ (P.lt l)))

end valuation_transfer_main

section ideal_rank_bound

variable {K : Type} [Field K] [Algebra dual_algebraic_closure_Q K] {β : Valuation dual_algebraic_closure_Q ℝ≥0} {x : K} {c : dual_algebraic_closure_Q} {ρ : ℝ}
  {μ : Valuation K ℝ≥0}

theorem measure_smul_eq_mul (V : Val.entropy_admissibility) (hρ : 0 < ρ) (h : local_data_structure_discriminant_height_main β x c ρ μ) (a : dual_algebraic_closure_Q) (φ : K) : μ (a • φ) = β a * μ φ := by
  have := h (C a)
  rw [(V.poly dual_algebraic_closure_Q β c ρ hρ).const, aeval_C] at this
  rw [Algebra.smul_def, map_mul, NNReal.coe_injective this]

omit [Algebra dual_algebraic_closure_Q K] in
theorem measure_sum_le_of_pointwise_le {ι : Type} (s : Finset ι) (φ : ι → K) {r t : ℝ} (hr : 0 ≤ r) (ht : 0 ≤ t)
    (h : ∀ i ∈ s, μ (φ i) * r ≤ t) : μ (∑ i ∈ s, φ i) * r ≤ t :=
  Finset.sum_induction φ (fun y => μ y * r ≤ t) (fun a b ha hb => by
    rcases le_max_iff.1 (μ.map_add a b) with h | h
    exacts [(mul_le_mul_of_nonneg_right (NNReal.coe_le_coe.2 h) hr).trans ha,
      (mul_le_mul_of_nonneg_right (NNReal.coe_le_coe.2 h) hr).trans hb]) (by simpa using ht) h

omit [Algebra dual_algebraic_closure_Q K] in
theorem measure_sum_lt_of_pointwise_lt {ι : Type} (s : Finset ι) (φ : ι → K) {r t : ℝ} (hr : 0 ≤ r) (ht : 0 < t)
    (h : ∀ i ∈ s, μ (φ i) * r < t) : μ (∑ i ∈ s, φ i) * r < t :=
  Finset.sum_induction φ (fun y => μ y * r < t) (fun a b ha hb => by
    rcases le_max_iff.1 (μ.map_add a b) with h | h
    exacts [(mul_le_mul_of_nonneg_right (NNReal.coe_le_coe.2 h) hr).trans_lt ha,
      (mul_le_mul_of_nonneg_right (NNReal.coe_le_coe.2 h) hr).trans_lt hb]) (by simpa using ht) h

theorem norm_bound_via_measure_condition (V : Val.entropy_admissibility) [alg_closed_char_zero_with_transcendental_ext dual_algebraic_closure_Q K] {X : Frame dual_algebraic_closure_Q K} {s : ℕ} {b : Fin s → dual_algebraic_closure_Q} (hb : tower_solution X b) {w : ℕ}
    (hw : 0 < w) {φ : K} (hφ : φ ∈ X.R w 0) {t : ℝ} (ht : 0 ≤ t)
    (h : ∀ c, ∀ ρ > 0, ∀ μ, local_data_structure_discriminant_height_main β X.x c ρ μ → μ φ * ρ ^ w ≤ t) : pairwise_sup_bound (weight_function_sieve_bilinear_intersection_axioms β) X b w φ ≤ t := by
  refine Real.iSup_le (fun π => ?_) ht
  rcases (NNReal.coe_nonneg (β (b π.1 - b π.2))).eq_or_lt with h0 | h0
  · simp only [g_image_finset, weight_function_sieve_bilinear_intersection_axioms, ← h0, zero_div, zero_pow hw.ne', mul_zero, ht]
  · obtain ⟨μ, h1, h2⟩ := V.valuation_upper_bound dual_algebraic_closure_Q K X s b hb β w φ hφ (b π.1) _ h0
    exact h2.trans (h _ _ h0 μ h1)

theorem abs_val_single_le_one (v : AbsoluteValue dual_algebraic_closure_Q ℝ) {r : ℕ} (i : Fin r) : ⨆ j, v ((Pi.single i 1 : Fin r → dual_algebraic_closure_Q) j) ≤ 1 :=
  Real.iSup_le (fun j => by by_cases h : j = i <;> simp [h]) zero_le_one

end ideal_rank_bound

theorem weight_ge_two {n₀ n₁ w : ℕ} (h₀ : 2 ≤ n₀) (h₁ : 2 ≤ n₁) (h : w ∈ weight_set n₀ n₁) : 2 ≤ w := by
  simp only [weight_set, Finset.mem_insert, Finset.mem_singleton] at h
  omega

end bounded_height_framework.scheme_height_bounds.main_approximation_theorem
