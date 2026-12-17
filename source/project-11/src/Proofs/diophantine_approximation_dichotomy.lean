import Proofs.mobius_branch_data

section

noncomputable section
namespace multivariate_polynomial_homogeneous.number_field_height_closure
open MvPolynomial _root_.NumberField IsDedekindDomain
namespace diophantine_approximation_dichotomy

private theorem square_one_factorization {L : Type} [Field L] {a b : L} (h : (a * b) ^ 2 = 1) :
    a = b⁻¹ ∨ a = -b⁻¹ := by
  rcases mul_self_eq_one_iff.1 ((sq (a * b)).symm.trans h) with h | h
  · exact .inl (eq_inv_of_mul_eq_one_left h)
  · exact .inr (neg_eq_iff_eq_neg.1 (eq_inv_of_mul_eq_one_left (by rw [neg_mul, h, neg_neg])))

private theorem valuation_neg_pair {L : Type} [Field L] [NumberField L] (w : height_one_spectrum_number_field_height_closure L) (q : ℕ) {a b : L}
    (h : (a * b) ^ 2 = 1) : valuation_ratio w q a = -valuation_ratio w q b := by
  have : w.valuation L a = (w.valuation L b)⁻¹ := by
    rcases square_one_factorization h with rfl | rfl <;> simp
  rw [valuation_ratio, valuation_ratio, height_one_valuation_log, this, WithZero.log_inv, ← neg_div, height_one_valuation_log,
      height_one_valuation_log]
  push_cast
  rfl

private theorem log_norm_neg_pair {L : Type} [Field L] (τ : L →+* ℂ) {a b : L} (h : (a * b) ^ 2 = 1) :
    Real.log ‖τ a‖ = -Real.log ‖τ b‖ := by
  rcases square_one_factorization h with rfl | rfl <;> simp

private theorem valuation_power_eq_one_iff {L : Type} [Field L] [NumberField L] (w : height_one_spectrum_number_field_height_closure L) (y :
    L)
    {N : ℕ} (hN : N ≠ 0) : w.valuation L (y ^ N) = 1 ↔ w.valuation L y = 1 := by
  rw [map_pow]
  exact ⟨fun h => le_antisymm ((pow_le_one_iff hN).1 h.le) ((one_le_pow_iff hN).1 h.ge),
    fun h => by rw [h, one_pow]⟩

theorem support_card_le_pow_height {s κ : ℕ} {H : MvPolynomial (Fin s) ℤ} (h : H.totalDegree ≤ κ) :
    H.support.card ≤ (κ + 1) ^ s := by
  have := Finset.card_le_card_of_injOn (s := H.support)
    (t := Fintype.piFinset fun _ : Fin s => Finset.range (κ + 1))
    (fun a => (a : Fin s → ℕ)) (fun a ha => ?_) fun a _ b _ e => DFunLike.coe_injective e
  · simpa using this
  · refine Finset.mem_coe.2 (Fintype.mem_piFinset.2 fun i => Finset.mem_range.2 ?_)
    exact Nat.lt_succ_of_le ((monomial_le_degreeOf i ha).trans
      ((degreeOf_le_totalDegree H i).trans h))

theorem diophantine_approximation_transfer_diophantine_approximation_dichotomy_2 {s κ m X : ℕ} {J : ℝ} {t : Fin s → ℚ} (hs : 0 < s)
    (hm : 0 < m) (hX : 2 ≤ X) (left_kernel_of_one_minus_eps : J ≤ m * Real.log X) (h : number_field_height_closure.small_height_root_exists κ m J t) :
    exists_bounded_vanishing_polynomial_algebraic_height_bounds_5 X (κ * s + 1) t := by
  obtain ⟨H, H0, ⟨hd, hc⟩, matrix_degree_bounds_and_growth⟩ := h
  refine ⟨H, H0, ⟨hd.trans ((Nat.le_mul_of_pos_right κ hs).trans (Nat.le_succ _)), ?_⟩, matrix_degree_bounds_and_growth⟩
  have coef : ∀ a, (H.coeff a).natAbs ≤ X := fun a => by
    have h₁ : bounded_height_framework.negation_vector (H.coeff a) ≤ Real.log X :=
      le_of_mul_le_mul_left ((hc a).trans left_kernel_of_one_minus_eps) (Nat.cast_pos.2 hm)
    have h₂ := (le_max_right _ _).trans
      ((Real.log_le_log_iff (by positivity) (Nat.cast_pos.2 (by omega : 0 < X))).1 h₁)
    rw [← Int.cast_abs, ← Nat.cast_natAbs] at h₂
    exact_mod_cast h₂
  refine (Finset.sum_le_card_nsmul _ _ X fun a _ => coef a).trans ?_
  rw [smul_eq_mul, pow_succ, pow_mul]
  exact Nat.mul_le_mul_right X ((support_card_le_pow_height hd).trans
    (Nat.pow_le_pow_left (Nat.lt_two_pow_self.trans_le (Nat.pow_le_pow_left hX κ)) s))

private theorem error_term_def {s b n c : ℕ} {J Y : ℝ} (hs : 0 < s) (quadratic_form_bound_by_rank : s ≤ b) (hc : c ≤ b)
    (hn : 2 * (n + 2) ≤ b) (hY : J / (n + 2) ≤ Y) (left_kernel_of_one_minus_eps : 100 * ((b : ℝ) + 1) ^ 5 ≤ J) :
    J / b ≤ s * Y - 4 * (s + 1) * (c + 1) ^ 2 := by
  have index_three : (0 : ℝ) < b := Nat.cast_pos.2 (by omega)
  have eisenstein_lambert_series : 0 ≤ J := le_trans (by positivity) left_kernel_of_one_minus_eps
  have h1 : 2 * (J / b) ≤ J / (n + 2) := by
    rw [← mul_div_assoc, div_le_div_iff₀ index_three (by positivity)]
    have : (2 * (n + 2) : ℝ) ≤ b := by exact_mod_cast hn
    nlinarith
  have covering_property_fast_growing_bounds_algebraic : 0 ≤ Y := le_trans (by positivity) hY
  have h2 : Y ≤ s * Y := le_mul_of_one_le_left covering_property_fast_growing_bounds_algebraic (Nat.one_le_cast.2 hs)
  have h3 : 4 * ((s : ℝ) + 1) * (c + 1) ^ 2 ≤ 4 * (b + 1) * (b + 1) ^ 2 := by gcongr
  have h4 : 4 * ((b : ℝ) + 1) * (b + 1) ^ 2 ≤ J / b := by
    rw [le_div_iff₀ index_three]
    refine le_trans ?_ left_kernel_of_one_minus_eps
    have : (0 : ℝ) ≤ (b + 1) ^ 3 := by positivity
    nlinarith [mul_nonneg this (sq_nonneg (b : ℝ)), mul_nonneg this index_three.le]
  linarith

variable {d : ℕ} {G : ℕ → ℕ} {geometric_bound_sequence : ℕ → ℕ → ℕ} {F : Type} [Field F] [NumberField F] {x₀ : F}

private theorem corrected_polynomials (hH : height_bound_general_case G) (hS : alternative_or_galois_construction G) (hW : height_bound_via_prime_sums d G geometric_bound_sequence)
    (hP : finite_place_bounds) (hF : fixed_point_under_galois_action) (hd : Module.finrank ℚ F = d) (h0 : x₀ ≠ 0) (h1 : x₀ ≠ 1)
    {X b s r m n : ℕ} (S₀ : galois_descent_data_galois_descent_heights X b s r (charpoly_coefficient_map d x₀)) (hsr : s + r = d) (hs : 0 < s)
    (hX : 2 ≤ X) (hb : d ≤ b) (hG : b ≤ G b) (hn : 2 * (n + 2) ≤ b)
    (hY : diophantine_approximation_height_bounds.ht x₀ / (n + 2) ≤ diophantine_approximation_height_bounds.ht x₀ - diophantine_approximation_height_bounds.normalized_varying_places_height x₀ - Real.log |(discr F : ℝ)| / d)
    (left_kernel_of_one_minus_eps : 100 * ((G b : ℝ) + 1) ^ 5 ≤ diophantine_approximation_height_bounds.ht x₀) (term_rmpaer : Real.log X ≤ diophantine_approximation_height_bounds.ht x₀)
    (ht : geometric_bound_sequence (G b) m * Real.log X ≤ diophantine_approximation_height_bounds.ht x₀) :
    exists_bounded_vanishing_polynomial_algebraic_height_bounds_5 X (G b) S₀.restrict_evaluation_to_finset ∨ number_field_height_closure.small_height_root_exists (G (G b)) m (diophantine_approximation_height_bounds.ht x₀)
        S₀.restrict_evaluation_to_finset := by
  refine (hS X b s r d F x₀ S₀ hd hsr h0 h1 hX hb hs).imp_right ?_
  rintro ⟨L, _, _, _, σ, ζ, ϑ, g, A, S, 𝓜, aeval_homogeneous_scaling_span_integrality_transcendence, hat, hgen, det_bound_divisibility, hfr⟩
  obtain ⟨w, H, τ, existence_bounded_near_invariant_shifted, hq, hi, -, hsum⟩ := hP L F σ x₀ ζ g A hd hgen det_bound_divisibility
  choose β π hβ hph using fun q => hfr (H q) (hq q).2.1
  obtain ⟨βi, -, -, h_z_eval⟩ := hfr existence_bounded_near_invariant_shifted hi
  refine hW s S 𝓜 X (G b) m _ _ L ϑ w β τ βi hs (by omega) (hb.trans hG) hX aeval_homogeneous_scaling_span_integrality_transcendence ht hat
    (hH X b s r d F x₀ S₀ hd hX hb term_rmpaer) (fun q => ⟨(hq q).1, fun hlt i h hh => ?_⟩) ?_
  · obtain ⟨γ, ρ, hγ, hact, dg_deg_bot_eq⟩ := (hq q).2.2.2.2 (hat.card.trans_lt hlt)
    rw [hβ]
    have fix : γ ∈ MulAction.stabilizer (L ≃ₐ[ℚ] L) ((H q (π q i)).tensor_table_evaluate ζ fun i => σ i x₀) :=
      hF L ζ _ γ _ hgen.prim ((hq q).2.2.1 _) (by rwa [dg_deg_bot_eq])
    exact (Subgroup.zpowers_le.2 fix (hγ.2 h hh) :)
  · have eps : ∀ q, 𝓜.valuation_indicator_recursive_system_solution Empty.elim S₀.restrict_evaluation_to_finset ϑ (w q) (β q) =
        valuation_indicator_number_field_height_closure ζ (fun i => σ i x₀) (w q) (H q) := fun q => by
      rw [recursive_system_structure.valuation_indicator_recursive_system_solution, valuation_indicator_number_field_height_closure]
      refine if_congr ?_ rfl rfl
      simp only [hβ, branch_data.tensor_table_evaluate, valuation_power_eq_one_iff _ _ d.factorial_ne_zero]
      exact (π q).forall_congr_right
        (q := fun a => (w q).valuation L ((H q a).sieve_main_bound ζ fun i => σ i x₀) = 1)
    simp only [fun q => valuation_neg_pair (w q) (q : Nat.Primes) (hph q), eps, log_norm_neg_pair τ h_z_eval,
      sub_neg_eq_add]
    exact (error_term_def hs (by omega) hat.card (hn.trans hG) hY left_kernel_of_one_minus_eps).trans hsum

theorem exists_X_prime_log_bound {J : ℝ} {Q X : ℕ} (hQ : 0 < Q) (hX : 2 ≤ X)
    (h : 4 * Q * Real.log X ≤ J) :
    ∃ X' : ℕ, X ≤ X' ∧ Q * Real.log X' ≤ J ∧ J ≤ (2 * Q : ℕ) * Real.log X' := by
  have vandermonde_and_nonvanishing : (0 : ℝ) < Q := Nat.cast_pos.2 hQ
  have valuation_dependent_determinant : (2 : ℝ) ≤ X := by exact_mod_cast hX
  have q_times_H1_times_exp_le_H1_pi : Real.log 2 ≤ Real.log X := Real.log_le_log two_pos valuation_dependent_determinant
  have relative_measure_of_cell_submodule : 0 < Real.log 2 := Real.log_pos one_lt_two
  have hy : 4 * Real.log X ≤ J / Q := (le_div_iff₀ vandermonde_and_nonvanishing).2 (by linarith)
  have h_idempotent_eq : X ≤ ⌊Real.exp (J / Q)⌋₊ :=
    Nat.le_floor ((Real.log_le_iff_le_exp (by linarith)).1 (by linarith))
  have floor_exp_bound : (2 : ℝ) ≤ ⌊Real.exp (J / Q)⌋₊ := valuation_dependent_determinant.trans (Nat.cast_le.2 h_idempotent_eq)
  refine ⟨_, h_idempotent_eq, ?_, ?_⟩
  · rw [← le_div_iff₀' vandermonde_and_nonvanishing, Real.log_le_iff_le_exp (by linarith)]
    exact Nat.floor_le (Real.exp_pos _).le
  · have h₁ : J / Q ≤ Real.log 2 + Real.log ⌊Real.exp (J / Q)⌋₊ := by
      rw [← Real.log_mul two_ne_zero (by linarith), Real.le_log_iff_exp_le (by linarith)]
      linarith [Nat.lt_floor_add_one (Real.exp (J / Q))]
    have h₂ : J / Q ≤ 2 * Real.log ⌊Real.exp (J / Q)⌋₊ := by linarith
    rw [div_le_iff₀ vandermonde_and_nonvanishing] at h₂
    push_cast
    linarith

def sup_exponential_weight (b : ℕ) (a : Fin d → ℚ) : galois_descent_data_galois_descent_heights 2 b d 0 a where
  left := (1 : Matrix (Fin d) (Fin d) ℤ).submatrix (Equiv.sumEmpty (Fin d) (Fin 0)) (Equiv.refl _)
  right := (1 : Matrix (Fin d) (Fin d) ℤ).submatrix (Equiv.refl _) (Equiv.sumEmpty (Fin d) (Fin 0))
  inv := by
    have one : ∀ i j : Fin d, ((1 : Matrix (Fin d) (Fin d) ℤ) i j).natAbs ≤ 2 ^ b := fun i j => by
      rw [Matrix.one_apply]
      split_ifs
      · exact Nat.one_le_two_pow
      · exact Nat.zero_le _
    exact ⟨by rw [Matrix.submatrix_mul_equiv, mul_one, Matrix.submatrix_one_equiv],
      by rw [Matrix.submatrix_mul_equiv, mul_one, Matrix.submatrix_one_equiv],
      fun _ _ => one _ _, fun _ _ => one _ _⟩
  scale := 1
  scale_nonzero_bound := ⟨one_ne_zero, Nat.one_le_two_pow⟩
  eqn := Fin.elim0
  monic_height_bound := fun i => i.elim0

end diophantine_approximation_dichotomy
open diophantine_approximation_dichotomy

theorem main_namespace_result_number_field_height_closure : diophantine_approximation_dichotomy := by
  intro d G geometric_bound_sequence _ hG hD morphism_evaluation_at_points hH hS hW hP hF hM n F _ _ hd x₀ h0 h1
  by_contra hlt
  rw [not_le] at hlt
  have sq : ∀ b, b * b + b + 1 ≤ G b := fun b =>
    le_trans (by nlinarith [Nat.pow_le_pow_right (Nat.succ_pos b) (by norm_num : 2 ≤ 5)]) (hG b)
  have up : ∀ b, b < G b := fun b => by have := sq b; omega
  have pos : ∀ s b, 0 < recursive_degree_bound_number_field_height_closure G geometric_bound_sequence s b := by
    rintro (_ | s) b
    · exact (Nat.zero_le _).trans_lt (up b)
    · have := up (G b)
      rw [recursive_degree_bound_number_field_height_closure]
      omega
  have covering_property_fast_growing_bounds_algebraic : 0 ≤ diophantine_approximation_height_bounds.normalized_varying_places_height x₀ + Real.log |(discr F : ℝ)| / d :=
    add_nonneg (bounded_height_framework.nonneg_bounded_height_framework x₀) (div_nonneg
      (Real.log_nonneg (by exact_mod_cast Int.one_le_abs (discr_ne_zero F))) (Nat.cast_nonneg d))
  have C0 : (0 : ℝ) ≤ final_degree_bound_number_field_height_closure G geometric_bound_sequence d n := Nat.cast_nonneg _
  have hC : (final_degree_bound_number_field_height_closure G geometric_bound_sequence d n : ℝ) ≤ diophantine_approximation_height_bounds.ht x₀ := by
    have : 0 ≤ (1 + 1 / ((n : ℝ) + 1)) * (diophantine_approximation_height_bounds.normalized_varying_places_height x₀ + Real.log |(discr F : ℝ)| / d) := by
      positivity
    linarith
  have hY : diophantine_approximation_height_bounds.ht x₀ / (n + 2) ≤
      diophantine_approximation_height_bounds.ht x₀ - diophantine_approximation_height_bounds.normalized_varying_places_height x₀ - Real.log |(discr F : ℝ)| / d := by
    have e : (1 + 1 / ((n : ℝ) + 1)) = (n + 2) / (n + 1) := by field_simp; ring
    have : (n + 2) / (n + 1) * (diophantine_approximation_height_bounds.normalized_varying_places_height x₀ + Real.log |(discr F : ℝ)| / d) ≤
        diophantine_approximation_height_bounds.ht x₀ := by rw [← e]; linarith
    rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)] at this
    rw [div_le_iff₀ (by positivity)]
    linarith
  have derivation_coefficient_uniqueness : ∀ s r b X : ℕ, s + r = d → d + 2 * n + 5 ≤ b → 2 ≤ X →
      galois_descent_data_galois_descent_heights X b s r (charpoly_coefficient_map d x₀) →
      recursive_degree_bound_number_field_height_closure G geometric_bound_sequence s b * Real.log X ≤ diophantine_approximation_height_bounds.ht x₀ → False := by
    intro s
    induction s with
    | zero =>
      intro r b X hr hb hX S left_kernel_of_one_minus_eps
      obtain rfl : r = d := by omega
      exact (morphism_evaluation_at_points X b r F x₀ hd hX (by omega) S).not_ge left_kernel_of_one_minus_eps
    | succ s ih =>
      intro r b X hr hb hX S left_kernel_of_one_minus_eps
      have bounded_rational_projection_from_linear_map : G^[4] b = G (G (G (G b))) := rfl
      rw [recursive_degree_bound_number_field_height_closure, bounded_rational_projection_from_linear_map] at left_kernel_of_one_minus_eps
      have vandermonde_and_nonvanishing := pos s (G (G (G (G b))))
      generalize hQ : recursive_degree_bound_number_field_height_closure G geometric_bound_sequence s (G (G (G (G b)))) = Q at left_kernel_of_one_minus_eps vandermonde_and_nonvanishing
      push_cast at left_kernel_of_one_minus_eps
      have q_times_H1_times_exp_le_H1_pi : 1 / 2 ≤ Real.log X :=
        le_trans (by linarith [Real.log_two_gt_d9])
          (Real.log_le_log two_pos (by exact_mod_cast hX))
      have relative_measure_of_cell_submodule : 0 ≤ Real.log X := by linarith
      have t1 : 0 ≤ geometric_bound_sequence (G b) (2 * Q) * Real.log X := by positivity
      have t2 : Real.log X ≤ Q * Real.log X := le_mul_of_one_le_left relative_measure_of_cell_submodule (Nat.one_le_cast.2 vandermonde_and_nonvanishing)
      have bound_on_bind_one_pow_lie_lattice_entry_bounds : (G (G b) : ℝ) * (1 / 2) ≤ G (G b) * Real.log X :=
        mul_le_mul_of_nonneg_left q_times_H1_times_exp_le_H1_pi (Nat.cast_nonneg _)
      have symplectic_action_implies_matrix_en : 100 * ((G b : ℝ) + 1) ^ 5 ≤ G (G b) := by exact_mod_cast hG (G b)
      have height_decrease_and_nor_bound_conclusion : (0 : ℝ) ≤ G (G b) := Nat.cast_nonneg _
      obtain ⟨X', h_idempotent_eq, hX1, hX2⟩ := exists_X_prime_log_bound (J := diophantine_approximation_height_bounds.ht x₀) vandermonde_and_nonvanishing hX (by linarith)
      have u1 := up b
      have primrec_snd_unpair := up (G b)
      have witt_vector_generator_root_height_bounds_3_2 := up (G (G b))
      have u4 := up (G (G (G b)))
      have hrel : exists_bounded_vanishing_polynomial_algebraic_height_bounds_5 X' (G (G (G b))) S.restrict_evaluation_to_finset := by
        rcases corrected_polynomials (m := 2 * Q) hH hS hW hP hF hd h0 h1 S hr s.succ_pos hX (by omega) u1.le
          (by omega) hY (by linarith) (by linarith) (by linarith) with h | h
        · exact hM.2 _ _ _ _ _ _ hX h_idempotent_eq (by omega) h
        · refine hM.2 _ _ _ _ _ _ (hX.trans h_idempotent_eq) le_rfl ?_
            (diophantine_approximation_transfer_diophantine_approximation_dichotomy_2 s.succ_pos (by omega) (hX.trans h_idempotent_eq) hX2 h)
          have := Nat.mul_le_mul_left (G (G b)) (by omega : s + 1 ≤ G (G b))
          have := sq (G (G b))
          omega
      obtain ⟨S', hS'⟩ := hM.1 X X' b (G (G (G b))) _ _ _ _ S hX h_idempotent_eq (by omega)
      obtain ⟨S''⟩ := hD X' _ s r d _ S' hr (hX.trans h_idempotent_eq) (by omega) (hS' ▸ hrel)
      exact ih (r + 1) _ X' (by omega) (by omega) (hX.trans h_idempotent_eq) S'' (hQ ▸ hX1)
  refine derivation_coefficient_uniqueness d 0 _ 2 rfl le_rfl le_rfl (sup_exponential_weight _ _) (le_trans (mul_le_of_le_one_right C0 ?_) hC)
  push_cast
  linarith [Real.log_two_lt_d9]

end multivariate_polynomial_homogeneous.number_field_height_closure
