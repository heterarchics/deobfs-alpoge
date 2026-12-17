import Mathlib
import Proofs.weighted_zero_count

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace zero_count_main

open Set

namespace matrix_reduction_relation

theorem mean_value_inequality_bound {φ ψ : ℝ → ℝ} {l M t : ℝ} (h : ∀ t ∈ Icc (-l) l, HasDerivAt φ (ψ t) t) (hM : ∀ t ∈ Ioo (-l) l, |ψ t| ≤ M)
    (ht : |t| ≤ l) : |φ 0 - φ t| ≤ M * |t| := by
  have key : ∀ a b, -l ≤ a → a < b → b ≤ l → |φ b - φ a| ≤ M * |b - a| := fun a b h1 h2 h3 => by
    obtain ⟨c, c1, c2⟩ := exists_hasDerivAt_eq_slope φ ψ h2 (fun x hx => (h x (Icc_subset_Icc h1 h3
      hx)).continuousAt.continuousWithinAt) fun x hx => h x (Icc_subset_Icc h1 h3 (Ioo_subset_Icc_self hx))
    rw [← div_le_iff₀ (abs_pos.2 (sub_pos.2 h2).ne'), ← abs_div, ← c2]
    exact hM c (Ioo_subset_Ioo h1 h3 c1)
  have p_adic_prime_nonzero := (abs_nonneg t).trans ht
  rcases lt_trichotomy t 0 with a | rfl | a
  · simpa using key t 0 (abs_le.1 ht).1 a p_adic_prime_nonzero
  · simp
  · simpa [abs_sub_comm] using key 0 t (by linarith) a (abs_le.1 ht).2

theorem unit_avoidance_subset (hL : taylor_remainder_bound_zero_count_main) {κ : ℕ} {φ : ℕ → ℝ → ℝ} {l p_adic_prime_nonzero t ρ : ℝ} (h0 : 0 < l) (h1 : l ≤ 1) (r2 : ρ ≤ 1 / 2)
    (hd : ∀ i, ∀ t ∈ Icc (-l) l, HasDerivAt (φ i) (φ (i + 1) t) t) (index_three : ∀ t ∈ Ioo (-l) l, |φ 0 t| ≤ 1)
    (bound_iterated : ∀ t ∈ Ioo (-l) l, |φ 1 t| ≤ 2)
    (k_leq_R_bound : (∀ t ∈ Ioo (-l) l, -1 ≤ φ (κ + 2) t) ∨ ∀ t ∈ Ioo (-l) l, φ (κ + 2) t ≤ 1) (ht : |t| = l - p_adic_prime_nonzero)
    (hl : p_adic_prime_nonzero = 0 ∧ l ≤ ρ ^ (κ + 1) ∨ 0 < p_adic_prime_nonzero ∧ l ≤ p_adic_prime_nonzero * (1 + ρ)) :
    (∀ i ≤ κ, |φ i t| * p_adic_prime_nonzero ^ i ≤ 2 ^ (κ + 5) ^ 2) ∧ |φ 0 0 - ∑ i ∈ Finset.range (κ + 1),
      φ i t * (-t / p_adic_prime_nonzero * p_adic_prime_nonzero) ^ i / i.factorial| ≤ 2 ^ (κ + 5) ^ 2 * ρ ^ (κ + 1) := by
  have c : (2 : ℝ) ^ 2 ≤ 2 ^ (κ + 5) ^ 2 := pow_le_pow_right₀ one_le_two
    (le_trans (by omega) (Nat.le_self_pow two_ne_zero _))
  have t0 := abs_nonneg t
  rcases hl with ⟨rfl, hl⟩ | ⟨a, hl⟩
  · have h2 := mean_value_inequality_bound (hd 0) bound_iterated (ht.trans (sub_zero l)).le
    have h3 := index_three 0 ⟨by linarith, h0⟩
    refine ⟨fun i _ => ?_, ?_⟩
    · rcases i with _ | i
      · rw [abs_sub_comm] at h2
        linarith [abs_sub_abs_le_abs_sub (φ 0 t) (φ 0 0)]
      · simp
    · simpa [Finset.sum_range_succ'] using h2.trans (mul_le_mul (le_trans (by norm_num) c) (by linarith) t0
        (by positivity) : _ ≤ _ * ρ ^ (κ + 1))
  · obtain ⟨h2, h3⟩ := hL κ φ l h0 h1 (fun i t h => hd i t (Ioo_subset_Icc_self h)) index_three k_leq_R_bound t (by nlinarith)
    rw [div_mul_cancel₀ _ a.ne']
    refine ⟨fun i hi => le_trans (by gcongr; linarith) (h2 i (by omega)), h3.trans ?_⟩
    gcongr
    rw [div_le_iff₀ h0]
    nlinarith [le_of_mul_le_mul_left (show p_adic_prime_nonzero * 0 ≤ p_adic_prime_nonzero * ρ by linarith) a]

theorem scaled_product_sum {ρ : ℝ} (r1 : 0 < ρ) (r2 : ρ ≤ 1) {n : ℕ} (hn : 1 ≤ n) : ∃ Λ : Finset ℝ, (Λ.card : ℝ) ≤ 3 * n / ρ ^ 2 ∧
    ∀ l ≤ 1, ∃ p_adic_prime_nonzero ∈ Λ, p_adic_prime_nonzero = 0 ∧ l ≤ ρ ^ n ∨ (0 < p_adic_prime_nonzero ∧ l ≤ p_adic_prime_nonzero * (1 + ρ)) ∧ p_adic_prime_nonzero ≤ l := by
  have a1 : 1 ≤ (ρ ^ 2)⁻¹ := (one_le_inv₀ (by positivity)).2 (pow_le_one₀ r1.le r2)
  have a2 := Nat.le_ceil (ρ ^ 2)⁻¹
  have a3 := Nat.ceil_lt_add_one (zero_le_one.trans a1)
  have a_le_t_minus_invR_times_J_with_Q : (1 + ρ)⁻¹ < 1 := inv_lt_one_of_one_lt₀ (by linarith)
  have n1 : (1 : ℝ) ≤ n := Nat.one_le_cast.2 hn
  generalize ⌈(ρ ^ 2)⁻¹⌉₊ = m at a2 a3
  refine ⟨insert 0 ((Finset.range (m * n)).image fun e => (1 + ρ)⁻¹ ^ (e + 1)), (Nat.cast_le.2
    ((Finset.card_insert_le _ _).trans (Nat.succ_le_succ Finset.card_image_le))).trans ?_, fun l hl => ?_⟩
  · rw [Finset.card_range, div_eq_mul_inv]; push_cast; nlinarith
  rcases le_or_gt l (ρ ^ n) with h | h
  · exact ⟨0, Finset.mem_insert_self _ _, .inl ⟨rfl, h⟩⟩
  obtain ⟨e, e1, e2⟩ := exists_nat_pow_near_of_lt_one ((pow_pos r1 n).trans h) hl (by positivity) a_le_t_minus_invR_times_J_with_Q
  refine ⟨_, Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ (Finset.mem_range.2 ?_)), .inr ⟨⟨by positivity,
    by rwa [pow_succ, inv_mul_cancel_right₀ (by positivity)]⟩, e1.le⟩⟩
  refine (pow_lt_pow_iff_right_of_lt_one₀ (by positivity) a_le_t_minus_invR_times_J_with_Q).1 (lt_of_le_of_lt ?_ (h.trans_le e2))
  rw [pow_mul, inv_pow]
  refine pow_le_pow_left₀ (by positivity) (inv_le_of_inv_le₀ r1 (le_trans ?_ (one_add_mul_le_pow (by linarith) m))) n
  rw [show ρ⁻¹ = (ρ ^ 2)⁻¹ * ρ by field_simp]
  nlinarith

variable {ι : Type} [Fintype ι] [DecidableEq ι] {L : List (bracket_structure ι)} {D E : ℕ} {f g s : bracket_structure ι} {v : ι → bracket_structure ι}

omit [Fintype ι] [DecidableEq ι] in
theorem mul (h : f ∈ W L ^ D) (h' : g ∈ W L ^ E) : f * g ∈ W L ^ (D + E) := pow_add (W L) D E ▸ Submodule.mul_mem_mul h h'

omit [Fintype ι] [DecidableEq ι] in
theorem nat_poly_bound_growth_bound_predicates (h : f ∈ W L ^ D) (n : ℕ) : f ^ n ∈ W L ^ (D * n) := pow_mul (W L) D n ▸ Submodule.pow_mem_pow _ h n

theorem mono (hA : master_axioms) (h : f ∈ W L ^ D) (l : D ≤ E) : f ∈ W L ^ E := (hA.1 ι L 0 D).1 E l h

theorem ring_hom_agreement_on_vanishing_elements (hA : master_axioms) (c : ℝ) : (fun _ => c) ∈ W L ^ D := by
  simpa using (hA.1 ι L 0 D).2.2.2.2.1 (MvPolynomial.C c) (by simp)

theorem restrict_upper (hA : master_axioms) (i : ι) : (fun x => x i) ∈ W L ^ 1 := by
  simpa using (hA.1 ι L 0 1).2.2.2.2.1 (MvPolynomial.X i) (by simp)

theorem edge_point (hA : master_axioms) {γ : ℝ → ι → ℝ} {t : ℝ} (h : HasDerivAt γ (fun j => v j (γ t) / s (γ t)) t) (hg : theta_function_properties_trace_identities_and_valuation_bounds g) :
    HasDerivAt (fun t => g (γ t)) (dvd_map v g (γ t) / s (γ t)) t := by
  refine (((hg 1).differentiable (by simp) (γ t)).hasFDerivAt.comp_hasDerivAt t h).congr_deriv (Eq.symm ?_)
  rw [(hA.1 ι [] 0 0).2.2.2.2.2.1, div_eq_inv_mul, ← smul_eq_mul, ← map_smul]
  exact congrArg _ (funext fun j => (div_eq_inv_mul _ _).symm)

omit [DecidableEq ι] in
theorem pullback_fderiv {κ : Type} [Fintype κ] (e : ι → κ) (hg : theta_function_properties_trace_identities_and_valuation_bounds g) (x : κ → ℝ) : HasFDerivAt (pull e g)
    ((fderiv ℝ g (x ∘ e)).comp (ContinuousLinearMap.pi fun i => ContinuousLinearMap.proj (e i))) x :=
  ((hg 1).differentiable (by simp) (x ∘ e)).hasFDerivAt.comp x
    (ContinuousLinearMap.pi fun i => ContinuousLinearMap.proj (R := ℝ) (φ := fun _ => ℝ) (e i)).hasFDerivAt

noncomputable def rational_num_bound (v : ι → bracket_structure ι) (s g : bracket_structure ι) : ℕ → bracket_structure ι
  | 0 => g
  | i + 1 => s * dvd_map v (rational_num_bound v s g i) - (2 * i : ℝ) • (rational_num_bound v s g i * dvd_map v s)

noncomputable def conjugate_tau {μ : Type} (v : ι → bracket_structure ι) (s : bracket_structure ι) (G : μ → bracket_structure ι) (ε : μ → Bool) (R : ℝ) (n : ℕ) :
    Option (Fin 3 × μ) → bracket_structure ι
  | none => (fun _ => R : bracket_structure ι) - ∑ i, (fun x => x i : bracket_structure ι) ^ 2
  | some (k, l) => ![(fun _ => 1 : bracket_structure ι) - G l ^ 2, (4 : ℝ) • s ^ 2 - dvd_map v (G l) ^ 2,
      (if ε l then 1 else -1 : ℝ) • rational_num_bound v s (G l) n + s ^ (2 * n)] k

theorem pointwise_algebraic_independence_and_height_bound (hA : master_axioms) (hL : taylor_remainder_bound_zero_count_main) {μ : Type} {G : μ → bracket_structure ι} {ε : μ → Bool} {R ρ η a b : ℝ} {κ : ℕ} {j : μ}
    (hs : s = dvd_map v (G j)) (submatrix_2 : theta_function_properties_trace_identities_and_valuation_bounds s) (hN : ∀ l i, theta_function_properties_trace_identities_and_valuation_bounds (rational_num_bound v s (G l) i)) (r2 : ρ ≤ 1 / 2) {Λ : Finset ℝ}
    (hΛ : ∀ l ≤ 1, ∃ p_adic_prime_nonzero ∈ Λ, p_adic_prime_nonzero = 0 ∧ l ≤ ρ ^ (κ + 1) ∨ (0 < p_adic_prime_nonzero ∧ l ≤ p_adic_prime_nonzero * (1 + ρ)) ∧ p_adic_prime_nonzero ≤ l) {γ : ℝ → ι → ℝ}
    (ha : a < 0) (hb : 0 < b) (tr : structure_morphism_data v s γ a b) (hη : 0 < η)
    (h1 : ∀ t ∈ Ioo a b, ∀ k, η < conjugate_tau v s G ε R (κ + 2) k (γ t)) :
    ∃ σ ∈ ({1, -1} : Finset ℝ), ∃ p_adic_prime_nonzero ∈ Λ, ∃ (u t θ : ℝ), (u = a ∨ u = b) ∧ 0 ≤ p_adic_prime_nonzero ∧ |θ| ≤ 1 ∧ s (γ t) ≠ 0 ∧
      G j (γ t) - G j (γ u) + σ * p_adic_prime_nonzero = 0 ∧ (∀ g, theta_function_properties_trace_identities_and_valuation_bounds g → dvd_map v g = 0 → g (γ u) = g (γ 0) ∧ g (γ t) = g (γ 0)) ∧
      ∀ l, (∀ i ≤ κ, |rational_num_bound v s (G l) i (γ t) / s (γ t) ^ (2 * i)| * p_adic_prime_nonzero ^ i ≤ 2 ^ (κ + 5) ^ 2) ∧
        |G l (γ 0) - ∑ i ∈ Finset.range (κ + 1), rational_num_bound v s (G l) i (γ t) / s (γ t) ^ (2 * i) * (θ * p_adic_prime_nonzero) ^ i /
          i.factorial| ≤ 2 ^ (κ + 5) ^ 2 * ρ ^ (κ + 1) := by
  obtain ⟨σ, l, s1, s2, cancellation_mod_three, l1, choice_q_H_pi_bound, m_divisible_by_three⟩ : ∃ σ l : ℝ, σ ∈ ({1, -1} : Finset ℝ) ∧ |σ| = 1 ∧ (σ * l = a ∨ σ * l = b) ∧
      0 < l ∧ a ≤ -l ∧ l ≤ b := (le_total b (-a)).elim (fun h => ⟨1, b, by simp, by simp, by simp, hb, by linarith,
        le_rfl⟩) fun h => ⟨-1, -a, by simp, by simp, by simp, by linarith, by simp, h⟩
  have tr := fun t ht => tr t (Icc_subset_Icc choice_q_H_pi_bound m_divisible_by_three ht)
  have h1 := fun t ht k => hη.trans (h1 t (Ioo_subset_Ioo choice_q_H_pi_bound m_divisible_by_three ht) k)
  have index_three : ∀ m, ∀ t ∈ Ioo (-l) l, |G m (γ t)| < 1 := fun m t ht => by simpa [conjugate_tau] using h1 t ht (some (0, m))
  have lin : ∀ t, |t| ≤ l → G j (γ t) = G j (γ 0) + t := fun t ht => by
    have := mean_value_inequality_bound (M := 0) (fun t ht => (edge_point hA (tr t ht).2 (hN j 0)).sub (hasDerivAt_id t)) (fun t ht => by
      simp [rational_num_bound, ← hs, (tr t (Ioo_subset_Icc_self ht)).1]) ht
    simp only [zero_mul, abs_nonpos_iff, Pi.sub_apply, rational_num_bound, id] at this
    linarith
  have choice_cp_log_q_bound : l ≤ 1 := not_lt.1 fun h => by
    linarith [lin 1 (by simpa using h.le), lin (-1) (by simpa using h.le), abs_lt.1 (index_three j 1 ⟨by linarith, h⟩),
      abs_lt.1 (index_three j (-1) ⟨by linarith, by linarith⟩)]
  obtain ⟨p_adic_prime_nonzero, m1, double_poly_map⟩ := hΛ l choice_cp_log_q_bound
  have ad_J_is_idempotent_cubed : 0 ≤ p_adic_prime_nonzero ∧ p_adic_prime_nonzero ≤ l := double_poly_map.elim (fun h => ⟨h.1.ge, h.1.trans_le l1.le⟩) fun h => ⟨h.1.1.le, h.2⟩
  have t1 : |σ * (l - p_adic_prime_nonzero)| = l - p_adic_prime_nonzero := by rw [abs_mul, s2, one_mul, abs_of_nonneg (sub_nonneg.2 ad_J_is_idempotent_cubed.2)]
  have t2 : |σ * (l - p_adic_prime_nonzero)| ≤ l := by linarith
  have sum_bounded_by_next_growth : |σ * l| ≤ l := by rw [abs_mul, s2, one_mul, abs_of_pos l1]
  refine ⟨σ, s1, p_adic_prime_nonzero, m1, σ * l, σ * (l - p_adic_prime_nonzero), -(σ * (l - p_adic_prime_nonzero)) / p_adic_prime_nonzero, cancellation_mod_three, ad_J_is_idempotent_cubed.1, ?_, (tr _ (abs_le.1 t2)).1,
    by rw [lin _ t2, lin _ sum_bounded_by_next_growth]; ring, fun g g1 g2 => ?_, fun m => ?_⟩
  · rcases double_poly_map with ⟨rfl, -⟩ | ⟨⟨h, h'⟩, -⟩
    · simp
    · rw [abs_div, abs_neg, t1, abs_of_pos h, div_le_one h]; nlinarith
  · have := fun t => mean_value_inequality_bound (t := t) (M := 0) (fun t ht => edge_point hA (tr t ht).2 g1) fun t _ => by simp [g2]
    simp only [zero_mul, abs_nonpos_iff, sub_eq_zero] at this
    exact ⟨(this _ sum_bounded_by_next_growth).symm, (this _ t2).symm⟩
  have sp := fun t (ht : t ∈ Ioo (-l) l) => (tr t (Ioo_subset_Icc_self ht)).1
  have := unit_avoidance_subset hL (φ := fun i t => rational_num_bound v s (G m) i (γ t) / s (γ t) ^ (2 * i)) l1 choice_cp_log_q_bound r2 (fun i t ht => by
      have s0 := (tr t ht).1
      refine ((edge_point hA (tr t ht).2 (hN m i)).div ((edge_point hA (tr t ht).2 submatrix_2).pow (2 * i))
        (pow_ne_zero _ s0)).congr_deriv ?_
      rcases i with _ | i <;> simp [rational_num_bound.eq_2 v s (G m) (_ + 1), rational_num_bound.eq_2 v s (G m) 0, mul_add] <;> field_simp
      ring)
    (fun t ht => by simpa [rational_num_bound] using (index_three m t ht).le) (fun t ht => by
      have h2 : dvd_map v (G m) (γ t) ^ 2 < 4 * s (γ t) ^ 2 := by simpa [conjugate_tau] using h1 t ht (some (1, m))
      have h3 := sp t ht
      rw [show rational_num_bound v s (G m) 1 (γ t) / s (γ t) ^ (2 * 1) = dvd_map v (G m) (γ t) / s (γ t) by simp [rational_num_bound]; field_simp]
      exact abs_le_of_sq_le_sq (by rw [div_pow, div_le_iff₀ (by positivity)]; linarith) zero_le_two) (by
      have h2 := fun t ht => h1 t ht (some (2, m))
      have h3 := fun t ht => (even_two_mul (κ + 2)).pow_pos (sp t ht)
      cases e : ε m <;> simp only [conjugate_tau, e] at h2
      · exact .inr fun t ht => (div_le_one (h3 t ht)).2 (by simpa using (h2 t ht).le)
      · exact .inl fun t ht => (le_div_iff₀ (h3 t ht)).2 (by simpa [neg_le_iff_add_nonneg] using (h2 t ht).le))
    t1 (double_poly_map.imp_right And.left)
  simpa only [rational_num_bound, mul_zero, pow_zero, div_one] using this

theorem sequence_selector_def (hA : master_axioms) {S : ℕ} (hS : 16 ≤ S) {m κ : ℕ} (hm : m ≤ S) (hκ : κ < S) :
    (m + 1) * 2 ^ (m + 1) * (2 * ((3 * (m + 1) + 1) * (3 * (κ + 1)))) ≤ iterated_power_tower_bounded_height_finiteness 2 S ∧
      (κ + 1) * (2 * 2 ^ (κ + 5) ^ 2) ≤ iterated_power_tower_bounded_height_finiteness 2 S ∧ 16 * S ^ 3 ≤ 2 ^ S := by
  have h1 := (hA.2.2 0 0 S 0).2.2 hS
  have h2 : S < 2 ^ S := Nat.lt_two_pow_self
  have h3 : 16 * S ^ 3 ≤ 2 ^ S := ((Nat.mul_le_mul_right _ hS).trans_eq (by ring)).trans h1
  have h4 : 16 * S ^ 2 ≤ S ^ 3 := (Nat.mul_le_mul_right _ hS).trans_eq (by ring)
  refine ⟨le_trans ?_ ((hA.2.2 0 0 (2 ^ S) 0).2.2 (by omega)), ?_, h3⟩
  · calc _ ≤ 2 ^ S * 2 ^ (S + S) * 2 ^ S := by
          gcongr
          exacts [by omega, by omega, le_trans (Nat.mul_le_mul_left _ (Nat.mul_le_mul
            (show _ ≤ 4 * S by omega) (show _ ≤ 3 * S by omega))) (by nlinarith)]
      _ = _ := by ring
  · refine (Nat.mul_le_mul_right _ (show κ + 1 ≤ 2 ^ S by omega)).trans ?_
    rw [← pow_succ', ← pow_add]
    exact Nat.pow_le_pow_right two_pos (show _ ≤ 2 ^ S by nlinarith)

end matrix_reduction_relation

open matrix_reduction_relation in
theorem non_splitting_from_weighted_sum : master_axioms → flow_uniqueness_and_extension → taylor_remainder_bound_zero_count_main → one_step_reduction := by
  classical
  intro hA hE hL c K ι A μ _ _ _ S κ ρ L H valid_params_probabilistic_independence_bounds F pt P ⟨ok, hH, hP⟩ ⟨m1, hF, double_poly_map⟩ ⟨a, ha⟩ hκ r1 r2 ne
  obtain ⟨hS, hι, partial_in_weierstrass, -, term_iyyhuq, -⟩ := K.out ok
  obtain ⟨integer_matrix_one, total_scale, power_p_minus_one_in_closure⟩ := sequence_selector_def hA hS m1 hκ
  have four_vector_interleave : 16 * S ^ 2 ≤ S ^ 3 := (Nat.mul_le_mul_right _ hS).trans_eq (by ring)
  have convexity_bound : 16 * S ≤ S ^ 2 := (Nat.mul_le_mul_right _ hS).trans_eq (by ring)
  have value_preservation : ∀ i ≤ κ + 2, (i + 1) * (7 * S ^ 2) ≤ 8 * S ^ 3 := fun i hi =>
    (Nat.mul_le_mul_right _ (show i + 1 ≤ S + 2 by omega)).trans (by nlinarith)
  have submatrix_2 := fun D => ((hA.1 ι L S D).2.2.2.2.2.2.2 partial_in_weierstrass).1
  have dq := (hA.1 ι L 0 0).2.2.2.2.2.1
  obtain ⟨v, v1, v2, v3⟩ := ((hA.1 ι L S S).2.2.2.2.2.2.2 partial_in_weierstrass).2 H a fun i _ => hH i
  have good_dim : ∀ {D f}, f ∈ W L ^ D → dvd_map v f ∈ W L ^ (D + 3 * S ^ 2) := fun h => sum_mem fun j _ =>
    mono hA (mul (v1 j) ((submatrix_2 _ _ h).2 j)) (by nlinarith)
  obtain ⟨M, hM⟩ := (P.image fun p => |H a (pt p)|).bddAbove
  obtain ⟨R, hR⟩ := (P.image fun p => ∑ i, pt p i ^ 2).bddAbove
  obtain ⟨G, g1, g2, eta2_over_eta3_cubed, analytic_zeta_polynomial_dependence_result⟩ : ∃ G : Option μ → bracket_structure ι, (∀ l, G (some l) = F l) ∧ (∀ l, G l ∈ W L ^ S) ∧
      (∀ p ∈ P, ∀ l, |G l (pt p)| < 1) ∧ ∀ p ∈ P, dvd_map v (G none) (pt p) ≠ 0 := by
    have M0 : 0 < |M| + 1 := by positivity
    refine ⟨fun o => o.elim ((|M| + 1)⁻¹ • H a) F, fun _ => rfl, Option.forall.2 ⟨Submodule.smul_mem _ _ (hH a), hF⟩,
      fun p hp => Option.forall.2 ⟨?_, double_poly_map p hp⟩, fun p hp => ?_⟩
    · show |(_ * _ : ℝ)| < 1
      rw [abs_mul, abs_of_pos (inv_pos.2 M0), inv_mul_lt_one₀ M0]
      linarith [hM (Finset.mem_image_of_mem _ hp), le_abs_self M]
    · have := (v3 (H a) _).1 ((Function.update_eq_self a H).symm ▸ (hP p hp).2)
      rw [dq] at this ⊢
      simpa [fderiv_const_smul_field, M0.ne'] using this
  obtain ⟨⟨j, ε⟩, -, poly_q, ⟨p1, p2⟩, two_pow_le_ack_three⟩ := hA.2.1 A (Option μ × (Option μ → Bool)) P Finset.univ (fun p b => ∀ l,
    |dvd_map v (G l) (pt p)| ≤ |dvd_map v (G b.1) (pt p)| ∧ 0 ≤ (if b.2 l then 1 else -1 : ℝ) * rational_num_bound v (dvd_map v (G b.1)) (G l) (κ + 2)
      (pt p)) (fun p _ => (Finite.exists_max fun l => |dvd_map v (G l) (pt p)|).elim fun j hj => ⟨(j, fun l => decide
        (0 ≤ rational_num_bound v (dvd_map v (G j)) (G l) (κ + 2) (pt p))), Finset.mem_univ _, fun l => ⟨hj l, by
          split_ifs with h <;> simp only [decide_eq_true_eq, not_le] at h <;> linarith⟩⟩) ne
  obtain ⟨s, hs⟩ : ∃ s, s = dvd_map v (G j) := ⟨_, rfl⟩
  simp only [← hs] at two_pow_le_ack_three
  have s1 : s ∈ W L ^ (S + 3 * S ^ 2) := hs ▸ good_dim (g2 j)
  have n1 : ∀ l i, rational_num_bound v s (G l) i ∈ W L ^ ((i + 1) * (7 * S ^ 2)) := fun l i => by
    induction i with
    | zero => exact mono hA (g2 l) (by omega)
    | succ i ih =>
      exact sub_mem (mono hA (mul s1 (good_dim ih)) (by rw [add_one_mul (i + 1)]; omega))
        (Submodule.smul_mem _ _ (mono hA (mul ih (good_dim s1)) (by rw [add_one_mul (i + 1)]; omega)))
  have bound_iterated : ∀ k, conjugate_tau v s G ε (R + 1) (κ + 2) k ∈ W L ^ 2 ^ S := by
    rintro (_ | ⟨k, l⟩)
    · exact sub_mem (ring_hom_agreement_on_vanishing_elements hA _) (sum_mem fun i _ => mono hA (nat_poly_bound_growth_bound_predicates (restrict_upper hA i) 2) (by omega))
    fin_cases k
    exacts [sub_mem (ring_hom_agreement_on_vanishing_elements hA _) (mono hA (nat_poly_bound_growth_bound_predicates (g2 l) 2) (by omega)), sub_mem (Submodule.smul_mem _ _ (mono hA (nat_poly_bound_growth_bound_predicates s1 2)
      (by omega))) (mono hA (nat_poly_bound_growth_bound_predicates (good_dim (g2 l)) 2) (by omega)), add_mem (Submodule.smul_mem _ _ (mono hA (n1 l _)
        ((value_preservation _ le_rfl).trans (by omega)))) (mono hA (nat_poly_bound_growth_bound_predicates s1 _) ((Nat.mul_le_mul (show _ ≤ 4 * S ^ 2 by omega)
          (show _ ≤ 4 * S by omega)).trans (le_trans (le_of_eq (by ring)) power_p_minus_one_in_closure)))]
  obtain ⟨η, e0, e1⟩ := (hE ι v fun j => (submatrix_2 _ _ (v1 j)).1).2 _ _ (G j) (poly_q.image pt) (fun k => (submatrix_2 _ _ (bound_iterated k)).1)
    (submatrix_2 _ _ (g2 j)).1 (isBounded_iff_forall_norm_le.2 ⟨|R| + 2, fun x hx => (pi_norm_le_iff_of_nonneg
      (by positivity)).2 fun i => by
        have h1 : ∑ i, x i ^ 2 < R + 1 := by simpa [conjugate_tau] using hx none
        have h2 := Finset.single_le_sum (fun i _ => sq_nonneg (x i)) (Finset.mem_univ i)
        exact abs_le.2 ⟨by nlinarith [le_abs_self R], by nlinarith [le_abs_self R]⟩⟩)
    (fun x hx e => by simpa [conjugate_tau, hs, e] using hx (some (1, j))) (Finset.forall_mem_image.2 fun p hp => by
      have h1 := abs_pos.1 ((abs_pos.2 (analytic_zeta_polynomial_dependence_result p (p1 hp))).trans_le (two_pow_le_ack_three p hp none).1)
      rintro (_ | ⟨k, l⟩)
      · simpa [conjugate_tau] using (hR (Finset.mem_image_of_mem _ (p1 hp))).trans_lt (lt_add_one R)
      fin_cases k
      · simpa [conjugate_tau] using eta2_over_eta3_cubed p (p1 hp) l
      · have := sq_le_sq.2 (two_pow_le_ack_three p hp l).1
        show 0 < 4 * s (pt p) ^ 2 - dvd_map v (G l) (pt p) ^ 2
        linarith [sq_pos_of_ne_zero h1]
      · exact add_pos_of_nonneg_of_pos (two_pow_le_ack_three p hp l).2 ((even_two_mul _).pow_pos h1))
  obtain ⟨Λ, l1, choice_q_H_pi_bound⟩ := scaled_product_sum r1 (by linarith) κ.succ_pos
  obtain ⟨⟨σ, k, p_adic_prime_nonzero⟩, -, lie_adjoint_and_bilinear_forms, ⟨q_bracket_bound, pm_identity⟩, ev_negation_identity⟩ := hA.2.1 A (ℝ × Option (Fin 3 × Option μ) × ℝ) poly_q
    ({1, -1} ×ˢ Finset.univ ×ˢ Λ) (fun p b => ∃ (x y : ι → ℝ) (θ : ℝ), conjugate_tau v s G ε (R + 1) (κ + 2) b.2.1 x = η ∧
      dvd_map v (conjugate_tau v s G ε (R + 1) (κ + 2) b.2.1) x ≠ 0 ∧ 0 ≤ b.2.2 ∧ |θ| ≤ 1 ∧ s y ≠ 0 ∧
      G j y - G j x + b.1 * b.2.2 = 0 ∧ (∀ g, theta_function_properties_trace_identities_and_valuation_bounds g → dvd_map v g = 0 → g x = g (pt p) ∧ g y = g (pt p)) ∧
      ∀ l, (∀ i ≤ κ, |rational_num_bound v s (G l) i y / s y ^ (2 * i)| * b.2.2 ^ i ≤ 2 ^ (κ + 5) ^ 2) ∧
        |G l (pt p) - ∑ i ∈ Finset.range (κ + 1), rational_num_bound v s (G l) i y / s y ^ (2 * i) * (θ * b.2.2) ^ i /
          i.factorial| ≤ 2 ^ (κ + 5) ^ 2 * ρ ^ (κ + 1)) (fun p hp => by
      obtain ⟨γ, a, b, c1, c2, abs_le_one_cases, main_result_step_three, linear_bound_coefficient, main_result_final⟩ := e1 _ (Finset.mem_image_of_mem _ hp)
      obtain ⟨σ, d1, p_adic_prime_nonzero, d2, u, t, θ, d3, D4_vec_mul_injective⟩ := pointwise_algebraic_independence_and_height_bound hA hL hs (submatrix_2 _ _ s1).1 (fun l i => (submatrix_2 _ _ (n1 l i)).1) r2 choice_q_H_pi_bound
        c1 c2 (hs ▸ main_result_step_three) e0 linear_bound_coefficient
      obtain ⟨k, complex_sum_bounded_by, derivation_six_is_zero⟩ := main_result_final u d3
      exact ⟨(σ, k, p_adic_prime_nonzero), by simpa [d2] using d1, γ u, γ t, θ, complex_sum_bounded_by, derivation_six_is_zero, abs_le_one_cases ▸ D4_vec_mul_injective⟩) (Finset.nonempty_iff_ne_empty.2
        fun e => by simp [e, ne.ne_empty] at p2)
  choose! x y θ x1 c0_prime_bound n0_times_c0_cubed_bound delta_le_v0_times_two_pow_T n_is_positive_choice_cardinality_bounds n_le_T_choice_cardinality_bounds_3 bound_256C_h_le_C0_v0_2T bound_512C_sq_le_C0 using ev_negation_identity
  have k_leq_R_bound := sub_mem (bound_iterated k) (ring_hom_agreement_on_vanishing_elements hA η)
  dsimp only at x1 c0_prime_bound n0_times_c0_cubed_bound n_le_T_choice_cardinality_bounds_3 bound_512C_sq_le_C0
  generalize conjugate_tau v s G ε (R + 1) (κ + 2) k = h at x1 c0_prime_bound k_leq_R_bound
  have up : ∀ f ∈ W L ^ 2 ^ S, ∀ i, Function.update H a f i ∈ W L ^ 2 ^ S := fun f hf =>
    (Function.forall_update_iff H fun _ g => g ∈ W L ^ 2 ^ S).2 ⟨hf, fun i _ => mono hA (hH i) (by omega)⟩
  have u0 := up _ k_leq_R_bound
  have u1 := up _ (mono hA (g2 j) (by omega))
  have w := fun D => (hA.1 (Option (ι ⊕ ι)) (L.map (pull (some ∘ .inl))) 0 D).2.1 (L.map (pull (some ∘ .inr)))
  have w_is_grade_zero := fun D f hf => (w D).1 ((hA.1 ι L 0 D).2.2.1 _ _ f hf)
  have w_of_EE_identity := fun D f hf => (w D).2 ((hA.1 ι L 0 D).2.2.1 _ _ f hf)
  have C0 : (0 : ℝ) < 2 ^ (κ + 5) ^ 2 := by positivity
  have C1 : (κ + 1 : ℝ) * (2 * 2 ^ (κ + 5) ^ 2) ≤ iterated_power_tower_bounded_height_finiteness 2 S := by exact_mod_cast total_scale
  generalize (2 : ℝ) ^ (κ + 5) ^ 2 = C at bound_512C_sq_le_C0 C0 C1
  refine ⟨_, fun o => o.elim ((fun z => z none) * pull (some ∘ .inr) s - fun _ => 1) (Sum.elim
      (fun i => pull (some ∘ .inl) (Function.update H a (h - fun _ => η) i)) fun i => pull (some ∘ .inr)
        (Function.update H a (G j) i) - pull (some ∘ .inl) (Function.update H a (G j) i) +
          fun _ => if i = a then σ * p_adic_prime_nonzero else 0), (valid_params_probabilistic_independence_bounds.erase a).image (some ∘ .inl),
    fun q => (p_adic_prime_nonzero ^ (q.1 : ℕ) / (2 * C)) • (pull (some ∘ .inr) (rational_num_bound v s (F q.2) q.1) * (fun z => z none) ^ (2 * (q.1 : ℕ))),
    fun p o => o.elim (s (y p))⁻¹ (Sum.elim (x p) (y p)), lie_adjoint_and_bilinear_forms, ⟨q_bracket_bound.trans p1, p2.trans ((mul_le_mul_of_nonneg_left pm_identity
      (by positivity)).trans ((mul_assoc _ _ _).ge.trans (mul_le_mul_of_nonneg_right ?_ (by positivity))))⟩,
    ⟨(K.out term_iyyhuq).2.2.2.1 _ (by omega), ?_, fun p hp => ⟨?_, fun ξ hξ => ?_⟩⟩, ⟨?_, fun q => Submodule.smul_mem _ _
      (mono hA (mul (w_of_EE_identity _ _ (g1 q.2 ▸ n1 _ _)) (nat_poly_bound_growth_bound_predicates (restrict_upper hA none) _)) (by have := value_preservation q.1 (by omega); omega)),
      fun p hp q => ?_⟩, ?_, fun p hp => ⟨fun i => 2 * C * θ p ^ (i : ℕ) / (i : ℕ).factorial, ?_, fun l => ?_⟩⟩
  · refine le_trans ?_ (div_le_div_of_nonneg_right (Nat.cast_le.2 integer_matrix_one) (by positivity))
    have : (({1, -1} : Finset ℝ).card : ℝ) ≤ 2 := by exact_mod_cast Finset.card_le_two
    simp only [Finset.card_univ, Finset.card_product, Fintype.card_prod, Fintype.card_option, Fintype.card_fun,
      Fintype.card_bool, Fintype.card_fin, Nat.cast_mul, mul_div_assoc, Nat.cast_ofNat] at l1 ⊢
    gcongr
  · rintro (_ | i | i)
    exacts [sub_mem (mono hA (mul (restrict_upper hA none) (w_of_EE_identity _ _ s1)) (by omega)) (ring_hom_agreement_on_vanishing_elements hA _), w_is_grade_zero _ _ (u0 i),
      add_mem (sub_mem (w_of_EE_identity _ _ (u1 i)) (w_is_grade_zero _ _ (u1 i))) (ring_hom_agreement_on_vanishing_elements hA _)]
  · rintro (_ | i | i) hi
    · exact sub_eq_zero.2 (inv_mul_cancel₀ (n_is_positive_choice_cardinality_bounds p hp))
    · show Function.update H a _ i (x p) = 0
      by_cases e : i = a
      · simp [e, x1 p hp]
      · rw [Function.update_of_ne e, (bound_256C_h_le_C0_v0_2T p hp _ (submatrix_2 _ _ (hH i)).1 (v2 i e)).1]
        exact (hP p (p1 (q_bracket_bound hp))).1 i fun m => hi (Finset.mem_image_of_mem _ (Finset.mem_erase.2 ⟨e, m⟩))
    · show Function.update H a _ i (y p) - Function.update H a _ i (x p) + _ = 0
      by_cases e : i = a
      · simpa [e] using n_le_T_choice_cardinality_bounds_3 p hp
      · simp [e, bound_256C_h_le_C0_v0_2T p hp _ (submatrix_2 _ _ (hH i)).1 (v2 i e)]
  · have f_i_nonzero : (fun i => ξ (some (.inl i))) = 0 := (v3 (h - fun _ => η) (x p)).2 (by
      have := c0_prime_bound p hp
      rwa [dq, ← fderiv_sub_const η, ← dq] at this) _ fun i =>
        (congrArg (· ξ) (pullback_fderiv _ (submatrix_2 _ _ (u0 i)).1 _).fderiv).symm.trans (hξ (some (.inl i)))
    have f1 : (fun i => ξ (some (.inr i))) = 0 := (v3 (G j) (y p)).2 (hs ▸ n_is_positive_choice_cardinality_bounds p hp) _ fun i => by
      have : fderiv ℝ _ (y p) (fun i => ξ (some (.inr i))) - fderiv ℝ _ (x p) (fun i => ξ (some (.inl i))) = (0 : ℝ) :=
        (congrArg (· ξ) (((pullback_fderiv _ (submatrix_2 _ _ (u1 i)).1 _).sub (pullback_fderiv _ (submatrix_2 _ _ (u1 i)).1 _)).add_const
          _).fderiv).symm.trans (hξ (some (.inr i)))
      rwa [f_i_nonzero, map_zero, sub_zero] at this
    have f2 : (s (y p))⁻¹ * fderiv ℝ s (y p) (fun i => ξ (some (.inr i))) + s (y p) * ξ none = 0 :=
      (congrArg (· ξ) (((hasFDerivAt_apply none _).mul (pullback_fderiv _ (submatrix_2 _ _ s1).1 _)).sub_const (1 : ℝ)).fderiv).symm.trans
        (hξ none)
    funext o
    rcases o with _ | i | i
    exacts [by simpa [f1, n_is_positive_choice_cardinality_bounds p hp] using f2, congrFun f_i_nonzero i, congrFun f1 i]
  · rw [Fintype.card_prod, Fintype.card_fin]
    exact (Nat.mul_le_mul hκ m1).trans (by nlinarith)
  · have := (bound_512C_sq_le_C0 p hp (some q.2)).1 q.1 (by omega)
    show |_ * (rational_num_bound v s (F q.2) q.1 (y p) * (s (y p))⁻¹ ^ _)| < 1
    rw [abs_mul, abs_of_nonneg (div_nonneg (pow_nonneg (n0_times_c0_cubed_bound p hp) _) (by positivity)), inv_pow, ← div_eq_mul_inv,
      ← g1, div_mul_eq_mul_div, div_lt_one (by positivity)]
    linarith
  · rw [Finset.card_image_of_injective _ ((Option.some_injective _).comp Sum.inl_injective),
      Finset.card_erase_add_one ha]
  · refine (Finset.sum_le_card_nsmul _ _ (2 * C) fun i _ => ?_).trans (by simpa using C1)
    rw [abs_div, abs_mul, abs_pow, abs_of_pos (by positivity), Nat.abs_cast]
    exact (div_le_self (by positivity) (Nat.one_le_cast.2 (Nat.factorial_pos _))).trans
      (mul_le_of_le_one_right (by positivity) (pow_le_one₀ (abs_nonneg _) (delta_le_v0_times_two_pow_T p hp)))
  · refine le_trans (le_of_eq ?_) ((bound_512C_sq_le_C0 p hp (some l)).2.trans (mul_le_mul_of_nonneg_right
      (by nlinarith [κ.cast_nonneg (α := ℝ)]) (by positivity)))
    rw [Finset.sum_range, g1]
    refine congrArg (|_ - ·|) (Finset.sum_congr rfl fun i _ => ?_)
    show _ * (_ * (rational_num_bound v s (F l) i (y p) * (s (y p))⁻¹ ^ _)) = _
    rw [inv_pow, ← div_eq_mul_inv, mul_pow]
    field_simp

end zero_count_main
