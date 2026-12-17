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
  have integral_operator_analytic := (abs_nonneg t).trans ht
  rcases lt_trichotomy t 0 with a | rfl | a
  · simpa using key t 0 (abs_le.1 ht).1 a integral_operator_analytic
  · simp
  · simpa [abs_sub_comm] using key 0 t (by linarith) a (abs_le.1 ht).2

theorem implies_loc (hL : taylor_remainder_bound_zero_count_main) {κ : ℕ} {φ : ℕ → ℝ → ℝ} {l integral_operator_analytic t ρ : ℝ} (h0 : 0 < l) (h1 : l ≤ 1) (r2 : ρ ≤ 1 / 2)
    (hd : ∀ i, ∀ t ∈ Icc (-l) l, HasDerivAt (φ i) (φ (i + 1) t) t) (index_three : ∀ t ∈ Ioo (-l) l, |φ 0 t| ≤ 1)
    (box_power : ∀ t ∈ Ioo (-l) l, |φ 1 t| ≤ 2)
    (box_scalar_multiple : (∀ t ∈ Ioo (-l) l, -1 ≤ φ (κ + 2) t) ∨ ∀ t ∈ Ioo (-l) l, φ (κ + 2) t ≤ 1) (ht : |t| = l - integral_operator_analytic)
    (hl : integral_operator_analytic = 0 ∧ l ≤ ρ ^ (κ + 1) ∨ 0 < integral_operator_analytic ∧ l ≤ integral_operator_analytic * (1 + ρ)) :
    (∀ i ≤ κ, |φ i t| * integral_operator_analytic ^ i ≤ 2 ^ (κ + 5) ^ 2) ∧ |φ 0 0 - ∑ i ∈ Finset.range (κ + 1),
      φ i t * (-t / integral_operator_analytic * integral_operator_analytic) ^ i / i.factorial| ≤ 2 ^ (κ + 5) ^ 2 * ρ ^ (κ + 1) := by
  have c : (2 : ℝ) ^ 2 ≤ 2 ^ (κ + 5) ^ 2 := pow_le_pow_right₀ one_le_two
    (le_trans (by omega) (Nat.le_self_pow two_ne_zero _))
  have t0 := abs_nonneg t
  rcases hl with ⟨rfl, hl⟩ | ⟨a, hl⟩
  · have h2 := mean_value_inequality_bound (hd 0) box_power (ht.trans (sub_zero l)).le
    have h3 := index_three 0 ⟨by linarith, h0⟩
    refine ⟨fun i _ => ?_, ?_⟩
    · rcases i with _ | i
      · rw [abs_sub_comm] at h2
        linarith [abs_sub_abs_le_abs_sub (φ 0 t) (φ 0 0)]
      · simp
    · simpa [Finset.sum_range_succ'] using h2.trans (mul_le_mul (le_trans (by norm_num) c) (by linarith) t0
        (by positivity) : _ ≤ _ * ρ ^ (κ + 1))
  · obtain ⟨h2, h3⟩ := hL κ φ l h0 h1 (fun i t h => hd i t (Ioo_subset_Icc_self h)) index_three box_scalar_multiple t (by nlinarith)
    rw [div_mul_cancel₀ _ a.ne']
    refine ⟨fun i hi => le_trans (by gcongr; linarith) (h2 i (by omega)), h3.trans ?_⟩
    gcongr
    rw [div_le_iff₀ h0]
    nlinarith [le_of_mul_le_mul_left (show integral_operator_analytic * 0 ≤ integral_operator_analytic * ρ by linarith) a]

theorem exists_floor_interval {ρ : ℝ} (r1 : 0 < ρ) (r2 : ρ ≤ 1) {n : ℕ} (hn : 1 ≤ n) : ∃ Λ : Finset ℝ, (Λ.card : ℝ) ≤ 3 * n / ρ ^ 2 ∧
    ∀ l ≤ 1, ∃ integral_operator_analytic ∈ Λ, integral_operator_analytic = 0 ∧ l ≤ ρ ^ n ∨ (0 < integral_operator_analytic ∧ l ≤ integral_operator_analytic * (1 + ρ)) ∧ integral_operator_analytic ≤ l := by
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

variable {ι : Type} [Fintype ι] [DecidableEq ι] {L : List (expressible_with_equality_constraint ι)} {D E : ℕ} {f g s : expressible_with_equality_constraint ι} {v : ι → expressible_with_equality_constraint ι}

omit [Fintype ι] [DecidableEq ι] in
theorem mul (h : f ∈ W L ^ D) (h' : g ∈ W L ^ E) : f * g ∈ W L ^ (D + E) := pow_add (W L) D E ▸ Submodule.mul_mem_mul h h'

omit [Fintype ι] [DecidableEq ι] in
theorem power_sum_product_bound (h : f ∈ W L ^ D) (n : ℕ) : f ^ n ∈ W L ^ (D * n) := pow_mul (W L) D n ▸ Submodule.pow_mem_pow _ h n

theorem mono (hA : master_axioms) (h : f ∈ W L ^ D) (l : D ≤ E) : f ∈ W L ^ E := (hA.1 ι L 0 D).1 E l h

theorem const_nat_is_pred (hA : master_axioms) (c : ℝ) : (fun _ => c) ∈ W L ^ D := by
  simpa using (hA.1 ι L 0 D).2.2.2.2.1 (MvPolynomial.C c) (by simp)

theorem main_result_3_2 (hA : master_axioms) (i : ι) : (fun x => x i) ∈ W L ^ 1 := by
  simpa using (hA.1 ι L 0 1).2.2.2.2.1 (MvPolynomial.X i) (by simp)

theorem edge_point (hA : master_axioms) {γ : ℝ → ι → ℝ} {t : ℝ} (h : HasDerivAt γ (fun j => v j (γ t) / s (γ t)) t) (hg : cost_structure g) :
    HasDerivAt (fun t => g (γ t)) (adjugate_times_eval v g (γ t) / s (γ t)) t := by
  refine (((hg 1).differentiable (by simp) (γ t)).hasFDerivAt.comp_hasDerivAt t h).congr_deriv (Eq.symm ?_)
  rw [(hA.1 ι [] 0 0).2.2.2.2.2.1, div_eq_inv_mul, ← smul_eq_mul, ← map_smul]
  exact congrArg _ (funext fun j => (div_eq_inv_mul _ _).symm)

omit [DecidableEq ι] in
theorem pullback_fderiv {κ : Type} [Fintype κ] (e : ι → κ) (hg : cost_structure g) (x : κ → ℝ) : HasFDerivAt (pull e g)
    ((fderiv ℝ g (x ∘ e)).comp (ContinuousLinearMap.pi fun i => ContinuousLinearMap.proj (e i))) x :=
  ((hg 1).differentiable (by simp) (x ∘ e)).hasFDerivAt.comp x
    (ContinuousLinearMap.pi fun i => ContinuousLinearMap.proj (R := ℝ) (φ := fun _ => ℝ) (e i)).hasFDerivAt

noncomputable def le_of_le_default (v : ι → expressible_with_equality_constraint ι) (s g : expressible_with_equality_constraint ι) : ℕ → expressible_with_equality_constraint ι
  | 0 => g
  | i + 1 => s * adjugate_times_eval v (le_of_le_default v s g i) - (2 * i : ℝ) • (le_of_le_default v s g i * adjugate_times_eval v s)

noncomputable def d_minus {μ : Type} (v : ι → expressible_with_equality_constraint ι) (s : expressible_with_equality_constraint ι) (G : μ → expressible_with_equality_constraint ι) (ε : μ → Bool) (R : ℝ) (n : ℕ) :
    Option (Fin 3 × μ) → expressible_with_equality_constraint ι
  | none => (fun _ => R : expressible_with_equality_constraint ι) - ∑ i, (fun x => x i : expressible_with_equality_constraint ι) ^ 2
  | some (k, l) => ![(fun _ => 1 : expressible_with_equality_constraint ι) - G l ^ 2, (4 : ℝ) • s ^ 2 - adjugate_times_eval v (G l) ^ 2,
      (if ε l then 1 else -1 : ℝ) • le_of_le_default v s (G l) n + s ^ (2 * n)] k

theorem evaluation_2 (hA : master_axioms) (hL : taylor_remainder_bound_zero_count_main) {μ : Type} {G : μ → expressible_with_equality_constraint ι} {ε : μ → Bool} {R ρ η a b : ℝ} {κ : ℕ} {j : μ}
    (hs : s = adjugate_times_eval v (G j)) (sum_is_type_fn : cost_structure s) (hN : ∀ l i, cost_structure (le_of_le_default v s (G l) i)) (r2 : ρ ≤ 1 / 2) {Λ : Finset ℝ}
    (hΛ : ∀ l ≤ 1, ∃ integral_operator_analytic ∈ Λ, integral_operator_analytic = 0 ∧ l ≤ ρ ^ (κ + 1) ∨ (0 < integral_operator_analytic ∧ l ≤ integral_operator_analytic * (1 + ρ)) ∧ integral_operator_analytic ≤ l) {γ : ℝ → ι → ℝ}
    (ha : a < 0) (hb : 0 < b) (tr : periodicity_data_structure v s γ a b) (hη : 0 < η)
    (h1 : ∀ t ∈ Ioo a b, ∀ k, η < d_minus v s G ε R (κ + 2) k (γ t)) :
    ∃ σ ∈ ({1, -1} : Finset ℝ), ∃ integral_operator_analytic ∈ Λ, ∃ (u t θ : ℝ), (u = a ∨ u = b) ∧ 0 ≤ integral_operator_analytic ∧ |θ| ≤ 1 ∧ s (γ t) ≠ 0 ∧
      G j (γ t) - G j (γ u) + σ * integral_operator_analytic = 0 ∧ (∀ g, cost_structure g → adjugate_times_eval v g = 0 → g (γ u) = g (γ 0) ∧ g (γ t) = g (γ 0)) ∧
      ∀ l, (∀ i ≤ κ, |le_of_le_default v s (G l) i (γ t) / s (γ t) ^ (2 * i)| * integral_operator_analytic ^ i ≤ 2 ^ (κ + 5) ^ 2) ∧
        |G l (γ 0) - ∑ i ∈ Finset.range (κ + 1), le_of_le_default v s (G l) i (γ t) / s (γ t) ^ (2 * i) * (θ * integral_operator_analytic) ^ i /
          i.factorial| ≤ 2 ^ (κ + 5) ^ 2 * ρ ^ (κ + 1) := by
  obtain ⟨σ, l, s1, s2, main_theorem_chain_2_main_implication_chains, l1, sum_type_cardinality_bound, H1_pi_plus_terms_le_exp_T⟩ : ∃ σ l : ℝ, σ ∈ ({1, -1} : Finset ℝ) ∧ |σ| = 1 ∧ (σ * l = a ∨ σ * l = b) ∧
      0 < l ∧ a ≤ -l ∧ l ≤ b := (le_total b (-a)).elim (fun h => ⟨1, b, by simp, by simp, by simp, hb, by linarith,
        le_rfl⟩) fun h => ⟨-1, -a, by simp, by simp, by simp, by linarith, by simp, h⟩
  have tr := fun t ht => tr t (Icc_subset_Icc sum_type_cardinality_bound H1_pi_plus_terms_le_exp_T ht)
  have h1 := fun t ht k => hη.trans (h1 t (Ioo_subset_Ioo sum_type_cardinality_bound H1_pi_plus_terms_le_exp_T ht) k)
  have index_three : ∀ m, ∀ t ∈ Ioo (-l) l, |G m (γ t)| < 1 := fun m t ht => by simpa [d_minus] using h1 t ht (some (0, m))
  have lin : ∀ t, |t| ≤ l → G j (γ t) = G j (γ 0) + t := fun t ht => by
    have := mean_value_inequality_bound (M := 0) (fun t ht => (edge_point hA (tr t ht).2 (hN j 0)).sub (hasDerivAt_id t)) (fun t ht => by
      simp [le_of_le_default, ← hs, (tr t (Ioo_subset_Icc_self ht)).1]) ht
    simp only [zero_mul, abs_nonpos_iff, Pi.sub_apply, le_of_le_default, id] at this
    linarith
  have cp_log_q_times_H1_pi_le_q_times : l ≤ 1 := not_lt.1 fun h => by
    linarith [lin 1 (by simpa using h.le), lin (-1) (by simpa using h.le), abs_lt.1 (index_three j 1 ⟨by linarith, h⟩),
      abs_lt.1 (index_three j (-1) ⟨by linarith, by linarith⟩)]
  obtain ⟨integral_operator_analytic, m1, rho_inv_mul_eq_one⟩ := hΛ l cp_log_q_times_H1_pi_le_q_times
  have implication_chain_14 : 0 ≤ integral_operator_analytic ∧ integral_operator_analytic ≤ l := rho_inv_mul_eq_one.elim (fun h => ⟨h.1.ge, h.1.trans_le l1.le⟩) fun h => ⟨h.1.1.le, h.2⟩
  have t1 : |σ * (l - integral_operator_analytic)| = l - integral_operator_analytic := by rw [abs_mul, s2, one_mul, abs_of_nonneg (sub_nonneg.2 implication_chain_14.2)]
  have t2 : |σ * (l - integral_operator_analytic)| ≤ l := by linarith
  have bound_on_bind_one_pow_height_bound_parameters : |σ * l| ≤ l := by rw [abs_mul, s2, one_mul, abs_of_pos l1]
  refine ⟨σ, s1, integral_operator_analytic, m1, σ * l, σ * (l - integral_operator_analytic), -(σ * (l - integral_operator_analytic)) / integral_operator_analytic, main_theorem_chain_2_main_implication_chains, implication_chain_14.1, ?_, (tr _ (abs_le.1 t2)).1,
    by rw [lin _ t2, lin _ bound_on_bind_one_pow_height_bound_parameters]; ring, fun g g1 g2 => ?_, fun m => ?_⟩
  · rcases rho_inv_mul_eq_one with ⟨rfl, -⟩ | ⟨⟨h, h'⟩, -⟩
    · simp
    · rw [abs_div, abs_neg, t1, abs_of_pos h, div_le_one h]; nlinarith
  · have := fun t => mean_value_inequality_bound (t := t) (M := 0) (fun t ht => edge_point hA (tr t ht).2 g1) fun t _ => by simp [g2]
    simp only [zero_mul, abs_nonpos_iff, sub_eq_zero] at this
    exact ⟨(this _ bound_on_bind_one_pow_height_bound_parameters).symm, (this _ t2).symm⟩
  have sp := fun t (ht : t ∈ Ioo (-l) l) => (tr t (Ioo_subset_Icc_self ht)).1
  have := implies_loc hL (φ := fun i t => le_of_le_default v s (G m) i (γ t) / s (γ t) ^ (2 * i)) l1 cp_log_q_times_H1_pi_le_q_times r2 (fun i t ht => by
      have s0 := (tr t ht).1
      refine ((edge_point hA (tr t ht).2 (hN m i)).div ((edge_point hA (tr t ht).2 sum_is_type_fn).pow (2 * i))
        (pow_ne_zero _ s0)).congr_deriv ?_
      rcases i with _ | i <;> simp [le_of_le_default.eq_2 v s (G m) (_ + 1), le_of_le_default.eq_2 v s (G m) 0, mul_add] <;> field_simp
      ring)
    (fun t ht => by simpa [le_of_le_default] using (index_three m t ht).le) (fun t ht => by
      have h2 : adjugate_times_eval v (G m) (γ t) ^ 2 < 4 * s (γ t) ^ 2 := by simpa [d_minus] using h1 t ht (some (1, m))
      have h3 := sp t ht
      rw [show le_of_le_default v s (G m) 1 (γ t) / s (γ t) ^ (2 * 1) = adjugate_times_eval v (G m) (γ t) / s (γ t) by simp [le_of_le_default]; field_simp]
      exact abs_le_of_sq_le_sq (by rw [div_pow, div_le_iff₀ (by positivity)]; linarith) zero_le_two) (by
      have h2 := fun t ht => h1 t ht (some (2, m))
      have h3 := fun t ht => (even_two_mul (κ + 2)).pow_pos (sp t ht)
      cases e : ε m <;> simp only [d_minus, e] at h2
      · exact .inr fun t ht => (div_le_one (h3 t ht)).2 (by simpa using (h2 t ht).le)
      · exact .inl fun t ht => (le_div_iff₀ (h3 t ht)).2 (by simpa [neg_le_iff_add_nonneg] using (h2 t ht).le))
    t1 (rho_inv_mul_eq_one.imp_right And.left)
  simpa only [le_of_le_default, mul_zero, pow_zero, div_one] using this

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
  intro hA hE hL c K ι A μ _ _ _ S κ ρ L H sieve_parameter_conditions F pt P ⟨ok, hH, hP⟩ ⟨m1, hF, rho_inv_mul_eq_one⟩ ⟨a, ha⟩ hκ r1 r2 ne
  obtain ⟨hS, hι, partial_in_weierstrass, -, term_scojkn, -⟩ := K.out ok
  obtain ⟨term_one_x, total_scale, power_p_minus_one_in_closure⟩ := sequence_selector_def hA hS m1 hκ
  have four_vector_interleave : 16 * S ^ 2 ≤ S ^ 3 := (Nat.mul_le_mul_right _ hS).trans_eq (by ring)
  have convexity_bound_2 : 16 * S ≤ S ^ 2 := (Nat.mul_le_mul_right _ hS).trans_eq (by ring)
  have value_preservation_2 : ∀ i ≤ κ + 2, (i + 1) * (7 * S ^ 2) ≤ 8 * S ^ 3 := fun i hi =>
    (Nat.mul_le_mul_right _ (show i + 1 ≤ S + 2 by omega)).trans (by nlinarith)
  have sum_is_type_fn := fun D => ((hA.1 ι L S D).2.2.2.2.2.2.2 partial_in_weierstrass).1
  have dq := (hA.1 ι L 0 0).2.2.2.2.2.1
  obtain ⟨v, v1, v2, v3⟩ := ((hA.1 ι L S S).2.2.2.2.2.2.2 partial_in_weierstrass).2 H a fun i _ => hH i
  have half_rank : ∀ {D f}, f ∈ W L ^ D → adjugate_times_eval v f ∈ W L ^ (D + 3 * S ^ 2) := fun h => sum_mem fun j _ =>
    mono hA (mul (v1 j) ((sum_is_type_fn _ _ h).2 j)) (by nlinarith)
  obtain ⟨M, hM⟩ := (P.image fun p => |H a (pt p)|).bddAbove
  obtain ⟨R, hR⟩ := (P.image fun p => ∑ i, pt p i ^ 2).bddAbove
  obtain ⟨G, g1, g2, eta2_over_eta3_cubed, analytic_zeta_polynomial_dependence_result⟩ : ∃ G : Option μ → expressible_with_equality_constraint ι, (∀ l, G (some l) = F l) ∧ (∀ l, G l ∈ W L ^ S) ∧
      (∀ p ∈ P, ∀ l, |G l (pt p)| < 1) ∧ ∀ p ∈ P, adjugate_times_eval v (G none) (pt p) ≠ 0 := by
    have M0 : 0 < |M| + 1 := by positivity
    refine ⟨fun o => o.elim ((|M| + 1)⁻¹ • H a) F, fun _ => rfl, Option.forall.2 ⟨Submodule.smul_mem _ _ (hH a), hF⟩,
      fun p hp => Option.forall.2 ⟨?_, rho_inv_mul_eq_one p hp⟩, fun p hp => ?_⟩
    · show |(_ * _ : ℝ)| < 1
      rw [abs_mul, abs_of_pos (inv_pos.2 M0), inv_mul_lt_one₀ M0]
      linarith [hM (Finset.mem_image_of_mem _ hp), le_abs_self M]
    · have := (v3 (H a) _).1 ((Function.update_eq_self a H).symm ▸ (hP p hp).2)
      rw [dq] at this ⊢
      simpa [fderiv_const_smul_field, M0.ne'] using this
  obtain ⟨⟨j, ε⟩, -, poly_q, ⟨p1, p2⟩, main_composite_result_height_bounds⟩ := hA.2.1 A (Option μ × (Option μ → Bool)) P Finset.univ (fun p b => ∀ l,
    |adjugate_times_eval v (G l) (pt p)| ≤ |adjugate_times_eval v (G b.1) (pt p)| ∧ 0 ≤ (if b.2 l then 1 else -1 : ℝ) * le_of_le_default v (adjugate_times_eval v (G b.1)) (G l) (κ + 2)
      (pt p)) (fun p _ => (Finite.exists_max fun l => |adjugate_times_eval v (G l) (pt p)|).elim fun j hj => ⟨(j, fun l => decide
        (0 ≤ le_of_le_default v (adjugate_times_eval v (G j)) (G l) (κ + 2) (pt p))), Finset.mem_univ _, fun l => ⟨hj l, by
          split_ifs with h <;> simp only [decide_eq_true_eq, not_le] at h <;> linarith⟩⟩) ne
  obtain ⟨s, hs⟩ : ∃ s, s = adjugate_times_eval v (G j) := ⟨_, rfl⟩
  simp only [← hs] at main_composite_result_height_bounds
  have s1 : s ∈ W L ^ (S + 3 * S ^ 2) := hs ▸ half_rank (g2 j)
  have n1 : ∀ l i, le_of_le_default v s (G l) i ∈ W L ^ ((i + 1) * (7 * S ^ 2)) := fun l i => by
    induction i with
    | zero => exact mono hA (g2 l) (by omega)
    | succ i ih =>
      exact sub_mem (mono hA (mul s1 (half_rank ih)) (by rw [add_one_mul (i + 1)]; omega))
        (Submodule.smul_mem _ _ (mono hA (mul ih (half_rank s1)) (by rw [add_one_mul (i + 1)]; omega)))
  have box_power : ∀ k, d_minus v s G ε (R + 1) (κ + 2) k ∈ W L ^ 2 ^ S := by
    rintro (_ | ⟨k, l⟩)
    · exact sub_mem (const_nat_is_pred hA _) (sum_mem fun i _ => mono hA (power_sum_product_bound (main_result_3_2 hA i) 2) (by omega))
    fin_cases k
    exacts [sub_mem (const_nat_is_pred hA _) (mono hA (power_sum_product_bound (g2 l) 2) (by omega)), sub_mem (Submodule.smul_mem _ _ (mono hA (power_sum_product_bound s1 2)
      (by omega))) (mono hA (power_sum_product_bound (half_rank (g2 l)) 2) (by omega)), add_mem (Submodule.smul_mem _ _ (mono hA (n1 l _)
        ((value_preservation_2 _ le_rfl).trans (by omega)))) (mono hA (power_sum_product_bound s1 _) ((Nat.mul_le_mul (show _ ≤ 4 * S ^ 2 by omega)
          (show _ ≤ 4 * S by omega)).trans (le_trans (le_of_eq (by ring)) power_p_minus_one_in_closure)))]
  obtain ⟨η, e0, e1⟩ := (hE ι v fun j => (sum_is_type_fn _ _ (v1 j)).1).2 _ _ (G j) (poly_q.image pt) (fun k => (sum_is_type_fn _ _ (box_power k)).1)
    (sum_is_type_fn _ _ (g2 j)).1 (isBounded_iff_forall_norm_le.2 ⟨|R| + 2, fun x hx => (pi_norm_le_iff_of_nonneg
      (by positivity)).2 fun i => by
        have h1 : ∑ i, x i ^ 2 < R + 1 := by simpa [d_minus] using hx none
        have h2 := Finset.single_le_sum (fun i _ => sq_nonneg (x i)) (Finset.mem_univ i)
        exact abs_le.2 ⟨by nlinarith [le_abs_self R], by nlinarith [le_abs_self R]⟩⟩)
    (fun x hx e => by simpa [d_minus, hs, e] using hx (some (1, j))) (Finset.forall_mem_image.2 fun p hp => by
      have h1 := abs_pos.1 ((abs_pos.2 (analytic_zeta_polynomial_dependence_result p (p1 hp))).trans_le (main_composite_result_height_bounds p hp none).1)
      rintro (_ | ⟨k, l⟩)
      · simpa [d_minus] using (hR (Finset.mem_image_of_mem _ (p1 hp))).trans_lt (lt_add_one R)
      fin_cases k
      · simpa [d_minus] using eta2_over_eta3_cubed p (p1 hp) l
      · have := sq_le_sq.2 (main_composite_result_height_bounds p hp l).1
        show 0 < 4 * s (pt p) ^ 2 - adjugate_times_eval v (G l) (pt p) ^ 2
        linarith [sq_pos_of_ne_zero h1]
      · exact add_pos_of_nonneg_of_pos (main_composite_result_height_bounds p hp l).2 ((even_two_mul _).pow_pos h1))
  obtain ⟨Λ, l1, sum_type_cardinality_bound⟩ := exists_floor_interval r1 (by linarith) κ.succ_pos
  obtain ⟨⟨σ, k, integral_operator_analytic⟩, -, lie_adjoint_and_bilinear_forms, ⟨field_extension_valuation_closure, existence_of_t_and_pi⟩, ev_negation_identity⟩ := hA.2.1 A (ℝ × Option (Fin 3 × Option μ) × ℝ) poly_q
    ({1, -1} ×ˢ Finset.univ ×ˢ Λ) (fun p b => ∃ (x y : ι → ℝ) (θ : ℝ), d_minus v s G ε (R + 1) (κ + 2) b.2.1 x = η ∧
      adjugate_times_eval v (d_minus v s G ε (R + 1) (κ + 2) b.2.1) x ≠ 0 ∧ 0 ≤ b.2.2 ∧ |θ| ≤ 1 ∧ s y ≠ 0 ∧
      G j y - G j x + b.1 * b.2.2 = 0 ∧ (∀ g, cost_structure g → adjugate_times_eval v g = 0 → g x = g (pt p) ∧ g y = g (pt p)) ∧
      ∀ l, (∀ i ≤ κ, |le_of_le_default v s (G l) i y / s y ^ (2 * i)| * b.2.2 ^ i ≤ 2 ^ (κ + 5) ^ 2) ∧
        |G l (pt p) - ∑ i ∈ Finset.range (κ + 1), le_of_le_default v s (G l) i y / s y ^ (2 * i) * (θ * b.2.2) ^ i /
          i.factorial| ≤ 2 ^ (κ + 5) ^ 2 * ρ ^ (κ + 1)) (fun p hp => by
      obtain ⟨γ, a, b, c1, c2, matrix_divisibility_implies_subspace_preservation, four_element_fin_vector, shifted_cl_index, main_result_104⟩ := e1 _ (Finset.mem_image_of_mem _ hp)
      obtain ⟨σ, d1, integral_operator_analytic, d2, u, t, θ, d3, two_le_W3_two_pow_2⟩ := evaluation_2 hA hL hs (sum_is_type_fn _ _ s1).1 (fun l i => (sum_is_type_fn _ _ (n1 l i)).1) r2 sum_type_cardinality_bound
        c1 c2 (hs ▸ four_element_fin_vector) e0 shifted_cl_index
      obtain ⟨k, complex_sum_le, derivation_six_is_zero⟩ := main_result_104 u d3
      exact ⟨(σ, k, integral_operator_analytic), by simpa [d2] using d1, γ u, γ t, θ, complex_sum_le, derivation_six_is_zero, matrix_divisibility_implies_subspace_preservation ▸ two_le_W3_two_pow_2⟩) (Finset.nonempty_iff_ne_empty.2
        fun e => by simp [e, ne.ne_empty] at p2)
  choose! x y θ x1 C0prime_lower_bound n0_cubed_le_n delta_le_v0_times_2T galois_height_bound_chain n_le_T_choice_cardinality_bounds_2 C_h_le_C0_v0_2T C_squared_le_C0 using ev_negation_identity
  have box_scalar_multiple := sub_mem (box_power k) (const_nat_is_pred hA η)
  dsimp only at x1 C0prime_lower_bound n0_cubed_le_n n_le_T_choice_cardinality_bounds_2 C_squared_le_C0
  generalize d_minus v s G ε (R + 1) (κ + 2) k = h at x1 C0prime_lower_bound box_scalar_multiple
  have up : ∀ f ∈ W L ^ 2 ^ S, ∀ i, Function.update H a f i ∈ W L ^ 2 ^ S := fun f hf =>
    (Function.forall_update_iff H fun _ g => g ∈ W L ^ 2 ^ S).2 ⟨hf, fun i _ => mono hA (hH i) (by omega)⟩
  have u0 := up _ box_scalar_multiple
  have u1 := up _ (mono hA (g2 j) (by omega))
  have w := fun D => (hA.1 (Option (ι ⊕ ι)) (L.map (pull (some ∘ .inl))) 0 D).2.1 (L.map (pull (some ∘ .inr)))
  have kronecker_delta_index := fun D f hf => (w D).1 ((hA.1 ι L 0 D).2.2.1 _ _ f hf)
  have period_matrix_col0 := fun D f hf => (w D).2 ((hA.1 ι L 0 D).2.2.1 _ _ f hf)
  have C0 : (0 : ℝ) < 2 ^ (κ + 5) ^ 2 := by positivity
  have C1 : (κ + 1 : ℝ) * (2 * 2 ^ (κ + 5) ^ 2) ≤ iterated_power_tower_bounded_height_finiteness 2 S := by exact_mod_cast total_scale
  generalize (2 : ℝ) ^ (κ + 5) ^ 2 = C at C_squared_le_C0 C0 C1
  refine ⟨_, fun o => o.elim ((fun z => z none) * pull (some ∘ .inr) s - fun _ => 1) (Sum.elim
      (fun i => pull (some ∘ .inl) (Function.update H a (h - fun _ => η) i)) fun i => pull (some ∘ .inr)
        (Function.update H a (G j) i) - pull (some ∘ .inl) (Function.update H a (G j) i) +
          fun _ => if i = a then σ * integral_operator_analytic else 0), (sieve_parameter_conditions.erase a).image (some ∘ .inl),
    fun q => (integral_operator_analytic ^ (q.1 : ℕ) / (2 * C)) • (pull (some ∘ .inr) (le_of_le_default v s (F q.2) q.1) * (fun z => z none) ^ (2 * (q.1 : ℕ))),
    fun p o => o.elim (s (y p))⁻¹ (Sum.elim (x p) (y p)), lie_adjoint_and_bilinear_forms, ⟨field_extension_valuation_closure.trans p1, p2.trans ((mul_le_mul_of_nonneg_left existence_of_t_and_pi
      (by positivity)).trans ((mul_assoc _ _ _).ge.trans (mul_le_mul_of_nonneg_right ?_ (by positivity))))⟩,
    ⟨(K.out term_scojkn).2.2.2.1 _ (by omega), ?_, fun p hp => ⟨?_, fun ξ hξ => ?_⟩⟩, ⟨?_, fun q => Submodule.smul_mem _ _
      (mono hA (mul (period_matrix_col0 _ _ (g1 q.2 ▸ n1 _ _)) (power_sum_product_bound (main_result_3_2 hA none) _)) (by have := value_preservation_2 q.1 (by omega); omega)),
      fun p hp q => ?_⟩, ?_, fun p hp => ⟨fun i => 2 * C * θ p ^ (i : ℕ) / (i : ℕ).factorial, ?_, fun l => ?_⟩⟩
  · refine le_trans ?_ (div_le_div_of_nonneg_right (Nat.cast_le.2 term_one_x) (by positivity))
    have : (({1, -1} : Finset ℝ).card : ℝ) ≤ 2 := by exact_mod_cast Finset.card_le_two
    simp only [Finset.card_univ, Finset.card_product, Fintype.card_prod, Fintype.card_option, Fintype.card_fun,
      Fintype.card_bool, Fintype.card_fin, Nat.cast_mul, mul_div_assoc, Nat.cast_ofNat] at l1 ⊢
    gcongr
  · rintro (_ | i | i)
    exacts [sub_mem (mono hA (mul (main_result_3_2 hA none) (period_matrix_col0 _ _ s1)) (by omega)) (const_nat_is_pred hA _), kronecker_delta_index _ _ (u0 i),
      add_mem (sub_mem (period_matrix_col0 _ _ (u1 i)) (kronecker_delta_index _ _ (u1 i))) (const_nat_is_pred hA _)]
  · rintro (_ | i | i) hi
    · exact sub_eq_zero.2 (inv_mul_cancel₀ (galois_height_bound_chain p hp))
    · show Function.update H a _ i (x p) = 0
      by_cases e : i = a
      · simp [e, x1 p hp]
      · rw [Function.update_of_ne e, (C_h_le_C0_v0_2T p hp _ (sum_is_type_fn _ _ (hH i)).1 (v2 i e)).1]
        exact (hP p (p1 (field_extension_valuation_closure hp))).1 i fun m => hi (Finset.mem_image_of_mem _ (Finset.mem_erase.2 ⟨e, m⟩))
    · show Function.update H a _ i (y p) - Function.update H a _ i (x p) + _ = 0
      by_cases e : i = a
      · simpa [e] using n_le_T_choice_cardinality_bounds_2 p hp
      · simp [e, C_h_le_C0_v0_2T p hp _ (sum_is_type_fn _ _ (hH i)).1 (v2 i e)]
  · have pair_zero_eq_eq : (fun i => ξ (some (.inl i))) = 0 := (v3 (h - fun _ => η) (x p)).2 (by
      have := C0prime_lower_bound p hp
      rwa [dq, ← fderiv_sub_const η, ← dq] at this) _ fun i =>
        (congrArg (· ξ) (pullback_fderiv _ (sum_is_type_fn _ _ (u0 i)).1 _).fderiv).symm.trans (hξ (some (.inl i)))
    have f1 : (fun i => ξ (some (.inr i))) = 0 := (v3 (G j) (y p)).2 (hs ▸ galois_height_bound_chain p hp) _ fun i => by
      have : fderiv ℝ _ (y p) (fun i => ξ (some (.inr i))) - fderiv ℝ _ (x p) (fun i => ξ (some (.inl i))) = (0 : ℝ) :=
        (congrArg (· ξ) (((pullback_fderiv _ (sum_is_type_fn _ _ (u1 i)).1 _).sub (pullback_fderiv _ (sum_is_type_fn _ _ (u1 i)).1 _)).add_const
          _).fderiv).symm.trans (hξ (some (.inr i)))
      rwa [pair_zero_eq_eq, map_zero, sub_zero] at this
    have f2 : (s (y p))⁻¹ * fderiv ℝ s (y p) (fun i => ξ (some (.inr i))) + s (y p) * ξ none = 0 :=
      (congrArg (· ξ) (((hasFDerivAt_apply none _).mul (pullback_fderiv _ (sum_is_type_fn _ _ s1).1 _)).sub_const (1 : ℝ)).fderiv).symm.trans
        (hξ none)
    funext o
    rcases o with _ | i | i
    exacts [by simpa [f1, galois_height_bound_chain p hp] using f2, congrFun pair_zero_eq_eq i, congrFun f1 i]
  · rw [Fintype.card_prod, Fintype.card_fin]
    exact (Nat.mul_le_mul hκ m1).trans (by nlinarith)
  · have := (C_squared_le_C0 p hp (some q.2)).1 q.1 (by omega)
    show |_ * (le_of_le_default v s (F q.2) q.1 (y p) * (s (y p))⁻¹ ^ _)| < 1
    rw [abs_mul, abs_of_nonneg (div_nonneg (pow_nonneg (n0_cubed_le_n p hp) _) (by positivity)), inv_pow, ← div_eq_mul_inv,
      ← g1, div_mul_eq_mul_div, div_lt_one (by positivity)]
    linarith
  · rw [Finset.card_image_of_injective _ ((Option.some_injective _).comp Sum.inl_injective),
      Finset.card_erase_add_one ha]
  · refine (Finset.sum_le_card_nsmul _ _ (2 * C) fun i _ => ?_).trans (by simpa using C1)
    rw [abs_div, abs_mul, abs_pow, abs_of_pos (by positivity), Nat.abs_cast]
    exact (div_le_self (by positivity) (Nat.one_le_cast.2 (Nat.factorial_pos _))).trans
      (mul_le_of_le_one_right (by positivity) (pow_le_one₀ (abs_nonneg _) (delta_le_v0_times_2T p hp)))
  · refine le_trans (le_of_eq ?_) ((C_squared_le_C0 p hp (some l)).2.trans (mul_le_mul_of_nonneg_right
      (by nlinarith [κ.cast_nonneg (α := ℝ)]) (by positivity)))
    rw [Finset.sum_range, g1]
    refine congrArg (|_ - ·|) (Finset.sum_congr rfl fun i _ => ?_)
    show _ * (_ * (le_of_le_default v s (F l) i (y p) * (s (y p))⁻¹ ^ _)) = _
    rw [inv_pow, ← div_eq_mul_inv, mul_pow]
    field_simp

end zero_count_main
