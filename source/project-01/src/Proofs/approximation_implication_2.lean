import Mathlib
import Proofs.poly_eval_rigidity

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace transcendence_approximation_main

open MvPolynomial Finset Filter Topology R

noncomputable section

theorem main_implication_chain_transcendence_approximation_main_4 : zero_count_main.master_axioms → zero_count_main.polynomial_construction_step → ideal_decomposition_property → product_sd_lower_bound := by
  classical
  intro al hy monotone_in_g_independence_valuation c K ι _ _ S e L g Λ J T P ⟨ok, hg, hT, hF, hP⟩ e1 e2 left_kernel_of_one_minus_eps hR ne
  obtain ⟨pow_k_eq_16, hι, -⟩ := K.out ok
  have delta_le_v0_times_2T := fun x => (al.2.2 0 0 x 0).2.2
  have root_counting_bound := delta_le_v0_times_2T S pow_k_eq_16
  have n1 : 2 * e ≤ 2 ^ (2 * S + 1) := by rw [pow_succ']; omega
  have up : ∀ k, (2 * S + 1) * k + 1 ≤ S ^ 4 → 2 * (2 * e) ^ k ≤ zero_count_main.iterated_power_tower_bounded_height_finiteness 2 S := fun k h =>
    (Nat.mul_le_mul_left 2 (Nat.pow_le_pow_left n1 k)).trans (by
      rw [← pow_mul, ← pow_succ']; exact Nat.pow_le_pow_right two_pos (h.trans root_counting_bound))
  have main_theorem_chain_2_main_implication_chains : 16 * S ^ 3 ≤ S ^ 4 := by rw [pow_succ' S 3]; exact Nat.mul_le_mul_right _ pow_k_eq_16
  have s2 : 16 * S ^ 2 ≤ S ^ 3 := by rw [pow_succ' S 2]; exact Nat.mul_le_mul_right _ pow_k_eq_16
  have s1 : 16 * S ≤ S ^ 2 := by rw [sq]; exact Nat.mul_le_mul_right _ pow_k_eq_16
  have u1 := up S (by linarith)
  have primrec_snd_unpair := up (S ^ 2) (by linarith)
  have witt_vector_generator_root_height_bounds_3_2 := up (S * S + S * (2 * S + 4)) (by linarith)
  have vec_to_int : J.card ≤ S := (card_le_univ J).trans hι
  have power_sum_product_bound : ∀ {a b}, a ≤ b → (2 * e) ^ a ≤ (2 * e) ^ b := Nat.pow_le_pow_right (by omega)
  have corrected_q_module_map := power_sum_product_bound vec_to_int
  have h_pow_le_pow_8 := power_sum_product_bound (Nat.pow_le_pow_left vec_to_int 2)
  have signed_divisors : 2 * e ≤ (2 * e) ^ S := Nat.le_self_pow (by omega) _
  rw [pow_add, pow_mul, pow_mul] at witt_vector_generator_root_height_bounds_3_2
  generalize (2 * e) ^ S = D at *
  obtain ⟨E, hE⟩ : ∃ E, E = D ^ S * D ^ (2 * S + 4) := ⟨_, rfl⟩
  have h_triple_4 : D ^ S ≤ E := hE ▸ Nat.le_mul_of_pos_right _ (Nat.pow_pos (by omega))
  have D1 : 1 ≤ D ^ S := Nat.pow_pos (by omega)
  choose F f1 f2 using hF
  have ex : ∀ j, j ∉ J → ∃ G : MvPolynomial ι ℝ, is_pull_family (⊤ : Subfield ℝ) D (insert j J) G ∧ (j ∈ Λ → ∀ p ∈ P, eval p G = 0) ∧
      (j ∉ Λ → ∀ x, eval x G = x j) := fun j hj => by
    by_cases h : j ∈ Λ
    · obtain ⟨G, a, b, c, d⟩ := hR j h hj
      exact ⟨G, ⟨a, b, c, fun _ => trivial⟩, fun _ => d, fun h' => absurd h h'⟩
    · exact ⟨X j, ⟨X_ne_zero j, by rw [totalDegree_X]; omega, by simp [vars_X], fun _ => trivial⟩, fun h' => absurd h' h,
        fun _ x => eval_X j⟩
  choose! G g1 g2 eta2_over_eta3_cubed using ex
  obtain ⟨R, Qs, poly_f, r1, r2, real_inequality_convexity⟩ := monotone_in_g_independence_valuation ℝ ι S D ⊤ J G hι (by omega) (by omega) g1
  let z : (ι → ℝ) → ι → ℝ := fun x => Λ.piecewise x 0
  have term_one_x : ∀ x, ∀ i ∈ Λ, z x i = x i := fun x i => piecewise_eq_of_mem _ _ _
  have zc : Continuous z := continuous_pi fun i => by
    by_cases h : i ∈ Λ
    exacts [by simpa [z, h] using continuous_apply i, by simpa [z, h] using continuous_const]
  have canonical_lift_to_function : ∀ x p, eval (z x) (F p) = g (Λ.piecewise x p) := fun x p => by rw [f2, piecewise_idem_left]
  obtain ⟨o, -, poly_q, ⟨p1, p2⟩, main_composite_result_height_bounds⟩ := al.2.1 _ _ P ((univ : Finset ι).disjSum (Qs.disjSum (univ : Finset (J × (ι → Fin (E + 1))))))
    (fun p => Sum.elim (fun j => eval p (R j) = 0) (Sum.elim (fun q => q ≤ RingHom.ker (eval (z p)) ∧ F p ∈ q) fun w =>
      ∀ᶠ x in 𝓝 p, g x = 0 → (∀ j ∈ Λ, j ∉ J → eval x (G j) = 0) →
        (∀ i ∈ J, x i = p i + (if i = w.1 then 1 else (w.2 i : ℕ) : ℝ) * (x w.1 - p w.1)) → x = p)) (fun p hp => by
      by_cases a1 : ∃ j, eval p (R j) = 0
      · exact a1.elim fun j h => ⟨.inl j, by simp, h⟩
      by_cases a2 : ∃ q ∈ Qs, q ≤ RingHom.ker (eval (z p)) ∧ F p ∈ q
      · exact a2.elim fun q h => ⟨.inr (.inl q), by simpa using h.1, h.2⟩
      push Not at a1 a2
      have ex : ∀ q ∈ Qs, ∃ Q, is_pull_family (⊤ : Subfield ℝ) (D ^ (2 * S + 4)) J Q ∧ ∀ᶠ x in 𝓝 p,
          q ≤ RingHom.ker (eval (z x)) → eval (z x) (F p) = 0 → eval x Q = 0 := fun q hq => by
        by_cases h : q ≤ RingHom.ker (eval (z p))
        · obtain ⟨Q, a, b⟩ := (r2 q hq).2.2.2 D (F p) le_rfl ⟨fun e => a2 q hq h (e ▸ zero_mem q), (f1 p).trans (by omega),
            subset_univ _, fun _ => trivial⟩ (a2 q hq h)
          exact ⟨Q, b, .of_forall fun x u v => (eval_congr_on_vars b.2.2.1 fun i hi => term_one_x x i (left_kernel_of_one_minus_eps hi)).symm.trans
            (sup_le u ((Ideal.span_singleton_le_iff_mem _).2 v) a)⟩
        · obtain ⟨H, a, b⟩ := SetLike.not_le_iff_exists.1 h
          exact ⟨1, ⟨one_ne_zero, by simp, by simp, fun _ => trivial⟩,
            (((continuous_eval H).comp zc).continuousAt.eventually_ne b).mono fun x n u => absurd (u a) n⟩
      choose! Q field_extension_valuation_closure existence_of_t_and_pi using ex
      have v : (∏ q ∈ Qs, Q q).vars ⊆ J := (vars_prod _).trans (biUnion_subset.2 fun q hq => (field_extension_valuation_closure q hq).2.2.1)
      have elliptic_curve_axioms := prod_ne_zero_iff.2 fun q hq => (field_extension_valuation_closure q hq).1
      have ev : ∀ᶠ x in 𝓝 p, g x = 0 → (∀ j ∈ Λ, j ∉ J → eval x (G j) = 0) → (∀ i, i ∉ Λ → x i = p i) →
          eval x (∏ q ∈ Qs, Q q) = 0 := by
        filter_upwards [(eventually_all_finset Qs).2 existence_of_t_and_pi,
          eventually_all.2 fun j => (continuous_eval (R j)).continuousAt.eventually_ne (a1 j)] with x a b g_at_base c d
        obtain ⟨q, hq, le⟩ := (real_inequality_convexity _ (RingHom.ker_isPrime (eval (z x))) fun j hj => by
          by_cases h : j ∈ Λ
          · exact (eval_congr_on_vars (g1 j hj).2.2.1 fun i hi => term_one_x x i (insert_subset h left_kernel_of_one_minus_eps hi)).trans (c j h hj)
          · exact (eta2_over_eta3_cubed j hj h _).trans (piecewise_eq_of_notMem _ _ _ h)).resolve_left fun ⟨j, h⟩ =>
            b j ((eval_congr_on_vars (r1 j).1.2.2.1 fun i hi => term_one_x x i (left_kernel_of_one_minus_eps hi)).symm.trans h)
        rw [map_prod]
        refine prod_eq_zero hq (a q hq le ?_)
        rw [canonical_lift_to_function, ← piecewise_congr _ (fun _ _ => rfl) d, piecewise_same, g_at_base]
      obtain ⟨l, hl⟩ : J.Nonempty := nonempty_iff_ne_empty.2 fun h => elliptic_curve_axioms (MvPolynomial.funext fun x =>
        (eval_congr_on_vars v (by simp [h])).trans ((ev.self_of_nhds (hP p hp).1 (fun j a b => g2 j b a p hp) fun _ _ => rfl).trans
          (map_zero _).symm))
      obtain ⟨u, hu⟩ := exists_floor_interval elliptic_curve_axioms (E := E) ((totalDegree_finsetProd _ _).trans ((sum_le_card_nsmul _ _ _
        fun q hq => (field_extension_valuation_closure q hq).2.1).trans (hE ▸ Nat.mul_le_mul_right _ poly_f))) p l
      have w := ((hP p hp).2.2 p hp).1
      rw [piecewise_same] at w
      exact ⟨.inr (.inr (⟨l, hl⟩, u)), by simp, span_single (w (hP p hp).1) (fun j h => (g1 j h).2.2.1) a1 (fun j => (r1 j).2) v ev hu⟩) ne
  have iterated_power_tower_bounded_height_finiteness := fun a b (h : a ≤ b) => (al.2.2 a b S S).2.1 h le_rfl
  have iterated_ackermann_bound_galois_descent_iterated_bounds : zero_count_main.iterated_power_tower_bounded_height_finiteness 2 S ^ (8 * S) ≤ zero_count_main.iterated_power_tower_bounded_height_finiteness (Λ.card + c + 7) S := by
    refine le_trans ?_ (iterated_power_tower_bounded_height_finiteness 3 _ (by omega))
    change (2 ^ 2 ^ S) ^ _ ≤ 2 ^ 2 ^ 2 ^ S
    rw [← pow_mul]
    refine Nat.pow_le_pow_right two_pos (le_trans ?_ (delta_le_v0_times_2T _ (by omega)))
    rw [pow_succ' _ 3]
    exact Nat.mul_le_mul_left _ (le_trans (by omega) (Nat.le_self_pow three_ne_zero _))
  have def_delta_weighted_term : (zero_count_main.iterated_power_tower_bounded_height_finiteness (Λ.card + c + 7) S : ℝ) ^ 4 ≤ zero_count_main.iterated_power_tower_bounded_height_finiteness (Λ.card + c + 8) S := by
    exact_mod_cast delta_le_v0_times_2T _ (pow_k_eq_16.trans (iterated_power_tower_bounded_height_finiteness 0 (Λ.card + c + 7) (by omega)))
  have parameter_y_at_least_one : (1 : ℝ) ≤ zero_count_main.iterated_power_tower_bounded_height_finiteness (Λ.card + c + 7) S := by exact_mod_cast le_trans (by omega) (pow_k_eq_16.trans (iterated_power_tower_bounded_height_finiteness 0 _ (by omega)))
  have h_filtered_seq_mono : (zero_count_main.iterated_power_tower_bounded_height_finiteness (J.card + c + 2) (zero_count_main.iterated_power_tower_bounded_height_finiteness 2 S) : ℝ) ≤ zero_count_main.iterated_power_tower_bounded_height_finiteness (Λ.card + c + 7) S := by
    rw [(al.2.2 _ _ S S).1]; exact_mod_cast iterated_power_tower_bounded_height_finiteness _ _ (by have := card_le_card left_kernel_of_one_minus_eps; omega)
  have bad_set : E + 1 ≤ zero_count_main.iterated_power_tower_bounded_height_finiteness 2 S := by omega
  replace p2 := p2.trans (mul_le_mul_of_nonneg_right (Nat.cast_le.2 (le_trans (by
    simp only [card_disjSum, card_univ, Fintype.card_prod, Fintype.card_fun, Fintype.card_fin, Fintype.card_coe]
    have box_power := (Nat.pow_le_pow_left bad_set _).trans (Nat.pow_le_pow_right (by omega) hι)
    have box_scalar_multiple := Nat.le_self_pow (n := S) (by omega) (zero_count_main.iterated_power_tower_bounded_height_finiteness 2 S)
    refine le_trans ?_ (Nat.pow_le_pow_right (by omega) (by omega : S + 1 ≤ _))
    rw [pow_succ']
    nlinarith [Nat.mul_le_mul vec_to_int box_power, Nat.mul_le_mul_right (zero_count_main.iterated_power_tower_bounded_height_finiteness 2 S ^ S) (by omega : S + 2 ≤ zero_count_main.iterated_power_tower_bounded_height_finiteness 2 S)]) iterated_ackermann_bound_galois_descent_iterated_bounds))
    (Nat.cast_nonneg _))
  have e0 : (0 : ℝ) < e := by exact_mod_cast (by omega : 0 < e)
  have T1 : 1 ≤ T ^ (8 * (S : ℝ) ^ 2 / e) := Real.one_le_rpow hT (by positivity)
  have pt : zero_count_main.dense_subset (zero_count_main.iterated_power_tower_bounded_height_finiteness (Λ.card + c + 8) S * T ^ (8 * (S : ℝ) ^ 2 / e)) P poly_q := ⟨p1, p2.trans (mul_le_mul_of_nonneg_right
    (((le_self_pow₀ parameter_y_at_least_one four_ne_zero).trans def_delta_weighted_term).trans (le_mul_of_one_le_right (Nat.cast_nonneg _) T1)) (Nat.cast_nonneg _))⟩
  rcases o with j | q | ⟨l, u⟩
  · exact ⟨poly_q, pt, .inl ⟨_, (r1 j).1.1, (r1 j).1.2.1, (r1 j).1.2.2.1, main_composite_result_height_bounds⟩⟩
  · obtain ⟨p', hp⟩ : poly_q.Nonempty := nonempty_iff_ne_empty.2 fun h => ne.card_ne_zero (by simpa [h] using p2)
    exact ⟨poly_q, pt, .inr ⟨p', hp, fun p h => (canonical_lift_to_function p' p).symm.trans ((main_composite_result_height_bounds p' hp).1 (main_composite_result_height_bounds p h).2)⟩⟩
  obtain ⟨lie_adjoint_and_bilinear_forms, ⟨a, b⟩, H, h0, h1, h2⟩ := shear_map al hy K (S' := zero_count_main.iterated_power_tower_bounded_height_finiteness 2 S) (e := e) (N := Λ \ J) (G := G) (P := poly_q)
    (u := fun i => u i) (E := (E + 1 : ℕ)) ok hg hT l.2 (by omega) (by omega) u1 (by omega)
    (fun j h => (g1 j (mem_sdiff.1 h).2).2.1) (fun i => by exact_mod_cast (u i).2) fun p hp => ⟨(hP p (p1 hp)).1,
      fun j h => g2 j (mem_sdiff.1 h).2 (mem_sdiff.1 h).1 p (p1 hp), fun i h => (hP p (p1 hp)).2.1 i (left_kernel_of_one_minus_eps h),
      Eventually.mono (main_composite_result_height_bounds p hp) fun x h g_at_base k => h g_at_base fun j a b => k j (mem_sdiff.2 ⟨a, b⟩)⟩
  refine ⟨lie_adjoint_and_bilinear_forms, ⟨a.trans p1, p2.trans ((mul_le_mul_of_nonneg_left b (by positivity)).trans ?_)⟩, .inl ⟨H, h0, h1.trans corrected_q_module_map, h2⟩⟩
  have weighted_finsupp_sum_def : (1 : ℝ) ≤ (E + 1 : ℕ) := by simp
  have nat_index_eq : ((E + 1 : ℕ) * T) ^ (8 * (J.card : ℝ) ^ 2 / e) ≤ zero_count_main.iterated_power_tower_bounded_height_finiteness (Λ.card + c + 7) S * T ^ (8 * (S : ℝ) ^ 2 / e) := by
    refine (Real.rpow_le_rpow_of_exponent_le (one_le_mul_of_one_le_of_one_le weighted_finsupp_sum_def hT)
      (by gcongr : _ ≤ 8 * (S : ℝ) ^ 2 / e)).trans ?_
    rw [Real.mul_rpow (by positivity) (by positivity)]
    refine mul_le_mul_of_nonneg_right ((Real.rpow_le_rpow_of_exponent_le weighted_finsupp_sum_def (z := (8 * S : ℕ)) ?_).trans ?_) (by positivity)
    · rw [div_le_iff₀ e0, sq, ← mul_assoc]; push_cast; gcongr
    · rw [Real.rpow_natCast]; exact_mod_cast (Nat.pow_le_pow_left bad_set _).trans iterated_ackermann_bound_galois_descent_iterated_bounds
  rw [← mul_assoc]
  refine mul_le_mul_of_nonneg_right ((mul_le_mul_of_nonneg_left (mul_le_mul h_filtered_seq_mono nat_index_eq (by positivity) (by positivity))
    (by positivity)).trans ?_) (by positivity)
  rw [← mul_assoc, ← mul_assoc, ← pow_three']
  exact mul_le_mul_of_nonneg_right ((pow_le_pow_right₀ parameter_y_at_least_one (by norm_num)).trans def_delta_weighted_term) (by positivity)

end

end transcendence_approximation_main
