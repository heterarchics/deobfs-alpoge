import Proofs.cone_system_height
import Proofs.place_height_cone_fundamentals

noncomputable section

namespace bounded_height_framework.height_bound_conjectures_2.Cone
open NumberField Module Real bounded_height_framework.V bounded_height_framework.V.algebraic_independence_bounding reduction_axioms

section approximation_condition_weighted_triple_approximation

private lemma poly_degree_monotone_algebraic_independence_bounding {σ : Type} {g g' : ℕ} (h : g ≤ g') {P : MvPolynomial σ ℤ} (hP : bounded_height_number_field_structure g P) :
    bounded_height_number_field_structure g' P :=
  ⟨hP.1.trans h, hP.2.trans (Nat.pow_le_pow_right (by norm_num) h)⟩

private lemma evaluation_divisibility_monotone {τ K : Type} [CommRing K] {y : τ → K} {x : K} {g g' : ℕ} (h : g ≤ g')
    (hx : bounded_dependence_with_constant g y x) : bounded_dependence_with_constant g' y x := by
  obtain ⟨H, hH, hb, hz⟩ := hx
  exact ⟨H, hH, poly_degree_monotone_algebraic_independence_bounding h hb, hz⟩

private lemma g_dominates_identity_bounded_complexity_framework {G : ℕ → ℕ} (hG : good_function_structure_probabilistic_independence_bounds G) (b : ℕ) : b ≤ G b :=
  (Nat.le_add_right b 2).trans ((Nat.le_self_pow (by omega) _).trans (hG.2 b))

private lemma cone_iterate_monotone {G : ℕ → ℕ} (hG : good_function_structure_probabilistic_independence_bounds G) {i j : ℕ} (h : i ≤ j) (b : ℕ) :
    G^[i] b ≤ G^[j] b := by
  induction h with
  | refl => exact le_rfl
  | step _ ih => exact ih.trans (by rw [Function.iterate_succ_apply']; exact g_dominates_identity_bounded_complexity_framework hG _)

private lemma cone_iterate_preservation {G : ℕ → ℕ} (hG : good_function_structure_probabilistic_independence_bounds G) (hL : has_nat_size.entropy_admissibility G) {n : ℕ} (Y : transcendence_cone_data n) {g : ℕ}
    (hn : n ≤ g) {x₀ : Y.K} (hx₀ : bounded_dependence_with_constant g Y.τ x₀) (u : Fin n → Y.K)
    (hu : ∀ l, bounded_dependence_with_constant g Y.τ (u l)) :
    bounded_dependence_with_constant (G^[4] g) Y.τ (log_sum_over_places Y.D u) := by
  let B : alg_indep_data_algebraic_independence_bounding := { K := Y.K, τ := Fin n, y := Y.τ, indep := Y.basis.1 }
  obtain ⟨h_extra_48, h_intro_var_49, -, -, -, -, -, h_theta_transform, -⟩ := hL
  have hg1 : g ≤ G g := g_dominates_identity_bounded_complexity_framework hG g
  have hg2 : G g ≤ G (G g) := g_dominates_identity_bounded_complexity_framework hG _
  have hg3 : G (G g) ≤ G (G (G g)) := g_dominates_identity_bounded_complexity_framework hG _
  have base_point_image := h_extra_48 B g x₀ x₀ hx₀ hx₀
  have house_one_le_one_house_function_and_theta_polynomials : bounded_dependence_with_constant (G g) Y.τ ((1 : ℤ) : Y.K) := base_point_image.2.2.2.2.2 1 (by simp [Nat.one_le_two_pow])
  have house_zero_eq_zero_house_function_and_theta_polynomials : bounded_dependence_with_constant (G g) Y.τ ((0 : ℤ) : Y.K) := base_point_image.2.2.2.2.2 0 (by simp)
  rw [Int.cast_one] at house_one_le_one_house_function_and_theta_polynomials
  rw [Int.cast_zero] at house_zero_eq_zero_house_function_and_theta_polynomials
  have weighted_monomial_function : ∀ a, B.good_tuple_structure_truncated_gauge_approximation (G g) (fun i => Y.D a (B.y i)) := fun a =>
    ⟨(Fintype.card_fin n).le.trans (hn.trans hg1), (Fintype.card_fin n).le.trans (hn.trans hg1), fun i => by
      show bounded_dependence_with_constant (G g) Y.τ (Y.D a (Y.τ i))
      rw [Y.dual a i]
      split_ifs
      exacts [house_one_le_one_house_function_and_theta_polynomials, house_zero_eq_zero_house_function_and_theta_polynomials]⟩
  have h_p_divides : ∀ a i, bounded_dependence_with_constant (G (G (G g))) Y.τ (Y.D a (u i) / u i) := fun a i => by
    have hd : bounded_dependence_with_constant (G (G g)) Y.τ (Y.D a (u i)) :=
      h_theta_transform B (G g) (Y.D a) (u i) (weighted_monomial_function a) (evaluation_divisibility_monotone hg1 (hu i))
    have hinv : bounded_dependence_with_constant (G (G g)) Y.τ (u i)⁻¹ :=
      evaluation_divisibility_monotone hg2 (h_extra_48 B g (u i) (u i) (hu i) (hu i)).2.2.2.1
    rw [div_eq_mul_inv]
    exact (h_extra_48 B (G (G g)) _ _ hd hinv).2.1
  exact (h_intro_var_49 B (G (G (G g))) (Fin n)).2 (Matrix.of fun a i => Y.D a (u i) / u i)
    (by simpa using ((hn.trans hg1).trans hg2).trans hg3) (fun a i => h_p_divides a i)

end approximation_condition_weighted_triple_approximation

section Restriction
variable {K L E : Type} [Field K] [Field L] [Field E]

private lemma valuation_apply_eq_phi_cone_fundamental_theory (z : ring_hom_data K E) {y : K} (h : y ∈ z.A) : z.val y = z.φ ⟨y, h⟩ := by
  simp [ring_hom_data.val, h]

private lemma valuation_additive_cone_fundamental_theory (z : ring_hom_data K E) {x y : K} (hx : x ∈ z.A) (hy : y ∈ z.A) :
    z.val (x + y) = z.val x + z.val y := by
  rw [valuation_apply_eq_phi_cone_fundamental_theory z (z.A.add_mem hx hy), valuation_apply_eq_phi_cone_fundamental_theory z hx, valuation_apply_eq_phi_cone_fundamental_theory z hy, ← map_add]
  rfl

private lemma valuation_multiplicative_cone_fundamental_theory (z : ring_hom_data K E) {x y : K} (hx : x ∈ z.A) (hy : y ∈ z.A) :
    z.val (x * y) = z.val x * z.val y := by
  rw [valuation_apply_eq_phi_cone_fundamental_theory z (z.A.mul_mem hx hy), valuation_apply_eq_phi_cone_fundamental_theory z hx, valuation_apply_eq_phi_cone_fundamental_theory z hy, ← map_mul]
  rfl

private lemma valuation_neg_cone_fundamental_theory (z : ring_hom_data K E) {x : K} (hx : x ∈ z.A) : z.val (-x) = -z.val x := by
  rw [valuation_apply_eq_phi_cone_fundamental_theory z (z.A.neg_mem hx), valuation_apply_eq_phi_cone_fundamental_theory z hx, ← map_neg]
  rfl

private lemma valuation_one_cone_fundamental_theory (z : ring_hom_data K E) : z.val 1 = 1 := by
  rw [valuation_apply_eq_phi_cone_fundamental_theory z z.A.one_mem, ← map_one z.φ]
  rfl

private lemma val_zero_cone_fundamental_theory (z : ring_hom_data K E) : z.val 0 = 0 := by
  rw [valuation_apply_eq_phi_cone_fundamental_theory z z.A.zero_mem, ← map_zero z.φ]
  rfl

private def valuation_pullback_cone_fundamental_theory [CharZero E] (z : ring_hom_data K E) (ι : L →+* K) (M : IntermediateField ℚ E) : ring_hom_data L M where
  A :=
    { carrier := {y | ι y ∈ z.A ∧ z.val (ι y) ∈ M}
      mul_mem' := fun {a b} ha hb => by
        simp only [Set.mem_ofPred_eq, map_mul] at *
        exact ⟨z.A.mul_mem ha.1 hb.1, by rw [valuation_multiplicative_cone_fundamental_theory z ha.1 hb.1]; exact M.mul_mem ha.2 hb.2⟩
      one_mem' := by
        simp only [Set.mem_ofPred_eq, map_one]
        exact ⟨z.A.one_mem, by rw [valuation_one_cone_fundamental_theory]; exact M.one_mem⟩
      add_mem' := fun {a b} ha hb => by
        simp only [Set.mem_ofPred_eq, map_add] at *
        exact ⟨z.A.add_mem ha.1 hb.1, by rw [valuation_additive_cone_fundamental_theory z ha.1 hb.1]; exact M.add_mem ha.2 hb.2⟩
      zero_mem' := by
        simp only [Set.mem_ofPred_eq, map_zero]
        exact ⟨z.A.zero_mem, by rw [val_zero_cone_fundamental_theory]; exact M.zero_mem⟩
      neg_mem' := fun {a} ha => by
        simp only [Set.mem_ofPred_eq, map_neg] at *
        exact ⟨z.A.neg_mem ha.1, by rw [valuation_neg_cone_fundamental_theory z ha.1]; exact M.neg_mem ha.2⟩ }
  φ :=
    { toFun := fun y => ⟨z.val (ι y), y.2.2⟩
      map_one' := Subtype.ext (by simp [valuation_one_cone_fundamental_theory])
      map_mul' := fun a b => Subtype.ext (by
        show z.val (ι (a * b)) = z.val (ι a) * z.val (ι b)
        rw [map_mul, valuation_multiplicative_cone_fundamental_theory z a.2.1 b.2.1])
      map_zero' := Subtype.ext (by simp [val_zero_cone_fundamental_theory])
      map_add' := fun a b => Subtype.ext (by
        show z.val (ι (a + b)) = z.val (ι a) + z.val (ι b)
        rw [map_add, valuation_additive_cone_fundamental_theory z a.2.1 b.2.1]) }

private lemma valuation_pullback_spec [CharZero E] (z : ring_hom_data K E) (ι : L →+* K) (M : IntermediateField ℚ E) {y : L}
    (hy : ι y ∈ z.A) (hM : z.val (ι y) ∈ M) :
    y ∈ (valuation_pullback_cone_fundamental_theory z ι M).A ∧ ((valuation_pullback_cone_fundamental_theory z ι M).val y : E) = z.val (ι y) := by
  have h : y ∈ (valuation_pullback_cone_fundamental_theory z ι M).A := ⟨hy, hM⟩
  refine ⟨h, ?_⟩
  simp only [ring_hom_data.val, h, dite_true]
  rfl

end Restriction

private lemma finite_place_rational_bound {E : Type} [Field E] [NumberField E] (v : FinitePlace E) (N : ℕ) :
    v (N : E) ≤ 1 := by
  rw [← FinitePlace.norm_embedding_eq]
  simpa using FinitePlace.norm_le_one (K := E) (v := FinitePlace.maximalIdeal v) (N : 𝓞 E)

theorem cone_lift_preserves_local_height_cone_fundamental_theory_3 : cone_lift_preserves_local_height_cone_fundamental_theory_2 := by
  intro h_covariance h_prop_5 G G' h_inj_result intro_hypothesis_2 auxiliary_inequality_main_result height_with_unity_prepended s n m X b F E _ _ _ _ z v hns hms hgen hfac hreg
  obtain ⟨Y, ι, r, w, b', h_reg_witness, hw, aeval_in_gen, h_c_prime_3, rfl, hb'⟩ := hreg
  have hG := h_inj_result.1
  have hGG' : ∀ i ≤ 99, G^[i] s ≤ G' s := fun i hi =>
    (cone_iterate_monotone hG hi s).trans (h_inj_result.2 s)
  obtain ⟨-, h_degree_bound_52, h_size_param, -⟩ := (h_covariance n X).1 Y ι h_reg_witness
  set g := G^[5] s with hg
  have hsg : s ≤ g := cone_iterate_monotone hG (i := 0) (by norm_num) s
  have h_iterate_bound_30 : G s ≤ g := cone_iterate_monotone hG (i := 1) (by norm_num) s
  have iterate_growth_bound_2 : g ≤ G' s := hGG' 5 (by norm_num)
  have h_g_le_g_prime_4 : G g ≤ G' s := by
    rw [hg, ← Function.iterate_succ_apply' G 5 s]; exact hGG' 6 (by norm_num)
  have g_le_g_prime : G s ≤ G' s := h_iterate_bound_30.trans iterate_growth_bound_2
  set T : Set E := Set.range (z.val ∘ ι ∘ w)
  let M : IntermediateField ℚ E :=
    (IntermediateField.adjoin F T).toSubfield.toIntermediateField (fun q => by simp)
  have h_lc_bound : ∀ x, x ∈ M ↔ x ∈ IntermediateField.adjoin F T := fun x => Iff.rfl
  have h_gen_image : ∀ y : Y.K, ι y ∈ gen (ι ∘ w) := by
    intro y
    have hy : y ∈ gen w := by rw [aeval_in_gen]; trivial
    have key : (gen w).map ι.toRatAlgHom = gen (ι ∘ w) := by
      rw [IntermediateField.adjoin_map, ← Set.range_comp]; rfl
    rw [← key]
    exact ⟨y, hy, rfl⟩
  have h_j_bound_5 : ∀ y : Y.K, bounded_dependence_with_constant g Y.τ y → ι y ∈ z.A ∧ z.val (ι y) ∈ M := by
    intro y hy
    have h_dist : bounded_dependence_with_constant g X.τ (ι y) := (h_size_param g y).2 hy
    have good_hyp_gen : X.good_hypothesis z (G g) := fun f hf => hgen f (evaluation_divisibility_monotone h_g_le_g_prime_4 hf)
    have h_approximation_3 := auxiliary_inequality_main_result g n X E z (hns.trans hsg) good_hyp_gen
    refine ⟨hgen _ (evaluation_divisibility_monotone iterate_growth_bound_2 h_dist), ?_⟩
    have nonvanishing_persists_on_closed_ball_valuation_transfer_conjugat := (h_approximation_3.2.2 (Fin r) (ι ∘ w)
      (fun i => evaluation_divisibility_monotone hsg ((h_size_param s (w i)).2 (hw.2 i)))).2
      (by simpa using hw.1.trans hsg) (ι y) (h_gen_image y) h_dist
    have hle : Subfield.closure (Set.range (z.val ∘ (ι ∘ w))) ≤ (IntermediateField.adjoin F T).toSubfield :=
      Subfield.closure_le.mpr (IntermediateField.subset_adjoin F T)
    exact hle nonvanishing_persists_on_closed_ball_valuation_transfer_conjugat
  set z' := valuation_pullback_cone_fundamental_theory z ι M
  have complex_sign_to_zmod2 : ∀ y, bounded_dependence_with_constant g Y.τ y → y ∈ z'.A ∧ (z'.val y : E) = z.val (ι y) := fun y hy =>
    valuation_pullback_spec z ι M (h_j_bound_5 y hy).1 (h_j_bound_5 y hy).2
  obtain ⟨w', k, hk, -, h_val_lt_one_5⟩ := (h_prop_5 E v).2 M
  obtain ⟨ϖ, h_varpi_ne_zero, deficiency_eq_one, h_prop_6, -⟩ := (h_prop_5 M w').1
  have valuation_eq_2 : ∀ x : M, v (x : E) = w' x ^ k := h_val_lt_one_5
  have hnorm : ∀ y, bounded_dependence_with_constant g Y.τ y → v (z.val (ι y)) = w' (z'.val y) ^ k := fun y hy => by
    rw [← valuation_eq_2, (complex_sign_to_zmod2 y hy).2]
  have nonvanishing_log_representation : ∀ y, bounded_dependence_with_constant g Y.τ y → log (v (z.val (ι y))) = k * log (w' (z'.val y)) := fun y hy => by
    rw [hnorm y hy, Real.log_pow]
  have log_plus_eq : ∀ y, bounded_dependence_with_constant g Y.τ y → log⁺ (v (z.val (ι y))) = k * log⁺ (w' (z'.val y)) := fun y hy => by
    rw [hnorm y hy, Real.posLog_pow]
  have h_factorial_val : v (((G s).factorial : ℕ) : E) = 1 := by
    obtain ⟨q, hq⟩ := Nat.factorial_dvd_factorial g_le_g_prime
    have h := hfac
    rw [hq, Nat.cast_mul, map_mul] at h
    have h1 := finite_place_rational_bound v (G s).factorial
    have h2 := finite_place_rational_bound v q
    have h3 : 0 ≤ v (q : E) := apply_nonneg _ _
    have h4 : 0 ≤ v ((G s).factorial : E) := apply_nonneg _ _
    nlinarith
  have w_factorial_eq_one : w' (((G s).factorial : ℕ) : M) = 1 := by
    have h := valuation_eq_2 ((G s).factorial : M)
    rw [show (((G s).factorial : M) : E) = ((G s).factorial : E) by push_cast; rfl, h_factorial_val] at h
    exact (pow_eq_one_iff_of_nonneg (apply_nonneg _ _) hk.ne').mp h.symm
  have hbound : log (valuation_subring_data_reduced_basis_valuation.bound (Sum.inr w' : valuation_subring_data_reduced_basis_valuation M) (nat_factorial (G s))) = 0 := by
    simp [valuation_subring_data_reduced_basis_valuation.bound, valuation_subring_data_reduced_basis_valuation.norm, nat_factorial, w_factorial_eq_one]
  have h_rat_expansion_2 : has_rational_expansion s Y.τ := ⟨Y.basis.1, hns, r, hw.1, w, hw.2, aeval_in_gen⟩
  have h_good_hypothesis_4 : Y.good_hypothesis z' (G s) := fun f hf => (complex_sign_to_zmod2 f (evaluation_divisibility_monotone h_iterate_bound_30 hf)).1
  obtain ⟨corollary_Q, hbs, r₂, t, ht, htv, h_formally_rational_2⟩ := hb'
  have h_extra_46 : Y.solution_point_data Y.is_rational_function_at_c z'.val (.inr w') s m b' := by
    refine ⟨corollary_Q, hbs, r₂, t, ht, fun j => ?_, h_formally_rational_2⟩
    have h1 := htv j
    change v (z.val (ι (t j))) ≤ 1 at h1
    change w' (z'.val (t j)) ≤ 1
    rw [hnorm _ (evaluation_divisibility_monotone hsg (ht.2 j))] at h1
    exact (pow_le_one_iff_of_nonneg (apply_nonneg _ _) hk.ne').mp h1
  obtain ⟨u', ⟨h_height_bound_9, h_u_prime_ne_zero⟩, hineq⟩ := (height_with_unity_prepended s n m Y b' M z' (.inr w') h_rat_expansion_2 hms h_good_hypothesis_4).2 h_extra_46
  have hbg : bounded_dependence_with_constant g Y.τ b' := evaluation_divisibility_monotone hsg hbs
  have h_bounded_dep_26 : ∀ l, bounded_dependence_with_constant g Y.τ (u' l) := fun l => evaluation_divisibility_monotone h_iterate_bound_30 (h_height_bound_9 l)
  let B : alg_indep_data_algebraic_independence_bounding := { K := Y.K, τ := Fin n, y := Y.τ, indep := Y.basis.1 }
  have h_card_bound_60 : ∀ l, bounded_dependence_with_constant g Y.τ (Y.τ l) := fun l =>
    evaluation_divisibility_monotone h_iterate_bound_30 ((intro_hypothesis_2.1 B s b' b' hbs hbs).2.2.2.2.1 l)
  have h_lub_zero : bounded_dependence_with_constant g Y.τ (log_sum_over_places Y.D u') := by
    have h := cone_iterate_preservation hG intro_hypothesis_2 Y (hns.trans (g_dominates_identity_bounded_complexity_framework hG s))
      (evaluation_divisibility_monotone (g_dominates_identity_bounded_complexity_framework hG s) hbs) u' h_height_bound_9
    rwa [← Function.iterate_succ_apply G 4 s] at h
  set zero_locus_subset_closure_of_nonvanishing_set := valuation_subring_data_reduced_basis_valuation.cone_relative_height (.inr v) (z.val ∘ (ι ∘ u')) with set_zero_locus_val
  set finite_place_conductor := valuation_subring_data_reduced_basis_valuation.cone_relative_height (.inr w') (z'.val ∘ u') with h_conductor_eq
  have transition_matrix_existence : (0 : ℝ) ≤ k := Nat.cast_nonneg k
  have hm0 : (0 : ℝ) ≤ m := Nat.cast_nonneg m
  have key : ∀ c : ℝ, zero_locus_subset_closure_of_nonvanishing_set ≤ k * finite_place_conductor + c → log (v (z.val (ι b'))) ≤
      m * (X.place_weight_cone_valuation_height_bounds z (.inr v) (ι ∘ u') + c) + X.norm_bound_term z (.inr v) m (ι b') / (s + 1) := by
    intro c hc
    have C_times_plus_T_pow : X.place_weight_cone_valuation_height_bounds z (.inr v) (ι ∘ u') = k * log (w' (z'.val (log_sum_over_places Y.D u'))) - zero_locus_subset_closure_of_nonvanishing_set := by
      unfold transcendence_cone_data.place_weight_cone_valuation_height_bounds
      rw [← h_degree_bound_52]
      change log (v _) - _ = _
      rw [nonvanishing_log_representation _ h_lub_zero]
    have nonvanishing_product_lambda_action_and_filtration : X.norm_bound_term z (.inr v) m (ι b') = k * Y.norm_bound_term z' (.inr w') m b' := by
      unfold transcendence_cone_data.norm_bound_term
      change log⁺ (v _) + 2 * m * ∑ l, log⁺ (v (z.val (X.τ l))) =
        k * (log⁺ (w' _) + 2 * m * ∑ l, log⁺ (w' (z'.val (Y.τ l))))
      have hτ : ∀ l, log⁺ (v (z.val (X.τ l))) = k * log⁺ (w' (z'.val (Y.τ l))) := fun l => by
        rw [← log_plus_eq _ (h_card_bound_60 l), ← congrFun h_reg_witness l]; rfl
      rw [log_plus_eq _ hbg, Finset.sum_congr rfl (fun l _ => hτ l), ← Finset.mul_sum]
      ring
    have h_height_inequality : log (w' (z'.val b')) ≤ m * (log (w' (z'.val (log_sum_over_places Y.D u'))) - finite_place_conductor) +
        Y.norm_bound_term z' (.inr w') m b' / (s + 1) := by
      have h := hineq
      unfold transcendence_cone_data.place_weight_cone_valuation_height_bounds at h
      rw [hbound, add_zero] at h
      exact h
    rw [C_times_plus_T_pow, nonvanishing_product_lambda_action_and_filtration, nonvanishing_log_representation _ hbg, mul_div_assoc]
    have h1 := mul_le_mul_of_nonneg_left h_height_inequality transition_matrix_existence
    have h2 := mul_le_mul_of_nonneg_left hc hm0
    nlinarith
  have hframe : X.base_change_fiber_data (G' s) (ι ∘ u') :=
    ⟨fun l => (h_size_param _ _).2 (evaluation_divisibility_monotone g_le_g_prime (h_height_bound_9 l)), by
      rw [← h_degree_bound_52]; exact (map_ne_zero ι).mpr h_u_prime_ne_zero⟩
  have integrality_under_hasse_derivative_property : place_factors_through_base F v (Set.range (z.val ∘ (ι ∘ u'))) := by
    intro a ha
    refine h_c_prime_3 a ((IntermediateField.adjoin_le_iff.mpr ?_) ha)
    rintro _ ⟨l, rfl⟩
    exact (h_lc_bound _).1 (h_j_bound_5 (u' l) (h_bounded_dep_26 l)).2
  by_cases cubic_diophantine_bound_for_helper_fn : ∀ l, w' (z'.val (u' l)) = 1
  · have hunit : ∀ l, v (z.val ((ι ∘ u') l)) = 1 := fun l => by
      change v (z.val (ι (u' l))) = 1
      rw [hnorm _ (h_bounded_dep_26 l), cubic_diophantine_bound_for_helper_fn l, one_pow]
    have h_conductor_zero : finite_place_conductor = 0 := by
      have hex : ¬ ∃ i, valuation_subring_data_reduced_basis_valuation.norm (Sum.inr w' : valuation_subring_data_reduced_basis_valuation M) ((z'.val ∘ u') i) ≠ 1 :=
        fun ⟨i, hi⟩ => hi (cubic_diophantine_bound_for_helper_fn i)
      simp only [h_conductor_eq, valuation_subring_data_reduced_basis_valuation.cone_relative_height, hex, ↓reduceIte]
    have h_zero_locus : zero_locus_subset_closure_of_nonvanishing_set = 0 := by
      have hex : ¬ ∃ i, valuation_subring_data_reduced_basis_valuation.norm (Sum.inr v : valuation_subring_data_reduced_basis_valuation E) ((z.val ∘ (ι ∘ u')) i) ≠ 1 :=
        fun ⟨i, hi⟩ => hi (hunit i)
      simp only [set_zero_locus_val, valuation_subring_data_reduced_basis_valuation.cone_relative_height, hex, ↓reduceIte]
    exact ⟨ι ∘ u', 0, hframe, integrality_under_hasse_derivative_property, Or.inl ⟨rfl, hunit⟩, key 0 (by rw [h_conductor_zero, h_zero_locus]; simp)⟩
  · simp only [not_forall] at cubic_diophantine_bound_for_helper_fn
    have h_finite_place_conductor : finite_place_conductor = valuation_subring_data_reduced_basis_valuation.cone_height (.inr w') := by
      have hex : ∃ i, valuation_subring_data_reduced_basis_valuation.norm (Sum.inr w' : valuation_subring_data_reduced_basis_valuation M) ((z'.val ∘ u') i) ≠ 1 := cubic_diophantine_bound_for_helper_fn
      simp only [h_conductor_eq, valuation_subring_data_reduced_basis_valuation.cone_relative_height, hex, ↓reduceIte]
    have h_log_norm_nonneg : 0 ≤ valuation_subring_data_reduced_basis_valuation.cone_height (.inr v : valuation_subring_data_reduced_basis_valuation E) := Real.log_natCast_nonneg _
    have h_locus_subset_closure : zero_locus_subset_closure_of_nonvanishing_set ≤ valuation_subring_data_reduced_basis_valuation.cone_height (.inr v) := by
      rw [set_zero_locus_val, valuation_subring_data_reduced_basis_valuation.cone_relative_height]
      split_ifs
      exacts [le_rfl, h_log_norm_nonneg]
    obtain ⟨a, ha⟩ := h_c_prime_3 (ϖ : E) ((h_lc_bound _).1 ϖ.2)
    have h_int_valuation_eq : v (ϖ : E) = w' ϖ ^ k := valuation_eq_2 ϖ
    have h_pos_w_varpi : 0 < w' ϖ := FinitePlace.pos_iff.mpr h_varpi_ne_zero
    refine ⟨ι ∘ u', valuation_subring_data_reduced_basis_valuation.cone_height (.inr v) - k * valuation_subring_data_reduced_basis_valuation.cone_height (.inr w'), hframe, integrality_under_hasse_derivative_property, Or.inr ⟨a, ?_, ?_, ?_⟩,
      key _ (by rw [h_finite_place_conductor]; linarith)⟩
    · rintro rfl
      rw [map_zero, map_zero, h_int_valuation_eq] at ha
      exact (pow_ne_zero _ h_pos_w_varpi.ne') ha
    · rw [← ha, h_int_valuation_eq]
      exact pow_lt_one₀ h_pos_w_varpi.le deficiency_eq_one hk.ne'
    · rw [← ha, h_int_valuation_eq, Real.log_pow, h_prop_6]
      linarith

end bounded_height_framework.height_bound_conjectures_2.Cone
