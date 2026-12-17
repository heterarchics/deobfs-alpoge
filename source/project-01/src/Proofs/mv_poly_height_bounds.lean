module
public import Proofs.bounded_exponent_integral_presentation
public import Proofs.adjoin_minimal_poly
public import Proofs.integral_dependence_degree
public import Proofs.fast_growing_iterate_bounds

@[expose] public section

noncomputable section

namespace bounded_height_framework_2.bounded_integral_presentation
open MvPolynomial bounded_height_framework_2.V.primcodable_structure

section approximation_condition_weighted_triple_approximation
variable {σ : Type}

theorem mv_poly_height_mono {g g' : ℕ} (h : g ≤ g') {P : MvPolynomial σ ℤ} (hP : bounded_height_number_field_conditions g P) :
    bounded_height_number_field_conditions g' P :=
  (bounded_poly_closure_properties_holds σ σ g g' P 0).1 h hP

theorem mv_poly_height_constant {g : ℕ} (m : ℤ) (hm : m.natAbs ≤ 2 ^ g) : bounded_height_number_field_conditions g (C m : MvPolynomial σ ℤ) :=
  (bounded_poly_closure_properties_holds σ σ g g 0 0).2.2.2.1 m hm

theorem isDiv_mul {g g' : ℕ} {P Q : MvPolynomial σ ℤ} (hP : bounded_height_number_field_conditions g P) (hQ : bounded_height_number_field_conditions g' Q) :
    bounded_height_number_field_conditions (g + g') (P * Q) :=
  (bounded_poly_closure_properties_holds σ σ g g' P Q).2.2.2.2.2.2.1 hP hQ

theorem isDiv_pow {g : ℕ} {P : MvPolynomial σ ℤ} (hP : bounded_height_number_field_conditions g P) (k : ℕ) :
    bounded_height_number_field_conditions (k * g) (P ^ k) :=
  (bounded_poly_closure_properties_holds σ σ g g P P).2.2.2.2.2.2.2.1 hP k

theorem mv_poly_height_sum_prod {τ : Type} {g : ℕ} (s : Finset τ) (f : τ → MvPolynomial σ ℤ)
    (hf : ∀ i ∈ s, bounded_height_number_field_conditions g (f i)) :
    bounded_height_number_field_conditions (g + s.card) (∑ i ∈ s, f i) ∧ bounded_height_number_field_conditions (s.card * g) (∏ i ∈ s, f i) :=
  (bounded_poly_closure_properties_holds σ τ g g 0 0).2.2.2.2.2.2.2.2.2.2.2.2.1 s f hf

theorem poly_mv_height_mono {g g' : ℕ} (h : g ≤ g') {q : Polynomial (MvPolynomial σ ℤ)}
    (hq : bounded_univariate_poly_of_mv g q) : bounded_univariate_poly_of_mv g' q :=
  ⟨hq.1.trans h, fun k => mv_poly_height_mono h (hq.2 k)⟩

end approximation_condition_weighted_triple_approximation

theorem alg_indep_data_algebraic_independence_bounding.smooth_nonvanishing_theta_structure.mono' {E : alg_indep_data_algebraic_independence_bounding} {g g' : ℕ} {ι : Type} [Fintype ι] {w : ι → E.K}
    (hw : E.smooth_nonvanishing_theta_structure g w) (h : g ≤ g') : E.smooth_nonvanishing_theta_structure g' w :=
  ⟨hw.1.trans h, hw.2.1.trans h, fun l => approx_bound_monotone_degree h (hw.2.2 l)⟩

theorem integral_element_height_bound_bounded_integral_presentation {G : ℕ → ℕ} (hG : good_basis_data G) (hInt : size_bound_class.Integral G)
    (h_extra_param_2 : size_bound_class.Quot G) (E : alg_indep_data_algebraic_independence_bounding) (s r : ℕ) (u : Fin r → E.K) (hu : E.smooth_nonvanishing_theta_structure s u) {κ : Type}
    [Fintype κ] (x : κ → E.K) (hκ : Fintype.card κ ≤ s) (hx : ∀ l, bounded_dependence_with_constant s E.y (x l))
    (hxi : ∀ l, IsIntegral (Algebra.adjoin (gen (Empty.elim : Empty → E.K)) (Set.range u)) (x l)) :
    ∃ (N : ℕ) (P : κ → Polynomial (MvPolynomial (Fin r) ℤ)), 0 < N ∧ N ≤ G^[9] s ∧
      ∀ l, (P l).Monic ∧ bounded_univariate_poly_of_mv (G^[9] s) (P l) ∧
        (P l).eval₂ (aeval u).toRingHom ((N : E.K) * x l) = 0 := by
  classical
  have hr : r ≤ s := by simpa using hu.2.1
  have hc : ∀ s', s ≤ s' → E.smooth_nonvanishing_theta_structure s' (Empty.elim : Empty → E.K) :=
    fun s' h => ⟨hu.1.trans h, by simp, fun e => e.elim⟩
  have hW := fun l => hInt E s Empty (Fin r) Empty.elim u (x l) (hc s le_rfl) hu (hx l) (hxi l)
  choose W h_int_structure zero_le_w_mul_d w_continuous_on hWr using hW
  have hs1 : s ≤ G s := (good_basis_data.B_lt_C hG s).le
  have hq : ∀ t : κ × ℕ × (Fin r →₀ ℕ), ∃ a b : ℤ, b ≠ 0 ∧
      (b : E.K) * (((W t.1).coeff t.2.1).coeff t.2.2 : E.K) = a ∧
      a.natAbs ≤ 2 ^ G (G s) ∧ b.natAbs ≤ 2 ^ G (G s) := fun t =>
    algebraic_number_from_empty_vars (h_extra_param_2 E (G s) Empty Empty.elim _ (hc _ hs1)
      ((w_continuous_on t.1 t.2.1).2 t.2.2) (((W t.1).coeff t.2.1).coeff t.2.2).2)
  choose hermitian_bilinear_form_pure field_hom_surjective_on_algebraic semiconj_property alg_closed_map hqa hqb using hq
  set S : Finset (κ × ℕ × (Fin r →₀ ℕ)) :=
    Finset.univ ×ˢ (Finset.range (G s + 1) ×ˢ bounded_exponent_finsupp_set_bounded_integral_presentation r (G s)) with hS
  obtain ⟨N, valuation_bound_submodule, h_factorial_bound, theta_nonvanishing⟩ := clear_rational_denominators S
    (fun t => (((W t.1).coeff t.2.1).coeff t.2.2 : E.K)) hermitian_bilinear_form_pure field_hom_surjective_on_algebraic (G (G s))
    (fun t _ => semiconj_property t) (fun t _ => alg_closed_map t) (fun t _ => hqa t) (fun t _ => hqb t)
  set B := G (G s) * S.card with hB
  have hz : ∀ l k a, ∃ z : ℤ, (z : E.K) = N * algebraMap (gen (Empty.elim : Empty → E.K)) E.K
      (((W l).coeff k).coeff a) ∧ z.natAbs ≤ 2 ^ B := by
    intro l k a
    by_cases h : (l, k, a) ∈ S
    · exact theta_nonvanishing _ h
    · have h0 : ((W l).coeff k).coeff a = 0 := by
        simp only [S, Finset.mem_product, Finset.mem_univ, true_and, Finset.mem_range,
          not_and_or] at h
        rcases h with hk | ha
        · rw [Polynomial.coeff_eq_zero_of_natDegree_lt (by have := zero_le_w_mul_d l; omega)]
          simp
        · exact MvPolynomial.notMem_support_iff.mp fun hm =>
            ha (support_subset_bounded_exponents (w_continuous_on l k).1 hm)
      exact ⟨0, by simp [h0], by simp⟩
  have hP := fun l => monic_poly_integer_lift_scaled_root u (W l) (h_int_structure l) (x l) (hWr l) N (G s) B h_factorial_bound
    (zero_le_w_mul_d l) (fun k => (w_continuous_on l k).1) (hz l)
  choose P p_eq_maximal_ideal h_p hPb h_t_3 using hP
  have unit_witt_vector : 1 ≤ G^[1] s := by
    rw [Function.iterate_one]; have := good_basis_data.g_lower_bound_linear hG s; omega
  have h_g_iterate_bound : G s + 1 ≤ G^[2] s := good_basis_data.norm_add_le_of_le_padic_norm_bounds_and_embeddings hG (i := 1) le_rfl unit_witt_vector
  have hcard : S.card ≤ G^[5] s := by
    have e2 : (G s + 1) ^ r ≤ G^[3] s := good_basis_data.two_pow_q_le_C hG h_g_iterate_bound (hr.trans (good_basis_data.iterate_G_ge_b hG 2 s))
    have phi_preserves_sum_condition : (G s + 1) * (bounded_exponent_finsupp_set_bounded_integral_presentation r (G s)).card ≤ G^[4] s :=
      good_basis_data.valuation_mul_mono hG (good_basis_data.up hG h_g_iterate_bound (by norm_num)) ((bounded_exponent_finsupp_card_le r (G s)).trans e2)
    have bounded_rational_projection_from_linear_map : Fintype.card κ * ((G s + 1) * (bounded_exponent_finsupp_set_bounded_integral_presentation r (G s)).card) ≤ G^[5] s :=
      good_basis_data.valuation_mul_mono hG (hκ.trans (good_basis_data.iterate_G_ge_b hG 4 s)) phi_preserves_sum_condition
    simpa [S, Finset.card_product] using bounded_rational_projection_from_linear_map
  have chain_link : B ≤ G^[6] s := good_basis_data.valuation_mul_mono hG (good_basis_data.lift_iterate_monotone hG (i := 2) (by norm_num) le_rfl) hcard
  have field_extension_transfer : 2 ^ B ≤ G^[7] s := good_basis_data.two_pow_le_V_pow hG chain_link
  have homogeneous_poly_eval_bound_galois_valuation_analytic_structure : (r + B + 1) * (G s + 1) ≤ G^[9] s := by
    have e1 : r + B ≤ G^[7] s := good_basis_data.norm_add_le_of_le_padic_norm_bounds_and_embeddings hG (hr.trans (good_basis_data.iterate_G_ge_b hG 6 s)) chain_link
    have e2 : r + B + 1 ≤ G^[8] s := good_basis_data.norm_add_le_of_le_padic_norm_bounds_and_embeddings hG e1 ((Nat.one_le_two_pow).trans field_extension_transfer)
    have phi_preserves_sum_condition : G s + 1 ≤ G^[8] s := good_basis_data.up hG h_g_iterate_bound (by norm_num)
    exact good_basis_data.valuation_mul_mono hG e2 phi_preserves_sum_condition
  refine ⟨N, P, valuation_bound_submodule, (h_factorial_bound.trans field_extension_transfer).trans (good_basis_data.lift_iterate_monotone hG (by norm_num) le_rfl), fun l =>
    ⟨p_eq_maximal_ideal l, poly_mv_height_mono homogeneous_poly_eval_bound_galois_valuation_analytic_structure (hPb l), h_t_3 l⟩⟩

theorem exists_represents_zero_val {G : ℕ → ℕ} (hG : good_basis_data G) (theta_span_submodule_2 : size_bound_class.Span G) (h_extra_param_2 : size_bound_class.Quot G)
    (E : alg_indep_data_algebraic_independence_bounding) (s m : ℕ) (θ x : E.K) (hθ : E.smooth_nonvanishing_theta_structure s fun j : Fin m => θ ^ (j : ℕ))
    (hy : E.smooth_nonvanishing_theta_structure s E.y) (hx : bounded_dependence_with_constant s E.y x)
    (hmem : x ∈ Submodule.span (gen E.y) (Set.range fun j : Fin m => θ ^ (j : ℕ))) :
    ∃ (a : Fin m → E.K) (p q : Fin m → MvPolynomial E.τ ℤ), x = ∑ j, a j * θ ^ (j : ℕ) ∧
      ∀ j, bounded_dependence_with_constant (G s) E.y (a j) ∧ bounded_height_number_field_conditions (G (G s)) (p j) ∧ bounded_height_number_field_conditions (G (G s)) (q j) ∧
        aeval E.y (q j) ≠ 0 ∧ aeval E.y (q j) * a j = aeval E.y (p j) := by
  obtain ⟨a, ha, hxa⟩ := theta_span_submodule_2 E s E.τ (Fin m) E.y _ x hy hθ hx hmem
  have hq : ∀ j, bounded_rational_expression (G (G s)) E.y (a j) := fun j =>
    h_extra_param_2 E (G s) E.τ E.y (a j) (alg_indep_data_algebraic_independence_bounding.smooth_nonvanishing_theta_structure.mono' hy (good_basis_data.B_lt_C hG s).le) (ha j).2 (ha j).1
  choose p q hp hq' zero_character_bounded_denominator hpq using hq
  exact ⟨a, p, q, hxa, fun j => ⟨(ha j).2, hp j, hq' j, zero_character_bounded_denominator j, hpq j⟩⟩

theorem trivial_eventually_dominated : transcendental_ratio_existence := by
  intro G G' hL hS h_contradiction_2 hPL h_weighted_homog_sum E g ι _ w hw
  classical
  obtain ⟨⟨h_extra_40, h_intro_var_72, h_intro_ctx, -, h_extra_param_2, theta_span_submodule_2, -, -, -, -, hInt, -⟩, -⟩ := hS
  have hG : good_basis_data G := hL.1
  have it : ∀ k, G (G^[k] g) = G^[k + 1] g := fun k => (Function.iterate_succ_apply' G k g).symm
  have iterate_tower_exp_ge_identity : ∀ {i j : ℕ}, i ≤ j → G^[i] g ≤ G^[j] g := fun h => good_basis_data.lift_iterate_monotone hG h le_rfl
  have g_le_b : ∀ k, g ≤ G^[k] g := fun k => good_basis_data.iterate_G_ge_b hG k g
  have pos : ∀ k, 1 ≤ G^[k + 1] g := fun k => by
    rw [← it]; have := good_basis_data.g_lower_bound_linear hG (G^[k] g); omega
  have hc : ∀ s, g ≤ s → E.smooth_nonvanishing_theta_structure s (Empty.elim : Empty → E.K) :=
    fun s h => ⟨hw.1.trans h, by simp, fun e => e.elim⟩
  obtain ⟨r, ℓ, hℓ, h_im_pos_2, hind, h_final_7⟩ := h_contradiction_2 E g Empty ι Empty.elim w (hc g le_rfl) hw
  set u : Fin r → E.K := fun k => ∑ i, (ℓ k i : E.K) * w i with h_u_exists_2
  have hu : AlgebraicIndependent ℚ u := algebraic_independence_over_q hind
  have hr : r ≤ G g := by simpa using h_im_pos_2.2.1
  have h_good_tuple_approx : ∀ k, 1 ≤ k → E.smooth_nonvanishing_theta_structure (G^[k] g) u := fun k hk =>
    alg_indep_data_algebraic_independence_bounding.smooth_nonvanishing_theta_structure.mono' h_im_pos_2 (by simpa using iterate_tower_exp_ge_identity (i := 1) hk)
  have hw' : ∀ k, E.smooth_nonvanishing_theta_structure (G^[k] g) w := fun k => alg_indep_data_algebraic_independence_bounding.smooth_nonvanishing_theta_structure.mono' hw (g_le_b k)
  obtain ⟨N, P, valuation_bound_submodule, h_factorial_bound, hP⟩ := integral_element_height_bound_bounded_integral_presentation hG hInt h_extra_param_2 E (G g) r u h_im_pos_2 w
    (hw.2.1.trans (good_basis_data.B_lt_C hG g).le) (fun l => approx_bound_monotone_degree (good_basis_data.B_lt_C hG g).le (hw.2.2 l)) h_final_7
  have n_le_iterate_g : N ≤ G^[10] g := h_factorial_bound
  obtain ⟨n, hn, hprim⟩ := hPL E (G g) (Fin r) ι u w h_im_pos_2 (alg_indep_data_algebraic_independence_bounding.smooth_nonvanishing_theta_structure.mono' hw (good_basis_data.B_lt_C hG g).le)
    fun l => is_integral_implies_is_algebraic (h_final_7 l)
  set ϑ : E.K := ∑ i, (n i : E.K) * w i with h_threshold_pos
  set θ : E.K := ∑ l, (n l : E.K) * ((N : E.K) * w l) with theta_def_2
  have hθ : θ = (N : E.K) * ϑ := by
    rw [theta_def_2, h_threshold_pos, Finset.mul_sum]
    exact Finset.sum_congr rfl fun l _ => by ring
  set prim : MvPolynomial ι ℤ := ∑ l, C ((N : ℤ) * n l) * X l with h_prim_def
  have h_aeval_eq_8 : aeval w prim = θ := by
    simp only [h_prim_def, theta_def_2, map_sum, map_mul, aeval_X, eq_intCast, map_natCast, map_intCast]
    exact Finset.sum_congr rfl fun l _ => by ring
  have bounded_height : bounded_height_number_field_conditions (G^[13] g) prim := by
    have h1 : ∀ l, ((N : ℤ) * n l).natAbs ≤ 2 ^ G^[11] g := fun l => by
      rw [Int.natAbs_mul, Int.natAbs_natCast]
      refine (good_basis_data.valuation_mul_mono hG n_le_iterate_g ((hn l).trans (iterate_tower_exp_ge_identity (i := 2) (by norm_num)))).trans
        (Nat.lt_two_pow_self).le
    refine mv_poly_height_mono ?_ (mv_poly_coefficient_bound_ball_containment _ _ h1)
    have e1 : G^[11] g + 1 ≤ G^[12] g := good_basis_data.norm_add_le_of_le_padic_norm_bounds_and_embeddings hG le_rfl (pos 10)
    exact good_basis_data.norm_add_le_of_le_padic_norm_bounds_and_embeddings hG e1 ((hw.2.1.trans (g_le_b 12)))
  obtain ⟨M, m_le_threshold, hM⟩ := minimal_poly_linear_combination hu (fun l => (N : E.K) * w l) n P (fun l => (hP l).1)
    fun l => (hP l).2.2
  change ∀ q : Polynomial (MvPolynomial (Fin r) ℤ), q.eval₂ (aeval u).toRingHom θ = 0 ↔ M ∣ q
    at hM
  have h_eval_zero_8 : M.eval₂ (aeval u).toRingHom θ = 0 := (hM M).2 dvd_rfl
  have integral_in_adjoin : IsIntegral (Algebra.adjoin (gen (Empty.elim : Empty → E.K)) (Set.range u)) θ := by
    refine IsIntegral.sum _ fun l _ => ?_
    refine IsIntegral.mul ?_ (IsIntegral.mul ?_ (h_final_7 l))
    · simpa using isIntegral_algebraMap
        (R := Algebra.adjoin (gen (Empty.elim : Empty → E.K)) (Set.range u)) (A := E.K)
        (x := ((n l : ℤ) : Algebra.adjoin (gen (Empty.elim : Empty → E.K)) (Set.range u)))
    · simpa using isIntegral_algebraMap
        (R := Algebra.adjoin (gen (Empty.elim : Empty → E.K)) (Set.range u)) (A := E.K)
        (x := ((N : ℕ) : Algebra.adjoin (gen (Empty.elim : Empty → E.K)) (Set.range u)))
  have h_bounded_dependence : ∀ j, j ≤ G^[23] g → bounded_dependence_with_constant (G^[25] g) E.y (θ ^ j) := fun j hj => by
    have hb : bounded_height_number_field_conditions (G^[24] g) (prim ^ j) :=
      mv_poly_height_mono (good_basis_data.valuation_mul_mono hG hj (iterate_tower_exp_ge_identity (i := 13) (j := 23) (by norm_num)))
        (isDiv_pow bounded_height j)
    rw [← it]
    refine (h_intro_var_72 E (G^[24] g) ι).1 w _ (fun l => (hw' 24).2.2 l) ⟨prim ^ j, 1, hb, ?_, by simp, ?_⟩
    · simpa using mv_poly_height_constant (σ := ι) (g := G^[24] g) 1 (by simp [Nat.one_le_two_pow])
    · simp [h_aeval_eq_8]
  have aeval_eq_sum_x : bounded_dependence_with_constant (G^[14] g) E.y θ := by
    rw [← it]
    refine (h_intro_var_72 E (G^[13] g) ι).1 w θ (fun l => (hw' 13).2.2 l) ⟨prim, 1, bounded_height, ?_, by simp, ?_⟩
    · simpa using mv_poly_height_constant (σ := ι) (g := G^[13] g) 1 (by simp [Nat.one_le_two_pow])
    · simp [h_aeval_eq_8]
  obtain ⟨h_height_bound_6, one_point_action, h_bound_130, -, h_eval_zero_3⟩ := integral_element_height_bound_bounded_integral_presentation hG hInt h_extra_param_2 E (G^[14] g) r u
    (h_good_tuple_approx 14 (by norm_num)) (fun _ : Unit => θ) (by simpa using pos 13)
    (fun _ => aeval_eq_sum_x) fun _ => integral_in_adjoin
  have hm : M.natDegree ≤ G^[23] g := by
    refine (degree_bound_scaled_root u M θ hM (one_point_action ()) (h_eval_zero_3 ()).1 h_height_bound_6 h_bound_130.ne' (h_eval_zero_3 ()).2.2).trans ?_
    have := (h_eval_zero_3 ()).2.1.1
    rw [← Function.iterate_add_apply] at this
    simpa using this
  have not_indep_x : ∀ x : E.K, bounded_dependence_with_constant (G^[25] g) E.y x →
      IsIntegral (Algebra.adjoin (gen (Empty.elim : Empty → E.K)) (Set.range u)) x →
      bounded_dependence_with_constant (G^[26] g) u x := fun x hx hxi => by
    rw [← it]
    refine h_intro_ctx E (G^[25] g) (Option (Fin r)) (fun o => o.elim x u) ⟨(hw' 25).1, ?_, ?_⟩
      (integral_element_breaks_independence hxi)
    · simpa using good_basis_data.norm_add_le_of_le_padic_norm_bounds_and_embeddings hG (hr.trans (iterate_tower_exp_ge_identity (i := 1) (j := 24) (by norm_num))) (pos 23)
    · rintro (_ | k)
      · exact hx
      · exact (h_good_tuple_approx 25 (by norm_num)).2.2 k
  let E' : alg_indep_data_algebraic_independence_bounding := { K := E.K, τ := Fin r, y := u, indep := hu }
  have card_le_iterate : Fintype.card E'.τ ≤ G^[26] g := by
    simp only [E', Fintype.card_fin]; exact hr.trans (iterate_tower_exp_ge_identity (i := 1) (j := 26) (by norm_num))
  have truncated_gauge_approx_2 : E'.smooth_nonvanishing_theta_structure (G^[26] g) E'.y :=
    ⟨card_le_iterate, card_le_iterate, fun k => approx_bound_monotone_degree (pos 25) (bounded_dependence_degree_one_base_case u k)⟩
  have h_gauge_approx_7 : E'.smooth_nonvanishing_theta_structure (G^[26] g) fun j : Fin M.natDegree => θ ^ (j : ℕ) :=
    ⟨truncated_gauge_approx_2.1, by simpa using hm.trans (iterate_tower_exp_ge_identity (i := 23) (j := 26) (by norm_num)), fun j =>
      not_indep_x _ (h_bounded_dependence j (by have := j.2; omega)) (integral_in_adjoin.pow _)⟩
  have theta_series_in_adjoin : ∀ x ∈ IntermediateField.adjoin (gen u) {ϑ},
      x ∈ Submodule.span (gen u) (Set.range fun j : Fin M.natDegree => θ ^ (j : ℕ)) :=
    fun x hx => adjoin_element_in_span_powers_order_integral_closure u M m_le_threshold θ h_eval_zero_8 N valuation_bound_submodule.ne' ϑ hθ x hx
  have theta_eventually_lt : θ ^ M.natDegree ∈ IntermediateField.adjoin (gen u) {ϑ} := by
    rw [hθ]
    exact pow_mem (mul_mem (natCast_mem _ _) (IntermediateField.mem_adjoin_simple_self _ _)) _
  obtain ⟨a, p, q, zero_lin_term_eq_one, represents_zero⟩ := exists_represents_zero_val hG theta_span_submodule_2 h_extra_param_2 E' (G^[26] g) M.natDegree θ
    (θ ^ M.natDegree) h_gauge_approx_7 truncated_gauge_approx_2
    (not_indep_x _ (h_bounded_dependence M.natDegree hm) (integral_in_adjoin.pow _)) (theta_series_in_adjoin _ theta_eventually_lt)
  have ha : ∀ j, a j = -aeval u (M.coeff j) := by
    have h0 := linear_independence_powers_root u M m_le_threshold θ hM (fun j => a j + aeval u (M.coeff j))
      (fun j => p j + q j * M.coeff j) q (fun j => (represents_zero j).2.2.2.1)
      (fun j => by
        have h := (represents_zero j).2.2.2.2
        change aeval u (q j) * a j = aeval u (p j) at h
        rw [map_add, map_mul, ← h]; ring) (by
        simp only [add_mul, Finset.sum_add_distrib]
        rw [← zero_lin_term_eq_one, monic_poly_root_expansion u M m_le_threshold θ h_eval_zero_8]
        ring)
    exact fun j => eq_neg_of_add_eq_zero_left (h0 j)
  have combined_geometry_hyp : ∀ j : Fin M.natDegree, bounded_height_number_field_conditions (G^[29] g) (M.coeff j) := fun j => by
    have h1 : bounded_dependence_with_constant (G^[28] g) E'.y (-a j) := by
      rw [← it]; exact (h_extra_40 E' (G^[27] g) (a j) (a j) (by rw [← it]; exact (represents_zero j).1)
        (by rw [← it]; exact (represents_zero j).1)).2.2.1
    rw [← it]
    refine h_weighted_homog_sum E' (G^[28] g) (M.coeff j) (card_le_iterate.trans (iterate_tower_exp_ge_identity (by norm_num))) ?_
    simpa [E', ha] using h1
  have h_aeval_eq_submodule : ∀ l, ∃ (a : Fin M.natDegree → E.K) (p q : Fin M.natDegree → MvPolynomial (Fin r) ℤ),
      w l = ∑ j, a j * θ ^ (j : ℕ) ∧ ∀ j, bounded_height_number_field_conditions (G^[28] g) (p j) ∧ bounded_height_number_field_conditions (G^[28] g) (q j) ∧
        aeval u (q j) ≠ 0 ∧ aeval u (q j) * a j = aeval u (p j) := fun l => by
    obtain ⟨a, p, q, hx, h⟩ := exists_represents_zero_val hG theta_span_submodule_2 h_extra_param_2 E' (G^[26] g) M.natDegree θ (w l) h_gauge_approx_7
      truncated_gauge_approx_2 (not_indep_x _ (approx_bound_monotone_degree (g_le_b 25) (hw.2.2 l)) (h_final_7 l)) (theta_series_in_adjoin _ (hprim l))
    refine ⟨a, p, q, hx, fun j => ⟨?_, ?_, (h j).2.2.2.1, (h j).2.2.2.2⟩⟩
    · rw [← it, ← it]; exact (h j).2.1
    · rw [← it, ← it]; exact (h j).2.2.1
  choose a' p' q' h_witness_36 hpq' using h_aeval_eq_submodule
  set den : MvPolynomial (Fin r) ℤ := ∏ t : ι × Fin M.natDegree, q' t.1 t.2 with rename_eq_x
  set num : ι → Polynomial (MvPolynomial (Fin r) ℤ) := fun l => ∑ j : Fin M.natDegree,
    Polynomial.C (p' l j * ∏ t ∈ Finset.univ.erase (l, j), q' t.1 t.2) * Polynomial.X ^ (j : ℕ)
    with h_with
  set base : Fin r → MvPolynomial ι ℤ := fun k => ∑ i, C (ℓ k i) * X i with base_def
  have homogeneous_poly_bound : (aeval w).comp (aeval base) = (aeval u : MvPolynomial (Fin r) ℤ →ₐ[ℤ] E.K) :=
    MvPolynomial.algHom_ext fun k => by
      simp [base_def, h_u_exists_2, map_sum, map_mul, aeval_X]
  have hcomp : ∀ p, aeval w (aeval base p) = aeval u p := fun p => AlgHom.congr_fun homogeneous_poly_bound p
  have key : ∀ (P₀ : Polynomial (MvPolynomial (Fin r) ℤ)) (x : MvPolynomial ι ℤ),
      aeval w (P₀.eval₂ (aeval base).toRingHom x) = P₀.eval₂ (aeval u).toRingHom (aeval w x) := by
    intro P₀ x
    have h := Polynomial.hom_eval₂ P₀ (aeval base).toRingHom (aeval w).toRingHom x
    have h2 : (aeval w).toRingHom.comp (aeval base).toRingHom = (aeval u).toRingHom :=
      RingHom.ext hcomp
    rw [h2] at h
    exact h
  have finrank_eq_card_4 : Fintype.card (ι × Fin M.natDegree) ≤ G^[24] g := by
    rw [Fintype.card_prod, Fintype.card_fin]
    exact good_basis_data.valuation_mul_mono hG (hw.2.1.trans (g_le_b 23)) hm
  have hden : bounded_height_number_field_conditions (G^[29] g) den :=
    mv_poly_height_mono (good_basis_data.valuation_mul_mono hG (good_basis_data.up hG finrank_eq_card_4 (by norm_num)) le_rfl)
      (mv_poly_height_sum_prod Finset.univ _ fun t _ => (hpq' t.1 t.2).2.1).2
  have h_bounded_height_iter : ∀ l j, bounded_height_number_field_conditions (G^[30] g) (p' l j * ∏ t ∈ Finset.univ.erase (l, j), q' t.1 t.2) :=
    fun l j => by
      have h1 := (mv_poly_height_sum_prod (Finset.univ.erase (l, j)) (fun t => q' t.1 t.2)
        fun t _ => (hpq' t.1 t.2).2.1).2
      have h2 : (Finset.univ.erase (l, j)).card * G^[28] g ≤ G^[29] g :=
        good_basis_data.valuation_mul_mono hG (((Finset.card_erase_le).trans (by simp)).trans
          (good_basis_data.up hG finrank_eq_card_4 (by norm_num))) le_rfl
      exact mv_poly_height_mono (good_basis_data.norm_add_le_of_le_padic_norm_bounds_and_embeddings hG (iterate_tower_exp_ge_identity (by norm_num)) h2)
        (isDiv_mul (hpq' l j).1 h1)
  have hnum : ∀ l, bounded_univariate_poly_of_mv (G^[31] g) (num l) := fun l => by
    refine ⟨?_, fun k => ?_⟩
    · refine (Polynomial.natDegree_sum_le_of_forall_le _ _ fun j _ =>
        (Polynomial.natDegree_C_mul_X_pow_le _ _).trans j.2.le).trans
        (hm.trans (iterate_tower_exp_ge_identity (by norm_num)))
    · simp only [h_with, Polynomial.finsetSum_coeff, Polynomial.coeff_C_mul_X_pow]
      have h := (mv_poly_height_sum_prod (σ := Fin r) (g := G^[30] g) Finset.univ
        (fun j : Fin M.natDegree => if k = (j : ℕ) then
          p' l j * ∏ t ∈ Finset.univ.erase (l, j), q' t.1 t.2 else 0) fun j _ => by
            split_ifs
            · exact h_bounded_height_iter l j
            · exact (bounded_poly_closure_properties_holds (Fin r) (Fin r) (G^[30] g) 0 0 0).2.1).1
      refine mv_poly_height_mono ?_ h
      rw [Finset.card_univ, Fintype.card_fin]
      exact good_basis_data.norm_add_le_of_le_padic_norm_bounds_and_embeddings hG le_rfl (hm.trans (iterate_tower_exp_ge_identity (by norm_num)))
  have hMb : bounded_univariate_poly_of_mv (G^[29] g) M := by
    refine ⟨hm.trans (iterate_tower_exp_ge_identity (by norm_num)), fun k => ?_⟩
    rcases lt_trichotomy k M.natDegree with hk | hk | hk
    · exact combined_geometry_hyp ⟨k, hk⟩
    · rw [hk, m_le_threshold.coeff_natDegree]
      exact mv_poly_height_constant 1 (Nat.one_le_two_pow)
    · rw [Polynomial.coeff_eq_zero_of_natDegree_lt hk]
      exact (bounded_poly_closure_properties_holds (Fin r) (Fin r) (G^[29] g) 0 0 0).2.1
  have hbase : ∀ k, bounded_height_number_field_conditions (G^[3] g) (base k) := fun k => by
    refine mv_poly_height_mono ?_
      (mv_poly_coefficient_bound_ball_containment (ℓ k) (G g) fun i => (hℓ k i).trans Nat.lt_two_pow_self.le)
    exact good_basis_data.norm_add_le_of_le_padic_norm_bounds_and_embeddings hG (good_basis_data.norm_add_le_of_le_padic_norm_bounds_and_embeddings hG (i := 1) le_rfl (pos 0)) (hw.2.1.trans (g_le_b 2))
  have h_lift_bound_4 : ∀ {x i : ℕ}, x ≤ G^[i] g → i ≤ 99 → x ≤ G' g := fun hx hi => Lift.le hL hx hi
  refine ⟨⟨r, base, prim, N, P, M, den, num,
    ⟨h_lift_bound_4 (i := 1) hr (by norm_num), h_lift_bound_4 n_le_iterate_g (by norm_num),
      fun k => mv_poly_height_mono (h_lift_bound_4 le_rfl (by norm_num)) (hbase k),
      mv_poly_height_mono (h_lift_bound_4 le_rfl (by norm_num)) bounded_height,
      fun l => ⟨poly_mv_height_mono (h_lift_bound_4 (i := 10) le_rfl (by norm_num)) (hP l).2.1,
        poly_mv_height_mono (h_lift_bound_4 le_rfl (by norm_num)) (hnum l)⟩,
      poly_mv_height_mono (h_lift_bound_4 le_rfl (by norm_num)) hMb,
      mv_poly_height_mono (h_lift_bound_4 le_rfl (by norm_num)) hden⟩,
    ?_, valuation_bound_submodule, fun l => (hP l).1, ?_, m_le_threshold, ?_, ?_, ?_⟩⟩
  · convert hu using 1
    funext k
    simp [base_def, h_u_exists_2, map_sum, map_mul, aeval_X]
  · intro l
    rw [RingHom.mem_ker, key]
    have h : aeval w (N • (X l : MvPolynomial ι ℤ)) = (N : E.K) * w l := by
      simp [nsmul_eq_mul]
    rw [h]
    exact (hP l).2.2
  · intro q₀
    rw [RingHom.mem_ker, key, h_aeval_eq_8]
    exact hM q₀
  · intro h
    have h1 := congrArg (aeval u) h
    rw [rename_eq_x, map_prod, map_zero] at h1
    exact (Finset.prod_ne_zero_iff.mpr fun t _ => (hpq' t.1 t.2).2.2.1) h1
  · intro l
    rw [RingHom.mem_ker, map_sub, map_mul, hcomp, aeval_X, key, h_aeval_eq_8, sub_eq_zero,
      h_witness_36 l, Finset.mul_sum]
    simp only [h_with, Polynomial.eval₂_finsetSum, Polynomial.eval₂_mul, Polynomial.eval₂_C,
      Polynomial.eval₂_X_pow]
    refine Finset.sum_congr rfl fun j _ => ?_
    have hd : aeval u den =
        aeval u (q' l j) * aeval u (∏ t ∈ Finset.univ.erase (l, j), q' t.1 t.2) := by
      rw [← map_mul, rename_eq_x]
      exact congrArg _ (Finset.mul_prod_erase Finset.univ
        (fun t : ι × Fin M.natDegree => q' t.1 t.2)
        (Finset.mem_univ (l, j))).symm
    simp only [AlgHom.toRingHom_eq_coe, RingHom.coe_coe] at *
    rw [hd, map_mul]
    linear_combination (aeval u (∏ t ∈ Finset.univ.erase (l, j), q' t.1 t.2)) * θ ^ (j : ℕ) *
      (hpq' l j).2.2.2

end bounded_height_framework_2.bounded_integral_presentation
