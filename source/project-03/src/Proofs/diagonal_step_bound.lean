module
public import Proofs.witt_vector_height_bounds_2
public import Proofs.witt_vector_height_2

public section
noncomputable section
namespace bounded_height_framework.linear_recurrence_and_polynomial_bounds.algebraic_independence_bounding
open entropy_decomposition_determinant entropy_decomposition_determinant.module_map_teichmuller.graded_ideal_witt_constructions MvPolynomial NumberField Module bounded_height_framework.V.algebraic_independence_bounding bounded_height_framework.V.algebraic_independence_bounding.matrix_word_data
  witt_vector_height_bounds
open bounded_height_framework.height_bound_implications.shift_invariance_bounds (witt_mv_polynomial combined_conclusion_height_bound_roth_theorem pull)
open bounded_height_framework.height_bound_monomial_system (log_house discr_log_bound_height_bound_monomial_system)
open Fintype (card)

theorem diagonal_step_holds : diagonal_step := by
  rintro hH hT - G G' hL hW hS h_contradiction hK hA ι _ _ 𝒟 u g h_lambda_decay F _ _ main_theorem_assembly_3 J γ x τ left_kernel_of_one_minus_eps house_zero_eq_zero_house_function_and_theta_polynomials hE hτ hγ h_nonzero_conductor
  by_contra hlt
  rw [not_lt] at hlt
  obtain ⟨d, hd⟩ : ∃ d, d = finrank ℚ F := ⟨_, rfl⟩
  rw [← hd] at main_theorem_assembly_3 hlt
  have moller_column_decomposition : 1 ≤ d := hd ▸ Module.finrank_pos
  have hg1 : 1 ≤ g := moller_column_decomposition.trans main_theorem_assembly_3
  obtain ⟨t, g_le_t, h_forall_b_y⟩ := hK ι 𝒟 g h_lambda_decay
  obtain ⟨a, ha⟩ : ∃ a : ℕ, a = g * (d * t * g + 1) := ⟨_, rfl⟩
  obtain ⟨e, k, h_div_le, h_forall_b_y⟩ := h_forall_b_y a
  obtain ⟨log2_color_count, hgs⟩ : ∃ log2_color_count : ℕ, log2_color_count = d + a + e + k + g := ⟨_, rfl⟩
  obtain ⟨bs, hbs⟩ : ∃ bs : ℕ, bs = G g + g + a + e + 2 := ⟨_, rfl⟩
  obtain ⟨B, hB⟩ : ∃ B : ℕ, B = d * (G g * g) := ⟨_, rfl⟩
  obtain ⟨mul_W_is_zero, local_witness⟩ : ∃ mul_W_is_zero : ℕ, mul_W_is_zero = G log2_color_count + g + 2 + bs + 2 * B + a * g + e * B := ⟨_, rfl⟩
  obtain ⟨ρ, hρ, hW'⟩ := hW d (ι ⊕ Fin 3) ({l // l ∉ 𝒟.T} ⊕ Fin 2) 2 1 mul_W_is_zero two_pos (by omega)
  set N := d + card (ι ⊕ Fin 3) + card ({l // l ∉ 𝒟.T} ⊕ Fin 2) + 2 + 1 + mul_W_is_zero with hN
  have h_sc_reaches : G N * bs ≤ G' g := by
    refine (iterated_growth_bound_witt_vector_height_bounds_2 hL.1 hg1 main_theorem_assembly_3 g_le_t ha h_div_le hgs hbs hB local_witness ?_).trans (hL.2 g)
    have h1 := h_lambda_decay.card_le
    have h2 : card {l // l ∉ 𝒟.T} ≤ card ι := Fintype.card_subtype_le _
    simp only [hN, Fintype.card_sum, Fintype.card_fin]
    omega
  have h_log_d_le_e : 1 ≤ discr_log_bound_height_bound_monomial_system F := (hH F).1
  have h_log_bound_2 : ∀ y : 𝓞 F, 0 ≤ log_house y := fun y => ((hH F).2 y y).2.2.2.1
  have g_le_n : (1 : ℝ) ≤ G N := by
    have := hL.1.2 N
    exact_mod_cast (Nat.one_le_iff_ne_zero.mpr (by positivity)).trans this
  obtain ⟨-, hJ1, h_valuation_bound_11, h_geom_bound⟩ := positivity_chain (bs := (bs : ℝ)) hρ g_le_n
    (by exact_mod_cast (by omega : 1 ≤ bs))
    (by exact_mod_cast h_sc_reaches) h_log_d_le_e left_kernel_of_one_minus_eps
  have j_squared_eq_neg_one : 0 < J := by linarith
  have g_nonzero_tau : ∀ l, 0 ≤ τ l := fun l =>
    (mul_nonneg_iff_of_pos_right j_squared_eq_neg_one).mp ((h_log_bound_2 (x l)).trans (hτ l).1)
  have h_mul_bound : ∀ n : ℕ, n ≤ mul_W_is_zero → ∀ r : ℝ, r ≤ n * J → r ≤ mul_W_is_zero * J := fun n hn r hr =>
    hr.trans (mul_le_mul_of_nonneg_right (by exact_mod_cast hn) j_squared_eq_neg_one.le)
  have h_poly_comb_prop : log_house (aeval x 𝒟.E) ≤ G g * (g * J) := by
    have hb : main_estimates_and_descent g (rename Sum.inr 𝒟.E : MvPolynomial (Empty ⊕ ι) ℤ) :=
      (bounded_poly_closure_properties_holds ι (Empty ⊕ ι) g 0 𝒟.E 0).2.2.2.2.2.2.2.2.2.1 h_lambda_decay.field_ext_data_2 Sum.inr
    have h := ((hS Empty ι _ g hb).2 F (fun c => c.elim) (g * J)
      (one_le_mul_of_one_le_of_one_le (by exact_mod_cast hg1) hJ1) (fun c => c.elim)).2 x
      (fun l => (hτ l).1.trans (mul_le_mul_of_nonneg_right (hτ l).2 j_squared_eq_neg_one.le))
    have e' : V.eval_at_derivation (fun c : Empty => c.elim) x (rename Sum.inr 𝒟.E) = aeval x 𝒟.E := by
      simp [V.eval_at_derivation, eval₂_rename, aeval_def, algebraMap_int_eq]
    rwa [e'] at h
  obtain ⟨main_bounded_result, h_pos_im, omega1_relation, h_log_house_eq_2, neg_vec_bound_3, h_norm_factor⟩ := norm_factor_height_bound hH hE h_poly_comb_prop
  obtain ⟨M, hM⟩ : ∃ M : ℤ, M = Algebra.norm ℤ (aeval x 𝒟.E) := ⟨_, rfl⟩
  rw [← hM] at h_pos_im omega1_relation h_log_house_eq_2 neg_vec_bound_3
  rw [← hd] at neg_vec_bound_3 h_norm_factor
  have h_bound_cj : (d : ℝ) * (G g * (g * J)) = B * J := by rw [hB]; push_cast; ring
  rw [h_bound_cj] at neg_vec_bound_3
  have h_log_house_bound_20 : log_house main_bounded_result ≤ ((2 * B : ℕ) : ℝ) * J := by push_cast; linarith
  obtain ⟨U, hU⟩ : ∃ U : 𝓞 F, U = x u ^ a * (M : 𝓞 F) ^ e := ⟨_, rfl⟩
  have h_remaining_25 : log_house U ≤ ((a * g + e * B : ℕ) : ℝ) * J := by
    have h := ((hH F).2 (x u ^ a) ((M : 𝓞 F) ^ e)).1
    have ha' := log_house_pow_le hH (x u) a
    have coroot_commutes_with_other_e := log_house_pow_le hH (M : 𝓞 F) e
    have hxu := mul_le_mul_of_nonneg_left ((hτ u).1.trans (mul_le_mul_of_nonneg_right (hτ u).2
      j_squared_eq_neg_one.le)) (Nat.cast_nonneg (α := ℝ) a)
    have norm_sum_eq_m := mul_le_mul_of_nonneg_left (h_log_house_eq_2 ▸ neg_vec_bound_3) (Nat.cast_nonneg (α := ℝ) e)
    rw [hU]
    push_cast
    linarith
  obtain ⟨z, hz⟩ : ∃ z : ι ⊕ Fin 3 → 𝓞 F, z = Sum.elim x ![main_bounded_result, (M : 𝓞 F), U] := ⟨_, rfl⟩
  obtain ⟨τ', hτ'⟩ : ∃ τ' : ι ⊕ Fin 3 → ℝ, τ' = Sum.elim τ ![log_house main_bounded_result / J, negation_vector M / J, log_house U / J] :=
    ⟨_, rfl⟩
  obtain ⟨witness_4, hγs⟩ : ∃ witness_4 : ℝ, witness_4 = d * (a * γ + t * g + e * τ' (.inr 1)) := ⟨_, rfl⟩
  have h_size : ∀ l, log_house (z l) ≤ τ' l * J ∧ τ' l ≤ mul_W_is_zero := by
    have log_height_division_bound : ∀ (n : ℕ) (y : ℝ), n ≤ mul_W_is_zero → y ≤ n * J → y ≤ y / J * J ∧ y / J ≤ mul_W_is_zero :=
      fun n y hn hy => ⟨(div_mul_cancel₀ y j_squared_eq_neg_one.ne').ge, (div_le_iff₀ j_squared_eq_neg_one).mpr (h_mul_bound n hn y hy)⟩
    rw [hz, hτ']
    rintro (l | i)
    · exact ⟨(hτ l).1, (hτ l).2.trans (by exact_mod_cast (by omega : g ≤ mul_W_is_zero))⟩
    · fin_cases i
      · exact log_height_division_bound _ _ (by omega) h_log_house_bound_20
      · simpa [h_log_house_eq_2] using log_height_division_bound B (negation_vector M) (by omega) neg_vec_bound_3
      · exact log_height_division_bound _ _ (by omega) h_remaining_25
  have h_rel : ∀ q, (map (Int.castRingHom (𝓞 F)) (witt_vector_system_def 𝒟.rel 𝒟.E u a e q)).totalDegree ≤ mul_W_is_zero ∧
      (∀ m, log_house ((map (Int.castRingHom (𝓞 F)) (witt_vector_system_def 𝒟.rel 𝒟.E u a e q)).coeff m) ≤ ρ * J) ∧
      eval z (map (Int.castRingHom (𝓞 F)) (witt_vector_system_def 𝒟.rel 𝒟.E u a e q)) = 0 := by
    intro q
    have hq := constructed_poly_degree_bound_witt_vector_height_bounds_2 (h_contradiction ι 𝒟 g h_lambda_decay).2.1 h_lambda_decay.field_ext_data_2 u a e q
    rw [← hbs] at hq
    refine ⟨(Finset.sup_mono (support_map_subset _ _)).trans (hq.1.trans (by omega)),
      fun m => ?_, ?_⟩
    · rw [coeff_map, eq_intCast, ((hH F).2 0 0).2.2.2.2.2.2.2.2.2]
      exact (log_bound_on_coefficients hq m).trans h_geom_bound
    · rw [hz, hU]
      exact extended_eval_vanishing _ _ u a e x main_bounded_result _ (fun i => house_zero_eq_zero_house_function_and_theta_polynomials _ ⟨i, rfl⟩) h_pos_im q
  have h_norm_nonzero_2 : Algebra.norm ℤ (x u) ≠ 0 := by
    intro h0
    have h_last_bound : negation_vector 0 = 0 := by simp [negation_vector]
    rw [h0, h_last_bound] at hlt
    have : 0 < ((d : ℝ) * γ + 1 / g) * J := mul_pos (add_pos_of_nonneg_of_pos
      (mul_nonneg (Nat.cast_nonneg _) hγ) (by positivity)) j_squared_eq_neg_one
    linarith
  have mul_w_zero_and_nonneg : ∀ j < 1, (fun _ => 1) j ≤ mul_W_is_zero ∧ 0 ≤ (fun _ : ℕ => witness_4) j ∧
      (fun _ : ℕ => witness_4) j + 1 / (mul_W_is_zero : ℝ) ≤
      ((fun _ => 1 : ℕ → ℕ) j : ℝ) * (negation_vector (Algebra.norm ℤ (z ((fun _ => .inr 2) j))) / J) := by
    intro j _
    have tau_inr_one : τ' (.inr 1) = negation_vector M / J := by rw [hτ']; rfl
    refine ⟨show 1 ≤ mul_W_is_zero by omega, ?_, ?_⟩
    · rw [hγs, tau_inr_one]
      have := valuation_nonneg_witt_vector_weight_filtration M
      positivity
    · have h_mem_u : z (.inr 2) = U := by rw [hz]; rfl
      have hm_root : Algebra.norm ℤ (M : 𝓞 F) = M ^ d := by
        rw [← eq_intCast (algebraMap ℤ     (𝓞 F)), Algebra.norm_algebraMap, RingOfIntegers.rank, hd]
      simp only [Nat.cast_one, one_mul]
      rw [h_mem_u, hU, map_mul, map_pow, map_pow, hm_root, mul_pow_additivity h_norm_nonzero_2 (pow_ne_zero _ omega1_relation),
        p_adic_val_pow omega1_relation, le_div_iff₀ j_squared_eq_neg_one, hγs, tau_inr_one]
      exact real_inequality_bound_witt_vector_height_bounds_2 ha (by omega)          (by omega) j_squared_eq_neg_one hlt
  obtain ⟨p, hp, s, h_mem_filter_snd, hkp, H_product_rule, h_ideal_membership_4⟩ := hW' F hd.symm J z
    (fun q => map (Int.castRingHom (𝓞 F)) (witt_vector_system_def 𝒟.rel 𝒟.E u a e q)) (fun _ => .inr 2)
    (fun _ => 1) τ' (fun _ => witness_4) M h_valuation_bound_11 h_size h_rel mul_w_zero_and_nonneg omega1_relation (h_mul_bound _ (by omega) _ neg_vec_bound_3)
  have h_is_unit_eval : ∀ i, IsUnit (s i (aeval x 𝒟.E)) :=
    witt_vector_norm_unit s H_product_rule _ (hM ▸ h_mem_filter_snd)
  have is_unit_s : ∀ i, IsUnit (s i (M : 𝓞 F)) := fun i => by
    rw [map_intCast]
    exact witt_vector_unit_of_coprime_witt_vector_height_bounds_2 h_mem_filter_snd
  have good_point_nonzero_eval : ∀ i, good_point_with_nonzero_eval (Set.range 𝒟.rel) 𝒟.E (fun l => s i (x l)) := fun i => by
    refine ⟨?_, ?_⟩
    · rintro _ ⟨l, rfl⟩
      rw [aeval_commutes_ring_hom, house_zero_eq_zero_house_function_and_theta_polynomials _ ⟨l, rfl⟩, map_zero]
    · rw [aeval_commutes_ring_hom]
      exact witt_vector_unit_zero_coeff (h_is_unit_eval i)
  have hY : ∀ i : Fin d, ∃ Y B' : witt_mv_polynomial (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) 2 ι,
      Y ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p _ _ τ (a * γ + t * g) ∧ Y ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p _ _ 1 k ∧ B' ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p _ _ 1 k ∧
      def_witt_coeff_power p _ 𝒟.E ^ e * (Y - def_witt_coeff_power p _ (X u) ^ a * B') ∈ def_shifted_submodule p _ 𝒟.rel k ∧
      ev _ _ (fun l => s i (x l)) Y ≠ 0 := fun i => by
    obtain ⟨P, R, symplectic_period_result, hP1, hR1, hP0, hPR⟩ := h_nonzero_conductor p (by omega) _ (good_point_nonzero_eval i)
    exact h_forall_b_y p (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) (by omega) u τ g γ P R _ (fun l => ⟨g_nonzero_tau l, (hτ l).2⟩) symplectic_period_result hP1
      hR1 hPR (good_point_nonzero_eval i) hP0
  choose Y B' h_y_b using hY
  have h_tau_extends : τ' ∘ Sum.inl = τ := by rw [hτ']; rfl
  have hmem := hA ι {l // l ∉ 𝒟.T} 𝒟.rel 𝒟.E u d a e k log2_color_count (by omega)
    (h_lambda_decay.field_ext_data_2.1.trans (by omega)) mul_W_is_zero (by omega) p (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) τ' (a * γ + t * g)
    (fun _ => witness_4) Y B' (fun i => ⟨h_tau_extends ▸ (h_y_b i).1, (h_y_b i).2.1, (h_y_b i).2.2.1, (h_y_b i).2.2.2.1⟩)
    (by rw [hγs])
  have h_eval_well_defined : (fun q : ({l // l ∉ 𝒟.T} ⊕ Fin 2) × Fin d => eval₂ ((WittVector.map C).comp (s q.2))
      (fun l => teichm_ller_lift p (fun _ => 2) (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) (l, q.2))
      (map (Int.castRingHom (𝓞 F)) (witt_vector_system_def 𝒟.rel 𝒟.E u a e q.1))) =
      fun q => aeval (fun l => teichm_ller_lift p (fun _ : (ι ⊕ Fin 3) × Fin d => 2) (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) (l, q.2))
        (witt_vector_system_def 𝒟.rel 𝒟.E u a e q.1) := by
    funext q
    rw [eval₂_map, aeval_def]
    congr 1
    exact RingHom.ext_int _ _
  have hzero' := h_ideal_membership_4 _ (by rw [h_eval_well_defined]; exact hmem)
  refine (Finset.prod_ne_zero_iff.mpr fun i _ => ?_) ((map_prod _ _ _).symm.trans hzero')
  have pullback_pos_def_instance := ((hT p (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) 2).2.2.2.1 (fun l : ι => (Sum.inl l, i))
    (fun l l' h => Sum.inl_injective (Prod.ext_iff.mp h).1)).2.2.1 (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p)
    (fun q => s q.2 (z q.1)) (Y i)
  rw [map_mul, map_pow, ev_X_coeff_zero_pow_p, pullback_pos_def_instance]
  refine mul_ne_zero (pow_ne_zero _ (pow_ne_zero _ ?_)) ?_
  · have house_bound_z : z (.inr 1) = (M : 𝓞 F) := by rw [hz]; rfl
    rw [house_bound_z]
    exact witt_vector_unit_zero_coeff (is_unit_s                       i)
  · have hx : (fun q => s q.2 (z q.1)) ∘ (fun l : ι => (Sum.inl l, i)) = fun l => s i (x l) := by
      rw [hz]; rfl
    rw [hx]
    exact (h_y_b i).2.2.2.2

end bounded_height_framework.linear_recurrence_and_polynomial_bounds.algebraic_independence_bounding
