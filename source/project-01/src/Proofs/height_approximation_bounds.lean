import Proofs.voronoi_lattice_morphism
import Proofs.height_proportionality_relation
import Proofs.galois_descent_modular
import Proofs.embedding_field_extension
import Proofs.low_discriminant_subfield

namespace matrix_quadratic_forms_2.height_approximation_main

open ring_automorphism_lifting.K vanishing_ideal_cone_geometry galois_stabilizer_spec NumberField Height Module shimura_data_matrix_quadratic_forms Finset

namespace period_domain_height_bound

theorem ring_aut_scalar_multiple {ι : Type} {σ : RingAut ℂ} {v w : ι → ℂ} {c : ℂ} (c₀ : c ≠ 0) (ratio_le_sum_cross : v = c • w)
    (hw : ∀ b, σ (w b) = w b) : ∃ κ : ℂ, σ ∘ v = κ • v :=
  ⟨σ c / c, funext fun b => by
    simp only [ratio_le_sum_cross, Function.comp_apply, Pi.smul_apply, smul_eq_mul, map_mul, hw]
    field_simp⟩

theorem log_sum_union_subadditive (S T : Finset ℕ) :
    ∑ p ∈ S ∪ T, Real.log p ≤ ∑ p ∈ S, Real.log p + ∑ p ∈ T, Real.log p := by
  rw [← Finset.sum_union_inter]
  exact le_add_of_nonneg_right (Finset.sum_nonneg fun p _ => Real.log_natCast_nonneg p)

theorem opaque_arithmetic_bound {e C : ℕ → ℕ → ℕ} {d t g k : ℕ} (hg : g ≤ t) (hk : k ≤ t) :
    (poly_d_explicit (factorial_bound_gkd g k d) + 2 * 64 ^ g + 2) * (((16 * (2 * def_factorial_power_bound g * k) ^ 2) ^ g) ^ 2 +
      (4 ^ g * factorial_bound_gkd g k d + 2) * final_bound_matrix_quadratic_forms e C g (2 * def_factorial_power_bound g) (factorial_bound_gkd g k d)) *
        (factorial_bound_gkd g k d * (2 * def_factorial_power_bound g) ^ 2) + factorial_bound_gkd g k d ≤ auxiliary_double_sum_bound e C d t := by
  let f : ℕ → ℕ → ℕ := fun g k =>
    (poly_d_explicit (factorial_bound_gkd g k d) + 2 * 64 ^ g + 2) * (((16 * (2 * def_factorial_power_bound g * k) ^ 2) ^ g) ^ 2 +
      (4 ^ g * factorial_bound_gkd g k d + 2) * final_bound_matrix_quadratic_forms e C g (2 * def_factorial_power_bound g) (factorial_bound_gkd g k d)) *
        (factorial_bound_gkd g k d * (2 * def_factorial_power_bound g) ^ 2) + factorial_bound_gkd g k d
  have e : auxiliary_double_sum_bound e C d t = ∑ g ∈ range (t + 1), ∑ k ∈ range (t + 1), f g k := rfl
  rw [e]
  exact (Finset.single_le_sum (f := fun k => f g k) (fun _ _ => Nat.zero_le _) (mem_range.2 (by omega))).trans
    (Finset.single_le_sum (f := fun g => ∑ k ∈ range (t + 1), f g k) (fun _ _ => Nat.zero_le _)
      (mem_range.2 (by omega)))

theorem opaque_real_bound_chain {η fL N2 M2 sc surjectivity_from_section D h_slope_2 slope h0 hn T lb : ℝ} (h_complexity_nn : 0 ≤ η) (fl_nonneg : 0 ≤ fL) (weighted_derivative_combination : fL ≤ D)
    (h_n2_nonneg : 0 ≤ N2) (h_m2_nonneg : 0 ≤ M2) (scale_params : 0 ≤ sc) (h_slope_nonneg : 0 ≤ slope) (h_nonneg_21 : 0 ≤ h_slope_2) (h_coord_projection_nonneg : 0 ≤ surjectivity_from_section)
    (h_nonneg_18 : 0 ≤ h0) (D₀ : 0 ≤ D) (low : 1 + h0 ≤ sc * (fL * (N2 * η))) (hn₀ : hn ≤ h0)
    (hT : T = (slope + 2 * h_slope_2 + 2) * (M2 + (surjectivity_from_section * D + 2) * sc) * (D * N2) + D) (sum_bound_delta_pow_674 : T ≤ lb) :
    hn ≤ lb * η ∧ ∀ sum_type_cardinality_bound s1 s2 : ℝ, sum_type_cardinality_bound ≤ 1 → s1 ≤ 2 * h_slope_2 * hn →
      s2 ≤ slope * (fL * (N2 * η) * M2 + h0 + surjectivity_from_section * D + 1) → 1 + (sum_type_cardinality_bound + s1 + s2) ≤ lb * η := by
  set η' := fL * (N2 * η) with eta_bound
  have eta_nonneg : 0 ≤ η' := by positivity
  set Q := (M2 + (surjectivity_from_section * D + 2) * sc) * η' with hQ
  have one : 1 ≤ sc * η' := by linarith
  have h_nonneg_product_6 : 0 ≤ sc * η' := by positivity
  have h_smul_le_q : sc * η' ≤ Q := by
    rw [hQ]
    nlinarith [mul_nonneg h_m2_nonneg eta_nonneg, mul_nonneg (by positivity : (0 : ℝ) ≤ surjectivity_from_section * D + 1) h_nonneg_product_6]
  have h_bound_sum : η' * M2 + h0 + surjectivity_from_section * D + 1 ≤ Q := by
    rw [hQ]
    nlinarith [mul_le_mul_of_nonneg_left one (by positivity : (0 : ℝ) ≤ surjectivity_from_section * D)]
  set A := slope + 2 * h_slope_2 + 2 with hA
  have A₁ : 1 ≤ A := by rw [hA]; linarith
  have Q₀ : 0 ≤ Q := le_trans (le_trans zero_le_one one) h_smul_le_q
  have all_valid_partitions_finset : A * Q ≤ lb * η := by
    have P₀ : 0 ≤ A * (M2 + (surjectivity_from_section * D + 2) * sc) := by positivity
    have h1 : η' ≤ D * N2 * η := by
      rw [eta_bound, ← mul_assoc]
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right weighted_derivative_combination h_n2_nonneg) h_complexity_nn
    have step : A * Q ≤ A * (M2 + (surjectivity_from_section * D + 2) * sc) * (D * N2 * η) := by
      rw [hQ, ← mul_assoc]
      exact mul_le_mul_of_nonneg_left h1 P₀
    have h2 : T * η ≤ lb * η := mul_le_mul_of_nonneg_right sum_bound_delta_pow_674 h_complexity_nn
    rw [hT] at h2
    nlinarith [mul_nonneg D₀ h_complexity_nn]
  refine ⟨by nlinarith [mul_le_mul_of_nonneg_right A₁ Q₀], fun sum_type_cardinality_bound s1 s2 hl hs1 pfaffian_as_determinant_of_submatrix => ?_⟩
  have d1 : s2 ≤ slope * Q := pfaffian_as_determinant_of_submatrix.trans (mul_le_mul_of_nonneg_left h_bound_sum h_slope_nonneg)
  have d2 : s1 ≤ 2 * h_slope_2 * Q := hs1.trans (mul_le_mul_of_nonneg_left (by linarith) (by positivity))
  have : A * Q = slope * Q + 2 * h_slope_2 * Q + 2 * Q := by rw [hA]; ring
  linarith

end period_domain_height_bound

open period_domain_height_bound

theorem opaque_main_implication_height_approximation_main : lattice_action_equivariance → lattice_torsion_normal_core → lattice_scaling_hermitian_bounds → height_growth_bound_for_sequences → galois_action_on_theta_functions → abelian_main_congruence_statement →
    padic_norm_height_bounds → period_domain_height_bound := by
  intro unique field rules bound lift_preserves red n_lt_T_bound e C invariant_2 g k Γ X d t a η g₀ hgt i₀ hd fixed height h_height
  have h_complexity_nn : 0 ≤ η := height.1
  set N := 2 * def_factorial_power_bound g with hN
  have four : 4 ∣ N := ⟨2 ^ (g + 3) * (g + 2).factorial, by simp only [hN, def_factorial_power_bound]; ring⟩
  obtain ⟨h_c_2, c_times_eight⟩ : ∃ c, c * 8 = N := ⟨2 ^ (g + 2) * (g + 2).factorial, by simp only [hN, def_factorial_power_bound]; ring⟩
  have N₀ : N ≠ 0 := by simp only [hN, def_factorial_power_bound]; positivity
  have h_pos_10 : 0 < h_c_2 := Nat.pos_of_ne_zero fun h => N₀ (by rw [← c_times_eight, h, zero_mul])
  have even : Even N := even_two_mul _
  set D := factorial_bound_gkd g k d with hD
  obtain ⟨rat, -, h_field_result⟩ := field g k Γ X N N₀ even
  obtain ⟨L, _, _, i, hL, rep⟩ := h_field_result d i₀ hd
  have hL' : finrank ℚ L ≤ D := hL
  have fix (j : ℕ) : X.is_g_invariant_measurable (j • a) := by
    rcases Nat.eq_zero_or_pos j with rfl | j₀
    · intro σ
      simpa [eval_zero_element] using (unique g k Γ X σ).2.1 0 0 (by rw [QuotientAddGroup.mk_zero, map_zero])
    · exact ((rules g k Γ X a η fixed).2 j _ j₀.ne' (by rw [sub_self]; exact zero_mem _)).1
  choose y hy using fun j : ℕ => rep _ (fix j)
  set a₀ : V (Fin g) := (N : ℝ) • a
  have repr (j : ℕ) : residue_pair_def i (y j) (evaluation_2 N X.Ω (j • a₀)) := by
    have e : evaluation_2 N X.Ω (j • a₀) = (cone_eval_at_scaled_point N X.Ω · (j • a)) := funext fun b => by
      simp only [cone_eval_at_scaled_point, a₀, smul_comm j (N : ℝ) a]
    rw [e]
    exact hy j
  have fL : (0 : ℝ) < finrank ℚ L := by exact_mod_cast Module.finrank_pos
  set η' : ℝ := finrank ℚ L * (N ^ 2 * η) with eta_bound
  have eta_nonneg : 0 ≤ η' := by positivity
  have function_growth_bounds : quadratic_log_height_bound y η' := by
    intro ε ε₀
    filter_upwards [(height.2 N (extended_index_type_sieve_bilinear_intersection_axioms (Fin g) N) (cone_eval_at_scaled_point N X.Ω) rat) (ε / finrank ℚ L) (by positivity)]
      with j hj
    refine (hj L i (y j) (hy j)).trans (le_of_eq ?_)
    rw [eta_bound]
    field_simp
  have h_factorial_bound_ne_zero : double_sum_factorial_bound e C d t ≠ 0 := by unfold double_sum_factorial_bound; positivity
  have dvd : ((sum_bound_gNd e C g N D + 2) * N ^ 2).factorial ∣ double_sum_factorial_bound e C d t := by
    unfold double_sum_factorial_bound
    refine Dvd.dvd.mul_left (Nat.factorial_dvd_factorial ?_) 2
    refine le_trans ?_ (Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_range.2 (show g < t + 1 by omega)))
    exact Finset.single_le_sum (f := fun k' => (sum_bound_gNd e C g (2 * def_factorial_power_bound g) (factorial_bound_gkd g k' d) + 2) *
      (2 * def_factorial_power_bound g) ^ 2) (fun _ _ => Nat.zero_le _) (Finset.mem_range.2 (show k < t + 1 by omega))
  obtain ⟨monotone_in_k_property, keep⟩ := lift_preserves g k Γ X (double_sum_factorial_bound e C d t) N (sum_bound_gNd e C g N D) a N₀ even h_factorial_bound_ne_zero dvd h_height
  obtain ⟨h_bound_result, bound_result⟩ := bound e C g N D X.Ω a₀ L i y η' invariant_2 g₀ le_rfl four X.symm_implies hL' repr function_growth_bounds monotone_in_k_property
  set implies_real_condition : extended_index_type_sieve_bilinear_intersection_axioms (Fin g) 8 → L := y 0 ∘ scale_bounded_vector h_pos_10 c_times_eight
  have fin_n_vector : residue_pair_def i implies_real_condition (evaluate_quadratic_form 8 X.Ω) := by
    obtain ⟨κ, infinite_place_coefficient_data, hκ⟩ := repr 0
    rw [zero_smul] at hκ
    refine ⟨κ, infinite_place_coefficient_data, funext fun b => ?_⟩
    rw [symmetric_matrix_specialization h_pos_10 c_times_eight X.symm_implies.1, hκ]
    rfl
  have h_y_pow_ne_zero : logHeight implies_real_condition ≤ logHeight (y 0) := logHeight_comp_le _ _
  set M := (16 * (N * k) ^ 2) ^ g
  set μ : ℝ := η' * (M : ℝ) ^ 2 + logHeight (y 0) + 4 ^ g * D with hμ
  have log_height_bound_4 (j : Fin M) : logHeight (y j) ≤ μ := by
    have hj : ((j : ℕ) : ℝ) ^ 2 ≤ (M : ℝ) ^ 2 := by gcongr; exact_mod_cast j.2.le
    refine (bound_result j).trans ?_
    rw [hμ]
    gcongr
  have M₀ : 0 < M := Nat.pos_of_ne_zero (pow_ne_zero _ (mul_ne_zero (by norm_num)
    (pow_ne_zero _ (mul_ne_zero N₀ X.ne_zero))))
  have μ₀ : 0 ≤ μ := (logHeight_nonneg _).trans (log_height_bound_4 ⟨0, M₀⟩)
  obtain ⟨F, _, _, f, x, -, field_sum_sq_bound, hx⟩ := existence_of_low_discriminant_subfield (α := Fin M) (y := fun j => y j) hL' μ₀ log_height_bound_4
  obtain ⟨S₁, s₁, real_condition_witness⟩ := (n_lt_T_bound L).1 (extended_index_type_sieve_bilinear_intersection_axioms (Fin g) 8) implies_real_condition
  obtain ⟨S₂, s₂, h_spec_map_comp⟩ := (n_lt_T_bound F).2.1
  have arith := opaque_real_bound_chain (η := η) (fL := finrank ℚ L) (N2 := (N : ℝ) ^ 2) (M2 := (M : ℝ) ^ 2)
    (sc := ((final_bound_matrix_quadratic_forms e C g N D : ℕ) : ℝ)) (surjectivity_from_section := 4 ^ g) (D := D) (h_slope_2 := 64 ^ g)
    (slope := poly_d_explicit D) (h0 := logHeight (y 0)) (hn := logHeight implies_real_condition)
    (T := (((poly_d_explicit D + 2 * 64 ^ g + 2) * (M ^ 2 + (4 ^ g * D + 2) * final_bound_matrix_quadratic_forms e C g N D) *
      (D * N ^ 2) + D : ℕ) : ℝ))
    (lb := auxiliary_double_sum_bound e C d t) h_complexity_nn fL.le (by exact_mod_cast hL') (by positivity) (by positivity) (Nat.cast_nonneg _)
    (Nat.cast_nonneg _) (by positivity) (by positivity) (logHeight_nonneg _) (by positivity) h_bound_result h_y_pow_ne_zero
    (by push_cast; ring) (by exact_mod_cast opaque_arithmetic_bound (by omega) (by omega))
  have filtration_shift_parameters : logHeight implies_real_condition ≤ auxiliary_double_sum_bound e C d t * η := arith.1
  refine ⟨⟨L, inferInstance, inferInstance, i, implies_real_condition, fin_n_vector, ?_, filtration_shift_parameters⟩, {2} ∪ S₁ ∪ S₂, ?_, ?_⟩
  · exact hL'.trans (le_trans (Nat.le_add_left _ _) (opaque_arithmetic_bound (e := e) (C := C) (by omega) (by omega)))
  · intro e' p _ ι σ γ hp hσ hγ
    simp only [Finset.mem_union, Finset.mem_singleton, not_or] at hp
    obtain ⟨⟨p₂, p₁⟩, p₂'⟩ := hp
    obtain ⟨h_galois_embedding, h_phi_eq_i⟩ := period_domain_height_bound.galois_embedding_transitivity i e'
    obtain ⟨term_kshaad, gal_embeddings_transitivity⟩ := period_domain_height_bound.galois_embedding_transitivity (i.comp f) e'
    have scalar_mul_filtration_step : X.good_matrix_predicate σ (cone_eval_at_scaled_point N X.Ω) := keep σ fixed fun j hj => by
      obtain ⟨κ₁, kappa_exists, h₁⟩ := hy j
      obtain ⟨κ₂, h_kappa_two, h₂⟩ := (hx ⟨j, hj⟩).1
      refine ring_aut_scalar_multiple (w := i ∘ f ∘ x ⟨j, hj⟩) (mul_ne_zero kappa_exists ((map_ne_zero i).2 h_kappa_two)) ?_ fun b => ?_
      · rw [h₁]
        funext b
        have := congrFun h₂ b
        simp only [Pi.smul_apply, smul_eq_mul, Function.comp_apply] at this ⊢
        rw [this, map_mul]
        ring
      · have e₁ := RingHom.congr_fun gal_embeddings_transitivity (x ⟨j, hj⟩ b)
        simp only [RingHom.comp_apply, Function.comp_apply] at e₁ ⊢
        rw [← e₁, hσ, h_spec_map_comp p term_kshaad ι γ p₂' hγ]
    refine galois_descent_modular red N₀ four rat.form p₂ hσ hγ (y := h_galois_embedding ∘ implies_real_condition) ?_ ?_ scalar_mul_filtration_step
    · obtain ⟨κ, infinite_place_coefficient_data, hκ⟩ := fin_n_vector
      refine ⟨κ, infinite_place_coefficient_data, hκ.trans (funext fun b => ?_)⟩
      simp only [Pi.smul_apply, Function.comp_apply, ← h_phi_eq_i, RingHom.comp_apply]
    · intro b b' hb hb'
      exact real_condition_witness p (ι.comp h_galois_embedding) p₁ b b' (fun h => hb (by simp [h])) (fun h => hb' (by simp [h]))
  · have s : ∑ p ∈ {2} ∪ S₁ ∪ S₂, Real.log p ≤ Real.log 2 + ∑ p ∈ S₁, Real.log p + ∑ p ∈ S₂, Real.log p := by
      refine (log_sum_union_subadditive _ _).trans (add_le_add ((log_sum_union_subadditive _ _).trans (le_of_eq ?_)) le_rfl)
      rw [Finset.sum_singleton, Nat.cast_ofNat]
    have card : (Fintype.card (extended_index_type_sieve_bilinear_intersection_axioms (Fin g) 8) : ℝ) = 64 ^ g := by
      simp only [Fintype.card_prod, Fintype.card_fun, Fintype.card_fin]
      push_cast
      rw [← mul_pow]
      norm_num
    rw [card] at s₁
    have transcendental_element_from_semilinear_map : Real.log 2 ≤ 1 := by
      have := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)
      linarith
    have := arith.2 (Real.log 2) (∑ p ∈ S₁, Real.log p) (∑ p ∈ S₂, Real.log p) transcendental_element_from_semilinear_map s₁
      (s₂.trans (by rw [hμ, eta_bound] at field_sum_sq_bound; exact field_sum_sq_bound))
    linarith

end matrix_quadratic_forms_2.height_approximation_main
