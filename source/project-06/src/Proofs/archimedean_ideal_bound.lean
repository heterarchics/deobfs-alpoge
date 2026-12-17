import Proofs.number_field_height_descent_2
import Proofs.valuation_exponent_bounds
import Proofs.height_bound_nonnegativity
import Proofs.discriminant_exp_bounds
import Proofs.division_approximation_transfer

noncomputable section
namespace bounded_height_framework.irreducibility_height_bounds.number_field_height_descent
open NumberField Module IsDedekindDomain irreducibility_height_bounds.valuation_exponent_bounds
open scoped nonZeroDivisors
open algebraic_number_theory_minkowski (height_bound_constant_def approximation_constant bounded_approximation_secondary_result division_approximation_from_opaque house_degree_at_least_two discriminant_exp_inequality
  field_lower_bound)
variable {F : Type} [Field F] [NumberField F]

theorem place_approximation_exp_bound {I : Ideal (𝓞 F)} (hI : I ≠ ⊥) (r : InfinitePlace F → ℝ)
    (h : (Ideal.absNorm I : ℝ) ≤ Real.exp (∑ w : InfinitePlace F, (w.mult : ℝ) * r w)) :
    ∃ u ∈ I, u ≠ 0 ∧ ∀ w : InfinitePlace F,
      2 * Real.exp (r w) ≤ w (u : F) ∧ w (u : F) ≤ Real.exp (2 * height_bound_constant_def F + r w) := by
  obtain ⟨u, hu, hb⟩ := bounded_approximation_secondary_result F (I : FractionalIdeal (𝓞 F)⁰ F) (fun w => Real.exp (r w))
    (by rw [Ne, FractionalIdeal.coeIdeal_eq_zero]; exact hI) (fun _ => Real.exp_pos _) (by
      rw [FractionalIdeal.coeIdeal_absNorm]
      simp only [← Real.exp_nat_mul]
      rw [← Real.exp_sum]
      push_cast
      exact h)
  obtain ⟨u, hm, rfl⟩ := (FractionalIdeal.mem_coeIdeal _).1 hu
  have lo : ∀ w : InfinitePlace F, 2 * Real.exp (r w) ≤ w (u : F) := fun w =>
    (mul_le_mul_of_nonneg_right house_degree_at_least_two (Real.exp_pos _).le).trans (hb w).1
  refine ⟨u, hm, fun h0 => ?_, fun w => ⟨lo w, (hb w).2.trans ?_⟩⟩
  · have := lo (Classical.arbitrary _)
    rw [h0, RingOfIntegers.coe_eq_algebraMap, map_zero, map_zero] at this
    linarith [Real.exp_pos (r (Classical.arbitrary _))]
  · rw [Real.exp_add]
    exact mul_le_mul_of_nonneg_right discriminant_exp_inequality (Real.exp_pos _).le

theorem exists_power_with_arch_bound {S : Finset (HeightOneSpectrum (𝓞 F))} {t : F} {m : ℕ} (height_of_finite_family_nonneg : t ≠ 0)
    (hm : 1 ≤ m) (hS : ∀ v ∉ S, v.valuation F t ≤ 1) :
    ∃ x u : 𝓞 F, u ≠ 0 ∧ (x : F) = t * (u : F) ^ m ∧ ∀ w : InfinitePlace F,
      2 * Real.exp (diophantine_approximation_height_bounds.ht t + m * average_log_norm_over_spectrum S - Real.log (max 1 (w t))) ≤ w ((u : F) ^ m) ∧
      w ((u : F) ^ m) ≤ Real.exp (diophantine_approximation_height_bounds.ht t + m * average_log_norm_over_spectrum S + m * (2 * height_bound_constant_def F) - Real.log (max 1 (w t))) := by
  have moller_character_formula : (finrank ℚ F : ℝ) ≠ 0 := by exact_mod_cast (Module.finrank_pos : 0 < finrank ℚ F).ne'
  have hm0 : (m : ℝ) ≠ 0 := by exact_mod_cast (by omega : m ≠ 0)
  unfold average_log_norm_over_spectrum
  obtain ⟨σ, sigma_def⟩ : ∃ σ, ∑ v ∈ S, Real.log (Ideal.absNorm v.asIdeal : ℝ) = σ := ⟨_, rfl⟩
  have hfin := abs_norm_product_bound_valuation_exponent_bounds S height_of_finite_family_nonneg
  obtain ⟨Λ, hΛ⟩ : ∃ Λ, ∑ w : InfinitePlace F, (w.mult : ℝ) * Real.log (max 1 (w t)) = Λ := ⟨_, rfl⟩
  rw [hΛ] at hfin
  have norm_times_unit : ∀ v : HeightOneSpectrum (𝓞 F), Ideal.absNorm v.asIdeal ≠ 0 := fun v h0 =>
    v.ne_bot (Ideal.absNorm_eq_zero_iff.1 h0)
  obtain ⟨b, b_def_3⟩ : ∃ b : Ideal (𝓞 F), ∏ v ∈ S, v.asIdeal ^ ((max_degree_exponent v t + m - 1) / m) = b := ⟨_, rfl⟩
  have main_result_assembled_ultrametric_germ_davenport := abs_norm_ceil_div_bound S t m
  rw [b_def_3] at main_result_assembled_ultrametric_germ_davenport
  have abs_norm_ne_zero : Ideal.absNorm b ≠ 0 := by
    rw [← b_def_3, map_prod]
    exact Finset.prod_ne_zero_iff.2 fun v _ => by rw [map_pow]; exact pow_ne_zero _ (norm_times_unit v)
  have hb : b ≠ ⊥ := fun h0 => abs_norm_ne_zero (Ideal.absNorm_eq_zero_iff.2 h0)
  have hQ : ((∏ v ∈ S, Ideal.absNorm v.asIdeal : ℕ) : ℝ) = Real.exp σ := by
    rw [← sigma_def, Real.exp_sum, Nat.cast_prod]
    exact Finset.prod_congr rfl fun v _ =>
      (Real.exp_log (by exact_mod_cast Nat.pos_of_ne_zero (norm_times_unit v))).symm
  have h_abs_norm_bound : (Ideal.absNorm b : ℝ) ^ m ≤ Real.exp ((finrank ℚ F : ℝ) * diophantine_approximation_height_bounds.ht t - Λ + m * σ) := by
    have h1 : ((Ideal.absNorm b ^ m : ℕ) : ℝ) ≤
        ((∏ v ∈ S, Ideal.absNorm v.asIdeal ^ max_degree_exponent v t : ℕ) : ℝ) *
          ((∏ v ∈ S, Ideal.absNorm v.asIdeal : ℕ) : ℝ) ^ m := by
      exact_mod_cast main_result_assembled_ultrametric_germ_davenport
    rw [Nat.cast_pow, hQ, ← Real.exp_nat_mul] at h1
    calc (Ideal.absNorm b : ℝ) ^ m ≤ _ := h1
      _ ≤ Real.exp ((finrank ℚ F : ℝ) * diophantine_approximation_height_bounds.ht t - Λ) * Real.exp (m * σ) := by gcongr
      _ = _ := by rw [← Real.exp_add]
  have h_le_t_2 : (Ideal.absNorm b : ℝ) ≤ Real.exp (((finrank ℚ F : ℝ) * diophantine_approximation_height_bounds.ht t - Λ) / m + σ) := by
    have e1 : Real.exp (((finrank ℚ F : ℝ) * diophantine_approximation_height_bounds.ht t - Λ) / m + σ) ^ m =
        Real.exp ((finrank ℚ F : ℝ) * diophantine_approximation_height_bounds.ht t - Λ + m * σ) := by
      rw [← Real.exp_nat_mul, mul_add, mul_div_cancel₀ _ hm0]
    refine (pow_le_pow_iff_left₀ (Nat.cast_nonneg _) (Real.exp_pos _).le (by omega : m ≠ 0)).1 ?_
    rw [e1]; exact h_abs_norm_bound
  rw [sigma_def]
  obtain ⟨u, select_local_pick_structure, hu0, huw⟩ := place_approximation_exp_bound hb
    (fun w => (diophantine_approximation_height_bounds.ht t + m * (σ / finrank ℚ F) - Real.log (max 1 (w t))) / m) (h_le_t_2.trans_eq (by
      congr 1
      simp only [← mul_div_assoc, mul_sub]
      rw [← Finset.sum_div, Finset.sum_sub_distrib, hΛ, ← Finset.sum_mul, ← Nat.cast_sum, InfinitePlace.sum_mult_eq]
      field_simp
      ring))
  rw [← b_def_3] at select_local_pick_structure
  obtain ⟨x, hx⟩ := exists_x_eq_t_y_pow_m hm hS select_local_pick_structure
  refine ⟨x, u, hu0, hx, fun w => ⟨?_, ?_⟩⟩
  · rw [map_pow]
    refine le_trans ?_ (pow_le_pow_left₀ (by positivity) (huw w).1 m)
    rw [mul_pow, ← Real.exp_nat_mul, mul_div_cancel₀ _ hm0]
    exact mul_le_mul_of_nonneg_right (le_self_pow₀ one_le_two (by omega)) (Real.exp_pos _).le
  · rw [map_pow]
    refine (pow_le_pow_left₀ (w.1.nonneg _) (huw w).2 m).trans_eq ?_
    rw [← Real.exp_nat_mul, mul_add, mul_div_cancel₀ _ hm0]
    congr 1
    ring

theorem rational_point_existence_number_field_height_descent : valuation_exponent_bounds := by
  intro m F _ _ S t Y hm height_of_pair_u_one hS hY
  have moller_character_formula : (0 : ℝ) < finrank ℚ F := by exact_mod_cast (Module.finrank_pos : 0 < finrank ℚ F)
  have hm1 : (1 : ℝ) ≤ m := by exact_mod_cast hm
  have hm0 : (m : ℝ) ≠ 0 := by linarith
  have height_bound_5 : ∀ w : InfinitePlace F, 1 / 2 ≤ w t := fun w => by
    have := height_of_pair_u_one w.embedding; rwa [w.norm_embedding_eq] at this
  have height_of_finite_family_nonneg : t ≠ 0 := fun h0 => by
    have := height_bound_5 (Classical.arbitrary _)
    rw [h0, map_zero] at this; norm_num at this
  have hσ : 0 ≤ average_log_norm_over_spectrum S := div_nonneg (Finset.sum_nonneg fun v _ => Real.log_natCast_nonneg _) moller_character_formula.le
  have hfe := field_lower_bound (F := F)
  have hh : 0 ≤ diophantine_approximation_height_bounds.ht t := div_nonneg (Height.zero_le_logHeight₁ t) (Nat.cast_nonneg _)
  obtain ⟨x, u, hu0, hx, hw⟩ := exists_power_with_arch_bound height_of_finite_family_nonneg hm hS
  have map_witt_vector_eq : Y ≤ m * Y := le_mul_of_one_le_left (by linarith) hm1
  have h_last_obtained : 0 ≤ m * average_log_norm_over_spectrum S := by positivity
  have bound_monotone_exponent : m * average_log_norm_over_spectrum S + m * (2 * height_bound_constant_def F) ≤ 2 * (m * Y) := by
    have := mul_le_mul_of_nonneg_left hY (by linarith : (0 : ℝ) ≤ m)
    linarith
  have forall_infinite_place : ∀ w : InfinitePlace F,
      w ((u : F) ^ m) ≤ Real.exp (diophantine_approximation_height_bounds.ht t + 2 * (m * Y) - Real.log (max 1 (w t))) :=
    fun w => (hw w).2.trans (Real.exp_le_exp.2 (by linarith))
  obtain ⟨hnorm, h_psi_sub_deriv⟩ := ideal_span_log_bound height_bound_5 height_of_finite_family_nonneg hu0 hx forall_infinite_place
  have hx1 : ∀ w : InfinitePlace F, 1 ≤ w (x : F) := fun w => by
    have a : Real.exp (Real.log (max 1 (w t))) ≤ 2 * w t := by
      rw [Real.exp_log (by positivity)]; exact max_le (by linarith [height_bound_5 w]) (by linarith [height_bound_5 w])
    have b := mul_le_mul a (hw w).1 (by positivity) (by linarith [height_bound_5 w])
    rw [mul_left_comm, ← Real.exp_add, add_sub_cancel] at b
    rw [hx, map_mul]
    linarith [Real.one_le_exp (add_nonneg hh h_last_obtained)]
  have hx0 : x ≠ 0 := fun h0 => by
    have := hx1 (Classical.arbitrary _)
    rw [h0, RingOfIntegers.coe_eq_algebraMap, map_zero, map_zero] at this
    linarith
  have frame_e1_minus_e0_nonzero_frame_lambda_nonzero_and_j_invariant : 10 * (m : ℝ) * Y = 10 * (m * Y) := mul_assoc _ _ _
  rw [frame_e1_minus_e0_nonzero_frame_lambda_nonzero_and_j_invariant]
  clear hw bound_monotone_exponent h_last_obtained
  generalize (m : ℝ) * Y = Z at map_witt_vector_eq forall_infinite_place hnorm ⊢
  generalize diophantine_approximation_height_bounds.ht t = h at hh forall_infinite_place hnorm h_psi_sub_deriv ⊢
  have hwx : ∀ w : InfinitePlace F, w (x : F) ≤ Real.exp (h + 2 * Z) := fun w => by
    have a : w t ≤ Real.exp (Real.log (max 1 (w t))) := by
      rw [Real.exp_log (by positivity)]; exact le_max_right _ _
    have b := mul_le_mul a (forall_infinite_place w) (w.1.nonneg _) (Real.exp_pos _).le
    rwa [← Real.exp_add, add_sub_cancel, ← map_mul, ← hx] at b
  have hwu : ∀ w : InfinitePlace F, w (u : F) ≤ Real.exp ((h + 2 * Z) / m) := fun w => by
    refine (pow_le_pow_iff_left₀ (w.1.nonneg _) (Real.exp_pos _).le (by omega : m ≠ 0)).1 ?_
    rw [← Real.exp_nat_mul, mul_div_cancel₀ _ hm0]
    refine le_trans (map_pow w _ _).ge ((forall_infinite_place w).trans (Real.exp_le_exp.2 ?_))
    linarith [Real.log_nonneg (le_max_left 1 (w t))]
  have hI : Ideal.span {x, u ^ m} ≠ ⊥ := fun h0 => hx0 (Ideal.span_eq_bot.1 h0 x (by simp))
  obtain ⟨m0, hmem, h_last_8, hmw⟩ := place_approximation_exp_bound hI (fun _ => 2 * Z) (by
    rw [← Finset.sum_mul, ← Nat.cast_sum, InfinitePlace.sum_mult_eq, ← Real.log_le_iff_le_exp
      (by exact_mod_cast Nat.pos_of_ne_zero fun h0 => hI (Ideal.absNorm_eq_zero_iff.1 h0))]
    exact hnorm.trans_eq (by ring))
  obtain ⟨c₁, c₂, hc⟩ := Ideal.mem_span_pair.1 hmem
  obtain ⟨c, h_aeval_eq_submodule⟩ := division_approximation_from_opaque F (c₂ * u ^ (m - 1)) x hx0
  have h_bezout : m0 = (c₁ + c * u) * x + (c₂ * u ^ (m - 1) - c * x) * u := by
    rw [← hc, ← pow_sub_one_mul (by omega : m ≠ 0) u]; ring
  generalize c₁ + c * u = u1 at h_bezout
  generalize c₂ * u ^ (m - 1) - c * x = primrec_snd_unpair at h_bezout h_aeval_eq_submodule
  have hρ : approximation_constant F ≤ Real.exp (2 * Z) := by
    linarith [discriminant_exp_inequality (F := F), house_degree_at_least_two (F := F),
      Real.exp_le_exp.2 (show 2 * height_bound_constant_def F ≤ 2 * Z by linarith)]
  have log_height_division_bound : (h + 2 * Z) / m ≤ h + 2 * Z := div_le_self (by linarith) hm1
  have h_place_bound : ∀ w : InfinitePlace F, w (m0 : F) ≤ Real.exp (4 * Z) :=
    fun w => (hmw w).2.trans (Real.exp_le_exp.2 (by linarith))
  refine ⟨x, u, u1, primrec_snd_unpair, m0, hx, hx0, hu0, h_last_8, h_bezout, (bounded_height_framework.F.adelic_bound_from_places x _ (by linarith) hwx).trans (by linarith), ?_,
    bounded_height_framework.F.adelic_bound_from_places u1 _ (by linarith) fun w => ?_, bounded_height_framework.F.adelic_bound_from_places primrec_snd_unpair _ (by linarith) fun w => ?_,
    (bounded_height_framework.F.adelic_bound_from_places m0 _ (by linarith) h_place_bound).trans (by linarith), ?_⟩
  · have := mul_le_mul_of_nonneg_left (bounded_height_framework.F.adelic_bound_from_places u _ (div_nonneg (by linarith) (by linarith)) hwu)
      (by linarith : (0 : ℝ) ≤ m)
    rw [mul_div_cancel₀ _ hm0] at this
    linarith
  · have a : (u1 : F) * x = m0 - primrec_snd_unpair * u := by rw [h_bezout]; push_cast; ring
    have b : w (u1 : F) * w (x : F) ≤ w (m0 : F)    + w (primrec_snd_unpair : F) * w (u : F) := by
      rw [← map_mul w, ← map_mul w, a]
      exact w.1.sub_le_add _ _
    have c : w (primrec_snd_unpair : F) * w (u : F) ≤ Real.exp (2 * Z) * w (x : F) * Real.exp (h + 2 * Z) :=
      mul_le_mul ((h_aeval_eq_submodule w).trans (mul_le_mul_of_nonneg_right hρ (w.1.nonneg _)))
        ((hwu w).trans (Real.exp_le_exp.2 log_height_division_bound)) (w.1.nonneg _) (by positivity)
    rw [mul_right_comm, ← Real.exp_add] at c
    have d : w (m0 : F) ≤ Real.exp (2 * Z + (h      + 2 * Z)) * w (x : F) :=
      ((h_place_bound w).trans (Real.exp_le_exp.2 (by linarith))).trans (le_mul_of_one_le_right (Real.exp_pos _).le (hx1 w))
    have e : w (u1 : F) ≤ 2 * Real.exp (2 * Z +     (h + 2 * Z)) :=
      le_of_mul_le_mul_right (by linarith) (lt_of_lt_of_le one_pos (hx1 w))
    refine e.trans ?_
    rw [show h + 10 * Z = 6 * Z + (2 * Z + (h +     2 * Z)) by ring, Real.exp_add (6 * Z)]
    exact mul_le_mul_of_nonneg_right (by linarith   [Real.add_one_le_exp (6 * Z)]) (Real.exp_pos _).le
  · refine (h_aeval_eq_submodule w).trans ((mul_le_mul hρ (hwx w) (w.1.nonneg _) (Real.exp_pos _).le).trans ?_)
    rw [← Real.exp_add]
    exact Real.exp_le_exp.2 (by linarith)
  · rw [algebraic_number_theory_minkowski.local_height_weight, le_div_iff₀ moller_character_formula]
    refine le_trans (by linarith) (h_psi_sub_deriv.trans (Real.log_le_log ?_ (le_max_right _ _)))
    exact abs_pos.2 (Int.cast_ne_zero.2 (Algebra.norm_ne_zero_iff.2 hx0))

end bounded_height_framework.irreducibility_height_bounds.number_field_height_descent
