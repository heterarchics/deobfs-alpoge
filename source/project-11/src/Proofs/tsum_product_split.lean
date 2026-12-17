import Proofs.boltzmann_partition_energy_bounds

open scoped ENNReal

namespace bounded_height_framework.witt_vector_weighted_frobenius

private theorem tsum_indicator_finite_set (r : ℕ → Prop) [DecidablePred r] (n : ℕ)
    (a : ℝ≥0∞) (hr : ∀ c, r c ↔ c < n) : ∑' c, (if r c then a else 0) = n * a := by
  simp only [hr]
  rw [tsum_eq_sum (s := Finset.range n) fun c hc => by simp_all,
    Finset.sum_ite_of_true fun c hc => Finset.mem_range.mp hc]
  simp [nsmul_eq_mul]

private theorem tsum_subtype_eq_tsum_ite_witt_vector_weighted_frobenius_3 {γ : Type*} (r : γ → Prop) [DecidablePred r]
    (F : γ → ℝ≥0∞) : ∑' x : {x // r x}, F x.1 = ∑' x, if r x then F x else 0 :=
  (tsum_subtype {x | r x} F).trans (tsum_congr fun x => by simp [Set.indicator_apply])

private theorem tsum_product_rule {β γ : Type*} (f : β → ℝ≥0∞) (g : γ → ℝ≥0∞) :
    (∑' a, f a) * ∑' b, g b = ∑' index_map_fin2_to_fin7 : β × γ, f index_map_fin2_to_fin7.1 * g index_map_fin2_to_fin7.2 := by
  rw [← ENNReal.tsum_mul_right]
  simp_rw [← ENNReal.tsum_mul_left]
  rw [← ENNReal.tsum_prod]

private theorem tsum_pair_product_decomposition {ι β : Type*} (r : ι × β → Prop)
    [DecidablePred r] (w : β → ℝ≥0∞) :
    ∑' x : {x : ι × β × β // r (x.1, x.2.1)}, w x.1.2.1 * w x.1.2.2 =
      (∑' z : ι × β, if r z then w z.2 else 0) * ∑' b, w b := by
  rw [tsum_subtype_eq_tsum_ite_witt_vector_weighted_frobenius_3 (fun x : ι × β × β => r (x.1, x.2.1)) fun x => w x.2.1 * w x.2.2,
    tsum_product_rule,
    ← (Equiv.prodAssoc ι β β).symm.tsum_eq]
  refine tsum_congr fun x => ?_
  simp only [Equiv.prodAssoc_symm_apply]
  split_ifs <;> simp

private theorem tsum_shift_count_identity {β : Type*} (u : β → ℕ) (w : β → ℝ≥0∞) (X : ℕ) :
    ∑' z : ℕ × β, (if z.1 + u z.2 < X then w z.2 else 0) =
      ∑' a, ((X - u a : ℕ) : ℝ≥0∞) * w a := by
  rw [ENNReal.tsum_prod', ENNReal.tsum_comm]
  exact tsum_congr fun a => tsum_indicator_finite_set _ (X - u a) (w a) fun c => by
    dsimp only; omega

private theorem tsum_double_shift_identity {β : Type*} (u : β → ℕ) (w : β → ℝ≥0∞) (X : ℕ) :
    ∑' x : {x : ℕ × β × β // x.1 + u x.2.1 + u x.2.2 ≤ X}, w x.1.2.1 * w x.1.2.2 =
      ∑' index_map_fin2_to_fin7 : β × β, ((X + 1 - (u index_map_fin2_to_fin7.1 + u index_map_fin2_to_fin7.2) : ℕ) : ℝ≥0∞) * (w index_map_fin2_to_fin7.1 * w index_map_fin2_to_fin7.2) := by
  rw [tsum_subtype_eq_tsum_ite_witt_vector_weighted_frobenius_3 (fun x : ℕ × β × β => x.1 + u x.2.1 + u x.2.2 ≤ X)
    fun x => w x.2.1 * w x.2.2]
  rw [ENNReal.tsum_prod', ENNReal.tsum_comm]
  exact tsum_congr fun index_map_fin2_to_fin7 =>
    tsum_indicator_finite_set _ (X + 1 - (u index_map_fin2_to_fin7.1 + u index_map_fin2_to_fin7.2)) (w index_map_fin2_to_fin7.1 * w index_map_fin2_to_fin7.2) fun c => by
      dsimp only; omega

private theorem tsum_recursive_split {β : Type*} (u : β → ℕ) (w : β → ℝ≥0∞) (Y V : ℕ) :
    ∑' x : ℕ × ℕ × β, (if Y + (x.1 + 1) * (V + x.2.1) < u x.2.2 then w x.2.2 else 0) =
      ∑' a, ((u a - (Y + V) : ℕ) : ℝ≥0∞) * w a +
        ∑' z : (ℕ × ℕ) × β, (if Y + (z.1.1 + 2) * (V + z.1.2) < u z.2 then w z.2 else 0) := by
  rw [ENNReal.tsum_prod', tsum_eq_zero_add' ENNReal.summable]
  congr 1
  · rw [ENNReal.tsum_prod', ENNReal.tsum_comm]
    exact tsum_congr fun a =>
      tsum_indicator_finite_set _ (u a - (Y + V)) (w a) fun s => by dsimp only; omega
  · rw [ENNReal.tsum_prod', ENNReal.tsum_prod']
    refine tsum_congr fun e => ?_
    rw [ENNReal.tsum_prod']

private theorem tsum_combined_upper_bound {β : Type*} (u : β → ℕ) (w : β → ℝ≥0∞)
    (X Y V : ℕ) (hX : Y + V = X) (R : ℝ≥0∞)
    (degree_bound_eq_2 : ∑' x : ℕ × ℕ × β, (if Y + (x.1 + 1) * (V + x.2.1) < u x.2.2 then w x.2.2 else 0) ≤
      R * ∑' a, w a) :
    ∑' a, ((X - u a : ℕ) : ℝ≥0∞) * w a + ∑' a, (u a : ℝ≥0∞) * w a +
        ∑' z : (ℕ × ℕ) × β, (if Y + (z.1.1 + 2) * (V + z.1.2) < u z.2 then w z.2 else 0) ≤
      (X + R) * ∑' a, w a := by
  subst hX
  have aux_poly_bound_hyp : ∑' a, ((Y + V - u a : ℕ) : ℝ≥0∞) * w a + ∑' a, (u a : ℝ≥0∞) * w a =
      ((Y + V : ℕ) : ℝ≥0∞) * ∑' a, w a + ∑' a, ((u a - (Y + V) : ℕ) : ℝ≥0∞) * w a := by
    rw [← ENNReal.tsum_mul_left, ← ENNReal.tsum_add, ← ENNReal.tsum_add]
    refine tsum_congr fun a => ?_
    rw [← add_mul, ← add_mul]
    congr 1
    exact_mod_cast (show Y + V - u a + u a = Y + V + (u a - (Y + V)) by omega)
  rw [aux_poly_bound_hyp, add_assoc, add_mul, ← tsum_recursive_split]
  gcongr

private theorem tsum_quadratic_lower_bound {β : Type*} (u : β → ℕ) (w : β → ℝ≥0∞) (M : ℕ) :
    ((M + 1 : ℕ) : ℝ≥0∞) * ((∑' a, w a) * ∑' a, w a) ≤
      ∑' index_map_fin2_to_fin7 : β × β, ((M + 1 - (u index_map_fin2_to_fin7.1 + u index_map_fin2_to_fin7.2) : ℕ) : ℝ≥0∞) * (w index_map_fin2_to_fin7.1 * w index_map_fin2_to_fin7.2) +
        ((∑' a, (u a : ℝ≥0∞) * w a) * ∑' a, w a + (∑' a, w a) * ∑' a, (u a : ℝ≥0∞) * w a) := by
  rw [tsum_product_rule w w, tsum_product_rule, tsum_product_rule,
    ← ENNReal.tsum_mul_left, ← ENNReal.tsum_add, ← ENNReal.tsum_add]
  refine ENNReal.tsum_le_tsum fun index_map_fin2_to_fin7 => ?_
  have h_factorization_4 : ((M + 1 : ℕ) : ℝ≥0∞) ≤
      ((M + 1 - (u index_map_fin2_to_fin7.1 + u index_map_fin2_to_fin7.2) : ℕ) : ℝ≥0∞) + u index_map_fin2_to_fin7.1 + u index_map_fin2_to_fin7.2 := by
    exact_mod_cast (le_tsub_add.trans (add_assoc _ _ _).symm.le)
  calc _ ≤ (((M + 1 - (u index_map_fin2_to_fin7.1 + u index_map_fin2_to_fin7.2) : ℕ) : ℝ≥0∞) + u index_map_fin2_to_fin7.1 + u index_map_fin2_to_fin7.2) * (w index_map_fin2_to_fin7.1 * w index_map_fin2_to_fin7.2) := by
        gcongr
    _ = _ := by ring

private theorem energy_bound_expression_nonnegativity (m D i : ℕ) {T : ℝ} (hT : 0 < T) : 0 ≤ energy_bound_expr m D i T := by
  unfold energy_bound_expr
  have exp_nilpotent_intertiner : Real.exp (-(i : ℝ) / T) ≤ 1 :=
    Real.exp_le_one_iff.mpr (div_nonpos_of_nonpos_of_nonneg (by simp) hT.le)
  have nonvanishing_log_representation : Real.log (1 - Real.exp (-(i : ℝ) / T)) ≤ 0 :=
    Real.log_nonpos (by linarith) (by linarith [Real.exp_pos (-(i : ℝ) / T)])
  have hneg : 0 ≤ -T * Real.log (1 - Real.exp (-(i : ℝ) / T)) :=
    mul_nonneg_of_nonpos_of_nonpos (by linarith) nonvanishing_log_representation
  exact mul_nonneg (mul_nonneg (by positivity) (Real.exp_pos _).le)
    (add_nonneg hneg (by positivity))

private theorem main_inequality_with_harmonic {q p m D i N : ℕ} {T μ : ℝ} (hq : 2 ≤ q) (hT : 0 < T) (hμ0 : 0 ≤ μ)
    (hμ : (p : ℝ) ^ m * (T * (harmonic m : ℝ) - 2) ≤ μ) (sieve_card_bound : parameter_constraints_main_result_estimates q m D i N T) :
    (q : ℝ≥0∞) * (((D + i) * p ^ m : ℕ) + ENNReal.ofReal ((p : ℝ) ^ m * energy_bound_expr m D i T)) ≤
      ((N * p ^ m : ℕ) : ℝ≥0∞) + ((q - 2 : ℕ) : ℝ≥0∞) * ENNReal.ofReal μ := by
  unfold parameter_constraints_main_result_estimates at sieve_card_bound
  have hpc := energy_bound_expression_nonnegativity m D i hT
  have finrank_eq_2 : (q : ℝ) * ((((D + i) * p ^ m : ℕ) : ℝ) + (p : ℝ) ^ m * energy_bound_expr m D i T) ≤
      ((N * p ^ m : ℕ) : ℝ) + ((q - 2 : ℕ) : ℝ) * μ := by
    have norm_inv_two_rat_le_one : (2 : ℝ) ≤ q := by exact_mod_cast hq
    have h1 := mul_le_mul_of_nonneg_right sieve_card_bound (pow_nonneg (Nat.cast_nonneg p) m)
    have h2 := mul_le_mul_of_nonneg_left hμ (sub_nonneg.mpr norm_inv_two_rat_le_one)
    rw [Nat.cast_sub hq]
    push_cast
    linarith
  calc _ = ENNReal.ofReal
        ((q : ℝ) * ((((D + i) * p ^ m : ℕ) : ℝ) + (p : ℝ) ^ m * energy_bound_expr m D i T)) := by
        rw [ENNReal.ofReal_mul (Nat.cast_nonneg q),
          ENNReal.ofReal_add (by positivity) (by positivity),
          ENNReal.ofReal_natCast, ENNReal.ofReal_natCast]
    _ ≤ ENNReal.ofReal (((N * p ^ m : ℕ) : ℝ) + ((q - 2 : ℕ) : ℝ) * μ) :=
        ENNReal.ofReal_le_ofReal finrank_eq_2
    _ = _ := by
        rw [ENNReal.ofReal_add (by positivity) (by positivity),
          ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_natCast, ENNReal.ofReal_natCast]

private theorem final_inequality_chain_witt_vector_weighted_frobenius {q M : ℕ} {A B K k X R U Z : ℝ≥0∞} (hq : 2 ≤ q) (h_z_nonneg : Z ≠ 0)
    (h_bound_27 : Z ≠ ⊤) (hk : k ≠ ⊤) (hK : K = k * Z) (h_nilpotent_2 : A + K + B ≤ (X + R) * Z)
    (sieve_card_bound : q * (X + R) ≤ M + ((q - 2 : ℕ) : ℝ≥0∞) * k)
    (hU : ((M + 1 : ℕ) : ℝ≥0∞) * (Z * Z) ≤ U + (K * Z + Z * K)) :
    q * (A * Z + B * Z) < U := by
  have main_result_component : K * Z ≠ ⊤ := hK ▸ ENNReal.mul_ne_top (ENNReal.mul_ne_top hk h_bound_27) h_bound_27
  have hle : q * (A * Z + B * Z) + q * (K * Z) ≤
      (M : ℝ≥0∞) * (Z * Z) + ((q - 2 : ℕ) : ℝ≥0∞) * (K * Z) :=
    calc q * (A * Z + B * Z) + q * (K * Z) = q * ((A + K + B) * Z) := by ring
      _ ≤ q * ((X + R) * Z * Z) := by gcongr
      _ = (q * (X + R)) * (Z * Z) := by ring
      _ ≤ ((M : ℝ≥0∞) + ((q - 2 : ℕ) : ℝ≥0∞) * k) * (Z * Z) := by gcongr
      _ = _ := by rw [hK]; ring
  have h_q_decomp : (q : ℝ≥0∞) = 2 + ((q - 2 : ℕ) : ℝ≥0∞) := by
    exact_mod_cast (show q = 2 + (q - 2) by omega)
  have h_quad_bound : q * (A * Z + B * Z) + 2 * (K * Z) ≤ (M : ℝ≥0∞) * (Z * Z) := by
    refine (ENNReal.add_le_add_iff_right
      (ENNReal.mul_ne_top (ENNReal.natCast_ne_top (q - 2)) main_result_component)).mp ?_
    calc _ = q * (A * Z + B * Z) + q * (K * Z) := by rw [h_q_decomp]; ring
      _ ≤ _ := hle
  have h_m_le_z_2 : (M : ℝ≥0∞) * (Z * Z) ≠ ⊤ :=
    ENNReal.mul_ne_top (ENNReal.natCast_ne_top _) (ENNReal.mul_ne_top h_bound_27 h_bound_27)
  refine lt_of_add_lt_add_right (a := 2 * (K * Z)) ?_
  calc _ ≤ (M : ℝ≥0∞) * (Z * Z) := h_quad_bound
    _ < (M : ℝ≥0∞) * (Z * Z) + Z * Z := ENNReal.lt_add_right h_m_le_z_2 (mul_ne_zero h_z_nonneg h_z_nonneg)
    _ = ((M + 1 : ℕ) : ℝ≥0∞) * (Z * Z) := by push_cast; ring
    _ ≤ _ := hU
    _ = _ := by ring

theorem opaque_equality_main_dependency : main_theorem_dependency := by
  intro h_sieve_weight degree_bound_eq_2 q p m D i N T hq hp hT hm hi sieve_card_bound
  obtain ⟨h_z_nonneg, h_bound_27, μ, hμ0, hμ, hK⟩ := h_sieve_weight p m T hp hT
  set w : (Fin m → ℕ) → ℝ≥0∞ := fun a => boltzmann_factor p m T ^ ratio_mod_p p a
  have h_last_component_2 : ∑' x : main_arithmetic_geometry_results p m D i, boltzmann_factor p m T ^ (ratio_mod_p p x.1.2.1 + ratio_mod_p p x.1.2.2) =
      (∑' a, (((D + i) * p ^ m - digit_value p a : ℕ) : ℝ≥0∞) * w a) * card_sum_le_nq_pow_100 p m T := by
    simp only [pow_add]
    exact (tsum_pair_product_decomposition
      (fun z : ℕ × (Fin m → ℕ) => z.1 + digit_value p z.2 < (D + i) * p ^ m) w).trans
      (by rw [tsum_shift_count_identity]; rfl)
  have h_intro_param_2 : ∑' x : cross_term_type p m D i, boltzmann_factor p m T ^ (ratio_mod_p p x.1.2.1 + ratio_mod_p p x.1.2.2) =
      (∑' z : (ℕ × ℕ) × (Fin m → ℕ), if D * p ^ m + (z.1.1 + 2) * (i * p ^ m + z.1.2) <
        digit_value p z.2 then w z.2 else 0) * card_sum_le_nq_pow_100 p m T := by
    simp only [pow_add]
    exact tsum_pair_product_decomposition (fun z : (ℕ × ℕ) × (Fin m → ℕ) =>
      D * p ^ m + (z.1.1 + 2) * (i * p ^ m + z.1.2) < digit_value p z.2) w
  have tsum_pow_bound : ∑' x : variable_type_a p m N, boltzmann_factor p m T ^ (ratio_mod_p p x.1.2.1 + ratio_mod_p p x.1.2.2) =
      ∑' index_map_fin2_to_fin7 : (Fin m → ℕ) × (Fin m → ℕ),
        ((N * p ^ m + 1 - (digit_value p index_map_fin2_to_fin7.1 + digit_value p index_map_fin2_to_fin7.2) : ℕ) : ℝ≥0∞) * (w index_map_fin2_to_fin7.1 * w index_map_fin2_to_fin7.2) := by
    simp only [pow_add]
    exact tsum_double_shift_identity (digit_value p) w (N * p ^ m)
  rw [h_last_component_2, h_intro_param_2]
  refine final_inequality_chain_witt_vector_weighted_frobenius hq h_z_nonneg h_bound_27 ENNReal.ofReal_ne_top hK
    (tsum_combined_upper_bound (digit_value p) w ((D + i) * p ^ m) (D * p ^ m) (i * p ^ m)
      (add_mul D i (p ^ m)).symm _ (degree_bound_eq_2 p m D i T hp hT hm hi))
    (main_inequality_with_harmonic hq hT hμ0 hμ sieve_card_bound) ?_
  rw [tsum_pow_bound]
  exact tsum_quadratic_lower_bound (digit_value p) w (N * p ^ m)

end bounded_height_framework.witt_vector_weighted_frobenius
