import Proofs.boltzmann_partition_energy_bounds

open scoped ENNReal BigOperators

namespace bounded_height_framework.witt_vector_weighted_frobenius

private lemma tsum_indicator_eq_nsmul (r : ℕ → Prop) [DecidablePred r] (n : ℕ) (a : ℝ≥0∞)
    (h : ∀ c, r c ↔ c < n) : ∑' c, (if r c then a else 0) = n * a := by
  have hf : (fun c => if r c then a else 0) = fun c => if c < n then a else 0 := by
    funext c
    simp only [h c]
  rw [hf, tsum_eq_sum (s := Finset.range n) (fun c hc => by simp_all)]
  rw [Finset.sum_ite_of_true fun c hc => Finset.mem_range.mp hc]
  simp [nsmul_eq_mul]

private lemma tsum_subtype_eq_tsum_ite_witt_vector_weighted_frobenius_2 {γ : Type*} (r : γ → Prop) [DecidablePred r] (F : γ → ℝ≥0∞) :
    ∑' x : {x // r x}, F x.1 = ∑' x, if r x then F x else 0 :=
  (tsum_subtype {x | r x} F).trans (tsum_congr fun x => by simp [Set.indicator_apply])

private lemma tsum_prod_factorization_witt_vector_weighted_frobenius {ι β : Type*} (g : ι × β → ℝ≥0∞) (h : β → ℝ≥0∞) :
    ∑' x : ι × β × β, g (x.1, x.2.1) * h x.2.2 = (∑' x : ι × β, g x) * ∑' b, h b := by
  rw [← ENNReal.tsum_mul_right]
  simp_rw [← ENNReal.tsum_mul_left]
  rw [← ENNReal.tsum_prod]
  exact ((Equiv.prodAssoc ι β β).tsum_eq fun x => g (x.1, x.2.1) * h x.2.2).symm

private lemma tsum_subtype_prod_factorization {ι β : Type*} (r : ι × β → Prop) [DecidablePred r] (w : β → ℝ≥0∞) :
    ∑' x : {x : ι × β × β // r (x.1, x.2.1)}, w x.1.2.1 * w x.1.2.2 =
      (∑' z : ι × β, if r z then w z.2 else 0) * ∑' b, w b := by
  rw [tsum_subtype_eq_tsum_ite_witt_vector_weighted_frobenius_2 (fun x : ι × β × β => r (x.1, x.2.1)) fun x => w x.2.1 * w x.2.2]
  rw [← tsum_prod_factorization_witt_vector_weighted_frobenius (fun z : ι × β => if r z then w z.2 else 0) w]
  refine tsum_congr fun x => ?_
  split_ifs <;> simp

private lemma tsum_count_below_threshold {β : Type*} (u : β → ℕ) (w : β → ℝ≥0∞) (X : ℕ) :
    ∑' z : ℕ × β, (if z.1 + u z.2 < X then w z.2 else 0) = ∑' a, ((X - u a : ℕ) : ℝ≥0∞) * w a := by
  rw [ENNReal.tsum_prod', ENNReal.tsum_comm]
  exact tsum_congr fun a => tsum_indicator_eq_nsmul _ (X - u a) (w a) fun c => by dsimp only; omega

private lemma tsum_mul_distrib {β : Type*} (f g : β → ℝ≥0∞) :
    (∑' a, f a) * ∑' b, g b = ∑' index_map_fin2_to_fin7 : β × β, f index_map_fin2_to_fin7.1 * g index_map_fin2_to_fin7.2 := by
  rw [← ENNReal.tsum_mul_right]
  simp_rw [← ENNReal.tsum_mul_left]
  rw [← ENNReal.tsum_prod]

private lemma tsum_count_pair_sum_bound {β : Type*} (u : β → ℕ) (w : β → ℝ≥0∞) (X : ℕ) :
    ∑' x : {x : ℕ × β × β // x.1 + u x.2.1 + u x.2.2 ≤ X}, w x.1.2.1 * w x.1.2.2 =
      ∑' index_map_fin2_to_fin7 : β × β, ((X + 1 - (u index_map_fin2_to_fin7.1 + u index_map_fin2_to_fin7.2) : ℕ) : ℝ≥0∞) * (w index_map_fin2_to_fin7.1 * w index_map_fin2_to_fin7.2) := by
  rw [tsum_subtype_eq_tsum_ite_witt_vector_weighted_frobenius_2 (fun x : ℕ × β × β => x.1 + u x.2.1 + u x.2.2 ≤ X)
    fun x => w x.2.1 * w x.2.2]
  rw [ENNReal.tsum_prod', ENNReal.tsum_comm]
  exact tsum_congr fun index_map_fin2_to_fin7 =>
    tsum_indicator_eq_nsmul _ (X + 1 - (u index_map_fin2_to_fin7.1 + u index_map_fin2_to_fin7.2)) (w index_map_fin2_to_fin7.1 * w index_map_fin2_to_fin7.2) fun c => by
      dsimp only; omega

private lemma tsum_split_linear_threshold {β : Type*} (u : β → ℕ) (w : β → ℝ≥0∞) (Y V : ℕ) :
    ∑' x : ℕ × ℕ × β, (if Y + (x.1 + 1) * (V + x.2.1) < u x.2.2 then w x.2.2 else 0) =
      ∑' a, ((u a - (Y + V) : ℕ) : ℝ≥0∞) * w a +
        ∑' z : (ℕ × ℕ) × β, (if Y + (z.1.1 + 2) * (V + z.1.2) < u z.2 then w z.2 else 0) := by
  rw [ENNReal.tsum_prod', tsum_eq_zero_add' ENNReal.summable]
  congr 1
  · rw [ENNReal.tsum_prod', ENNReal.tsum_comm]
    exact tsum_congr fun a => tsum_indicator_eq_nsmul _ (u a - (Y + V)) (w a) fun s => by
      dsimp only; omega
  · rw [ENNReal.tsum_prod', ENNReal.tsum_prod']
    refine tsum_congr fun e => ?_
    rw [ENNReal.tsum_prod']

private lemma error_term_nonneg_witt_vector_weighted_frobenius (m D i : ℕ) {T : ℝ} (hT : 0 < T) : 0 ≤ energy_bound_expr m D i T := by
  unfold energy_bound_expr
  have he : Real.exp (-(i : ℝ) / T) ≤ 1 :=
    Real.exp_le_one_iff.mpr (div_nonpos_of_nonpos_of_nonneg (by simp) hT.le)
  have hl : Real.log (1 - Real.exp (-(i : ℝ) / T)) ≤ 0 :=
    Real.log_nonpos (by linarith) (by linarith [Real.exp_pos (-(i : ℝ) / T)])
  have nonvanishing_log_representation : 0 ≤ -T * Real.log (1 - Real.exp (-(i : ℝ) / T)) :=
    mul_nonneg_of_nonpos_of_nonpos (by linarith) hl
  exact mul_nonneg (mul_nonneg (by positivity) (Real.exp_pos _).le)
    (add_nonneg nonvanishing_log_representation (by positivity))

theorem main_combinatorial_inequality_dependency_proof : main_theorem_dependency := by
  intro h_sieve_weight degree_bound_eq_2 q p m D i N T hq hp hT hm hi sieve_card_bound
  obtain ⟨h_z_nonneg, h_bound_35, μ, hμ0, hμ, hK⟩ := h_sieve_weight p m T hp hT
  have eq_inv_right := degree_bound_eq_2 p m D i T hp hT hm hi
  set y := boltzmann_factor p m T with hy
  set w : (Fin m → ℕ) → ℝ≥0∞ := fun a => y ^ ratio_mod_p p a with hw
  set Z := card_sum_le_nq_pow_100 p m T with morphism_evaluation_at_points
  have h_morphism_eval : Z = ∑' a, w a := rfl
  set K := ∑' a, (digit_value p a : ℝ≥0∞) * w a with h_k_def_2
  have hK' : K = ENNReal.ofReal μ * Z := hK
  set X := (D + i) * p ^ m with hX
  set A := ∑' a, ((X - digit_value p a : ℕ) : ℝ≥0∞) * w a with hA
  set positive_dot_set := ∑' z : (ℕ × ℕ) × (Fin m → ℕ),
    (if D * p ^ m + (z.1.1 + 2) * (i * p ^ m + z.1.2) < digit_value p z.2 then w z.2 else 0) with d_pow_d_pos
  set R := ENNReal.ofReal ((p : ℝ) ^ m * energy_bound_expr m D i T) with hR
  have h_last_component_3 : ∑' x : main_arithmetic_geometry_results p m D i, y ^ (ratio_mod_p p x.1.2.1 + ratio_mod_p p x.1.2.2) = A * Z := by
    simp only [pow_add]
    exact (tsum_subtype_prod_factorization (fun z : ℕ × (Fin m → ℕ) => z.1 + digit_value p z.2 < X) w).trans
      (by rw [tsum_count_below_threshold]; rfl)
  have h_intro_param_4 : ∑' x : cross_term_type p m D i, y ^ (ratio_mod_p p x.1.2.1 + ratio_mod_p p x.1.2.2) = positive_dot_set * Z := by
    simp only [pow_add]
    exact tsum_subtype_prod_factorization (fun z : (ℕ × ℕ) × (Fin m → ℕ) =>
      D * p ^ m + (z.1.1 + 2) * (i * p ^ m + z.1.2) < digit_value p z.2) w
  have tsum_pow_bound : ∑' x : variable_type_a p m N, y ^ (ratio_mod_p p x.1.2.1 + ratio_mod_p p x.1.2.2) =
      ∑' index_map_fin2_to_fin7 : (Fin m → ℕ) × (Fin m → ℕ),
        ((N * p ^ m + 1 - (digit_value p index_map_fin2_to_fin7.1 + digit_value p index_map_fin2_to_fin7.2) : ℕ) : ℝ≥0∞) * (w index_map_fin2_to_fin7.1 * w index_map_fin2_to_fin7.2) := by
    simp only [pow_add]
    exact tsum_count_pair_sum_bound (digit_value p) w (N * p ^ m)
  have sum_absorbed_by_product : A + K + positive_dot_set ≤ (X + R) * Z := by
    have h1 : A + K = X * Z + ∑' a, ((digit_value p a - X : ℕ) : ℝ≥0∞) * w a := by
      rw [h_morphism_eval, ← ENNReal.tsum_mul_left, ← ENNReal.tsum_add, ← ENNReal.tsum_add]
      refine tsum_congr fun a => ?_
      rw [← add_mul, ← add_mul]
      congr 1
      exact_mod_cast (show X - digit_value p a + digit_value p a = X + (digit_value p a - X) by omega)
    have hsplit := tsum_split_linear_threshold (digit_value p) w (D * p ^ m) (i * p ^ m)
    rw [show D * p ^ m + i * p ^ m = X by rw [hX]; ring] at hsplit
    calc A + K + positive_dot_set = X * Z + (∑' a, ((digit_value p a - X : ℕ) : ℝ≥0∞) * w a + positive_dot_set) := by
          rw [h1, add_assoc]
      _ ≤ X * Z + R * Z := by
          gcongr
          rw [d_pow_d_pos, ← hsplit]
          exact eq_inv_right
      _ = (X + R) * Z := by rw [add_mul]
  have finrank_eq_2 : (q : ℝ≥0∞) * (X + R) ≤ ((N * p ^ m : ℕ) : ℝ≥0∞) + ((q - 2 : ℕ) : ℝ≥0∞) * ENNReal.ofReal μ := by
    have hpc := error_term_nonneg_witt_vector_weighted_frobenius m D i hT
    have hp0 : (0 : ℝ) ≤ (p : ℝ) ^ m := by positivity
    have norm_inv_two_rat_le_one : (2 : ℝ) ≤ q := by exact_mod_cast hq
    have key : (q : ℝ) * ((X : ℝ) + (p : ℝ) ^ m * energy_bound_expr m D i T) ≤
        ((N * p ^ m : ℕ) : ℝ) + ((q - 2 : ℕ) : ℝ) * μ := by
      rw [hX]
      push_cast [Nat.cast_sub hq]
      unfold parameter_constraints_main_result_estimates at sieve_card_bound
      have h1 := mul_le_mul_of_nonneg_right sieve_card_bound hp0
      have h2 := mul_le_mul_of_nonneg_left hμ (show (0 : ℝ) ≤ q - 2 by linarith)
      linarith
    calc (q : ℝ≥0∞) * (X + R) = ENNReal.ofReal ((q : ℝ) * ((X : ℝ) + (p : ℝ) ^ m * energy_bound_expr m D i T)) := by
          rw [ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_add (by positivity) (by positivity),
            ENNReal.ofReal_natCast, ENNReal.ofReal_natCast]
      _ ≤ ENNReal.ofReal (((N * p ^ m : ℕ) : ℝ) + ((q - 2 : ℕ) : ℝ) * μ) := ENNReal.ofReal_le_ofReal key
      _ = _ := by
          rw [ENNReal.ofReal_add (by positivity) (by positivity), ENNReal.ofReal_mul (by positivity),
            ENNReal.ofReal_natCast, ENNReal.ofReal_natCast]
  have hU : ((N * p ^ m + 1 : ℕ) : ℝ≥0∞) * (Z * Z) ≤
      ∑' x : variable_type_a p m N, y ^ (ratio_mod_p p x.1.2.1 + ratio_mod_p p x.1.2.2) + (K * Z + Z * K) := by
    rw [tsum_pow_bound, h_k_def_2, h_morphism_eval, tsum_mul_distrib w w, tsum_mul_distrib, tsum_mul_distrib,
      ← ENNReal.tsum_mul_left, ← ENNReal.tsum_add, ← ENNReal.tsum_add]
    refine ENNReal.tsum_le_tsum fun index_map_fin2_to_fin7 => ?_
    have hc : ((N * p ^ m + 1 : ℕ) : ℝ≥0∞) ≤
        ((N * p ^ m + 1 - (digit_value p index_map_fin2_to_fin7.1 + digit_value p index_map_fin2_to_fin7.2) : ℕ) : ℝ≥0∞) + digit_value p index_map_fin2_to_fin7.1 + digit_value p index_map_fin2_to_fin7.2 := by
      exact_mod_cast (le_tsub_add.trans (add_assoc _ _ _).symm.le)
    calc _ ≤ (((N * p ^ m + 1 - (digit_value p index_map_fin2_to_fin7.1 + digit_value p index_map_fin2_to_fin7.2) : ℕ) : ℝ≥0∞) + digit_value p index_map_fin2_to_fin7.1 + digit_value p index_map_fin2_to_fin7.2) *
          (w index_map_fin2_to_fin7.1 * w index_map_fin2_to_fin7.2) := by gcongr
      _ = _ := by ring
  have main_result_component : K * Z ≠ ⊤ := by
    rw [hK']
    exact ENNReal.mul_ne_top (ENNReal.mul_ne_top ENNReal.ofReal_ne_top h_bound_35) h_bound_35
  rw [h_last_component_3, h_intro_param_4]
  have h1 : q * (A * Z + positive_dot_set * Z) + q * (K * Z) ≤
      ((N * p ^ m : ℕ) : ℝ≥0∞) * (Z * Z) + ((q - 2 : ℕ) : ℝ≥0∞) * (K * Z) :=
    calc q * (A * Z + positive_dot_set * Z) + q * (K * Z) = q * ((A + K + positive_dot_set) * Z) := by ring
      _ ≤ q * ((X + R) * Z * Z) := by gcongr
      _ = (q * (X + R)) * (Z * Z) := by ring
      _ ≤ (((N * p ^ m : ℕ) : ℝ≥0∞) + ((q - 2 : ℕ) : ℝ≥0∞) * ENNReal.ofReal           μ) * (Z * Z) :=
          by gcongr
      _ = _ := by rw [hK']; ring
  have norm_inv_two_rat_le_one : (q : ℝ≥0∞) = 2 + ((q - 2 : ℕ) : ℝ≥0∞) := by
    exact_mod_cast (show q = 2 + (q - 2) by omega)
  have h2 : q * (A * Z + positive_dot_set * Z) + 2 * (K * Z) ≤ ((N * p ^ m : ℕ) : ℝ≥0∞) * (Z * Z) := by
    have kernel_nonzero : ((q - 2 : ℕ) : ℝ≥0∞) * (K * Z) ≠ ⊤ := ENNReal.mul_ne_top (ENNReal.natCast_ne_top _) main_result_component
    refine (ENNReal.add_le_add_iff_right kernel_nonzero).mp ?_
    calc _ = q * (A * Z + positive_dot_set * Z) + q * (K * Z) := by rw [norm_inv_two_rat_le_one]; ring
      _ ≤ _ := h1
  have nonvanishing_period : ((N * p ^ m : ℕ) : ℝ≥0∞) * (Z * Z) ≠ ⊤ :=
    ENNReal.mul_ne_top (ENNReal.natCast_ne_top _) (ENNReal.mul_ne_top h_bound_35 h_bound_35)
  have h3 : q * (A * Z + positive_dot_set * Z) + 2 * (K * Z) <
      ∑' x : variable_type_a p m N, y ^ (ratio_mod_p p x.1.2.1 + ratio_mod_p p x.1.2.2) + 2 * (K * Z) :=
    calc _ ≤ ((N * p ^ m : ℕ) : ℝ≥0∞) * (Z * Z) := h2
      _ < ((N * p ^ m : ℕ) : ℝ≥0∞) * (Z * Z) + Z * Z := ENNReal.lt_add_right nonvanishing_period (mul_ne_zero h_z_nonneg h_z_nonneg)
      _ = ((N * p ^ m + 1 : ℕ) : ℝ≥0∞) * (Z * Z) := by push_cast; ring
      _ ≤ _ := hU
      _ = _ := by ring
  exact lt_of_add_lt_add_right h3

end bounded_height_framework.witt_vector_weighted_frobenius
