import Proofs.algebraic_height_house_bound_3
import Proofs.monomial_degree_bound

noncomputable section
namespace bounded_height_framework.F
open NumberField Module bounded_height_framework.height_bound_monomial_system
open entropy_decomposition_determinant.module_map_teichmuller.prime_factorization_radical_bounds (ex)

section column_truncation_submodule
variable {F : Type} [Field F] [NumberField F]

theorem log_abs_norm_equals_log_span_norm (x : 𝓞 F) : place_weight_place_norm_weight_bound x = Real.log (Ideal.absNorm (Ideal.span {x}) : ℝ) := by
  unfold place_weight_place_norm_weight_bound
  rw [Ideal.absNorm_span_singleton, Nat.cast_natAbs, Int.cast_abs]

theorem abs_norm_span_product {ι : Type} [Fintype ι] (u : ι → 𝓞 F) (k : ι → ℕ) :
    Ideal.absNorm (Ideal.span {∏ j, u j ^ k j}) = ∏ j, Ideal.absNorm (Ideal.span {u j}) ^ k j := by
  rw [← Ideal.prod_span_singleton, map_prod]
  simp only [← Ideal.span_singleton_pow, map_pow]

theorem log_ideal_norm_product {ι : Type} [Fintype ι] (u : ι → 𝓞 F) (k : ι → ℕ) (hu : ∀ j, u j ≠ 0) :
    place_weight_place_norm_weight_bound (∏ j, u j ^ k j) = ∑ j, (k j : ℝ) * place_weight_place_norm_weight_bound (u j) := by
  have hn : ∀ j, (Ideal.absNorm (Ideal.span {u j}) : ℝ) ≠ 0 := fun j => by
    rw [Nat.cast_ne_zero, ne_eq, Ideal.absNorm_eq_zero_iff, Ideal.span_singleton_eq_bot]
    exact hu j
  rw [log_abs_norm_equals_log_span_norm, abs_norm_span_product]
  push_cast
  rw [Real.log_prod (fun j _ => pow_ne_zero _ (hn j))]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Real.log_pow, log_abs_norm_equals_log_span_norm]

theorem sum_range_succ_double (n : ℕ) : (∑ i ∈ Finset.range n, (i + 1)) * 2 = n * (n + 1) := by
  induction n with
  | zero => simp
  | succ n ih => rw [Finset.sum_range_succ, add_mul, ih]; ring

theorem ex_sum_bounded_by_r_pow_four {r : ℕ} (hr : 2 ≤ r) : ∑ j, ex r j ≤ r ^ 4 := by
  rw [Fin.sum_univ_succ]
  have h0 : ex r 0 = r := by simp [ex]
  have h1 : ∀ i : Fin (r ^ 2), ex r i.succ = (i : ℕ) + 1 := fun i => by
    simp [ex, Fin.succ_ne_zero]
  simp only [h0, h1]
  rw [Fin.sum_univ_eq_sum_range (fun i => i + 1) (r ^ 2)]
  have h2 := sum_range_succ_double (r ^ 2)
  have h3 : 4 ≤ r ^ 2 := by nlinarith
  have h4 : r ^ 4 = r ^ 2 * r ^ 2 := by ring
  have h5 : 4 * r ^ 2 ≤ r ^ 4 := by rw [h4]; exact Nat.mul_le_mul_right _ h3
  have reduction_coordinate_height_dichotomy : 2 * r ≤ r ^ 2 := by nlinarith
  nlinarith

theorem log_height_one_nonpositive (hL : height_axiom_system_algebraic_height_and_house_bound) : log_house (1 : 𝓞 F) ≤ 0 := by
  have h := ((hL F 0 0).2.2.2.2.2.2.2 1).1
  rw [Int.cast_one] at h
  rw [h]; simp [negation_vector]

theorem log_height_power_subadditive (hL : height_axiom_system_algebraic_height_and_house_bound) (x : 𝓞 F) (k : ℕ) : log_house (x ^ k) ≤ k * log_house x := by
  induction k with
  | zero => simpa using log_height_one_nonpositive hL
  | succ k ih => rw [pow_succ]; push_cast; linarith [(hL F (x ^ k) x).1]

theorem log_height_product_subadditive (hL : height_axiom_system_algebraic_height_and_house_bound) {ι : Type} (s : Finset ι) (u : ι → 𝓞 F) (k : ι → ℕ) :
    log_house (∏ j ∈ s, u j ^ k j) ≤ ∑ j ∈ s, (k j : ℝ) * log_house (u j) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using log_height_one_nonpositive hL
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.sum_insert ha]
    linarith [(hL F (u a ^ k a) (∏ j ∈ s, u j ^ k j)).1, log_height_power_subadditive hL (u a) (k a)]

theorem ideal_factorization_with_height_bound_algebraic_height_and_house_bound (hM : minkowski_existence) (hL : height_axiom_system_algebraic_height_and_house_bound) (U : Ideal (𝓞 F)) (hU : U ≠ ⊥) :
    ∃ (u : 𝓞 F) (m : Ideal (𝓞 F)), u ≠ 0 ∧ Ideal.span {u} = U * m ∧
      log_house u ≤ discr_log_bound_height_bound_monomial_system F + Real.log (Ideal.absNorm U : ℝ) / finrank ℚ F ∧
      place_weight_place_norm_weight_bound u = Real.log (Ideal.absNorm U : ℝ) + Real.log (Ideal.absNorm m : ℝ) ∧
      0 < Ideal.absNorm m ∧ Real.log (Ideal.absNorm m : ℝ) ≤ finrank ℚ F * discr_log_bound_height_bound_monomial_system F := by
  have hd : (0 : ℝ) < finrank ℚ F := by exact_mod_cast Module.finrank_pos
  have h_log_d_le_e : 0 ≤ discr_log_bound_height_bound_monomial_system F := by linarith [discriminant_log_bound_at_least_one_height_bound_monomial_system F]
  have h_param_bound_4 : 0 < Ideal.absNorm U := Nat.pos_of_ne_zero (by rwa [ne_eq, Ideal.absNorm_eq_zero_iff])
  have hN : (0 : ℝ) < Ideal.absNorm U := Nat.cast_pos.2 h_param_bound_4
  have hN1 : (1 : ℝ) ≤ Ideal.absNorm U := Nat.one_le_cast.2 h_param_bound_4
  let t : ℝ := (Ideal.absNorm U : ℝ) ^ ((1 : ℝ) / finrank ℚ F)
  have ht : 0 < t := Real.rpow_pos_of_pos hN _
  have height_eq_one_when_in_ring : 1 ≤ t := Real.one_le_rpow hN1 (by positivity)
  have htd : t ^ finrank ℚ F = Ideal.absNorm U := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hN.le, one_div_mul_cancel hd.ne', Real.rpow_one]
  obtain ⟨u, h_u_exists_3, hu0, hw⟩ := hM F U hU (fun _ => t) (fun _ => ht) (by
    show (Ideal.absNorm U : ℝ) ≤ ∏ w : InfinitePlace F, t ^ w.mult
    rw [Finset.prod_pow_eq_pow_sum, InfinitePlace.sum_mult_eq, htd])
  have hh : house (u : F) ≤ Real.exp (discr_log_bound_height_bound_monomial_system F) * t := by
    refine (pi_norm_le_iff_of_nonneg (by positivity)).2 fun φ => ?_
    have e1 : (canonicalEmbedding F (u : F)) φ = φ (u : F) := by simp
    rw [e1]
    have := hw (InfinitePlace.mk φ)
    rwa [InfinitePlace.apply] at this
  have hlh : log_house u ≤ discr_log_bound_height_bound_monomial_system F + Real.log (Ideal.absNorm U : ℝ) / finrank ℚ F := by
    unfold log_house
    calc Real.log (max 1 (house (u : F))) ≤ Real.log (Real.exp (discr_log_bound_height_bound_monomial_system F) * t) :=
          Real.log_le_log (by positivity)
            (max_le (one_le_mul_of_one_le_of_one_le (Real.one_le_exp h_log_d_le_e) height_eq_one_when_in_ring) hh)
      _ = discr_log_bound_height_bound_monomial_system F + Real.log (Ideal.absNorm U : ℝ) / finrank ℚ F := by
          rw [Real.log_mul (Real.exp_pos _).ne' ht.ne', Real.log_exp, Real.log_rpow hN]
          ring
  have homogeneous_submodule_as_span : Ideal.span {u} ≤ U := (Ideal.span_singleton_le_iff_mem _).2 h_u_exists_3
  obtain ⟨m, hm⟩ := Ideal.dvd_iff_le.2 homogeneous_submodule_as_span
  have select_local_pick_structure : Ideal.span {u} ≠ ⊥ := by rwa [ne_eq, Ideal.span_singleton_eq_bot]
  have hmb : m ≠ ⊥ := by
    rintro rfl
    exact select_local_pick_structure (by rw [hm, Ideal.mul_bot])
  have mem_adjoin_inverse_eval : 0 < Ideal.absNorm m := Nat.pos_of_ne_zero (by rwa [ne_eq, Ideal.absNorm_eq_zero_iff])
  have hsplit : place_weight_place_norm_weight_bound u = Real.log (Ideal.absNorm U : ℝ) + Real.log (Ideal.absNorm m : ℝ) := by
    rw [log_abs_norm_equals_log_span_norm, hm, map_mul, Nat.cast_mul, Real.log_mul hN.ne' (Nat.cast_pos.2 mem_adjoin_inverse_eval).ne']
  refine ⟨u, m, hu0, hm, hlh, hsplit, mem_adjoin_inverse_eval, ?_⟩
  have h1 := ((hL F u 0).2.2.2.2.2.1 hu0).2
  have h2 : (finrank ℚ F : ℝ) * log_house u ≤ finrank ℚ F * discr_log_bound_height_bound_monomial_system F + Real.log (Ideal.absNorm U : ℝ) := by
    calc (finrank ℚ F : ℝ) * log_house u
        ≤ (finrank ℚ F : ℝ) * (discr_log_bound_height_bound_monomial_system F + Real.log (Ideal.absNorm U : ℝ) / finrank ℚ F) :=
          mul_le_mul_of_nonneg_left hlh hd.le
      _ = _ := by field_simp
  linarith

end column_truncation_submodule

theorem splitting_polynomial_number_field : prop_chain_b_ideal_factorization_to_span := by
  intro hS hM hL F _ _ r hr y hy
  have hd : (0 : ℝ) < finrank ℚ F := by exact_mod_cast Module.finrank_pos
  have h_log_d_le_e : 0 ≤ discr_log_bound_height_bound_monomial_system F := by linarith [discriminant_log_bound_at_least_one_height_bound_monomial_system F]
  have hyb : Ideal.span {y} ≠ ⊥ := by rwa [ne_eq, Ideal.span_singleton_eq_bot]
  obtain ⟨U, hdvd, hineq⟩ := hS F r hr _ hyb
  have hex : ∀ j, 1 ≤ ex r j := fun j => (entropy_decomposition_determinant.module_map_teichmuller.prime_factorization_radical_bounds.ex_bounds_prime_factorization_radical_bounds_2 (by omega) j).1
  have hU : ∀ j, U j ≠ ⊥ := by
    intro j hj
    apply hyb
    have h : U j ^ ex r j ∣ Ideal.span {y} :=
      (Finset.dvd_prod_of_mem (fun i => U i ^ ex r i) (Finset.mem_univ j)).trans hdvd
    rw [hj, ← Ideal.zero_eq_bot, zero_pow (by have := hex j; omega), zero_dvd_iff] at h
    rw [h, Ideal.zero_eq_bot]
  have u_pos_at_places : ∀ j, 0 < Ideal.absNorm (U j) := fun j =>
    Nat.pos_of_ne_zero (by rw [ne_eq, Ideal.absNorm_eq_zero_iff]; exact hU j)
  choose u m hu0 hum hlh h_mem_cast hm0 h_half_dim using fun j => ideal_factorization_with_height_bound_algebraic_height_and_house_bound hM hL (U j) (hU j)
  obtain ⟨n, hn⟩ : ∃ n : ℤ, n = ∏ j, ((Ideal.absNorm (m j) : ℕ) : ℤ) ^ ex r j := ⟨_, rfl⟩
  have h_deformation : Ideal.span {∏ j, u j ^ ex r j} = (∏ j, U j ^ ex r j) * ∏ j, m j ^ ex r j := by
    rw [← Ideal.prod_span_singleton]
    simp only [← Ideal.span_singleton_pow, hum, mul_pow, Finset.prod_mul_distrib]
  have hmem : (n : 𝓞 F) * y ∈ Ideal.span {∏ j, u j ^ ex r j} := by
    rw [h_deformation, mul_comm]
    apply Ideal.mul_mem_mul
    · rw [hn]
      push_cast
      exact Ideal.prod_mem_prod fun j _ => Ideal.pow_mem_pow (Ideal.absNorm_mem _) _
    · exact (Ideal.dvd_iff_le.1 hdvd) (Ideal.mem_span_singleton_self y)
  obtain ⟨y₂, hy₂⟩ := Ideal.mem_span_singleton'.1 hmem
  have is_integral_y : ∑ j, (ex r j : ℝ) * Real.log (Ideal.absNorm (U j) : ℝ) ≤ place_weight_place_norm_weight_bound y := by
    have hpos : 0 < Ideal.absNorm (Ideal.span {y}) :=
      Nat.pos_of_ne_zero (by rwa [ne_eq, Ideal.absNorm_eq_zero_iff])
    have hle : Ideal.absNorm (∏ j, U j ^ ex r j) ≤ Ideal.absNorm (Ideal.span {y}) :=
      Nat.le_of_dvd hpos (map_dvd Ideal.absNorm hdvd)
    have hc : (Ideal.absNorm (∏ j, U j ^ ex r j) : ℝ) = ∏ j, (Ideal.absNorm (U j) : ℝ) ^ ex r j := by
      rw [map_prod]; simp only [map_pow]; push_cast; rfl
    have hp : (0 : ℝ) < ∏ j, (Ideal.absNorm (U j) : ℝ) ^ ex r j :=
      Finset.prod_pos fun j _ => pow_pos (Nat.cast_pos.2 (u_pos_at_places j)) _
    rw [log_abs_norm_equals_log_span_norm]
    calc ∑ j, (ex r j : ℝ) * Real.log (Ideal.absNorm (U j) : ℝ)
        = Real.log (∏ j, (Ideal.absNorm (U j) : ℝ) ^ ex r j) := by
          rw [Real.log_prod (fun j _ => (pow_pos (Nat.cast_pos.2 (u_pos_at_places j)) _).ne')]
          simp only [Real.log_pow]
      _ ≤ _ := Real.log_le_log hp (by rw [← hc]; exact_mod_cast hle)
  refine ⟨u, n, y₂, ?_, ?_, ?_, ?_, ?_⟩
  · rw [hn]
    exact Finset.prod_ne_zero_iff.2 fun j _ => pow_ne_zero _ (by exact_mod_cast (hm0 j).ne')
  · have nonvanishing_log_representation : Real.log |(n : ℝ)| = ∑ j, (ex r j : ℝ) * Real.log (Ideal.absNorm (m j) : ℝ) := by
      rw [hn]
      push_cast
      rw [abs_of_nonneg (by positivity),
        Real.log_prod (fun j _ => pow_ne_zero _ (by exact_mod_cast (hm0 j).ne'))]
      simp only [Real.log_pow]
    rw [nonvanishing_log_representation]
    calc ∑ j, (ex r j : ℝ) * Real.log (Ideal.absNorm (m j) : ℝ)
        ≤ ∑ j, (ex r j : ℝ) * (finrank ℚ F * discr_log_bound_height_bound_monomial_system F) :=
          Finset.sum_le_sum fun j _ => mul_le_mul_of_nonneg_left (h_half_dim j) (Nat.cast_nonneg _)
      _ = ((∑ j, ex r j : ℕ) : ℝ) * (finrank ℚ F * discr_log_bound_height_bound_monomial_system F) := by push_cast; rw [Finset.sum_mul]
      _ ≤ ((r ^ 4 : ℕ) : ℝ) * (finrank ℚ F * discr_log_bound_height_bound_monomial_system F) :=
          mul_le_mul_of_nonneg_right (by exact_mod_cast ex_sum_bounded_by_r_pow_four hr) (mul_nonneg hd.le h_log_d_le_e)
      _ = _ := by push_cast; ring
  · rw [← hy₂, mul_comm]
  · intro k hk
    have hyh : place_weight_place_norm_weight_bound y ≤ finrank ℚ F * log_house y := ((hL F y 0).2.2.2.2.2.1 hy).2
    refine (log_height_product_subadditive hL Finset.univ u k).trans ?_
    have hj : ∀ j, (k j : ℝ) * log_house (u j) ≤
        (ex r j : ℝ) * (discr_log_bound_height_bound_monomial_system F + Real.log (Ideal.absNorm (U j) : ℝ) / finrank ℚ F) := by
      intro j
      have h_last_bound : 0 ≤ Real.log (Ideal.absNorm (U j) : ℝ) := Real.log_nonneg (Nat.one_le_cast.2 (u_pos_at_places j))
      calc (k j : ℝ) * log_house (u j)
          ≤ k j * (discr_log_bound_height_bound_monomial_system F + Real.log (Ideal.absNorm (U j) : ℝ) / finrank ℚ F) :=
            mul_le_mul_of_nonneg_left (hlh j) (Nat.cast_nonneg _)
        _ ≤ _ := mul_le_mul_of_nonneg_right (by exact_mod_cast hk j) (add_nonneg h_log_d_le_e (div_nonneg h_last_bound hd.le))
    have hq : place_weight_place_norm_weight_bound y / finrank ℚ F ≤ log_house y := by rw [div_le_iff₀ hd]; linarith
    calc ∑ j, (k j : ℝ) * log_house (u j)
        ≤ ∑ j, (ex r j : ℝ) * (discr_log_bound_height_bound_monomial_system F + Real.log (Ideal.absNorm (U j) : ℝ) / finrank ℚ F) :=
          Finset.sum_le_sum fun j _ => hj j
      _ = ((∑ j, ex r j : ℕ) : ℝ) * discr_log_bound_height_bound_monomial_system F +
            (∑ j, (ex r j : ℝ) * Real.log (Ideal.absNorm (U j) : ℝ)) / finrank ℚ F := by
          push_cast
          rw [Finset.sum_div, Finset.sum_mul, ← Finset.sum_add_distrib]
          exact Finset.sum_congr rfl fun j _ => by ring
      _ ≤ ((r ^ 4 : ℕ) : ℝ) * discr_log_bound_height_bound_monomial_system F + place_weight_place_norm_weight_bound y / finrank ℚ F :=
          add_le_add (mul_le_mul_of_nonneg_right (by exact_mod_cast ex_sum_bounded_by_r_pow_four hr) h_log_d_le_e)
            (div_le_div_of_nonneg_right is_integral_y hd.le)
      _ ≤ log_house y + (r : ℝ) ^ 4 * discr_log_bound_height_bound_monomial_system F := by push_cast; linarith
  · have hpr := log_ideal_norm_product u (fun j => ex r j - 1) hu0
    rw [hpr]
    rw [log_abs_norm_equals_log_span_norm y]
    refine hineq.trans (Finset.sum_le_sum fun j _ => ?_)
    rw [Nat.cast_sub (hex j), Nat.cast_one]
    have hm1 : 0 ≤ Real.log (Ideal.absNorm (m j) : ℝ) := Real.log_nonneg (Nat.one_le_cast.2 (hm0 j))
    have he1 : (1 : ℝ) ≤ ex r j := Nat.one_le_cast.2 (hex j)
    exact mul_le_mul_of_nonneg_left (by rw [h_mem_cast j]; linarith) (by linarith)

end bounded_height_framework.F
