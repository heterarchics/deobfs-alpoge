module

public import Proofs.cardinality_bound_propositions

@[expose] public section

noncomputable section
namespace bounded_height_framework.divisor_bound_lattice_geometry.main_existence_theorem
open bounded_height_framework.divisor_bound_lattice_geometry.Pair

private theorem gcd_divides_component (x : Fin 3 → ℤ) (i : Fin 3) : vector_gcd x ∣ x i :=
  Finset.gcd_dvd (Finset.mem_univ i)

private theorem gcd_positive_for_nonzero {x : Fin 3 → ℤ} (hx : x ≠ 0) : 0 < vector_gcd x := by
  have h0 : 0 ≤ vector_gcd x := Int.nonneg_of_normalize_eq_self Finset.normalize_gcd
  refine lt_of_le_of_ne h0 (Ne.symm fun h => hx ?_)
  unfold vector_gcd at h
  funext i
  simpa using Finset.gcd_eq_zero_iff.1 h i (Finset.mem_univ i)

private theorem gcd_times_coprime_equals_component (x : Fin 3 → ℤ) (i : Fin 3) :
    vector_gcd x * primitive_part x i = x i :=
  Int.mul_ediv_cancel' (gcd_divides_component x i)

private theorem coprime_quotient_has_gcd_one {x : Fin 3 → ℤ} (hx : x ≠ 0) : vector_gcd (primitive_part x) = 1 := by
  obtain ⟨i, hi⟩ : ∃ i, x i ≠ 0 := Function.ne_iff.1 hx
  exact Finset.gcd_div_eq_one (Finset.mem_univ i) hi

private theorem norm_sq_decomposition (x : Fin 3 → ℤ) :
    squared_norm x = vector_gcd x ^ 2 * squared_norm (primitive_part x) := by
  have h : x = vector_gcd x • primitive_part x := funext fun i => (gcd_times_coprime_equals_component x i).symm
  unfold squared_norm
  conv_lhs => rw [h]
  rw [smul_dotProduct, dotProduct_smul, smul_eq_mul, smul_eq_mul, sq, mul_assoc]

private theorem component_bounded_by_norm (x : Fin 3 → ℤ) (i : Fin 3) : |x i| ≤ squared_norm x := by
  have h1 : x i * x i ≤ squared_norm x := by
    unfold squared_norm dotProduct
    exact Finset.single_le_sum (f := fun j => x j * x j) (fun j _ => mul_self_nonneg (x j)) (Finset.mem_univ i)
  calc |x i| ≤ |x i| ^ 2 := Int.le_self_sq _
    _ = x i * x i := by rw [sq, abs_mul_abs_self]
    _ ≤ squared_norm x := h1

private theorem card_bounded_by_norm {m : ℕ} (T : Finset (Fin 3 → ℤ)) (hT : ∀ x ∈ T, squared_norm x = m) :
    (T.card : ℝ) ≤ (2 * m + 1) ^ 3 := by
  have hsub : T ⊆ Fintype.piFinset fun _ : Fin 3 => Finset.Icc (-(m : ℤ)) m := by
    intro x hx
    rw [Fintype.mem_piFinset]
    intro i
    have h := component_bounded_by_norm x i
    rw [hT x hx] at h
    exact Finset.mem_Icc.2 (abs_le.1 h)
  have hc := Finset.card_le_card hsub
  rw [Fintype.card_piFinset, Int.card_Icc] at hc
  simp only [Finset.prod_const, Finset.card_univ, Fintype.card_fin] at hc
  have h2 : ((m : ℤ) + 1 - -(m : ℤ)).toNat = 2 * m + 1 := by omega
  rw [h2] at hc
  exact_mod_cast hc

private theorem card_bound_with_density (finsupp_from_box : partition_into_bounded_classes) {m₀ : ℝ → ℕ} (small : small_set_cardinality_bound m₀) {δ : ℝ}
    (hδ : 0 < δ) {n m : ℕ} {g r : ℝ} (hg : 1 ≤ g) (hn : (n : ℝ) = g ^ 2 * m) (hm : 0 < m) (hr : 0 ≤ r)
    (T : Finset (Fin 3 → ℤ)) (hT : ∀ x ∈ T, squared_norm x = m ∧ vector_gcd x = 1)
    (hd : ∀ x ∈ T, ∀ y ∈ T, ∀ i, |((x i - y i : ℤ) : ℝ)| ≤ r / g) :
    (T.card : ℝ) ≤ 204 * (2 * m₀ δ + 1) ^ 3 * (n : ℝ) ^ (3 * δ) * (1 + r ^ 2 / √(n : ℝ)) := by
  have hm' : (0 : ℝ) < m := by exact_mod_cast hm
  have hg2 : 1 ≤ g ^ 2 := one_le_pow₀ hg
  have hmn : (m : ℝ) ≤ n := by rw [hn]; nlinarith
  have quadratic_form_real_part_nonnegativity : (0 : ℝ) < n := by linarith
  have hn1 : (1 : ℝ) ≤ n := by
    have h : 0 < n := by exact_mod_cast quadratic_form_real_part_nonnegativity
    exact_mod_cast h
  have hX : 1 ≤ 1 + r ^ 2 / √(n : ℝ) := le_add_of_nonneg_right (by positivity)
  have hB : (1 : ℝ) ≤ (2 * m₀ δ + 1) ^ 3 :=
    one_le_pow₀ (by linarith [(Nat.cast_nonneg (m₀ δ) : (0 : ℝ) ≤ m₀ δ)])
  have h_scaled_bound_6 : 1 ≤ (n : ℝ) ^ (3 * δ) := Real.one_le_rpow hn1 (by positivity)
  rcases lt_or_ge m (m₀ δ) with hlt | independent_on_Z
  · have hmM : (m : ℝ) ≤ m₀ δ := by exact_mod_cast hlt.le
    calc (T.card : ℝ) ≤ (2 * m + 1) ^ 3 := card_bounded_by_norm T fun x hx => (hT x hx).1
      _ ≤ (2 * m₀ δ + 1) ^ 3 := by gcongr
      _ = 1 * (2 * m₀ δ + 1) ^ 3 * 1 * 1 := by ring
      _ ≤ 204 * (2 * m₀ δ + 1) ^ 3 * (n : ℝ) ^ (3 * δ) * (1 + r ^ 2 / √(n : ℝ)) := by gcongr; norm_num
  · set t : ℝ := (m : ℝ) ^ (1 / 4 - δ) with h_t_def
    have ht : 0 < t := Real.rpow_pos_of_pos hm' _
    have galois_descent_main_group_action_analytic_chart_data : t ^ 4 * (m : ℝ) ^ (4 * δ) = m := by
      rw [h_t_def, ← Real.rpow_natCast, ← Real.rpow_mul hm'.le, ← Real.rpow_add hm',
        show (1 / 4 - δ) * ((4 : ℕ) : ℝ) + 4 * δ = 1 by push_cast; ring, Real.rpow_one]
    have height_of_pair_u_one : t ^ 2 * (m : ℝ) ^ (2 * δ) = √(m : ℝ) := by
      rw [h_t_def, ← Real.rpow_natCast, ← Real.rpow_mul hm'.le, ← Real.rpow_add hm', Real.sqrt_eq_rpow]
      congr 1
      push_cast
      ring
    obtain ⟨meet_step_sub, h_j_bound_2, h_factorization_8⟩ := finsupp_from_box m (t / 4) (by positivity)
    have last_component_2 : ∀ p ∈ T.image meet_step_sub, (({x ∈ T | meet_step_sub x = p}).card : ℝ) ≤ (n : ℝ) ^ δ := by
      intro p _
      have hcap := small δ hδ m independent_on_Z {x ∈ T | meet_step_sub x = p} (fun x hx => hT x (Finset.mem_filter.1 hx).1) (by
        intro x hx y hy i
        obtain ⟨h_prod_ne_zero, hxp⟩ := Finset.mem_filter.1 hx
        obtain ⟨hyT, hyp⟩ := Finset.mem_filter.1 hy
        have h4 : |((x i - y i : ℤ) : ℝ)| ≤ t := by
          have h := h_j_bound_2 x y (hT x h_prod_ne_zero).1 (hT y hyT).1 (hxp.trans hyp.symm) i
          linarith
        calc ((x i - y i : ℤ) : ℝ) ^ 4 * (m : ℝ) ^ (4 * δ)
            = |((x i - y i : ℤ) : ℝ)| ^ 4 * (m : ℝ) ^ (4 * δ) := by rw [Even.pow_abs ⟨2, rfl⟩]
          _ ≤ t ^ 4 * (m : ℝ) ^ (4 * δ) := by gcongr
          _ = m := galois_descent_main_group_action_analytic_chart_data)
      calc _ ≤ (m : ℝ) ^ δ := hcap
        _ ≤ (n : ℝ) ^ δ := Real.rpow_le_rpow hm'.le hmn hδ.le
    have hsum : (T.card : ℝ) ≤ ((T.image meet_step_sub).card : ℝ) * (n : ℝ) ^ δ := by
      rw [Finset.card_eq_sum_card_image meet_step_sub T, Nat.cast_sum]
      calc ∑ p ∈ T.image meet_step_sub, (({x ∈ T | meet_step_sub x = p}).card : ℝ) ≤ ∑ p ∈ T.image meet_step_sub, (n : ℝ) ^ δ :=
            Finset.sum_le_sum last_component_2
        _ = _ := by rw [Finset.sum_const, nsmul_eq_mul]
    have hg0 : 0 < g := by linarith
    have hpc := h_factorization_8 (r / g) T (div_nonneg hr hg0.le) (fun x hx => (hT x hx).1) hd
    set a : ℝ := r / g / (t / 4) with a_norm_sq
    have product_eq : a * (g * t) = 4 * r := by
      rw [a_norm_sq]
      field_simp
    have half_pow_sq : √(n : ℝ) = g * √(m : ℝ) := by
      rw [hn, Real.sqrt_mul (by positivity), Real.sqrt_sq hg0.le]
    have v_le_bound_expr : a ^ 2 * √(n : ℝ) ≤ 16 * r ^ 2 * (n : ℝ) ^ (2 * δ) := by
      have h_shift_two : (m : ℝ) ^ (2 * δ) ≤ (n : ℝ) ^ (2 * δ) := Real.rpow_le_rpow hm'.le hmn (by positivity)
      have h1 : √(n : ℝ) ≤ g ^ 2 * t ^ 2 * (n : ℝ) ^ (2 * δ) := by
        calc √(n : ℝ) = g * (t ^ 2 * (m : ℝ) ^ (2 * δ)) := by rw [half_pow_sq, height_of_pair_u_one]
          _ ≤ g ^ 2 * (t ^ 2 * (m : ℝ) ^ (2 * δ)) :=
            mul_le_mul_of_nonneg_right (by nlinarith) (by positivity)
          _ ≤ g ^ 2 * (t ^ 2 * (n : ℝ) ^ (2 * δ)) := by gcongr
          _ = _ := by ring
      calc a ^ 2 * √(n : ℝ) ≤ a ^ 2 * (g ^ 2 * t ^ 2 * (n : ℝ) ^ (2 * δ)) := by gcongr
        _ = (a * (g * t)) ^ 2 * (n : ℝ) ^ (2 * δ) := by ring
        _ = 16 * r ^ 2 * (n : ℝ) ^ (2 * δ) := by rw [product_eq]; ring
    have h_sqrt_pos : 0 < √(n : ℝ) := Real.sqrt_pos.2 quadratic_form_real_part_nonnegativity
    have hN2 : 1 ≤ (n : ℝ) ^ (2 * δ) := Real.one_le_rpow hn1 (by positivity)
    have main_implication_one_holds_number_theoretic_transfer : a ^ 2 ≤ 16 * (n : ℝ) ^ (2 * δ) * (r ^ 2 / √(n : ℝ)) := by
      rw [mul_div_assoc', le_div_iff₀ h_sqrt_pos]
      linarith
    have hq : 0 ≤ r ^ 2 / √(n : ℝ) := by positivity
    have norm_sum_bound : ((T.image meet_step_sub).card : ℝ) ≤ 192 * (n : ℝ) ^ (2 * δ) * (1 + r ^ 2 / √(n : ℝ)) := by
      calc ((T.image meet_step_sub).card : ℝ) ≤ 6 * (a + 2) ^ 2 := hpc
        _ ≤ 12 * a ^ 2 + 48 := by nlinarith [sq_nonneg (a - 2)]
        _ ≤ 192 * (n : ℝ) ^ (2 * δ) * (1 + r ^ 2 / √(n : ℝ)) := by nlinarith
    have h_scale_bound : (192 : ℝ) ≤ 204 * (2 * m₀ δ + 1) ^ 3 := by linarith
    calc (T.card : ℝ) ≤ ((T.image meet_step_sub).card : ℝ) * (n : ℝ) ^ δ := hsum
      _ ≤ 192 * (n : ℝ) ^ (2 * δ) * (1 + r ^ 2 / √(n : ℝ)) * (n : ℝ) ^ δ := by gcongr
      _ = 192 * (n : ℝ) ^ (3 * δ) * (1 + r ^ 2 / √(n : ℝ)) := by
        rw [show 3 * δ = 2 * δ + δ by ring, Real.rpow_add quadratic_form_real_part_nonnegativity]
        ring
      _ ≤ 204 * (2 * m₀ δ + 1) ^ 3 * (n : ℝ) ^ (3 * δ) * (1 + r ^ 2 / √(n : ℝ)) := by gcongr

theorem main_implication_holds_lattice_point_cardinality_bounds : main_implication_proposition_lattice_point_cardinality_bounds := by
  intro divisors finsupp_from_box m₀ small ε hε n hn r hr S hS hd
  have hδ : 0 < ε / 8 := by positivity
  have quadratic_form_real_part_nonnegativity : (0 : ℝ) < n := by exact_mod_cast hn
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hx0 : ∀ x ∈ S, x ≠ 0 := by
    intro x hx h0
    have h : (n : ℤ) = 0 := by rw [← hS x hx, h0]; simp [squared_norm]
    omega
  have hper : ∀ g ∈ S.image vector_gcd, (({x ∈ S | vector_gcd x = g}).card : ℝ) ≤
      204 * (2 * m₀ (ε / 8) + 1) ^ 3 * (n : ℝ) ^ (3 * (ε / 8)) * (1 + r ^ 2 / √(n : ℝ)) := by
    intro g hg
    obtain ⟨x₀, hx₀, mem_image_witness⟩ := Finset.mem_image.1 hg
    have pow_g_plus_one_pos : 0 < g := mem_image_witness ▸ gcd_positive_for_nonzero (hx0 x₀ hx₀)
    have hnorm : ∀ x ∈ S, vector_gcd x = g → (n : ℤ) = g ^ 2 * squared_norm (primitive_part x) := fun x hx hxg => by
      rw [← hS x hx, norm_sq_decomposition x, hxg]
    have hs0 : 0 ≤ squared_norm (primitive_part x₀) := by
      unfold squared_norm dotProduct
      exact Finset.sum_nonneg fun i _ => mul_self_nonneg _
    set m : ℕ := (squared_norm (primitive_part x₀)).toNat
    have h_convolution_2 : (m : ℤ) = squared_norm (primitive_part x₀) := Int.toNat_of_nonneg hs0
    have hnm : (n : ℤ) = g ^ 2 * m := by rw [h_convolution_2]; exact hnorm x₀ hx₀ mem_image_witness
    have hm : 0 < m := by
      rcases Nat.eq_zero_or_pos m with h | h
      · rw [h] at hnm
        simp at hnm
        omega
      · exact h
    have hg2 : g ^ 2 ≠ 0 := pow_ne_zero 2 pow_g_plus_one_pos.ne'
    have hsq : ∀ x ∈ S, vector_gcd x = g → squared_norm (primitive_part x) = m := fun x hx hxg =>
      mul_left_cancel₀ hg2 ((hnorm x hx hxg).symm.trans hnm)
    have hinj : Set.InjOn primitive_part
        (({x ∈ S | vector_gcd x = g} : Finset (Fin 3 → ℤ)) : Set (Fin 3 → ℤ)) := by
      intro x hx y hy hxy
      obtain ⟨-, hxg⟩ := Finset.mem_filter.1 (Finset.mem_coe.1 hx)
      obtain ⟨-, hyg⟩ := Finset.mem_filter.1 (Finset.mem_coe.1 hy)
      funext i
      calc x i = vector_gcd x * primitive_part x i := (gcd_times_coprime_equals_component x i).symm
        _ = vector_gcd y * primitive_part y i := by rw [hxg, hyg, hxy]
        _ = y i := gcd_times_coprime_equals_component y i
    rw [← Finset.card_image_of_injOn hinj]
    have h_g_le_n_3 : (0 : ℝ) < g := by exact_mod_cast pow_g_plus_one_pos
    refine card_bound_with_density finsupp_from_box small hδ (g := (g : ℝ)) (by exact_mod_cast pow_g_plus_one_pos) ?_ hm hr _ ?_ ?_
    · have h := congrArg (Int.cast : ℤ → ℝ) hnm
      push_cast at h
      exact h
    · intro x' hx'
      obtain ⟨x, hx, rfl⟩ := Finset.mem_image.1 hx'
      obtain ⟨hxS, hxg⟩ := Finset.mem_filter.1 hx
      exact ⟨hsq x hxS hxg, coprime_quotient_has_gcd_one (hx0 x hxS)⟩
    · intro x' hx' y' hy' i
      obtain ⟨x, hx, rfl⟩ := Finset.mem_image.1 hx'
      obtain ⟨y, hy, rfl⟩ := Finset.mem_image.1 hy'
      obtain ⟨hxS, hxg⟩ := Finset.mem_filter.1 hx
      obtain ⟨hyS, hyg⟩ := Finset.mem_filter.1 hy
      have he : ((x i - y i : ℤ) : ℝ) = (g : ℝ) * ((primitive_part x i - primitive_part y i : ℤ) : ℝ) := by
        rw [← gcd_times_coprime_equals_component x i, ← gcd_times_coprime_equals_component y i, hxg, hyg]
        push_cast
        ring
      have h := hd x hxS y hyS i
      rw [he, abs_mul, abs_of_pos h_g_le_n_3] at h
      rw [le_div_iff₀ h_g_le_n_3]
      linarith
  have hG : ((S.image vector_gcd).card : ℝ) ≤ divisor_bound_exponent_pair_correlation_hypotheses (ε / 8) * (n : ℝ) ^ (ε / 8) := by
    have hle : (S.image vector_gcd).card ≤ n.divisors.card := by
      apply Finset.card_le_card_of_injOn Int.toNat
      · intro g hg
        obtain ⟨x, hx, rfl⟩ := Finset.mem_image.1 (Finset.mem_coe.1 hg)
        have hpos := gcd_positive_for_nonzero (hx0 x hx)
        rw [Finset.mem_coe, Nat.mem_divisors]
        refine ⟨?_, hn.ne'⟩
        have hdvd : vector_gcd x ∣ (n : ℤ) := by
          rw [← hS x hx, norm_sq_decomposition x]
          exact Dvd.intro (vector_gcd x * squared_norm (primitive_part x)) (by ring)
        rw [← Int.natCast_dvd_natCast, Int.toNat_of_nonneg hpos.le]
        exact hdvd
      · intro a ha b hb hab
        obtain ⟨x, hx, rfl⟩ := Finset.mem_image.1 (Finset.mem_coe.1 ha)
        obtain ⟨y, hy, rfl⟩ := Finset.mem_image.1 (Finset.mem_coe.1 hb)
        have hxp := gcd_positive_for_nonzero (hx0 x hx)
        have hyp := gcd_positive_for_nonzero (hx0 y hy)
        omega
    calc ((S.image vector_gcd).card : ℝ) ≤ n.divisors.card := by exact_mod_cast hle
      _ ≤ _ := divisors _ hδ n hn
  have hD : 0 ≤ divisor_bound_exponent_pair_correlation_hypotheses (ε / 8) := by
    unfold divisor_bound_exponent_pair_correlation_hypotheses
    positivity
  have hX : 0 ≤ 1 + r ^ 2 / √(n : ℝ) := by positivity
  have hC : 0 ≤ threshold_function_definition m₀ ε := by
    unfold threshold_function_definition
    positivity
  have house_pow_le_pow_house : (n : ℝ) ^ (4 * (ε / 8)) ≤ (n : ℝ) ^ ε := Real.rpow_le_rpow_of_exponent_le hn1 (by linarith)
  calc (S.card : ℝ) = ∑ g ∈ S.image vector_gcd, (({x ∈ S | vector_gcd x = g}).card : ℝ) := by
        rw [Finset.card_eq_sum_card_image vector_gcd S, Nat.cast_sum]
    _ ≤ ∑ g ∈ S.image vector_gcd,
          204 * (2 * m₀ (ε / 8) + 1) ^ 3 * (n : ℝ) ^ (3 * (ε / 8)) * (1 + r ^ 2 / √(n : ℝ)) :=
        Finset.sum_le_sum hper
    _ = ((S.image vector_gcd).card : ℝ) *
          (204 * (2 * m₀ (ε / 8) + 1) ^ 3 * (n : ℝ) ^ (3 * (ε / 8)) * (1 + r ^ 2 / √(n : ℝ))) := by
        rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ divisor_bound_exponent_pair_correlation_hypotheses (ε / 8) * (n : ℝ) ^ (ε / 8) *
          (204 * (2 * m₀ (ε / 8) + 1) ^ 3 * (n : ℝ) ^ (3 * (ε / 8)) * (1 + r ^ 2 / √(n : ℝ))) := by
        gcongr
    _ = threshold_function_definition m₀ ε * (n : ℝ) ^ (4 * (ε / 8)) * (1 + r ^ 2 / √(n : ℝ)) := by
        rw [threshold_function_definition, show 4 * (ε / 8) = ε / 8 + 3 * (ε / 8) by ring, Real.rpow_add quadratic_form_real_part_nonnegativity]
        ring
    _ ≤ threshold_function_definition m₀ ε * (n : ℝ) ^ ε * (1 + r ^ 2 / √(n : ℝ)) := by gcongr

end bounded_height_framework.divisor_bound_lattice_geometry.main_existence_theorem
