import Proofs.height_bound_conjectures

noncomputable section
namespace bounded_height_framework_2.additive_point_functor
open diophantine_approximation_height_bounds NumberField Height MvPolynomial Module bounded_height_framework_2.V bounded_height_framework_2.V.four_distinct_indices bounded_height_framework_2.V.primcodable_structure bounded_height_framework_2.V.primcodable_structure.height_bound_implication_chain
open bounded_height_framework_2.algebraic_number_theory_minkowski
open bounded_height_framework_2.algebraic_number_theory_minkowski.approximation_teichmuller
private theorem pderiv_coeff_sum_bound_height_bound_conjectures_and_lattice_reduction {ι : Type} (P : MvPolynomial ι ℤ) (i : ι) :
    ∑ a ∈ (pderiv i P).support, ((pderiv i P).coeff a).natAbs ≤
      P.totalDegree * ∑ a ∈ P.support, (P.coeff a).natAbs := by
  classical
  have hinj : Function.Injective fun a : ι →₀ ℕ => a + Finsupp.single i 1 :=
    add_left_injective _
  have hmem : ∀ a ∈ (pderiv i P).support, a + Finsupp.single i 1 ∈ P.support := by
    intro a ha
    rw [MvPolynomial.mem_support_iff] at ha ⊢
    intro h
    rw [coeff_pderiv, h, zero_mul] at ha
    exact ha rfl
  calc ∑ a ∈ (pderiv i P).support, ((pderiv i P).coeff a).natAbs
      ≤ ∑ a ∈ (pderiv i P).support,
          P.totalDegree * (P.coeff (a + Finsupp.single i 1)).natAbs := by
        refine Finset.sum_le_sum fun a ha => ?_
        have total_coeff_degree := le_totalDegree (hmem a ha)
        set b : ι →₀ ℕ := a + Finsupp.single i 1 with hb
        have hi : b i ≤ b.sum fun _ e => e := by
          by_cases h : i ∈ b.support
          · exact Finset.single_le_sum (f := fun j => b j) (fun _ _ => Nat.zero_le _) h
          · simp [Finsupp.notMem_support_iff.mp h]
        rw [coeff_pderiv, Int.natAbs_mul, mul_comm]
        gcongr
        have : ((a i : ℤ) + 1).natAbs = b i := by simp [hb]; omega
        rw [this]
        exact hi.trans total_coeff_degree
    _ = P.totalDegree * ∑ b ∈ (pderiv i P).support.image fun a => a + Finsupp.single i 1,
          (P.coeff b).natAbs := by
        rw [← Finset.mul_sum, Finset.sum_image fun a _ b _ h => hinj h]
    _ ≤ P.totalDegree * ∑ a ∈ P.support, (P.coeff a).natAbs := by
        gcongr
        intro b hb
        obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hb
        exact hmem a ha

private theorem degree_pderiv {ι : Type} {g N : ℕ} {P : MvPolynomial ι ℤ}
    (hP : P.IsHomogeneous N) (hb : bounded_height_number_field_conditions g P) (i : ι) : bounded_height_number_field_conditions (3 * g) (pderiv i P) := by
  have hg : g < 2 ^ g := Nat.lt_two_pow_self
  refine ⟨?_, ?_⟩
  · by_cases h0 : P = 0
    · simp [h0]
    · have := hP.totalDegree h0
      have := hP.pderiv (i := i) |>.totalDegree_le
      have := hb.1
      omega
  · calc _ ≤ P.totalDegree * ∑ a ∈ P.support, (P.coeff a).natAbs :=
          pderiv_coeff_sum_bound_height_bound_conjectures_and_lattice_reduction P i
      _ ≤ 2 ^ g * 2 ^ g := Nat.mul_le_mul (hb.1.trans hg.le) hb.2
      _ ≤ 2 ^ (3 * g) := by
          rw [← pow_add]; exact Nat.pow_le_pow_right (by norm_num) (by omega)

private theorem poly_degree_monotone_algebraic_independence_bounding {σ : Type} {e e' : ℕ} {H : MvPolynomial σ ℤ} (h : e ≤ e')
    (hH : bounded_height_number_field_conditions e H) : bounded_height_number_field_conditions e' H :=
  ⟨hH.1.trans h, hH.2.trans (Nat.pow_le_pow_right (by norm_num) h)⟩

private theorem tower_growth_factor_16 {k : ℕ} (hk : 1 ≤ k) :
    16 * is_scalar_tower_map 3 k ≤ is_scalar_tower_map 3 (k + 1) := by
  have ht : is_scalar_tower_map 3 k = 2 ^ 2 ^ 2 ^ k := rfl
  have ht' : is_scalar_tower_map 3 (k + 1) = 2 ^ (2 ^ 2 ^ k) ^ 2 := by
    change 2 ^ 2 ^ 2 ^ (k + 1) = _
    rw [pow_succ, pow_mul]
  set t := 2 ^ 2 ^ k with t_def
  have h4 : 4 ≤ t := by
    have : 2 ≤ 2 ^ k := by
      calc 2 = 2 ^ 1 := by norm_num
        _ ≤ 2 ^ k := Nat.pow_le_pow_right (by norm_num) hk
    calc 4 = 2 ^ 2 := by norm_num
      _ ≤ t := Nat.pow_le_pow_right (by norm_num) this
  rw [ht, ht']
  calc 16 * 2 ^ t = 2 ^ (t + 4) := by rw [pow_add]; ring
    _ ≤ 2 ^ t ^ 2 := Nat.pow_le_pow_right (by norm_num) (by nlinarith)

private theorem tower_monotone_height_bound_conjectures_and_lattice_reduction {k l : ℕ} (h : k ≤ l) : is_scalar_tower_map 3 k ≤ is_scalar_tower_map 3 l := by
  change 2 ^ 2 ^ 2 ^ k ≤ 2 ^ 2 ^ 2 ^ l
  exact Nat.pow_le_pow_right (by norm_num)
    (Nat.pow_le_pow_right (by norm_num) (Nat.pow_le_pow_right (by norm_num) h))

private theorem tower_exceeds_power_of_two {k y : ℕ} (h : y ≤ 2 ^ k) : 2 ^ y ≤ is_scalar_tower_map 3 k := by
  change 2 ^ y ≤ 2 ^ 2 ^ 2 ^ k
  exact Nat.pow_le_pow_right (by norm_num) (h.trans
    (Nat.pow_le_pow_right (by norm_num) Nat.lt_two_pow_self.le))

private theorem polynomial_upper_bound_u30 (u : ℕ) (hu : 1 ≤ u) :
    10 ^ 15 * ((4 * u ^ 2 + 1) ^ 3 + 1) ^ 5 + 1 ≤ 10 ^ 26 * u ^ 30 := by
  have h1 : 4 * u ^ 2 + 1 ≤ 5 * u ^ 2 := by nlinarith [Nat.one_le_pow 2 u hu]
  have reduction_coordinate_height_dichotomy : 1 ≤ u ^ 6 := Nat.one_le_pow 6 u hu
  have h2 : (4 * u ^ 2 + 1) ^ 3 + 1 ≤ 126 * u ^ 6 := by
    have := Nat.pow_le_pow_left h1 3
    have e : (5 * u ^ 2) ^ 3 = 125 * u ^ 6 := by ring
    omega
  have h3 : ((4 * u ^ 2 + 1) ^ 3 + 1) ^ 5 ≤ 126 ^ 5 * u ^ 30 := by
    have := Nat.pow_le_pow_left h2 5
    have e : (126 * u ^ 6) ^ 5 = 126 ^ 5 * u ^ 30 := by ring
    omega
  have t_pow_bound : 1 ≤ u ^ 30 := Nat.one_le_pow 30 u hu
  nlinarith

private theorem polynomial_lower_bound_composite (u : ℕ) (hu : 1 ≤ u) :
    270 * u ^ 3 + u + 63 ≤ 10 ^ 15 * ((4 * u ^ 2 + 1) ^ 3 + 1) ^ 5 := by
  have hk : u ≤ (4 * u ^ 2 + 1) ^ 3 + 1 := by
    have : u ≤ 4 * u ^ 2 + 1 := by nlinarith
    have : 4 * u ^ 2 + 1 ≤ (4 * u ^ 2 + 1) ^ 3 := Nat.le_self_pow (by norm_num) _
    omega
  have h5 : u ^ 3 ≤ ((4 * u ^ 2 + 1) ^ 3 + 1) ^ 5 :=
    (Nat.pow_le_pow_left hk 3).trans (Nat.pow_le_pow_right (by omega) (by norm_num))
  have h3 : u ≤ u ^ 3 := Nat.le_self_pow (by norm_num) _
  have h1 : 1 ≤ u ^ 3 := Nat.one_le_pow 3 u hu
  nlinarith

private theorem iterate_bound_n_steps (h_closed_bound : growth_hierarchy_axioms_number_field_approximation_and_witt_vectors) {u k : ℕ} (hk : u + 63 ≤ k) :
    (tower_growth_function_number_field_approximation_and_witt_vectors 0)^[9] u ≤ is_scalar_tower_map 3 k := by
  have h : (tower_growth_function_number_field_approximation_and_witt_vectors 0)^[9] u ≤ (u + 2) ^ 11 ^ 18 := by
    simpa using (h_closed_bound 0).2.1 9 u
  refine h.trans ?_
  have hu2 : u + 2 ≤ 2 ^ (u + 1) := Nat.lt_two_pow_self
  have poly_pow_bound : 11 ^ 18 ≤ 2 ^ 63 := by norm_num
  calc (u + 2) ^ 11 ^ 18 ≤ (2 ^ (u + 1)) ^ 11 ^ 18 := Nat.pow_le_pow_left hu2 _
    _ = 2 ^ ((u + 1) * 11 ^ 18) := by rw [← pow_mul]
    _ ≤ is_scalar_tower_map 3 k := by
        refine tower_exceeds_power_of_two ?_
        calc (u + 1) * 11 ^ 18 ≤ 2 ^ u * 2 ^ 63 := Nat.mul_le_mul Nat.lt_two_pow_self poly_pow_bound
          _ = 2 ^ (u + 63) := by rw [pow_add]
          _ ≤ 2 ^ k := Nat.pow_le_pow_right (by norm_num) hk

private theorem poly_exp_bound_208_2000 (h_closed_bound : growth_hierarchy_axioms_number_field_approximation_and_witt_vectors) (g : ℕ) :
    2 * (is_scalar_tower_map 3 (10 ^ 15 * ((4 * (g + 1) ^ 2 + 1) ^ 3 + 1) ^ 5) + 1 + (tower_growth_function_number_field_approximation_and_witt_vectors 0)^[9] (g + 1) + 1 +
      2 ^ (10 * (3 * g + 2) ^ 3)) ≤ is_scalar_tower_map 3 (10 ^ 26 * (g + 1) ^ 30) := by
  have hA1 := polynomial_upper_bound_u30 (g + 1) (by omega)
  have hAs := polynomial_lower_bound_composite (g + 1) (by omega)
  have hC : 10 * (3 * g + 2) ^ 3 ≤ 270 * (g + 1) ^ 3 := by
    have := Nat.pow_le_pow_left (by omega : 3 * g + 2 ≤ 3 * (g + 1)) 3
    have e : (3 * (g + 1)) ^ 3 = 27 * (g + 1) ^ 3 := by ring
    omega
  generalize 10 ^ 15 * ((4 * (g + 1) ^ 2 + 1) ^ 3 + 1) ^ 5 = A at hA1 hAs ⊢
  generalize 10 ^ 26 * (g + 1) ^ 30 = B at hA1 ⊢
  generalize 10 * (3 * g + 2) ^ 3 = c at hC ⊢
  have h_unipotent_radical_subgroup : (tower_growth_function_number_field_approximation_and_witt_vectors 0)^[9] (g + 1) ≤ is_scalar_tower_map 3 A := iterate_bound_n_steps h_closed_bound (by omega)
  have hCE : 2 ^ c ≤ is_scalar_tower_map 3 A :=
    tower_exceeds_power_of_two ((show c ≤ A by omega).trans Nat.lt_two_pow_self.le)
  have hb_applied : 16 * is_scalar_tower_map 3 A ≤ is_scalar_tower_map 3 B :=
    (tower_growth_factor_16 (by omega)).trans (tower_monotone_height_bound_conjectures_and_lattice_reduction (by omega))
  have fourier_parity : 1 ≤ is_scalar_tower_map 3 A := Nat.one_le_two_pow
  omega

private theorem monotonicity_of_field_function (hS : degree_function_properties) (F : Type) [Field F] [NumberField F]
    {A C T : ℕ} (h : 2 * (A + C) ≤ T) : 2 * (auxiliary_bound_gaussian_theta_transformations A F + (C : ℝ)) ≤ auxiliary_bound_gaussian_theta_transformations T F := by
  obtain ⟨-, hs⟩ := hS F
  obtain ⟨-, hA, hmono⟩ := hs A
  obtain ⟨h1, hT, -⟩ := hs T
  have h_transpose_eq : height_bound_threshold A F ≤ height_bound_threshold T F := hmono T (by omega)
  rw [hA, hT]
  have hcast : 2 * ((A : ℝ) + C) ≤ T := by exact_mod_cast h
  have h_poly_coeff_nonneg : (0 : ℝ) ≤ A := Nat.cast_nonneg _
  have valuation_compat_3 : (0 : ℝ) ≤ C := Nat.cast_nonneg _
  nlinarith [mul_le_mul_of_nonneg_left h_transpose_eq h_poly_coeff_nonneg, mul_le_mul_of_nonneg_left h1 valuation_compat_3,
    mul_le_mul_of_nonneg_right hcast (zero_le_one.trans h1)]

theorem conjecture_C_holds : conjecture_C_diophantine_approximation_framework_2 := by
  intro hS h_closed_bound h_chain_ratio_sum hquot log_height_eq_2 h_bound_106 hframes g n N Φ hN hΦ hb eval_homogeneous_scaling_integral_nullstellensatz F _ _ x hx h0
  classical
  have phi_zero : Φ ≠ 0 := by
    rintro rfl
    have := congrFun (eval_homogeneous_scaling_integral_nullstellensatz 1 fun i => by simp) none
    simp at this
  have h_param_bound_4 : N ≤ g := (hΦ.totalDegree phi_zero).symm.le.trans hb.1
  have reduce_polynomial_identity_to_S : matrix_reduction_relation 0 (tower_growth_function_number_field_approximation_and_witt_vectors 0) (tower_growth_function_number_field_approximation_and_witt_vectors 0)^[9] := ⟨(h_closed_bound 0).1, fun _ => le_rfl⟩
  have hG : Monotone (tower_growth_function_number_field_approximation_and_witt_vectors 0)^[9] := (h_closed_bound 0).1.1.iterate 9
  have hgb := log_height_eq_2 hS _ _ hG (h_chain_ratio_sum 0 _ _ reduce_polynomial_identity_to_S) (hquot hS _ hframes) g n N Φ (by omega)
    hΦ hb F x hx h0
  have hc := poly_exp_bound_208_2000 h_closed_bound g
  beta_reduce at hgb ⊢
  generalize is_scalar_tower_map 3 (10 ^ 15 * ((4 * (g + 1) ^ 2 + 1) ^ 3 + 1) ^ 5) = E at hgb hc
  generalize (tower_growth_function_number_field_approximation_and_witt_vectors 0)^[9] (g + 1) = K at hgb hc
  generalize is_scalar_tower_map 3 (10 ^ 26 * (g + 1) ^ 30) = T at hc ⊢
  rcases hgb with ⟨H, k, h_alg_indep_apply, l_maps_to_zero, h_second_component_25, h_remaining_23⟩ | hgb
  · refine Or.inl ⟨H, k, h_alg_indep_apply, l_maps_to_zero, poly_degree_monotone_algebraic_independence_bounding ?_ h_second_component_25, h_remaining_23⟩
    exact (Nat.le_add_right _ _).trans (Nat.le_mul_of_pos_left _ two_pos) |>.trans hc
  right
  have hfh := h_bound_106 (3 * g) (N - 1) (Option (Fin n)) (Option (Fin n)) (fun i => pderiv i Φ)
    (by simp; omega) (fun i => ⟨hΦ.pderiv, degree_pderiv hΦ hb i⟩) eval_homogeneous_scaling_integral_nullstellensatz F x
  beta_reduce at hfh
  have hx0 := logHeight_nonneg x
  have hN1 : (n : ℝ) + 1 ≤ ((N - 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : n + 1 ≤ N - 1)
  have h_nonneg_mul := mul_le_mul_of_nonneg_right hN1 hx0
  generalize 2 ^ (10 * (3 * g + 2) ^ 3) = C at hfh hc
  have h_height_error_eq := monotonicity_of_field_function hS F hc
  have hd : (0 : ℝ) ≤ finrank ℚ F := Nat.cast_nonneg _
  have hdt := mul_le_mul_of_nonneg_left h_height_error_eq hd
  nlinarith

end bounded_height_framework_2.additive_point_functor
