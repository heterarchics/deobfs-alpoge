import Mathlib
import Proofs.galois_descent_valuation_6

set_option autoImplicit false
noncomputable section
namespace almost_complex_lattice_automorphic.expressible_by_small_shifted_circuit
open Matrix data_bundle_almost_complex_lattice_automorphic
open Top (filtration_structure_filtration_weight_decomposition)
open frobenius_lift_framework (rule_entry)


theorem nonarchimedean_abs_val_integral_le_one {ν : AbsoluteValue ℂ ℝ} (le_add_dup : IsNonarchimedean ν) {b : ℂ} (hb : IsIntegral ℤ b) : ν b ≤ 1 := by
  by_contra h
  have h1 : 1 < ν b := not_le.1 h
  have hz : ∀ c : ℤ, ν c ≤ 1 := fun c => le_add_dup.apply_intCast_le_one (by simp) (map_one ν) (fun a => map_neg_eq_map ν a)
  obtain ⟨P, hm, hP⟩ := hb
  have hn : 0 < P.natDegree := by
    by_contra h0
    have k_nonneg : P.natDegree = 0 := by omega
    have hc := hm.coeff_natDegree
    rw [k_nonneg] at hc
    have hP1 : P = 1 := by rw [Polynomial.eq_C_of_natDegree_eq_zero k_nonneg, hc, map_one]
    rw [hP1] at hP
    simp at hP
  have e : (P.aeval b) = 0 := by simpa [Polynomial.aeval_def] using hP
  rw [Polynomial.aeval_eq_sum_range, Finset.sum_range_succ, hm.coeff_natDegree, one_smul] at e
  have e2 : b ^ P.natDegree = -∑ i ∈ Finset.range P.natDegree, P.coeff i • b ^ i := by
    rw [eq_neg_iff_add_eq_zero, add_comm]; exact e
  obtain ⟨i, hi, hle⟩ := le_add_dup.finset_image_add_of_nonempty (Finset.nonempty_range_iff.2 hn.ne')
    (g := fun i => P.coeff i • b ^ i)
  have hi' : i < P.natDegree := Finset.mem_range.1 hi
  have h3 : ν (P.coeff i • b ^ i) ≤ ν b ^ i := by
    rw [zsmul_eq_mul, map_mul, map_pow]
    calc ν (P.coeff i : ℂ) * ν b ^ i ≤ 1 * ν b ^ i := by gcongr; exact hz _
      _ = ν b ^ i := one_mul _
  have h4 : ν b ^ i < ν b ^ P.natDegree := pow_lt_pow_right₀ h1 hi'
  have h5 := congrArg ν e2
  rw [map_neg_eq_map, map_pow] at h5
  linarith

theorem p_adic_val_of_coprime_is_one {p : ℕ} (v : rule_entry p) {m : ℕ} (hm : ¬ p ∣ m) : v.ν m = 1 := by
  have hcop : Nat.Coprime p m := (Nat.Prime.coprime_iff_not_dvd v.hp.1).2 hm
  have hg := Nat.gcd_eq_gcd_ab p m
  rw [hcop] at hg
  have e : (1 : ℂ) = (p : ℂ) * (Nat.gcdA p m : ℂ) + (m : ℂ) * (Nat.gcdB p m : ℂ) := by exact_mod_cast hg
  have hz : ∀ c : ℤ, v.ν c ≤ 1 := fun c =>
    v.le_add_dup.apply_intCast_le_one (by simp) (map_one v.ν) (fun a => map_neg_eq_map v.ν a)
  have h_convolution_2 : v.ν m ≤ 1 := by exact_mod_cast hz m
  have hp1 : v.ν p < 1 := by
    rw [v.hp.2]; exact inv_lt_one_of_one_lt₀ (by exact_mod_cast v.hp.1.one_lt)
  have h1 := v.le_add_dup ((p : ℂ) * (Nat.gcdA p m : ℂ)) ((m : ℂ) * (Nat.gcdB p m : ℂ))
  rw [← e, map_one, map_mul, map_mul] at h1
  have ha := hz (Nat.gcdA p m)
  have hb := hz (Nat.gcdB p m)
  refine le_antisymm h_convolution_2 ?_
  rcases le_max_iff.1 h1 with h | h
  · exfalso
    have : v.ν p * v.ν (Nat.gcdA p m) < 1 :=
      lt_of_le_of_lt (mul_le_of_le_one_right (v.ν.nonneg _) ha) hp1
    linarith
  · by_contra hlt
    have : v.ν m * v.ν (Nat.gcdB p m) < 1 :=
      lt_of_le_of_lt (mul_le_of_le_one_right (v.ν.nonneg _) hb) (not_le.1 hlt)
    linarith

theorem clear_denominator_for_integral_complex {z : ℂ} (hz : IsIntegral ℚ z) : ∃ d : ℕ, 0 < d ∧ IsIntegral ℤ ((d : ℂ) * z) := by
  obtain ⟨y, hy0, hy⟩ := ((IsFractionRing.isAlgebraic_iff ℤ ℚ ℂ).2 hz.isAlgebraic).exists_integral_multiple
  refine ⟨y.natAbs, Int.natAbs_pos.2 hy0, ?_⟩
  rw [zsmul_eq_mul] at hy
  rcases Int.natAbs_eq y with h | h
  · rw [h] at hy; simpa using hy
  · rw [h] at hy
    have := hy.neg
    simpa using this

theorem uniform_p_adic_condition_for_cone {D : data_bundle_almost_complex_lattice_automorphic} (C : D.galois_descent_data_approximation_admissibility) {k : filtration_structure_filtration_weight_decomposition} {y : vec_2 D.n ℝ} (opaque_X_property_from_group_data : C.monotone_predicate_le k y) :
    ∃ N, 0 < N ∧ ∀ p (v : rule_entry p), ¬ p ∣ N → One v k → uniform_diophantine_structural_data.good_function_structure_probabilistic_independence_bounds C v y := by
  obtain ⟨hy, hfd, -, hr⟩ := opaque_X_property_from_group_data
  haveI := hfd
  have hd : ∀ i j : Fin (C.r 3), ∃ d : ℕ, 0 < d ∧ IsIntegral ℤ ((d : ℂ) * (C.θ 3 y i / C.θ 3 y j)) := by
    intro i j
    have hint : IsIntegral ℚ (C.θ 3 y i / C.θ 3 y j) := by
      have : IsIntegral ℚ (⟨_, hr i j⟩ : k) := .of_finite ℚ _
      exact this.map k.val
    exact clear_denominator_for_integral_complex hint
  choose d moller_character_formula hdi using hd
  refine ⟨∏ i, ∏ j, d i j, Finset.prod_pos fun i _ => Finset.prod_pos fun j _ => moller_character_formula i j,
    fun p v hp boolean_component_weight => ⟨hy, ?_, fun i j ε hε => boolean_component_weight.2 _ (hr i j) ε hε⟩⟩
  have hle : ∀ i j, v.ν (C.θ 3 y i / C.θ 3 y j) ≤ 1 := fun i j => by
    have h1 := nonarchimedean_abs_val_integral_le_one v.le_add_dup (hdi i j)
    have factorial_smul_divided_power : ¬ p ∣ d i j := fun h => hp (dvd_trans h (dvd_trans
      (Finset.dvd_prod_of_mem (fun j => d i j) (Finset.mem_univ j))
      (Finset.dvd_prod_of_mem (fun i => ∏ j, d i j) (Finset.mem_univ i))))
    rwa [map_mul, p_adic_val_of_coprime_is_one v factorial_smul_divided_power, one_mul] at h1
  have homogeneous_poly_eval_bound_galois_valuation_analytic_structure : ∀ i j, C.θ 3 y i ≠ 0 → v.ν (C.θ 3 y j) ≤ v.ν (C.θ 3 y i) := fun i j hi => by
    have : C.θ 3 y j = C.θ 3 y j / C.θ 3 y i * C.θ 3 y i := (div_mul_cancel₀ _ hi).symm
    rw [this, map_mul]
    exact mul_le_of_le_one_left (v.ν.nonneg _) (hle j i)
  obtain ⟨T, hT, H_product_rule⟩ := (C.base 3 (by norm_num) dvd_rfl).1.model.Z_F_family y hy
  refine ⟨T, hT, ?_⟩
  have kernel_nonzero : ∀ i ∈ T, C.θ 3 y i ≠ 0 := fun i hi => Finset.prod_ne_zero_iff.1 H_product_rule i hi
  have hnm : ∀ i ∈ T, v.ν (C.θ 3 y i) = frobenius_lift_framework.trace_JAJA C v y := fun i hi => by
    haveI : Nonempty (Fin (C.r 3)) := ⟨i⟩
    unfold frobenius_lift_framework.trace_JAJA
    exact le_antisymm (le_ciSup (f := fun j => v.ν (C.θ 3 y j)) (Finite.bddAbove_range _) i) (ciSup_le fun j => homogeneous_poly_eval_bound_galois_valuation_analytic_structure i j (kernel_nonzero i hi))
  have is_unit_preserved_under_ring_map : ∀ s : Finset (Fin (C.r 3)), v.ν (∏ i ∈ s, C.θ 3 y i) = ∏ i ∈ s, v.ν (C.θ 3 y i) := by
    intro s
    classical
    induction s using Finset.induction_on with
    | empty => simp
    | insert a s ha ih => rw [Finset.prod_insert ha, Finset.prod_insert ha, map_mul, ih]
  rw [is_unit_preserved_under_ring_map, Finset.prod_congr rfl hnm, Finset.prod_const]

theorem ratio_equality_from_proportionality {κ : Type} {a b : κ → ℂ} (h : matrix_quadratic_form_bounds.valid_params_probabilistic_independence_bounds a b) (i j : κ) : b i / b j = a i / a j := by
  obtain ⟨s, hs, rfl⟩ := h
  simp only [Pi.smul_apply, smul_eq_mul]
  exact mul_div_mul_left _ _ hs

theorem integral_ratio_implies_galois_condition {D : data_bundle_almost_complex_lattice_automorphic} (C : D.galois_descent_data_approximation_admissibility) {x : vec_2 D.n ℝ} (hx : x ∈ D.X)
    (halg : ∀ i j, IsIntegral ℚ (C.θ 3 x i / C.θ 3 x j)) :
    ∃ k, C.monotone_predicate_le k x ∧ ∀ τ u, τ (C.ζ 3) = C.ζ 3 → C.is_Galois_equivariant_pair τ x x u → stabilizer_of_coloring k τ := by
  set S : Set ℂ := insert (C.ζ 3) (Set.range fun nat_log_eval : Fin (C.r 3) × Fin (C.r 3) => C.θ 3 x nat_log_eval.1 / C.θ 3 x nat_log_eval.2)
    with hS
  haveI : Finite S := ((Set.finite_range _).insert _).to_subtype
  have hfd : FiniteDimensional ℚ (IntermediateField.adjoin ℚ S) := by
    refine IntermediateField.finiteDimensional_adjoin ?_
    rintro z (rfl | ⟨nat_log_eval, rfl⟩)
    · exact (C.base 3 (by norm_num) dvd_rfl).2.isIntegral
    · exact halg _ _
  refine ⟨IntermediateField.adjoin ℚ S, ⟨hx, hfd, IntermediateField.subset_adjoin ℚ S (Set.mem_insert _ _),
    fun i j => IntermediateField.subset_adjoin ℚ S (Set.mem_insert_of_mem _ ⟨(i, j), rfl⟩)⟩, fun τ u hτ hm => ?_⟩
  have hc3 : congruent_mod_n 3 (u 3) 1 := (C.wf τ x x u hm).2.2.1
  have hconj := (C.ex 3 τ (by norm_num) dvd_rfl hτ).2 x x u hm hc3
  have hr : ∀ i j, τ (C.θ 3 x i / C.θ 3 x j) = C.θ 3 x i / C.θ 3 x j := fun i j => by
    rw [map_div₀]; exact (ratio_equality_from_proportionality hconj.2.2 i j).symm
  intro a ha
  induction ha using IntermediateField.adjoin_induction with
  | mem z hz =>
    rcases hz with rfl | ⟨nat_log_eval, rfl⟩
    · exact hτ
    · exact hr _ _
  | algebraMap r => simp
  | add a b _ _ ha hb => rw [map_add, ha, hb]
  | inv a _ ha => rw [map_inv₀, ha]
  | mul a b _ _ ha hb => rw [map_mul, ha, hb]

theorem global_integral_ratio_conclusion (h : ∀ (D : data_bundle_almost_complex_lattice_automorphic) (C : D.galois_descent_data_approximation_admissibility) (x : vec_2 D.n ℝ), D.matrix_entrywise_bounded_analytic x → ∀ i j, IsIntegral ℚ (C.θ 3 x i / C.θ 3 x j)) :
    base_data_existence_prop := fun D C => ⟨fun _ _ opaque_X_property_from_group_data => uniform_p_adic_condition_for_cone C opaque_X_property_from_group_data, fun x hx => integral_ratio_implies_galois_condition C hx.1 (h D C x hx)⟩

end almost_complex_lattice_automorphic.expressible_by_small_shifted_circuit
