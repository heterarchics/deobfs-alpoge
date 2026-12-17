module
public import Proofs.place_height_product_formula

@[expose] public section

noncomputable section
namespace bounded_height_framework.diophantine_approximation_bounds_2.height_and_lattice_definitions.adjoin_derivation_lift
open NumberField Matrix

variable {K : Type} [Field K] [NumberField K] {n : ℕ}

theorem membership_in_orthogonal_complement {R k : ℕ} {L : Fin R → Fin n → K} {om subspace_membership_implies_domain : Fin (n.choose k) → K} :
    subspace_membership_implies_domain ∈ orthogonality_submodule L om ↔
      ∀ J : Fin k → Fin R, reindex_max_minors L J ⬝ᵥ om = 0 → reindex_max_minors L J ⬝ᵥ subspace_membership_implies_domain = 0 := Iff.rfl

theorem product_inequality_over_place_classes {G : Type} [Fintype G] [DecidableEq G]
    (h_nat_sum_eq : InfinitePlace K → G) (T : Finset (FinitePlace K)) (monomial_basis_function : FinitePlace K → G)
    (u₁ v₁ : InfinitePlace K → ℝ) (sum_problem_instance_parameters v₂ : FinitePlace K → ℝ) {q : ℝ}
    (h : ∀ γ : G, (∏ w ∈ Finset.univ.filter (fun w => h_nat_sum_eq w = γ), u₁ w ^ w.mult) *
        ∏ v ∈ T.filter (fun v => monomial_basis_function v = γ), sum_problem_instance_parameters v ≤
      ((∏ w ∈ Finset.univ.filter (fun w => h_nat_sum_eq w = γ), v₁ w ^ w.mult) *
        ∏ v ∈ T.filter (fun v => monomial_basis_function v = γ), v₂ v) * q)
    (hu₁ : ∀ w, 0 ≤ u₁ w) (hu₂ : ∀ v, 0 ≤ sum_problem_instance_parameters v) :
    (∏ w, u₁ w ^ w.mult) * ∏ v ∈ T, sum_problem_instance_parameters v ≤
      ((∏ w, v₁ w ^ w.mult) * ∏ v ∈ T, v₂ v) * q ^ Fintype.card G := by
  calc (∏ w, u₁ w ^ w.mult) * ∏ v ∈ T, sum_problem_instance_parameters v
      = ∏ γ : G, ((∏ w ∈ Finset.univ.filter (fun w => h_nat_sum_eq w = γ), u₁ w ^ w.mult) *
          ∏ v ∈ T.filter (fun v => monomial_basis_function v = γ), sum_problem_instance_parameters v) := by
        rw [Finset.prod_mul_distrib, Finset.prod_fiberwise, Finset.prod_fiberwise]
    _ ≤ ∏ γ : G, (((∏ w ∈ Finset.univ.filter (fun w => h_nat_sum_eq w = γ), v₁ w ^ w.mult) *
          ∏ v ∈ T.filter (fun v => monomial_basis_function v = γ), v₂ v) * q) :=
        Finset.prod_le_prod₀ (fun γ _ => mul_nonneg
          (Finset.prod_nonneg fun w _ => pow_nonneg (hu₁ w) _)
          (Finset.prod_nonneg fun v _ => hu₂ v)) fun γ _ => h γ
    _ = ((∏ w, v₁ w ^ w.mult) * ∏ v ∈ T, v₂ v) * q ^ Fintype.card G := by
        rw [Finset.prod_mul_distrib, Finset.prod_mul_distrib, Finset.prod_fiberwise,
          Finset.prod_fiberwise, Finset.prod_const, Finset.card_univ]

theorem monotone_weight_product_inequality {k : ℕ} {lam : Fin n → ℝ} (is_homogeneous_2 : ∀ j, 0 < lam j) (hmono : Monotone lam)
    (hk : k < n) (from_membership : 1 ≤ k) {I : Fin (n.choose k)} (hI : I ≠ canonical_k_subset_fin n k hk.le) :
    (∏ b : Fin k, lam (Fin.castLE hk.le b)) * lam ⟨k, hk⟩ ≤
      (∏ b, lam (index_to_s_subset n k I b)) * lam ⟨k - 1, by omega⟩ := by
  set last : Fin k := ⟨k - 1, by omega⟩ with hlast
  rw [← Finset.mul_prod_erase _ (fun b => lam (Fin.castLE hk.le b)) (Finset.mem_univ last),
    ← Finset.mul_prod_erase _ (fun b => lam (index_to_s_subset n k I b)) (Finset.mem_univ last)]
  have h1 : ∏ b ∈ Finset.univ.erase last, lam (Fin.castLE hk.le b) ≤
      ∏ b ∈ Finset.univ.erase last, lam (index_to_s_subset n k I b) :=
    Finset.prod_le_prod₀ (fun b _ => (is_homogeneous_2 _).le) fun b _ =>
      hmono (Fin.le_def.mpr (by simpa using strict_mono_fin_val_le (index_selection_strict_mono I) b))
  have h2 : lam ⟨k, hk⟩ ≤ lam (index_to_s_subset n k I last) :=
    hmono (Fin.le_def.mpr (non_min_index_embedding_bound hk.le from_membership hI))
  have h3 : Fin.castLE hk.le last = ⟨k - 1, by omega⟩ := Fin.ext rfl
  rw [h3]
  calc lam ⟨k - 1, by omega⟩ * (∏ b ∈ Finset.univ.erase last, lam (Fin.castLE hk.le b)) *
        lam ⟨k, hk⟩
      = lam ⟨k - 1, by omega⟩ *
          ((∏ b ∈ Finset.univ.erase last, lam (Fin.castLE hk.le b)) * lam ⟨k, hk⟩) := by ring
    _ ≤ lam ⟨k - 1, by omega⟩ *
          ((∏ b ∈ Finset.univ.erase last, lam (index_to_s_subset n k I b)) * lam (index_to_s_subset n k I last)) :=
        mul_le_mul_of_nonneg_left (mul_le_mul h1 h2 (is_homogeneous_2 _).le
          (Finset.prod_nonneg fun b _ => (is_homogeneous_2 _).le)) (is_homogeneous_2 _).le
    _ = _ := by ring

theorem log_binomial_coefficient_bound (n k : ℕ) : Real.log (n.choose k : ℝ) ≤ n := by
  rcases Nat.eq_zero_or_pos (n.choose k) with h | h
  · rw [h, Nat.cast_zero, Real.log_zero]
    exact Nat.cast_nonneg n
  · calc Real.log (n.choose k : ℝ) ≤ Real.log ((2 : ℝ) ^ n) :=
          Real.log_le_log (by exact_mod_cast h) (by exact_mod_cast Nat.choose_le_two_pow n k)
      _ = n * Real.log 2 := Real.log_pow _ _
      _ ≤ n * 1 := mul_le_mul_of_nonneg_left (by linarith [Real.log_two_lt_d9]) (Nat.cast_nonneg n)
      _ = n := mul_one _

theorem log_factorial_le_quadratic (m : ℕ) : Real.log (m.factorial : ℝ) ≤ m * Real.log m := by
  rw [← Real.log_pow]
  exact Real.log_le_log (by exact_mod_cast Nat.factorial_pos m)
    (by exact_mod_cast Nat.factorial_le_pow m)

theorem log_factorial_quadratic_bound (m : ℕ) : Real.log (m.factorial : ℝ) ≤ (m : ℝ) ^ 2 :=
  (log_factorial_le_quadratic m).trans (by
    rw [sq]
    exact mul_le_mul_of_nonneg_left (Real.log_le_self (Nat.cast_nonneg m)) (Nat.cast_nonneg m))

theorem product_power_inequality_height_bounds_and_product_formulas {k : ℕ} (T : Finset (FinitePlace K))
    (p₁ p₂ p₃ P : InfinitePlace K → ℝ) (q₁ q₂ q₃ Q : FinitePlace K → ℝ)
    (hp₁ : ∀ w, 0 ≤ p₁ w) (hp₂ : ∀ w, 0 ≤ p₂ w) (hp₃ : ∀ w, 0 ≤ p₃ w)
    (hq₁ : ∀ v, 0 ≤ q₁ v) (hq₂ : ∀ v, 0 ≤ q₂ v) (hq3_2 : ∀ v, 0 ≤ q₃ v)
    (hP : ∀ w, p₁ w ^ k * p₂ w * p₃ w ≤ P w) (hQ : ∀ v ∈ T, q₁ v ^ k * q₂ v * q₃ v ≤ Q v) :
    ((∏ w, p₁ w ^ w.mult) * ∏ v ∈ T, q₁ v) ^ k * ((∏ w, p₂ w ^ w.mult) * ∏ v ∈ T, q₂ v) *
      ((∏ w, p₃ w ^ w.mult) * ∏ v ∈ T, q₃ v) ≤ (∏ w, P w ^ w.mult) * ∏ v ∈ T, Q v := by
  have hw : ∀ w, 0 ≤ p₁ w ^ k * p₂ w * p₃ w := fun w =>
    mul_nonneg (mul_nonneg (pow_nonneg (hp₁ w) _) (hp₂ w)) (hp₃ w)
  have boolean_component_weight : ∀ v, 0 ≤ q₁ v ^ k * q₂ v * q₃ v := fun v =>
    mul_nonneg (mul_nonneg (pow_nonneg (hq₁ v) _) (hq₂ v)) (hq3_2 v)
  have e : ((∏ w, p₁ w ^ w.mult) * ∏ v ∈ T, q₁ v) ^ k * ((∏ w, p₂ w ^ w.mult) * ∏ v ∈ T, q₂ v) *
      ((∏ w, p₃ w ^ w.mult) * ∏ v ∈ T, q₃ v) =
      (∏ w, (p₁ w ^ k * p₂ w * p₃ w) ^ w.mult) * ∏ v ∈ T, (q₁ v ^ k * q₂ v * q₃ v) := by
    simp only [mul_pow, Finset.prod_mul_distrib, ← Finset.prod_pow]
    have h : ∀ w : InfinitePlace K, (p₁ w ^ w.mult) ^ k = (p₁ w ^ k) ^ w.mult :=
      fun w => pow_right_comm _ _ _
    simp only [h]
    ring
  rw [e]
  exact mul_le_mul
    (Finset.prod_le_prod₀ (fun w _ => pow_nonneg (hw w) _) fun w _ =>
      pow_le_pow_left₀ (hw w) (hP w) _)
    (Finset.prod_le_prod₀ (fun v _ => boolean_component_weight v) hQ) (Finset.prod_nonneg fun v _ => boolean_component_weight v)
    (Finset.prod_nonneg fun w _ => pow_nonneg ((hw w).trans (hP w)) _)

theorem logarithmic_parametric_inequality {k d R₁ R₂ : ℕ} {height_product_height_and_lattice_definitions h_param_14 Θ Δ D idempotent_decomposition_properties bounded_by_m ρ param_shift M c₂ evaluation_construction_data distance_p1X_2L : ℝ}
    (h_rel_bound_3 : 0 < height_product_height_and_lattice_definitions) (h_distance_nonneg : 0 < distance_p1X_2L) (solution_bundle_eq : 0 < idempotent_decomposition_properties) (h_l1_norm_height : 0 < bounded_by_m) (h_delta_bound_4 : 0 ≤ ρ)
    (det_ratio_ne_zero : 0 ≤ param_shift) (omega1_relation : 0 < M) (hc₂ : 0 < c₂) (h_finrank_bound_5 : 0 < evaluation_construction_data) (h_cast_nonneg_4 : 0 ≤ Θ) (hD0 : 0 ≤ D)
    (hrel : height_product_height_and_lattice_definitions ≤ h_param_14) (hΘ : h_param_14 ≤ Θ * (c₂ ^ d * height_product_height_and_lattice_definitions) ^ R₁) (hΔ : 1 ≤ Δ)
    (hD : 1 ≤ D * (evaluation_construction_data ^ d) ^ R₂) (log_bound_2 : D ^ k * Δ * Θ ≤ idempotent_decomposition_properties ^ d * bounded_by_m ^ d * ρ ^ d * param_shift ^ k)
    (hM : param_shift ≤ M) (hρ : ρ * distance_p1X_2L ≤ 1) :
    Real.log height_product_height_and_lattice_definitions + d * Real.log distance_p1X_2L ≤ d * Real.log idempotent_decomposition_properties + d * Real.log bounded_by_m + k * Real.log M +
      R₁ * (d * Real.log c₂ + Real.log height_product_height_and_lattice_definitions) + k * (R₂ * (d * Real.log evaluation_construction_data)) := by
  have hq₁ : 0 < (c₂ ^ d * height_product_height_and_lattice_definitions) ^ R₁ := by positivity
  have hq₂ : 0 < (evaluation_construction_data ^ d) ^ R₂ := by positivity
  have h1 : height_product_height_and_lattice_definitions ≤ (D ^ k * Δ * Θ) * (c₂ ^ d * height_product_height_and_lattice_definitions) ^ R₁ * ((evaluation_construction_data ^ d) ^ R₂) ^ k := by
    have house_one_le_one_house_function_and_theta_polynomials : (1 : ℝ) ≤ Δ * (D * (evaluation_construction_data ^ d) ^ R₂) ^ k :=
      one_le_mul_of_one_le_of_one_le hΔ (one_le_pow₀ hD)
    calc height_product_height_and_lattice_definitions ≤ Θ * (c₂ ^ d * height_product_height_and_lattice_definitions) ^ R₁ := hrel.trans hΘ
      _ ≤ Θ * (c₂ ^ d * height_product_height_and_lattice_definitions) ^ R₁ * (Δ * (D * (evaluation_construction_data ^ d) ^ R₂) ^ k) :=
        le_mul_of_one_le_right (mul_nonneg h_cast_nonneg_4 hq₁.le) house_one_le_one_house_function_and_theta_polynomials
      _ = _ := by ring
  have h2 : height_product_height_and_lattice_definitions ≤ (idempotent_decomposition_properties ^ d * bounded_by_m ^ d * ρ ^ d * M ^ k) * (c₂ ^ d * height_product_height_and_lattice_definitions) ^ R₁ *
      ((evaluation_construction_data ^ d) ^ R₂) ^ k := by
    refine h1.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
      (log_bound_2.trans ?_) hq₁.le) (by positivity))
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ det_ratio_ne_zero hM k) (by positivity)
  have h3 : height_product_height_and_lattice_definitions * distance_p1X_2L ^ d ≤
      idempotent_decomposition_properties ^ d * bounded_by_m ^ d * M ^ k * (c₂ ^ d * height_product_height_and_lattice_definitions) ^ R₁ * ((evaluation_construction_data ^ d) ^ R₂) ^ k := by
    calc height_product_height_and_lattice_definitions * distance_p1X_2L ^ d ≤ (idempotent_decomposition_properties ^ d * bounded_by_m ^ d * ρ ^ d * M ^ k) * (c₂ ^ d * height_product_height_and_lattice_definitions) ^ R₁ *
          ((evaluation_construction_data ^ d) ^ R₂) ^ k * distance_p1X_2L ^ d := mul_le_mul_of_nonneg_right h2 (by positivity)
      _ = (idempotent_decomposition_properties ^ d * bounded_by_m ^ d * M ^ k * (c₂ ^ d * height_product_height_and_lattice_definitions) ^ R₁ * ((evaluation_construction_data ^ d) ^ R₂) ^ k) *
          (ρ * distance_p1X_2L) ^ d := by ring
      _ ≤ (idempotent_decomposition_properties ^ d * bounded_by_m ^ d * M ^ k * (c₂ ^ d * height_product_height_and_lattice_definitions) ^ R₁ * ((evaluation_construction_data ^ d) ^ R₂) ^ k) * 1 :=
          mul_le_mul_of_nonneg_left (pow_le_one₀ (mul_nonneg h_delta_bound_4 h_distance_nonneg.le) hρ) (by positivity)
      _ = _ := mul_one _
  have h4 := Real.log_le_log (by positivity) h3
  rw [Real.log_mul (by positivity : height_product_height_and_lattice_definitions ≠ 0) (by positivity : distance_p1X_2L ^ d ≠ 0),
    Real.log_mul (by positivity : idempotent_decomposition_properties ^ d * bounded_by_m ^ d * M ^ k * (c₂ ^ d * height_product_height_and_lattice_definitions) ^ R₁ ≠ 0)
      (by positivity : ((evaluation_construction_data ^ d) ^ R₂) ^ k ≠ 0),
    Real.log_mul (by positivity : idempotent_decomposition_properties ^ d * bounded_by_m ^ d * M ^ k ≠ 0)
      (by positivity : (c₂ ^ d * height_product_height_and_lattice_definitions) ^ R₁ ≠ 0),
    Real.log_mul (by positivity : idempotent_decomposition_properties ^ d * bounded_by_m ^ d ≠ 0) (by positivity : M ^ k ≠ 0),
    Real.log_mul (by positivity : idempotent_decomposition_properties ^ d ≠ 0) (by positivity : bounded_by_m ^ d ≠ 0)] at h4
  simp only [Real.log_pow] at h4
  rw [Real.log_mul (by positivity : c₂ ^ d ≠ 0) (by positivity : height_product_height_and_lattice_definitions ≠ 0), Real.log_pow] at h4
  linarith

theorem log_factorial_exp_bound_height_bounds_and_product_formulas {n k R : ℕ} (hk : k ≤ n) (hR : 1 ≤ R) {h₁ : ℝ} (hh₁ : 0 ≤ h₁) :
    Real.log ((n.choose k : ℝ) ^ 2 * (k.factorial : ℝ) ^ 3 * (n.factorial : ℝ) ^ k *
        Real.exp h₁ ^ k) +
      Real.log (((n.choose k - 1).factorial : ℝ) *
        ((k.factorial : ℝ) * Real.exp h₁ ^ k) ^ (n.choose k - 1)) +
      (R : ℝ) ^ k * Real.log ((n.choose k : ℝ) * ((k.factorial : ℝ) * Real.exp h₁ ^ k)) +
      k * ((R : ℝ) ^ n * Real.log ((n.factorial : ℝ) * Real.exp h₁ ^ n)) ≤
    16 * ((R : ℝ) ^ n + 1) * 2 ^ n * ((n : ℝ) + 1) ^ 3 * (1 + h₁) := by
  have hN : (0 : ℝ) < n.choose k := by exact_mod_cast Nat.choose_pos hk
  have hkf : (0 : ℝ) < k.factorial := by exact_mod_cast Nat.factorial_pos k
  have bounded_integer_matrix_span : (0 : ℝ) < n.factorial := by exact_mod_cast Nat.factorial_pos n
  have nf_exists : (0 : ℝ) < (n.choose k - 1).factorial := by exact_mod_cast Nat.factorial_pos _
  have he : (0 : ℝ) < Real.exp h₁ := Real.exp_pos h₁
  have e1 : Real.log ((n.choose k : ℝ) ^ 2 * (k.factorial : ℝ) ^ 3 * (n.factorial : ℝ) ^ k *
      Real.exp h₁ ^ k) = 2 * Real.log (n.choose k) + 3 * Real.log k.factorial +
        k * Real.log n.factorial + k * h₁ := by
    rw [Real.log_mul (by positivity : (n.choose k : ℝ) ^ 2 * (k.factorial : ℝ) ^ 3 *
        (n.factorial : ℝ) ^ k ≠ 0) (by positivity : Real.exp h₁ ^ k ≠ 0),
      Real.log_mul (by positivity : (n.choose k : ℝ) ^ 2 * (k.factorial : ℝ) ^ 3 ≠ 0)
        (by positivity : (n.factorial : ℝ) ^ k ≠ 0),
      Real.log_mul (by positivity : (n.choose k : ℝ) ^ 2 ≠ 0)
        (by positivity : (k.factorial : ℝ) ^ 3 ≠ 0)]
    simp only [Real.log_pow, Real.log_exp, Nat.cast_ofNat]
  have e2 : Real.log (((n.choose k - 1).factorial : ℝ) *
      ((k.factorial : ℝ) * Real.exp h₁ ^ k) ^ (n.choose k - 1)) =
      Real.log (n.choose k - 1).factorial +
        ((n.choose k - 1 : ℕ) : ℝ) * (Real.log k.factorial + k * h₁) := by
    rw [Real.log_mul (by positivity) (by positivity), Real.log_pow,
      Real.log_mul (by positivity) (by positivity), Real.log_pow, Real.log_exp]
  have eval_rename_sum_inr_eq_aeval_map : Real.log ((n.choose k : ℝ) * ((k.factorial : ℝ) * Real.exp h₁ ^ k)) =
      Real.log (n.choose k) + Real.log k.factorial + k * h₁ := by
    rw [Real.log_mul (by positivity) (by positivity), Real.log_mul (by positivity) (by positivity),
      Real.log_pow, Real.log_exp]
    ring
  have bounded_rational_projection_from_linear_map : Real.log ((n.factorial : ℝ) * Real.exp h₁ ^ n) = Real.log n.factorial + n * h₁ := by
    rw [Real.log_mul (by positivity) (by positivity), Real.log_pow, Real.log_exp]
  rw [e1, e2, eval_rename_sum_inr_eq_aeval_map, bounded_rational_projection_from_linear_map]
  have ha0 : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  have height_eq_one_when_in_ring : (1 : ℝ) ≤ 2 ^ n := one_le_pow₀ (by norm_num)
  have hr1 : (1 : ℝ) ≤ (R : ℝ) ^ n := one_le_pow₀ (by exact_mod_cast hR)
  have f1 : Real.log (n.choose k) ≤ n := log_binomial_coefficient_bound n k
  have q_factor : 0 ≤ Real.log (n.choose k) := Real.log_natCast_nonneg _
  have parametric_hypotheses_imply_cardinality_bound : Real.log n.factorial ≤ (n : ℝ) ^ 2 := log_factorial_quadratic_bound n
  have log_factorial_nonneg : 0 ≤ Real.log n.factorial := Real.log_natCast_nonneg _
  have f2 : Real.log k.factorial ≤ (n : ℝ) ^ 2 :=
    (Real.log_le_log hkf (by exact_mod_cast Nat.factorial_le hk)).trans parametric_hypotheses_imply_cardinality_bound
  have h_witness_20 : 0 ≤ Real.log k.factorial := Real.log_natCast_nonneg _
  have pair_five_eq_ex : ((n.choose k - 1 : ℕ) : ℝ) ≤ 2 ^ n := by
    exact_mod_cast (Nat.sub_le _ _).trans (Nat.choose_le_two_pow n k)
  have h_log_decomposition : Real.log ((n.choose k - 1 : ℕ) : ℝ) ≤ n := by
    rcases Nat.eq_zero_or_pos (n.choose k - 1) with h0 | hpos
    · rw [h0, Nat.cast_zero, Real.log_zero]
      exact ha0
    · exact (Real.log_le_log (by exact_mod_cast hpos) (by exact_mod_cast Nat.sub_le _ _)).trans f1
  have pair_four_eq_and : Real.log (n.choose k - 1).factorial ≤ 2 ^ n * n :=
    (log_factorial_le_quadratic _).trans (mul_le_mul pair_five_eq_ex h_log_decomposition (Real.log_natCast_nonneg _) (by linarith))
  have G_property_6 : (k : ℝ) ≤ n := by exact_mod_cast hk
  have G_property_7 : (R : ℝ) ^ k ≤ (R : ℝ) ^ n := pow_le_pow_right₀ (by exact_mod_cast hR) hk
  have transition_matrix_existence : (0 : ℝ) ≤ k := Nat.cast_nonneg k
  have exponential_size_bound : (k : ℝ) * Real.log n.factorial ≤ n * (n : ℝ) ^ 2 := mul_le_mul G_property_6 parametric_hypotheses_imply_cardinality_bound log_factorial_nonneg ha0
  have product_le_exponential : (k : ℝ) * h₁ ≤ n * h₁ := mul_le_mul_of_nonneg_right G_property_6 hh₁
  have card_le_two_pow_threshold : ((n.choose k - 1 : ℕ) : ℝ) * (Real.log k.factorial + k * h₁) ≤
      2 ^ n * ((n : ℝ) ^ 2 + n * h₁) :=
    mul_le_mul pair_five_eq_ex (add_le_add f2 product_le_exponential) (add_nonneg h_witness_20 (mul_nonneg transition_matrix_existence hh₁)) (by linarith)
  have complex_expression_le_bound : (R : ℝ) ^ k * (Real.log (n.choose k) + Real.log k.factorial + k * h₁) ≤
      (R : ℝ) ^ n * (n + (n : ℝ) ^ 2 + n * h₁) :=
    mul_le_mul G_property_7 (add_le_add (add_le_add f1 f2) product_le_exponential)
      (add_nonneg (add_nonneg q_factor h_witness_20) (mul_nonneg transition_matrix_existence hh₁)) (by linarith)
  have bound_le_two_pow_threshold : (k : ℝ) * ((R : ℝ) ^ n * (Real.log n.factorial + n * h₁)) ≤
      n * ((R : ℝ) ^ n * ((n : ℝ) ^ 2 + n * h₁)) :=
    mul_le_mul G_property_6 (mul_le_mul_of_nonneg_left (add_le_add parametric_hypotheses_imply_cardinality_bound le_rfl) (by linarith))
      (mul_nonneg (by linarith) (add_nonneg log_factorial_nonneg (mul_nonneg ha0 hh₁))) ha0
  obtain ⟨P, hP⟩ : ∃ P : ℝ, P = ((R : ℝ) ^ n + 1) * 2 ^ n * ((n : ℝ) + 1) ^ 3 := ⟨_, rfl⟩
  have key : ∀ x y z : ℝ, 0 ≤ x → x ≤ (R : ℝ) ^ n + 1 → 0 ≤ y → y ≤ 2 ^ n → 0 ≤ z →
      z ≤ ((n : ℝ) + 1) ^ 3 → x * y * z ≤ P := fun x y z hx hxr hy specialization_transfer_preservation_polynomial_evaluation_and_n hz hza => by
    rw [hP]
    exact mul_le_mul (mul_le_mul hxr specialization_transfer_preservation_polynomial_evaluation_and_n hy (by linarith)) hza hz (by positivity)
  have derivation_pair_in_closure : (n : ℝ) ≤ ((n : ℝ) + 1) ^ 3 := by nlinarith
  have total_scale : (n : ℝ) ^ 2 ≤ ((n : ℝ) + 1) ^ 3 := by nlinarith
  have power_p_minus_one_in_closure : (n : ℝ) ^ 3 ≤ ((n : ℝ) + 1) ^ 3 := pow_le_pow_left₀ ha0 (by linarith) 3
  have m1 := key 1 1 n zero_le_one (by linarith) zero_le_one height_eq_one_when_in_ring ha0 derivation_pair_in_closure
  have double_poly_map := key 1 1 ((n : ℝ) ^ 2) zero_le_one (by linarith) zero_le_one height_eq_one_when_in_ring (by positivity) total_scale
  have implication_chain_3 := key 1 1 ((n : ℝ) ^ 3) zero_le_one (by linarith) zero_le_one height_eq_one_when_in_ring (by positivity) power_p_minus_one_in_closure
  have galois_division_valuation := key 1 (2 ^ n) n zero_le_one (by linarith) (by linarith) le_rfl ha0 derivation_pair_in_closure
  have transfer_integral_closure := key 1 (2 ^ n) ((n : ℝ) ^ 2) zero_le_one (by linarith) (by linarith) le_rfl
    (by positivity) total_scale
  have galois_analytic_div := key ((R : ℝ) ^ n) 1 n (by linarith) (by linarith) zero_le_one height_eq_one_when_in_ring ha0 derivation_pair_in_closure
  have stabilizer_axioms := key ((R : ℝ) ^ n) 1 ((n : ℝ) ^ 2) (by linarith) (by linarith) zero_le_one height_eq_one_when_in_ring
    (by positivity) total_scale
  have chart_existence := key ((R : ℝ) ^ n) 1 ((n : ℝ) ^ 3) (by linarith) (by linarith) zero_le_one height_eq_one_when_in_ring
    (by positivity) power_p_minus_one_in_closure
  have hm1 := mul_le_mul_of_nonneg_right m1 hh₁
  have exp_inv_level_two := mul_le_mul_of_nonneg_right galois_division_valuation hh₁
  have h_one_le_pow_9 := mul_le_mul_of_nonneg_right galois_analytic_div hh₁
  have h_iterate_bound_12 := mul_le_mul_of_nonneg_right stabilizer_axioms hh₁
  have hgoal : 16 * ((R : ℝ) ^ n + 1) * 2 ^ n * ((n : ℝ) + 1) ^ 3 * (1 + h₁) =
      16 * P * (1 + h₁) := by
    rw [hP]
    ring
  have hP0 : 0 ≤ P := by rw [hP]; positivity
  have h_nonvanishing_13 : 0 ≤ P * h₁ := mul_nonneg hP0 hh₁
  rw [hgoal]
  linarith [hP0, h_nonvanishing_13, hm1, exp_inv_level_two, h_one_le_pow_9, h_iterate_bound_12, m1, double_poly_map, implication_chain_3, galois_division_valuation, transfer_integral_closure, galois_analytic_div, stabilizer_axioms, chart_existence, exponential_size_bound, product_le_exponential, card_le_two_pow_threshold, complex_expression_le_bound, bound_le_two_pow_threshold, pair_four_eq_and]

end bounded_height_framework.diophantine_approximation_bounds_2.height_and_lattice_definitions.adjoin_derivation_lift
