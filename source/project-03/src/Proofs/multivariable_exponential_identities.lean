import Proofs.linear_recurrence_asymptotics
import Proofs.multivariable_exponential_bounds

noncomputable section

namespace bounded_height_framework.diophantine_approximation_bounds_2.matrix_rank_height_property

open bounded_height_framework.diophantine_approximation_bounds_2.height_and_lattice_definitions NumberField

private theorem multivariable_exponential_neg_exponent {n : ℕ} (x : Fin n → ℂ) (b : Fin n → ℤ) :
    monomial_product_height_and_lattice_definitions x (-b) = (monomial_product_height_and_lattice_definitions x b)⁻¹ := by
  simp [monomial_product_height_and_lattice_definitions, zpow_neg, Finset.prod_inv_distrib]

private theorem multivariable_exponential_power {n : ℕ} (x : Fin n → ℂ) (b : Fin n → ℤ) (q : ℕ) :
    monomial_product_height_and_lattice_definitions (fun j => x j ^ q) b = monomial_product_height_and_lattice_definitions x b ^ q := by
  simp only [monomial_product_height_and_lattice_definitions, ← Finset.prod_pow]
  refine Finset.prod_congr rfl fun j _ => ?_
  rw [← zpow_natCast, ← zpow_natCast (x j ^ b j), ← zpow_mul, ← zpow_mul, mul_comm]

private theorem multivariable_exponential_unit_norm {n : ℕ} {x : Fin n → ℂ} (hx : all_unit_modulus x)
    (b : Fin n → ℤ) : ‖monomial_product_height_and_lattice_definitions x b‖ = 1 := by
  rw [monomial_product_height_and_lattice_definitions, norm_prod]
  exact Finset.prod_eq_one fun j _ => by rw [norm_zpow, hx j, one_zpow]

private theorem multivariable_exponential_conjugate {n : ℕ} {x : Fin n → ℂ} (hx : all_unit_modulus x)
    (b : Fin n → ℤ) : starRingEnd ℂ (monomial_product_height_and_lattice_definitions x b) = monomial_product_height_and_lattice_definitions x (-b) := by
  rw [multivariable_exponential_neg_exponent, Complex.inv_eq_conj (multivariable_exponential_unit_norm hx b)]

private theorem power_preserves_unit_circle {n : ℕ} {x : Fin n → ℂ} (hx : all_unit_modulus x) (q : ℕ) :
    all_unit_modulus (fun j => x j ^ q) := fun j => by
  simp only [norm_pow, hx j, one_pow]

private theorem multivariable_exponential_padding {n s : ℕ} (hsn : s ≤ n) (x : Fin n → ℂ) (b : Fin s → ℤ) :
    monomial_product_height_and_lattice_definitions x (fun i : Fin n => if hi : (i : ℕ) < s then b ⟨i, hi⟩ else 0) =
      monomial_product_height_and_lattice_definitions (fun i : Fin s => x (Fin.castLE hsn i)) b := by
  unfold monomial_product_height_and_lattice_definitions
  have hsub : (Finset.univ : Finset (Fin s)).map ⟨Fin.castLE hsn, Fin.castLE_injective hsn⟩ ⊆
      (Finset.univ : Finset (Fin n)) := Finset.subset_univ _
  rw [← Finset.prod_subset hsub, Finset.prod_map]
  · refine Finset.prod_congr rfl fun i _ => ?_
    simp [i.2]
  · intro i _ hi
    have hnot : ¬ (i : ℕ) < s := fun h =>
      hi (Finset.mem_map.2 ⟨⟨i, h⟩, Finset.mem_univ _, Fin.ext rfl⟩)
    simp [hnot]

private theorem sum_pair_split {M : Type*} [AddCommMonoid M] (n : ℕ) (f : Fin (2 * n) → M) :
    ∑ i, f i = ∑ s : Fin n, (f ⟨s, by have := s.isLt; omega⟩ +
      f ⟨n + s, by have := s.isLt; omega⟩) := by
  rw [← Fin.sum_congr' f (two_mul n).symm, Fin.sum_univ_add, ← Finset.sum_add_distrib]
  rfl

private theorem hermitian_form_real_part {n : ℕ} (a : Fin n → ℂ) (E : Fin n → Fin n → ℤ)
    {x : Fin n → ℂ} (hx : all_unit_modulus x) :
    ∑ s, (a s * monomial_product_height_and_lattice_definitions x (E s) + starRingEnd ℂ (a s) * monomial_product_height_and_lattice_definitions x (-E s)) =
      ((2 * ∑ s, (a s * monomial_product_height_and_lattice_definitions x (E s)).re : ℝ) : ℂ) := by
  push_cast [Finset.mul_sum]
  refine Finset.sum_congr rfl fun s _ => ?_
  rw [← multivariable_exponential_conjugate hx, ← map_mul, Complex.add_conj]
  push_cast
  ring

private theorem height_submultiplicative_exponential_and_computability_lemmas {K : Type} [Field K] [NumberField K] (a b : K) :
    log_height_single_element (a * b) ≤ log_height_single_element a + log_height_single_element b :=
  (height_subadditivity_from_normalization height_normalization_conjecture_theorem K a b).1

private theorem height_subadditive_exponential_and_computability_lemmas {K : Type} [Field K] [NumberField K] (a b : K) :
    log_height_single_element (a + b) ≤ log_height_single_element a + log_height_single_element b + Real.log 2 :=
  (height_subadditivity_from_normalization height_normalization_conjecture_theorem K a b).2

private theorem height_integer_power {K : Type} [Field K] [NumberField K] (a : K) (i : ℤ) :
    log_height_single_element (a ^ i) = |(i : ℝ)| * log_height_single_element a :=
  height_power_multiplicativity_from_normalization height_normalization_conjecture_theorem K a i

private theorem height_natural_power {K : Type} [Field K] [NumberField K] (a : K) (k : ℕ) :
    log_height_single_element (a ^ k) = k * log_height_single_element a := by
  simpa using height_integer_power a k

private theorem height_inverse_eq_exponential_and_computability_lemmas {K : Type} [Field K] [NumberField K] (a : K) :
    log_height_single_element a⁻¹ = log_height_single_element a := by
  simpa using height_integer_power a (-1)

private theorem height_zero_exponential_and_computability_lemmas {K : Type} [Field K] [NumberField K] : log_height_single_element (0 : K) = 0 := by
  rw [height_normalization_conjecture_theorem.1 K, Height.logHeight₁_zero, zero_div]

private theorem height_neg_one {K : Type} [Field K] [NumberField K] :
    log_height_single_element (-1 : K) = 0 := by
  rw [height_normalization_conjecture_theorem.1 K, Height.logHeight₁_neg, Height.logHeight₁_one, zero_div]

private theorem exp_le_three_pow_exponential_and_computability_lemmas (N : ℕ) : Real.exp N ≤ (3 : ℝ) ^ N := by
  rw [← Real.exp_one_pow]
  have h1 := Real.exp_one_lt_d9
  exact pow_le_pow_left₀ (Real.exp_pos 1).le (by norm_num at h1 ⊢; linarith) N

private theorem lower_bound_sigma_w_minus_one {K : Type} [Field K] [NumberField K] (σ : K →+* ℂ) (w : K)
    (hw : w ≠ 1) (A : ℕ) (hA : log_height_single_element w ≤ A) :
    1 / ((3 : ℝ) ^ (Module.finrank ℚ K * (A + 1))) ≤ ‖σ w - 1‖ := by
  have kernel_nonzero : w - 1 ≠ 0 := sub_ne_zero.2 hw
  have hL := number_field_embedding_lower_bound_instance K σ (w - 1) kernel_nonzero
  have hh : log_height_single_element (w - 1) ≤ A + Real.log 2 := by
    have h1 := height_subadditive_exponential_and_computability_lemmas w (-1)
    rw [← sub_eq_add_neg, height_neg_one] at h1
    linarith
  rw [map_sub, map_one] at hL
  have nonvanishing_log_representation : Real.log 2 < 1 := by have := Real.log_two_lt_d9; linarith
  have group_convolution_form : height_with_unity_prepended ![w - 1] = log_height_single_element (w - 1) := rfl
  calc 1 / ((3 : ℝ) ^ (Module.finrank ℚ K * (A + 1)))
      ≤ 1 / Real.exp ((Module.finrank ℚ K * (A + 1) : ℕ) : ℝ) :=
        one_div_le_one_div_of_le (Real.exp_pos _) (exp_le_three_pow_exponential_and_computability_lemmas _)
    _ = Real.exp (-((Module.finrank ℚ K * (A + 1) : ℕ) : ℝ)) := by rw [Real.exp_neg, one_div]
    _ ≤ Real.exp (-((Module.finrank ℚ K : ℝ) * height_with_unity_prepended ![w - 1])) := by
        apply Real.exp_le_exp.2
        rw [group_convolution_form]
        push_cast
        nlinarith
    _ ≤ ‖σ w - 1‖ := hL

private theorem pow_mul_commute {K : Type} [Field K] (a : K) (L : ℕ) (c : ℤ) :
    (a ^ L) ^ c = (a ^ c) ^ L := by
  rw [← zpow_natCast, ← zpow_mul, ← zpow_natCast (a ^ c), ← zpow_mul, mul_comm]

private theorem prod_pow_smul {K : Type} [Field K] {n : ℕ} (v : Fin n → K) (z : ℤ)
    (a : Fin n → ℤ) : ∏ j, v j ^ (z • a) j = (∏ j, v j ^ a j) ^ z := by
  rw [← Finset.prod_zpow]
  exact Finset.prod_congr rfl fun j _ => by rw [Pi.smul_apply, smul_eq_mul, mul_comm, zpow_mul]

private theorem torsion_in_span {K : Type} [Field K] {n r : ℕ} (v : Fin n → K)
    (boolean_component_weight : ∀ j, v j ≠ 0) (b : Fin r → Fin n → ℤ)
    (hb : ∀ i, ∃ m : ℕ, 0 < m ∧ (∏ j, v j ^ b i j) ^ m = 1) (c : Fin n → ℤ)
    (hc : c ∈ Submodule.span ℤ (Set.range b)) : ∃ m : ℕ, 0 < m ∧ (∏ j, v j ^ c j) ^ m = 1 := by
  let S : Submodule ℤ (Fin n → ℤ) :=
    { carrier := {c | ∃ m : ℕ, 0 < m ∧ (∏ j, v j ^ c j) ^ m = 1}
      add_mem' := by
        rintro a a' ⟨m, hm, ha⟩ ⟨m', hm', ha'⟩
        refine ⟨m * m', Nat.mul_pos hm hm', ?_⟩
        have hsplit : ∏ j, v j ^ (a + a') j = (∏ j, v j ^ a j) * ∏ j, v j ^ a' j := by
          rw [← Finset.prod_mul_distrib]
          exact Finset.prod_congr rfl fun j _ => by rw [Pi.add_apply, zpow_add₀ (boolean_component_weight j)]
        rw [hsplit, mul_pow, pow_mul, ha, one_pow, one_mul, mul_comm m m', pow_mul, ha', one_pow]
      zero_mem' := ⟨1, one_pos, by simp⟩
      smul_mem' := by
        rintro z a ⟨m, hm, ha⟩
        refine ⟨m, hm, ?_⟩
        change (∏ j, v j ^ (z • a) j) ^ m = 1
        rw [prod_pow_smul, ← zpow_natCast, ← zpow_mul, mul_comm, zpow_mul, zpow_natCast, ha,
          one_zpow] }
  exact (Submodule.span_le.2 (by rintro _ ⟨i, rfl⟩; exact hb i) :
    Submodule.span ℤ (Set.range b) ≤ S) hc

private theorem root_of_unity_power_root_of_unity {K : Type} [Field K] (u : K) (q : ℤ) (hq : q ≠ 0)
    (hu : ∃ m : ℕ, 0 < m ∧ (u ^ q) ^ m = 1) : ∃ m : ℕ, 0 < m ∧ u ^ m = 1 := by
  obtain ⟨m, hm, h1⟩ := hu
  refine ⟨q.natAbs * m, Nat.mul_pos (Int.natAbs_pos.2 hq) hm, ?_⟩
  rw [pow_mul]
  rcases Int.natAbs_eq q with hq' | hq'
  · rw [hq', zpow_natCast] at h1
    exact h1
  · rw [hq', zpow_neg, zpow_natCast, inv_pow, inv_eq_one] at h1
    exact h1


private theorem sigma_tau_approximation {K : Type} [Field K] [NumberField K] (σ : K →+* ℂ)
    (τ : K →+* K) (hτ : ∀ x, σ (τ x) = starRingEnd ℂ (σ x)) (n h : ℕ) (β : Fin n → K)
    (beta_ne_zero : ∀ s, β s ≠ 0) (quot_bound : ∀ s, log_height_single_element (β s) ≤ h) :
    ∃ (L : ℕ) (E : Fin n → Fin n → ℤ) (y : Fin n → ℂ), 0 < L ∧
      L ≤ power_2d_d_plus_1 (Module.finrank ℚ K) ∧ all_unit_modulus y ∧
      (∀ s j, |E s j| ≤ (factorial_power_bound_height_and_lattice_definitions_2 n (degree_bound_n_d_h n (Module.finrank ℚ K)
        (2 * h * power_2d_d_plus_1 (Module.finrank ℚ K))) : ℤ)) ∧
      (∀ s, σ ((β s * (τ (β s))⁻¹) ^ L) = monomial_product_height_and_lattice_definitions y (E s)) ∧
      ∀ z : Fin n → ℂ, all_unit_modulus z → ∀ k : ℕ, 0 < k → ∃ q : ℕ,
        ∀ s, ‖σ ((β s * (τ (β s))⁻¹) ^ L) ^ q - monomial_product_height_and_lattice_definitions z (E s)‖ < 1 / (k : ℝ) := by
  have intro_hyp_3 : torsion_order_bound_height_and_lattice_definitions := torsion_order_bound_in_number_fields
  have polynomial_evaluation_main_result : multiplicative_relation_lattice :=
    multiplicative_relation_implication_instance small_height_implies_root_of_unity_main height_product_formula_main height_axioms_height_and_lattice_definitions_2
  have h_fourth_intro : multiplicative_group_structure := multiplicative_group_structure_main
  have transfer_equiv : simultaneous_power_approximation := simultaneous_power_approximation_main
  have h_height_axiom : height_axioms_height_and_lattice_definitions_3 := height_axioms_height_and_lattice_definitions_2
  classical
  obtain ⟨L, l_pos, h_valuation_comap, h_last_component_24⟩ := intro_hyp_3 K
  set Lt := power_2d_d_plus_1 (Module.finrank ℚ K) with lt_definition
  set two_h_lt := 2 * h * Lt with double_h_lt
  have h_tau_fixed_2 : ∀ s, τ (β s) ≠ 0 := fun s => (map_ne_zero τ).2 (beta_ne_zero s)
  have sigma_fixes_beta : ∀ s, σ (β s) ≠ 0 := fun s => (map_ne_zero σ).2 (beta_ne_zero s)
  have h_cont_within : ∀ x : K, log_height_single_element (τ x) = log_height_single_element x := (h_height_axiom K).2.2.2.2.1 τ
  have h_reg_cond : (L : ℝ) ≤ Lt := by exact_mod_cast h_valuation_comap
  obtain ⟨μ, hμ⟩ : ∃ μ : Fin n → K, μ = fun s => β s * (τ (β s))⁻¹ := ⟨_, rfl⟩
  obtain ⟨ν, hν⟩ : ∃ ν : Fin n → K, ν = fun s => μ s ^ L := ⟨_, rfl⟩
  have hμs : ∀ s, μ s = β s * (τ (β s))⁻¹ := fun s => by rw [hμ]
  have hνs : ∀ s, ν s = μ s ^ L := fun s => by rw [hν]
  have hμ0 : ∀ s, μ s ≠ 0 := fun s => by
    rw [hμs]; exact mul_ne_zero (beta_ne_zero s) (inv_ne_zero (h_tau_fixed_2 s))
  have h_nonneg_8 : ∀ s, ν s ≠ 0 := fun s => by rw [hνs]; exact pow_ne_zero _ (hμ0 s)
  have sigma_mu_eq : ∀ s, σ (μ s) = σ (β s) / starRingEnd ℂ (σ (β s)) := fun s => by
    rw [hμs, map_mul, map_inv₀, hτ, div_eq_mul_inv]
  have h_sigma_norm_eq_one : ∀ s, ‖σ (μ s)‖ = 1 := fun s => by
    rw [sigma_mu_eq, norm_div, Complex.norm_conj, div_self (norm_ne_zero_iff.2 (sigma_fixes_beta s))]
  have obtain_component_3 : ∀ s, log_height_single_element (μ s) ≤ 2 * h := fun s => by
    have h1 := height_submultiplicative_exponential_and_computability_lemmas (β s) (τ (β s))⁻¹
    rw [height_inverse_eq_exponential_and_computability_lemmas, h_cont_within] at h1
    have := quot_bound s
    rw [hμs]; linarith
  have h_extra_11 : ∀ s, log_height_single_element (ν s) ≤ (two_h_lt : ℝ) := fun s => by
    rw [hνs, height_natural_power, double_h_lt]
    have h1 := obtain_component_3 s
    push_cast
    nlinarith [mul_le_mul_of_nonneg_left h1 (Nat.cast_nonneg L : (0 : ℝ) ≤ L),
      mul_le_mul_of_nonneg_right h_reg_cond (by positivity : (0 : ℝ) ≤ 2 * h)]
  obtain ⟨r, b, h_bounded_height_3n, h_index, h_li⟩ := polynomial_evaluation_main_result K n ν two_h_lt h_nonneg_8 h_extra_11
  have all_unit_modulus_2 : all_unit_modulus (fun j => σ (ν j)) := fun j => by
    change ‖σ (ν j)‖ = 1
    rw [hνs, map_pow, norm_pow, h_sigma_norm_eq_one, one_pow]
  have hmono : ∀ c : Fin n → ℤ, monomial_product_height_and_lattice_definitions (fun j => σ (ν j)) c = σ (∏ j, ν j ^ c j) :=
    fun c => by simp [monomial_product_height_and_lattice_definitions, map_prod, map_zpow₀]
  have eigenvector_witness : ∀ c : Fin n → ℤ, ∏ j, ν j ^ c j = (∏ j, μ j ^ c j) ^ L := fun c => by
    rw [← Finset.prod_pow]
    exact Finset.prod_congr rfl fun j _ => by rw [hνs, pow_mul_commute]
  have hiff : ∀ c : Fin n → ℤ, monomial_product_height_and_lattice_definitions (fun j => σ (ν j)) c = 1 ↔
      ∃ q : ℤ, q ≠ 0 ∧ q • c ∈ Submodule.span ℤ (Set.range b) := by
    intro c
    constructor
    · intro h1
      rw [hmono, ← map_one σ] at h1
      exact h_li c ⟨1, one_pos, by rw [σ.injective h1, one_pow]⟩
    · rintro ⟨q, hq, hmem⟩
      obtain ⟨M, hM, bounded_integral_power_and_root⟩ := root_of_unity_power_root_of_unity (∏ j, ν j ^ c j) q hq
        (by rw [← prod_pow_smul]; exact torsion_in_span ν h_nonneg_8 b h_index _ hmem)
      have h_forall_b_y := h_last_component_24 (∏ j, μ j ^ c j)
        ⟨L * M, Nat.mul_pos l_pos hM, by rw [pow_mul, ← eigenvector_witness, bounded_integral_power_and_root]⟩
      rw [hmono, eigenvector_witness, h_forall_b_y, map_one]
  obtain ⟨alternating_dot_product, B, y, hsn, hy, h_cross_term, h_last_bound_2, h_aeval_sum_zero⟩ :=
    h_fourth_intro n (fun j => σ (ν j)) all_unit_modulus_2 r (degree_bound_n_d_h n (Module.finrank ℚ K) two_h_lt) b h_bounded_height_3n hiff
  obtain ⟨E, hE⟩ : ∃ E : Fin n → Fin n → ℤ,
      E = fun j (i : Fin n) => if hi : (i : ℕ) < alternating_dot_product then B j ⟨i, hi⟩ else 0 := ⟨_, rfl⟩
  have h_monotone_3 : ∀ (x : Fin n → ℂ) j, monomial_product_height_and_lattice_definitions x (E j) =
      monomial_product_height_and_lattice_definitions (fun i : Fin alternating_dot_product => x (Fin.castLE hsn i)) (B j) := fun x j => by
    rw [hE]; exact multivariable_exponential_padding hsn x (B j)
  obtain ⟨y', hy'⟩ : ∃ y' : Fin n → ℂ,
      y' = fun (i : Fin n) => if hi : (i : ℕ) < alternating_dot_product then y ⟨i, hi⟩ else 1 := ⟨_, rfl⟩
  have h_cast_eq_2 : (fun i : Fin alternating_dot_product => y' (Fin.castLE hsn i)) = y := funext fun i => by
    simp [hy', i.2]
  have h_unit_modulus : all_unit_modulus y' := fun i => by
    rw [hy']
    by_cases hi : (i : ℕ) < alternating_dot_product
    · simp only [hi, dite_true]; exact hy _
    · simp [hi]
  have h_sigma_nu_image : ∀ j, σ (ν j) = monomial_product_height_and_lattice_definitions y' (E j) := fun j => by
    rw [h_monotone_3, h_cast_eq_2]; exact h_last_bound_2 j
  have h_entry_bound_2 : ∀ j i, |E j i| ≤
      (factorial_power_bound_height_and_lattice_definitions_2 n (degree_bound_n_d_h n (Module.finrank ℚ K) two_h_lt) : ℤ) := fun j i => by
    rw [hE]; dsimp only
    split_ifs
    · exact h_cross_term _ _
    · simp
  refine ⟨L, E, y', l_pos, h_valuation_comap, h_unit_modulus, h_entry_bound_2, fun s => by rw [← hμs, ← hνs]; exact h_sigma_nu_image s, ?_⟩
  intro z hz k transition_matrix_existence
  have h_monomial_height_eq : ∀ c' : Fin n → ℤ, monomial_product_height_and_lattice_definitions (fun j => σ (ν j)) c' = 1 →
      monomial_product_height_and_lattice_definitions (fun j => monomial_product_height_and_lattice_definitions z (E j)) c' = 1 := by
    intro c' hc'
    have hres : all_unit_modulus (fun i : Fin alternating_dot_product => z (Fin.castLE hsn i)) := fun i => hz _
    have h1 := h_aeval_sum_zero _ hres c' hc'
    simpa only [h_monotone_3] using h1
  have apply_k := h_height_axiom K
  set κ := 3 ^ (Module.finrank ℚ K * (n * coefficient_bound_n_k n k * two_h_lt + 1)) with kappa_def
  have liouville_ineq : ∀ c' : Fin n → ℤ, (∀ j, |c' j| ≤ coefficient_bound_n_k n k) →
      monomial_product_height_and_lattice_definitions (fun j => σ (ν j)) c' ≠ 1 →
      1 / (κ : ℝ) ≤ ‖monomial_product_height_and_lattice_definitions (fun j => σ (ν j)) c' - 1‖ := by
    intro c' c_norm_bound kernel_nonzero
    rw [hmono] at kernel_nonzero ⊢
    have hw1 : ∏ j, ν j ^ c' j ≠ 1 := fun h1 => kernel_nonzero (by rw [h1, map_one])
    have height_bound_with_discriminant_height_and_lattice_definitions : ∀ x : K, 0 ≤ log_height_single_element x := apply_k.2.2.1
    have linear_map_diff : log_height_single_element (∏ j, ν j ^ c' j) ≤ ((n * coefficient_bound_n_k n k * two_h_lt : ℕ) : ℝ) := by
      refine (apply_k.2.1 (Fin n) Finset.univ (fun j => ν j ^ c' j)).trans ?_
      calc ∑ j, log_height_single_element (ν j ^ c' j)
          ≤ ∑ _j : Fin n, ((coefficient_bound_n_k n k : ℝ) * (two_h_lt : ℝ)) := by
            refine Finset.sum_le_sum fun j _ => ?_
            rw [height_integer_power]
            have h1 : |((c' j : ℤ) : ℝ)| ≤ coefficient_bound_n_k n k := by exact_mod_cast c_norm_bound j
            exact mul_le_mul h1 (h_extra_11 j) (height_bound_with_discriminant_height_and_lattice_definitions _) (Nat.cast_nonneg _)
        _ = ((n * coefficient_bound_n_k n k * two_h_lt : ℕ) : ℝ) := by
            rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
            push_cast; ring
    have h2 := lower_bound_sigma_w_minus_one σ _ hw1 _ linear_map_diff
    rw [kappa_def]
    push_cast
    exact h2
  have h_nonneg_expression : 0 < κ := by rw [kappa_def]; positivity
  have hzt : all_unit_modulus (fun j => monomial_product_height_and_lattice_definitions z (E j)) := fun j => multivariable_exponential_unit_norm hz _
  obtain ⟨q, -, -, hqz⟩ := transfer_equiv n (fun j => σ (ν j)) (fun j => monomial_product_height_and_lattice_definitions z (E j))
    all_unit_modulus_2 hzt h_monomial_height_eq k κ transition_matrix_existence h_nonneg_expression liouville_ineq 0
  exact ⟨q, fun s => by rw [← hμs, ← hνs]; exact hqz s⟩

private theorem expand_power_identity (p b μ R : ℂ) (hb : b ^ 2 = R ^ 2 * μ) (L q r ε : ℕ) :
    p * b ^ (2 * (L * q + r) + ε) = (R ^ 2) ^ (L * q + r) * (p * (b ^ ε * μ ^ r) * (μ ^ L) ^ q) := by
  rw [pow_add b, pow_mul b, hb, mul_pow, pow_add μ (L * q) r, pow_mul μ]
  ring

open Polynomial in
theorem main_polynomial_approximation_exponential_and_computability_lemmas {K : Type} [Field K] [NumberField K] (σ : K →+* ℂ) (τ : K →+* K)
    (hτ : ∀ x, σ (τ x) = starRingEnd ℂ (σ x)) (n h : ℕ) (β : Fin n → K) (P : Fin n → K[X])
    (beta_ne_zero : ∀ i, β i ≠ 0) (quot_bound : ∀ i, log_height_single_element (β i) ≤ h)
    (h_nonvanishing_11 : ∀ i j, log_height_single_element ((P i).coeff j) ≤ h) :
    ∃ (L : ℕ) (c : ℕ → ℕ → Fin (2 * n) → K[X]) (E : Fin (2 * n) → Fin n → ℤ) (y : Fin n → ℂ),
      0 < L ∧ L ≤ power_2d_d_plus_1 (Module.finrank ℚ K) ∧ all_unit_modulus y ∧
      (∀ i j, |E i j| ≤ (factorial_power_bound_height_and_lattice_definitions_2 n (degree_bound_n_d_h n (Module.finrank ℚ K)
          (2 * h * power_2d_d_plus_1 (Module.finrank ℚ K))) : ℤ)) ∧
      (∀ r ε, r < L → ε < 2 → ∀ i j, log_height_single_element ((c r ε i).coeff j) ≤
          ((2 * h + 2 * h * power_2d_d_plus_1 (Module.finrank ℚ K) + 2 : ℕ) : ℝ)) ∧
      (∀ r ε i, (c r ε i).natDegree ≤ Finset.univ.sup fun i => (P i).natDegree) ∧
      (∀ r ε (x : ℝ) z, all_unit_modulus z →
          (linear_combination_monomials_height_and_lattice_definitions (fun i => (c r ε i).eval₂ σ (x : ℂ)) E z).im = 0) ∧
      (∀ r ε q (x : ℝ), dominant_term_real_part (fun i => σ (β i)) (fun i => (P i).map σ) x
          (2 * (L * q + r) + ε) = (max_abs_char_root (fun i => σ (β i)) ^ 2) ^ (L * q + r) / 2 *
            (linear_combination_monomials_height_and_lattice_definitions (fun i => (c r ε i).eval₂ σ (x : ℂ)) E (fun j => y j ^ q)).re) ∧
      (∀ r ε q (x : ℝ), (∀ z, all_unit_modulus z →
          0 ≤ (linear_combination_monomials_height_and_lattice_definitions (fun i => (c r ε i).eval₂ σ (x : ℂ)) E z).re) →
          0 ≤ dominant_term_real_part (fun i => σ (β i)) (fun i => (P i).map σ) x (2 * (L * q + r) + ε)) ∧
      (eventually_nonneg_dominant (fun i => σ (β i)) (fun i => (P i).map σ) → ∀ r ε,
        ∀ᶠ x : ℝ in Filter.atTop, ∀ z, all_unit_modulus z →
          0 ≤ (linear_combination_monomials_height_and_lattice_definitions (fun i => (c r ε i).eval₂ σ (x : ℂ)) E z).re) := by
  classical
  have h_height_axiom : height_axioms_height_and_lattice_definitions_3 := height_axioms_height_and_lattice_definitions_2
  obtain ⟨L, E, y, l_pos, h_valuation_comap, hy, h_entry_bound_2, h_sigma_nu_image, h_second_component_11⟩ :=
    sigma_tau_approximation σ τ hτ n h β beta_ne_zero quot_bound
  obtain ⟨μ, hμ⟩ : ∃ μ : Fin n → K, μ = fun s => β s * (τ (β s))⁻¹ := ⟨_, rfl⟩
  have hμs : ∀ s, μ s = β s * (τ (β s))⁻¹ := fun s => by rw [hμ]
  simp only [← hμs] at h_sigma_nu_image h_second_component_11
  have sigma_fixes_beta : ∀ s, σ (β s) ≠ 0 := fun s => (_root_.map_ne_zero σ).2 (beta_ne_zero s)
  have h_cont_within : ∀ x : K, log_height_single_element (τ x) = log_height_single_element x := (h_height_axiom K).2.2.2.2.1 τ
  have height_bound_with_discriminant_height_and_lattice_definitions : ∀ x : K, 0 ≤ log_height_single_element x := (h_height_axiom K).2.2.1
  have sigma_mu_eq : ∀ s, σ (μ s) = σ (β s) / starRingEnd ℂ (σ (β s)) := fun s => by
    rw [hμs, _root_.map_mul, map_inv₀, hτ, div_eq_mul_inv]
  have hsq : ∀ s, ‖σ (β s)‖ = max_abs_char_root (fun i => σ (β i)) →
      σ (β s) ^ 2 = (max_abs_char_root (fun i => σ (β i)) : ℂ) ^ 2 * σ (μ s) := fun s hs => by
    have hc : starRingEnd ℂ (σ (β s)) ≠ 0 := (_root_.map_ne_zero _).2 (sigma_fixes_beta s)
    have hm : σ (β s) * starRingEnd ℂ (σ (β s)) =
        (max_abs_char_root (fun i => σ (β i)) : ℂ) ^ 2 := by
      rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, hs]; push_cast; ring
    rw [sigma_mu_eq, ← hm]
    field_simp
  have obtain_component_3 : ∀ s, log_height_single_element (μ s) ≤ 2 * h := fun s => by
    have h1 := height_submultiplicative_exponential_and_computability_lemmas (β s) (τ (β s))⁻¹
    rw [height_inverse_eq_exponential_and_computability_lemmas, h_cont_within] at h1
    have := quot_bound s
    rw [hμs]; linarith
  obtain ⟨c, hc⟩ : ∃ c : ℕ → ℕ → Fin n → K[X], c = fun r ε s =>
      if ‖σ (β s)‖ = max_abs_char_root (fun i => σ (β i)) then P s * C (β s ^ ε * μ s ^ r)
      else 0 := ⟨_, rfl⟩
  obtain ⟨cc, hcc⟩ : ∃ cc : ℕ → ℕ → Fin (2 * n) → K[X], cc = fun r ε (i : Fin (2 * n)) =>
      if hi : (i : ℕ) < n then c r ε ⟨i, hi⟩
      else (c r ε ⟨i - n, by have := i.isLt; omega⟩).map τ := ⟨_, rfl⟩
  obtain ⟨partial_diag_product, hee⟩ : ∃ partial_diag_product : Fin (2 * n) → Fin n → ℤ, partial_diag_product = fun (i : Fin (2 * n)) =>
      if hi : (i : ℕ) < n then E ⟨i, hi⟩ else -E ⟨i - n, by have := i.isLt; omega⟩ :=
    ⟨_, rfl⟩
  have hcomp : σ.comp τ = (starRingEnd ℂ).comp σ := RingHom.ext fun a => by simp [hτ]
  have hconj : ∀ (p : K[X]) (x : ℝ),
      (p.map τ).eval₂ σ (x : ℂ) = starRingEnd ℂ (p.eval₂ σ (x : ℂ)) := by
    intro p x
    rw [eval₂_map, hcomp, Polynomial.hom_eval₂, Complex.conj_ofReal]
  have h_lift_preserves_pair : ∀ r ε (x : ℝ) (z : Fin n → ℂ), all_unit_modulus z →
      linear_combination_monomials_height_and_lattice_definitions (fun i => (cc r ε i).eval₂ σ (x : ℂ)) partial_diag_product z =
        ((2 * ∑ s, ((c r ε s).eval₂ σ (x : ℂ) * monomial_product_height_and_lattice_definitions z (E s)).re : ℝ) : ℂ) := by
    intro r ε x z hz
    rw [← hermitian_form_real_part _ E hz, linear_combination_monomials_height_and_lattice_definitions, sum_pair_split]
    refine Finset.sum_congr rfl fun s _ => ?_
    have h1 : ¬ (n + (s : ℕ) < n) := by omega
    simp [hcc, hee, h1, s.2, hconj]
  have h_v_le_sub : ∀ r ε q (x : ℝ), ∑ i ∈ dominant_roots_indices (fun i => σ (β i)),
      ((P i).map σ).eval (x : ℂ) * σ (β i) ^ (2 * (L * q + r) + ε) =
      ((max_abs_char_root (fun i => σ (β i)) : ℂ) ^ 2) ^ (L * q + r) *
        ∑ s, (c r ε s).eval₂ σ (x : ℂ) * σ (μ s ^ L) ^ q := by
    intro r ε q x
    rw [dominant_roots_indices, Finset.sum_filter, Finset.mul_sum]
    refine Finset.sum_congr rfl fun s _ => ?_
    rw [hc]
    beta_reduce
    by_cases hs : ‖σ (β s)‖ = max_abs_char_root (fun i => σ (β i))
    · rw [if_pos hs, if_pos hs, eval_map, eval₂_mul, eval₂_C]
      simp only [_root_.map_mul, _root_.map_pow]
      rw [expand_power_identity _ _ _ _ (hsq s hs)]
    · simp [hs]
  have h_dominant_term_real : ∀ r ε q (x : ℝ), dominant_term_real_part (fun i => σ (β i)) (fun i => (P i).map σ) x
      (2 * (L * q + r) + ε) = (max_abs_char_root (fun i => σ (β i)) ^ 2) ^ (L * q + r) *
        (∑ s, (c r ε s).eval₂ σ (x : ℂ) * σ (μ s ^ L) ^ q).re := by
    intro r ε q x
    simp only [dominant_term_real_part]
    rw [h_v_le_sub r ε q x]
    have h1 : ((max_abs_char_root (fun i => σ (β i)) : ℂ) ^ 2) ^ (L * q + r) =
        (((max_abs_char_root (fun i => σ (β i)) ^ 2) ^ (L * q + r) : ℝ) : ℂ) := by
      push_cast; ring
    rw [h1, Complex.re_ofReal_mul]
  have group_convolution_form : ∀ r ε q (x : ℝ), dominant_term_real_part (fun i => σ (β i)) (fun i => (P i).map σ) x
      (2 * (L * q + r) + ε) = (max_abs_char_root (fun i => σ (β i)) ^ 2) ^ (L * q + r) / 2 *
        (linear_combination_monomials_height_and_lattice_definitions (fun i => (cc r ε i).eval₂ σ (x : ℂ)) partial_diag_product (fun j => y j ^ q)).re := by
    intro r ε q x
    rw [h_dominant_term_real, h_lift_preserves_pair r ε x _ (power_preserves_unit_circle hy q), Complex.ofReal_re, Complex.re_sum]
    have h2 : ∀ s, monomial_product_height_and_lattice_definitions (fun j => y j ^ q) (E s) = σ (μ s ^ L) ^ q := fun s => by
      rw [multivariable_exponential_power, h_sigma_nu_image]
    simp only [h2]
    ring
  have h_card_mul_le : ∀ r ε, r < L → ε < 2 → ∀ s j, log_height_single_element ((c r ε s).coeff j) ≤
      ((2 * h + 2 * h * power_2d_d_plus_1 (Module.finrank ℚ K) + 2 : ℕ) : ℝ) := by
    intro r ε hr hε s j
    have h_r_in_l : (r : ℝ) ≤ power_2d_d_plus_1 (Module.finrank ℚ K) := by exact_mod_cast hr.le.trans h_valuation_comap
    have epsilon_minus_one_mem : (ε : ℝ) ≤ 1 := by exact_mod_cast Nat.lt_succ_iff.1 hε
    have h_scaled_bound_8 : (0 : ℝ) ≤ h := Nat.cast_nonneg _
    rw [hc]; dsimp only
    split_ifs
    · rw [coeff_mul_C]
      have h1 := height_submultiplicative_exponential_and_computability_lemmas ((P s).coeff j) (β s ^ ε * μ s ^ r)
      have h2 := height_submultiplicative_exponential_and_computability_lemmas (β s ^ ε) (μ s ^ r)
      rw [height_natural_power, height_natural_power] at h2
      have h3 := obtain_component_3 s
      have h4 := h_nonvanishing_11 s j
      have h5 := quot_bound s
      have reduction_coordinate_height_dichotomy := height_bound_with_discriminant_height_and_lattice_definitions (β s)
      push_cast
      nlinarith [mul_le_mul_of_nonneg_left h3 (Nat.cast_nonneg r : (0 : ℝ) ≤ r),
        mul_le_mul_of_nonneg_right epsilon_minus_one_mem reduction_coordinate_height_dichotomy,
        mul_le_mul_of_nonneg_right h_r_in_l (by positivity : (0 : ℝ) ≤ 2 * h)]
    · rw [coeff_zero, height_zero_exponential_and_computability_lemmas]; positivity
  have total_degree_bound_4 : ∀ r ε s, (c r ε s).natDegree ≤ Finset.univ.sup fun i => (P i).natDegree := by
    intro r ε s
    rw [hc]; dsimp only
    split_ifs
    · exact (natDegree_mul_C_le _ _).trans (Finset.le_sup (f := fun i => (P i).natDegree)
        (Finset.mem_univ s))
    · rw [natDegree_zero]; exact Nat.zero_le _
  refine ⟨L, cc, partial_diag_product, y, l_pos, h_valuation_comap, hy, ?_, ?_, ?_, ?_, group_convolution_form, ?_, ?_⟩
  · intro i j
    rw [hee]; dsimp only
    split_ifs
    · exact h_entry_bound_2 _ _
    · rw [Pi.neg_apply, abs_neg]; exact h_entry_bound_2 _ _
  · intro r ε hr hε i j
    rw [hcc]; dsimp only
    split_ifs
    · exact h_card_mul_le r ε hr hε _ j
    · rw [coeff_map, h_cont_within]; exact h_card_mul_le r ε hr hε _ j
  · intro r ε i
    rw [hcc]; dsimp only
    split_ifs
    · exact total_degree_bound_4 r ε _
    · exact natDegree_map_le.trans (total_degree_bound_4 r ε _)
  · intro r ε x z hz
    rw [h_lift_preserves_pair r ε x z hz, Complex.ofReal_im]
  · intro r ε q x hg
    rw [group_convolution_form]
    exact mul_nonneg (div_nonneg (pow_nonneg (sq_nonneg _) _) two_pos.le)
      (hg _ (power_preserves_unit_circle hy q))
  · rintro ⟨X, hX⟩ r ε
    filter_upwards [Filter.eventually_ge_atTop X] with x hx z hz
    rw [h_lift_preserves_pair r ε x z hz, Complex.ofReal_re]
    by_contra hneg
    obtain ⟨G, h_zero⟩ : ∃ G : ℝ,
        G = ∑ s, ((c r ε s).eval₂ σ (x : ℂ) * monomial_product_height_and_lattice_definitions z (E s)).re := ⟨_, rfl⟩
    have hG : G < 0 := by rw [h_zero]; have := not_le.1 hneg; linarith
    obtain ⟨M, hM⟩ : ∃ M : ℝ, M = ∑ s, ‖(c r ε s).eval₂ σ (x : ℂ)‖ := ⟨_, rfl⟩
    have omega1_relation : 0 ≤ M := by rw [hM]; exact Finset.sum_nonneg fun s _ => norm_nonneg _
    obtain ⟨k, hk⟩ := exists_nat_gt (M / -G)
    have h_k_pos : (0 : ℝ) < k := lt_of_le_of_lt (div_nonneg omega1_relation (by linarith)) hk
    obtain ⟨q, hq⟩ := h_second_component_11 z hz k (by exact_mod_cast h_k_pos)
    have h_approx_bound_6 : ‖∑ s, (c r ε s).eval₂ σ (x : ℂ) * σ (μ s ^ L) ^ q -
        ∑ s, (c r ε s).eval₂ σ (x : ℂ) * monomial_product_height_and_lattice_definitions z (E s)‖ ≤ M * (1 / k) := by
      rw [← Finset.sum_sub_distrib, hM, Finset.sum_mul]
      refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun s _ => ?_)
      rw [← mul_sub, norm_mul]
      exact mul_le_mul_of_nonneg_left (hq s).le (norm_nonneg _)
    have h_real_part_eq_g : (∑ s, (c r ε s).eval₂ σ (x : ℂ) * monomial_product_height_and_lattice_definitions z (E s)).re = G := by
      rw [h_zero, Complex.re_sum]
    have hasFDeriv_re_of_hasDerivAt := (Complex.re_le_norm _).trans h_approx_bound_6
    rw [Complex.sub_re, h_real_part_eq_g] at hasFDeriv_re_of_hasDerivAt
    have hMk : M * (1 / (k : ℝ)) < -G := by
      rw [mul_one_div, div_lt_iff₀ h_k_pos]
      rw [div_lt_iff₀ (neg_pos.2 hG)] at hk
      linarith
    have hS : (∑ s, (c r ε s).eval₂ σ (x : ℂ) * σ (μ s ^ L) ^ q).re < 0 := by linarith
    have hV := hX x hx (2 * (L * q + r) + ε)
    rw [h_dominant_term_real] at hV
    rcases eq_or_ne (max_abs_char_root (fun i => σ (β i))) 0 with r_nonneg | r_nonneg
    · have h_min_spec : G = 0 := by
        rw [h_zero]
        refine Finset.sum_eq_zero fun s _ => ?_
        have hs : ¬ ‖σ (β s)‖ = max_abs_char_root (fun i => σ (β i)) := by
          rw [r_nonneg]; exact norm_ne_zero_iff.2 (sigma_fixes_beta s)
        simp [hc, hs]
      linarith
    · have valuation_compat : 0 < max_abs_char_root (fun i => σ (β i)) ^ 2 :=
        lt_of_le_of_ne (sq_nonneg _) (Ne.symm (pow_ne_zero 2 r_nonneg))
      exact absurd hV (not_le.2 (mul_neg_of_pos_of_neg (pow_pos valuation_compat _) hS))

end bounded_height_framework.diophantine_approximation_bounds_2.matrix_rank_height_property
