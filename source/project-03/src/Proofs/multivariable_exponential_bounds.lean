import Proofs.bounded_negativity_decidability
import Proofs.height_normalization
import Proofs.height_subadditivity
import Proofs.height_power_multiplicativity
import Proofs.number_field_embedding_bound

noncomputable section

namespace bounded_height_framework.diophantine_approximation_bounds_2.matrix_rank_height_property

open bounded_height_framework.diophantine_approximation_bounds_2.height_and_lattice_definitions NumberField

def step_size_bound_exponential_and_computability_lemmas (n d h : ℕ) : ℕ :=
  let Lt := power_2d_d_plus_1 d
  let hν := 2 * h * Lt
  let hc := 2 * h + 2 * h * Lt + 2
  let δ := bound_d_s_m_D0_h d n (2 * n) (factorial_power_bound_height_and_lattice_definitions_2 n (degree_bound_n_d_h n d hν)) hc
  let k := 4 * n * 3 ^ (d * hc) * δ + 1
  2 * Lt * (exponential_bound_n_k_kappa n k (3 ^ (d * (n * coefficient_bound_n_k n k * hν + 1))) + 2)

def denominator_bound_exponential_and_computability_lemmas (n d h : ℕ) : ℕ :=
  let Lt := power_2d_d_plus_1 d
  let hν := 2 * h * Lt
  let hc := 2 * h + 2 * h * Lt + 2
  4 * bound_d_s_m_D0_h d n (2 * n) (factorial_power_bound_height_and_lattice_definitions_2 n (degree_bound_n_d_h n d hν)) hc * 3 ^ (d * h)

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

private theorem gaussian_sum_decomposition_height_and_lattice_definitions {K : Type} [Field K] (σ : K →+* ℂ) (τ : K →+* K) {n : ℕ}
    (c : Fin n → K) (E : Fin n → Fin n → ℤ) (x : Fin n → ℂ) :
    linear_combination_monomials_height_and_lattice_definitions
        (fun i : Fin (2 * n) => σ (if hi : (i : ℕ) < n then c ⟨i, hi⟩
          else τ (c ⟨i - n, by have := i.isLt; omega⟩)))
        (fun i : Fin (2 * n) => if hi : (i : ℕ) < n then E ⟨i, hi⟩
          else -E ⟨i - n, by have := i.isLt; omega⟩) x =
      ∑ s, (σ (c s) * monomial_product_height_and_lattice_definitions x (E s) + σ (τ (c s)) * monomial_product_height_and_lattice_definitions x (-E s)) := by
  rw [linear_combination_monomials_height_and_lattice_definitions, sum_pair_split]
  refine Finset.sum_congr rfl fun s _ => ?_
  have h1 : ¬ (n + (s : ℕ) < n) := by omega
  simp [h1, s.2]

private theorem natural_number_inequality_bound_height_and_lattice_definitions {N₀ L Lt q ρ ε W a r : ℕ} (hdm : 2 * L * a + r = N₀)
    (exponential_inverse_for_level_two : 2 * L * (q + 1) ≤ 2 * L * (a + 1 + W)) (m_ge_three : L * (W + 1) ≤ Lt * (W + 1))
    (h_lt_bound_2 : 1 ≤ Lt) (hρ : ρ + 1 ≤ L) (hε : ε ≤ 1) :
    2 * (L * q + ρ) + ε < N₀ + 2 * Lt * (W + 2) := by
  nlinarith

private theorem natural_number_inequality_upper_bound {N₀ L q ρ ε a r : ℕ} (hdm : 2 * L * a + r = N₀) (hr : r < 2 * L)
    (hm1 : 2 * L * (a + 1) ≤ 2 * L * q) : N₀ ≤ 2 * (L * q + ρ) + ε := by
  nlinarith

theorem exists_good_power {K : Type} [Field K] [NumberField K] (σ : K →+* ℂ)
    (τ : K →+* K) (hτ : ∀ x, σ (τ x) = starRingEnd ℂ (σ x)) (n h : ℕ) (α e : Fin n → K) (R : ℝ)
    (hα0 : ∀ s, α s ≠ 0) (log_height_bound : ∀ s, log_height_single_element (α s) ≤ h) (h_approx_main : ∀ s, log_height_single_element (e s) ≤ h)
    (hneg : ∃ m₁, (restricted_weighted_power_sum (fun s => σ (e s)) (fun s => σ (α s)) R m₁).re < 0) (N₀ : ℕ) :
    ∃ m, N₀ ≤ m ∧ m < N₀ + step_size_bound_exponential_and_computability_lemmas n (Module.finrank ℚ K) h ∧
      (restricted_weighted_power_sum (fun s => σ (e s)) (fun s => σ (α s)) R m).re ≤
        -(R ^ m) / denominator_bound_exponential_and_computability_lemmas n (Module.finrank ℚ K) h := by
  have intro_hyp_3 : torsion_order_bound_height_and_lattice_definitions := torsion_order_bound_in_number_fields
  have polynomial_evaluation_main_result : multiplicative_relation_lattice :=
    multiplicative_relation_implication_instance small_height_implies_root_of_unity_main height_product_formula_main height_axioms_height_and_lattice_definitions_2
  have h_fourth_intro : multiplicative_group_structure := multiplicative_group_structure_main
  have transfer_equiv : simultaneous_power_approximation := simultaneous_power_approximation_main
  have hMin : real_part_sign_dichotomy := sign_dichotomy_unconditional optimization_root_of_unity_existence matrix_diagonalization_identity_holds
    determinant_leading_coefficient_limit determinant_height_degree_bound_instance root_separation_bound_instance height_axioms_height_and_lattice_definitions_2
  have h_height_axiom : height_axioms_height_and_lattice_definitions_3 := height_axioms_height_and_lattice_definitions_2
  classical
  obtain ⟨L, l_pos, h_valuation_comap, h_last_component_24⟩ := intro_hyp_3 K
  set Lt := power_2d_d_plus_1 (Module.finrank ℚ K) with lt_definition
  set two_h_lt := 2 * h * Lt with double_h_lt
  set Hc := 2 * h + 2 * h * Lt + 2 with h_c_def_5
  set D₀ := factorial_power_bound_height_and_lattice_definitions_2 n (degree_bound_n_d_h n (Module.finrank ℚ K) two_h_lt) with d0_def
  set δ := bound_d_s_m_D0_h (Module.finrank ℚ K) n (2 * n) D₀ Hc with h_det_eq_7
  set k := 4 * n * 3 ^ (Module.finrank ℚ K * Hc) * δ + 1 with k_def
  set κ := 3 ^ (Module.finrank ℚ K * (n * coefficient_bound_n_k n k * two_h_lt + 1)) with kappa_def
  have h_sigma_ne_zero : ∀ s, σ (α s) ≠ 0 := fun s => (map_ne_zero σ).2 (hα0 s)
  have h_tau_ne_zero_2 : ∀ s, τ (α s) ≠ 0 := fun s => (map_ne_zero τ).2 (hα0 s)
  have h_cont_within : ∀ x : K, log_height_single_element (τ x) = log_height_single_element x := (h_height_axiom K).2.2.2.2.1 τ
  have height_bound_with_discriminant_height_and_lattice_definitions : ∀ x : K, 0 ≤ log_height_single_element x := (h_height_axiom K).2.2.1
  have h_reg_cond : (L : ℝ) ≤ Lt := by exact_mod_cast h_valuation_comap
  have h_scaled_bound_8 : (0 : ℝ) ≤ h := Nat.cast_nonneg _
  obtain ⟨μ, hμ⟩ : ∃ μ : Fin n → K, μ = fun s => α s * (τ (α s))⁻¹ := ⟨_, rfl⟩
  obtain ⟨ν, hν⟩ : ∃ ν : Fin n → K, ν = fun s => μ s ^ L := ⟨_, rfl⟩
  have hμs : ∀ s, μ s = α s * (τ (α s))⁻¹ := fun s => by rw [hμ]
  have hνs : ∀ s, ν s = μ s ^ L := fun s => by rw [hν]
  have hμ0 : ∀ s, μ s ≠ 0 := fun s => by
    rw [hμs]; exact mul_ne_zero (hα0 s) (inv_ne_zero (h_tau_ne_zero_2 s))
  have h_nonneg_8 : ∀ s, ν s ≠ 0 := fun s => by rw [hνs]; exact pow_ne_zero _ (hμ0 s)
  have sigma_mu_eq : ∀ s, σ (μ s) = σ (α s) / starRingEnd ℂ (σ (α s)) := fun s => by
    rw [hμs, map_mul, map_inv₀, hτ, div_eq_mul_inv]
  have h_sigma_norm_eq_one : ∀ s, ‖σ (μ s)‖ = 1 := fun s => by
    rw [sigma_mu_eq, norm_div, Complex.norm_conj, div_self (norm_ne_zero_iff.2 (h_sigma_ne_zero s))]
  have hsq : ∀ s, ‖σ (α s)‖ = R → σ (α s) ^ 2 = (R : ℂ) ^ 2 * σ (μ s) := fun s hs => by
    have hc : starRingEnd ℂ (σ (α s)) ≠ 0 := (map_ne_zero _).2 (h_sigma_ne_zero s)
    have hm : σ (α s) * starRingEnd ℂ (σ (α s)) = (R : ℂ) ^ 2 := by
      rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, hs]; push_cast; ring
    rw [sigma_mu_eq, ← hm]
    field_simp
  have obtain_component_3 : ∀ s, log_height_single_element (μ s) ≤ 2 * h := fun s => by
    have h1 := height_submultiplicative_exponential_and_computability_lemmas (α s) (τ (α s))⁻¹
    rw [height_inverse_eq_exponential_and_computability_lemmas, h_cont_within] at h1
    have := log_height_bound s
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
  have h_entry_bound_2 : ∀ j i, |E j i| ≤ (D₀ : ℤ) := fun j i => by
    rw [hE]; dsimp only
    split_ifs
    · exact h_cross_term _ _
    · simp
  obtain ⟨m₁, hm₁⟩ := hneg
  obtain ⟨ε, t₁, hε, rfl⟩ : ∃ ε t, ε < 2 ∧ m₁ = 2 * t + ε :=
    ⟨m₁ % 2, m₁ / 2, Nat.mod_lt _ two_pos, (Nat.div_add_mod m₁ 2).symm⟩
  obtain ⟨ρ, q₁, hρ, rfl⟩ : ∃ ρ q, ρ < L ∧ t₁ = L * q + ρ :=
    ⟨t₁ % L, t₁ / L, Nat.mod_lt _ l_pos, (Nat.div_add_mod t₁ L).symm⟩
  obtain ⟨c, hc⟩ : ∃ c : Fin n → K,
      c = fun s => if ‖σ (α s)‖ = R then e s * α s ^ ε * μ s ^ ρ else 0 := ⟨_, rfl⟩
  have h_v_le_sub : ∀ q, restricted_weighted_power_sum (fun s => σ (e s)) (fun s => σ (α s)) R (2 * (L * q + ρ) + ε) =
      ((R : ℂ) ^ 2) ^ (L * q + ρ) * ∑ s, σ (c s) * σ (ν s) ^ q := by
    intro q
    rw [restricted_weighted_power_sum, Finset.sum_filter, Finset.mul_sum]
    refine Finset.sum_congr rfl fun s _ => ?_
    rw [hc]
    by_cases hs : ‖σ (α s)‖ = R
    · simp only [hs, ↓reduceIte, map_mul, map_pow, hνs]
      rw [pow_add (σ (α s)), pow_mul (σ (α s)), hsq s hs, mul_pow, pow_add (σ (μ s)),
        pow_mul (σ (μ s))]
      ring
    · simp [hs]
  have r_expression : ∀ q, (restricted_weighted_power_sum (fun s => σ (e s)) (fun s => σ (α s)) R (2 * (L * q + ρ) + ε)).re =
      (R ^ 2) ^ (L * q + ρ) * (∑ s, σ (c s) * σ (ν s) ^ q).re := fun q => by
    rw [h_v_le_sub]
    have h1 : ((R : ℂ) ^ 2) ^ (L * q + ρ) = (((R ^ 2) ^ (L * q + ρ) : ℝ) : ℂ) := by push_cast; ring
    rw [h1, Complex.re_ofReal_mul]
  have one_le_h : (∑ s, σ (c s) * σ (ν s) ^ q₁).re < 0 := by
    have h1 := hm₁
    rw [r_expression] at h1
    by_contra hcon
    push Not at hcon
    exact absurd h1 (not_lt.2 (mul_nonneg (pow_nonneg (sq_nonneg R) _) hcon))
  have hR : R ≠ 0 := by
    rintro rfl
    have h1 := hm₁
    rw [restricted_weighted_power_sum, Finset.filter_false_of_mem (fun s _ => norm_ne_zero_iff.2 (h_sigma_ne_zero s)),
      Finset.sum_empty] at h1
    simp at h1
  have valuation_compat : 0 < R ^ 2 := lt_of_le_of_ne (sq_nonneg R) (Ne.symm (pow_ne_zero 2 hR))
  have hch : ∀ s, log_height_single_element (c s) ≤ (Hc : ℝ) := fun s => by
    have h_rho : (ρ : ℝ) ≤ L := by exact_mod_cast hρ.le
    have epsilon_minus_one_mem : (ε : ℝ) ≤ 1 := by exact_mod_cast Nat.lt_succ_iff.1 hε
    rw [hc, h_c_def_5]; dsimp only
    split_ifs
    · have h1 := height_submultiplicative_exponential_and_computability_lemmas (e s * α s ^ ε) (μ s ^ ρ)
      have h2 := height_submultiplicative_exponential_and_computability_lemmas (e s) (α s ^ ε)
      rw [height_natural_power] at h1 h2
      have h3 := obtain_component_3 s
      have h4 := h_approx_main s
      have h5 := log_height_bound s
      have reduction_coordinate_height_dichotomy := height_bound_with_discriminant_height_and_lattice_definitions (α s)
      push_cast
      nlinarith [mul_le_mul_of_nonneg_left h3 (Nat.cast_nonneg ρ : (0 : ℝ) ≤ ρ),
        mul_le_mul_of_nonneg_right epsilon_minus_one_mem reduction_coordinate_height_dichotomy,
        mul_le_mul_of_nonneg_right (h_rho.trans h_reg_cond) (by positivity : (0 : ℝ) ≤ 2 * h)]
    · rw [height_zero_exponential_and_computability_lemmas]; positivity
  have norm_c_eq : ∀ s, ‖σ (c s)‖ ≤ (3 : ℝ) ^ (Module.finrank ℚ K * Hc) := fun s => by
    refine ((h_height_axiom K).2.2.2.2.2 σ (c s)).trans ?_
    refine (Real.exp_le_exp.2 ?_).trans (exp_le_three_pow_exponential_and_computability_lemmas (Module.finrank ℚ K * Hc))
    have moller_character_formula : (0 : ℝ) ≤ Module.finrank ℚ K := Nat.cast_nonneg _
    push_cast
    exact mul_le_mul_of_nonneg_left (hch s) moller_character_formula
  obtain ⟨cc, hcc⟩ : ∃ cc : Fin (2 * n) → K, cc = fun (i : Fin (2 * n)) =>
      if hi : (i : ℕ) < n then c ⟨i, hi⟩ else τ (c ⟨i - n, by have := i.isLt; omega⟩) :=
    ⟨_, rfl⟩
  obtain ⟨partial_diag_product, hee⟩ : ∃ partial_diag_product : Fin (2 * n) → Fin n → ℤ, partial_diag_product = fun (i : Fin (2 * n)) =>
      if hi : (i : ℕ) < n then E ⟨i, hi⟩ else -E ⟨i - n, by have := i.isLt; omega⟩ :=
    ⟨_, rfl⟩
  have h_lift_preserves_pair : ∀ x : Fin n → ℂ, all_unit_modulus x → linear_combination_monomials_height_and_lattice_definitions (fun i => σ (cc i)) partial_diag_product x =
      ((2 * ∑ s, (σ (c s) * monomial_product_height_and_lattice_definitions x (E s)).re : ℝ) : ℂ) := fun x hx => by
    have h1 := gaussian_sum_decomposition_height_and_lattice_definitions σ τ c E x
    simp_rw [hτ] at h1
    rw [hcc, hee]
    exact h1.trans (hermitian_form_real_part _ E hx)
  have h_partial_diag_bound : ∀ i j, |partial_diag_product i j| ≤ (D₀ : ℤ) := by
    intro i j
    rw [hee]; dsimp only
    split_ifs
    · exact h_entry_bound_2 _ _
    · rw [Pi.neg_apply, abs_neg]; exact h_entry_bound_2 _ _
  have h_height_bound_46 : ∀ i, log_height_single_element (cc i) ≤ (Hc : ℝ) := by
    intro i
    rw [hcc]; dsimp only
    split_ifs
    · exact hch _
    · rw [h_cont_within]; exact hch _
  have h_g_exists_2 : ∀ q : ℕ, ∑ s, (σ (c s) * monomial_product_height_and_lattice_definitions (fun i => y' i ^ q) (E s)).re =
      (∑ s, σ (c s) * σ (ν s) ^ q).re := fun q => by
    rw [Complex.re_sum]
    exact Finset.sum_congr rfl fun s _ => by rw [multivariable_exponential_power, ← h_sigma_nu_image]
  rcases hMin K σ n (2 * n) D₀ Hc cc partial_diag_product h_partial_diag_bound h_height_bound_46
      (fun x hx => by rw [h_lift_preserves_pair x hx, Complex.ofReal_im]) with hpos | ⟨xs, hxs, xs_existence⟩
  · exfalso
    have h1 := hpos _ (power_preserves_unit_circle h_unit_modulus q₁)
    rw [h_lift_preserves_pair _ (power_preserves_unit_circle h_unit_modulus q₁), Complex.ofReal_re, h_g_exists_2] at h1
    linarith
  have hxs' : 2 * (∑ s, σ (c s) * monomial_product_height_and_lattice_definitions xs (E s)).re ≤ -1 / (δ : ℝ) := by
    have h1 := xs_existence
    rw [h_lift_preserves_pair xs hxs, Complex.ofReal_re, ← Complex.re_sum] at h1
    exact h1
  have hz : all_unit_modulus (fun j => monomial_product_height_and_lattice_definitions xs (E j)) := fun j => multivariable_exponential_unit_norm hxs _
  have h_monomial_height_eq : ∀ c' : Fin n → ℤ, monomial_product_height_and_lattice_definitions (fun j => σ (ν j)) c' = 1 →
      monomial_product_height_and_lattice_definitions (fun j => monomial_product_height_and_lattice_definitions xs (E j)) c' = 1 := by
    intro c' hc'
    have hres : all_unit_modulus (fun i : Fin alternating_dot_product => xs (Fin.castLE hsn i)) := fun i => hxs _
    have h1 := h_aeval_sum_zero _ hres c' hc'
    simpa only [h_monotone_3] using h1
  have liouville_ineq : ∀ c' : Fin n → ℤ, (∀ j, |c' j| ≤ coefficient_bound_n_k n k) →
      monomial_product_height_and_lattice_definitions (fun j => σ (ν j)) c' ≠ 1 →
      1 / (κ : ℝ) ≤ ‖monomial_product_height_and_lattice_definitions (fun j => σ (ν j)) c' - 1‖ := by
    intro c' c_norm_bound kernel_nonzero
    rw [hmono] at kernel_nonzero ⊢
    have hw1 : ∏ j, ν j ^ c' j ≠ 1 := fun h1 => kernel_nonzero (by rw [h1, map_one])
    have linear_map_diff : log_height_single_element (∏ j, ν j ^ c' j) ≤ ((n * coefficient_bound_n_k n k * two_h_lt : ℕ) : ℝ) := by
      refine ((h_height_axiom K).2.1 (Fin n) Finset.univ (fun j => ν j ^ c' j)).trans ?_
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
  have transition_matrix_existence : 0 < k := by rw [k_def]; exact Nat.succ_pos _
  have h_nonneg_expression : 0 < κ := by rw [kappa_def]; positivity
  obtain ⟨q, integral_valued_implies_bounded_denominator, norm_inv_two_rat_le_one, hqz⟩ := transfer_equiv n (fun j => σ (ν j)) (fun j => monomial_product_height_and_lattice_definitions xs (E j))
    all_unit_modulus_2 hz h_monomial_height_eq k κ transition_matrix_existence h_nonneg_expression liouville_ineq (N₀ / (2 * L) + 1)
  have h_approx_bound_6 : ‖(∑ s, σ (c s) * σ (ν s) ^ q) - ∑ s, σ (c s) * monomial_product_height_and_lattice_definitions xs (E s)‖ ≤
      n * (3 : ℝ) ^ (Module.finrank ℚ K * Hc) * (1 / k) := by
    rw [← Finset.sum_sub_distrib]
    refine (norm_sum_le _ _).trans ?_
    calc ∑ s, ‖σ (c s) * σ (ν s) ^ q - σ (c s) * monomial_product_height_and_lattice_definitions xs (E s)‖
        ≤ ∑ _s : Fin n, (3 : ℝ) ^ (Module.finrank ℚ K * Hc) * (1 / k) := by
          refine Finset.sum_le_sum fun s _ => ?_
          rw [← mul_sub, norm_mul]
          exact mul_le_mul (norm_c_eq s) (hqz s).le (norm_nonneg _) (by positivity)
      _ = n * (3 : ℝ) ^ (Module.finrank ℚ K * Hc) * (1 / k) := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; ring
  have hasFDeriv_re_of_hasDerivAt := (Complex.re_le_norm _).trans h_approx_bound_6
  rw [Complex.sub_re] at hasFDeriv_re_of_hasDerivAt
  have h_delta_nonneg_2 : (0 : ℝ) < δ := by
    rw [h_det_eq_7]; unfold bound_d_s_m_D0_h; positivity
  have v_le_bound_expr : 2 * (n * (3 : ℝ) ^ (Module.finrank ℚ K * Hc) * (1 / k)) ≤ 1 / (2 * δ) := by
    have h_k_le_d : (k : ℝ) = 4 * n * 3 ^ (Module.finrank ℚ K * Hc) * δ + 1 := by
      rw [k_def]; push_cast; ring
    rw [h_k_le_d]
    have hA : (0 : ℝ) ≤ 4 * n * 3 ^ (Module.finrank ℚ K * Hc) := by positivity
    have hpos : (0 : ℝ) < 4 * n * 3 ^ (Module.finrank ℚ K * Hc) * δ + 1 := by positivity
    have h1 : 2 * (n * (3 : ℝ) ^ (Module.finrank ℚ K * Hc) *
        (1 / (4 * n * 3 ^ (Module.finrank ℚ K * Hc) * δ + 1))) =
        2 * n * 3 ^ (Module.finrank ℚ K * Hc) /
          (4 * n * 3 ^ (Module.finrank ℚ K * Hc) * δ + 1) := by
      ring
    rw [h1, div_le_div_iff₀ hpos (by positivity)]
    nlinarith
  have h_bounded_scaling_eq : (∑ s, σ (c s) * σ (ν s) ^ q).re ≤ -((1 / (δ : ℝ)) / 4) := by
    have h1 : 2 * (∑ s, σ (c s) * σ (ν s) ^ q).re ≤
        2 * (∑ s, σ (c s) * monomial_product_height_and_lattice_definitions xs (E s)).re +
          2 * (n * (3 : ℝ) ^ (Module.finrank ℚ K * Hc) * (1 / k)) := by linarith
    have h3 := hxs'
    have h5 : -1 / (δ : ℝ) = -(1 / δ) := by ring
    rw [h5] at h3
    have reduction_coordinate_height_dichotomy : (1 : ℝ) / (2 * δ) = (1 / δ) / 2 := by ring
    linarith
  obtain ⟨s₀, hs₀⟩ : ∃ s, ‖σ (α s)‖ = R := by
    by_contra hcon
    push Not at hcon
    have h1 := hm₁
    rw [restricted_weighted_power_sum, Finset.filter_false_of_mem (fun s _ => hcon s), Finset.sum_empty] at h1
    simp at h1
  have valuation_compat_expansion : R ≤ (3 : ℝ) ^ (Module.finrank ℚ K * h) := by
    rw [← hs₀]
    refine ((h_height_axiom K).2.2.2.2.2 σ (α s₀)).trans ?_
    refine (Real.exp_le_exp.2 ?_).trans (exp_le_three_pow_exponential_and_computability_lemmas (Module.finrank ℚ K * h))
    push_cast
    exact mul_le_mul_of_nonneg_left (log_height_bound s₀) (Nat.cast_nonneg _)
  have h_pow_lower_bound : (1 : ℝ) ≤ (3 : ℝ) ^ (Module.finrank ℚ K * h) := one_le_pow₀ (by norm_num)
  have radius_bound : R ^ ε ≤ (3 : ℝ) ^ (Module.finrank ℚ K * h) := by
    interval_cases ε
    · simpa using h_pow_lower_bound
    · simpa using valuation_compat_expansion
  have h_power_ineq_3 : denominator_bound_exponential_and_computability_lemmas n (Module.finrank ℚ K) h =
      4 * δ * 3 ^ (Module.finrank ℚ K * h) := by
    rw [h_det_eq_7, d0_def, h_c_def_5, double_h_lt, lt_definition]
    simp only [denominator_bound_exponential_and_computability_lemmas]
  have h_integral : (denominator_bound_exponential_and_computability_lemmas n (Module.finrank ℚ K) h : ℝ) =
      4 * δ * (3 : ℝ) ^ (Module.finrank ℚ K * h) := by
    rw [h_power_ineq_3]; push_cast; ring
  have hW : step_size_bound_exponential_and_computability_lemmas n (Module.finrank ℚ K) h = 2 * Lt * (exponential_bound_n_k_kappa n k κ + 2) := by
    rw [kappa_def, k_def, h_det_eq_7, d0_def, h_c_def_5, double_h_lt, lt_definition]
    simp only [step_size_bound_exponential_and_computability_lemmas]
  have hP : 0 < 2 * L := by omega
  have hdm := Nat.div_add_mod N₀ (2 * L)
  have infimum_related_value := Nat.mod_lt N₀ hP
  have hm1 := Nat.mul_le_mul_left (2 * L) integral_valued_implies_bounded_denominator
  have h_valuation_le : q + 1 ≤ N₀ / (2 * L) + 1 + exponential_bound_n_k_kappa n k κ := norm_inv_two_rat_le_one
  have exponential_inverse_for_level_two := Nat.mul_le_mul_left (2 * L) h_valuation_le
  have m_ge_three := Nat.mul_le_mul_right (exponential_bound_n_k_kappa n k κ + 1) h_valuation_comap
  have h_lt_bound_2 : 1 ≤ Lt := le_trans l_pos h_valuation_comap
  refine ⟨2 * (L * q + ρ) + ε, ?_, ?_, ?_⟩
  · exact natural_number_inequality_upper_bound hdm infimum_related_value hm1
  · rw [hW]
    exact natural_number_inequality_bound_height_and_lattice_definitions hdm exponential_inverse_for_level_two m_ge_three h_lt_bound_2 hρ (Nat.lt_succ_iff.1 hε)
  · have h_pow_bound_4 : 0 < (R ^ 2) ^ (L * q + ρ) := pow_pos valuation_compat _
    have hb := mul_le_mul_of_nonneg_left radius_bound
      (mul_nonneg h_pow_bound_4.le (mul_pos (by norm_num : (0 : ℝ) < 4) h_delta_nonneg_2).le)
    rw [r_expression]
    calc (R ^ 2) ^ (L * q + ρ) * (∑ s, σ (c s) * σ (ν s) ^ q).re
        ≤ (R ^ 2) ^ (L * q + ρ) * -((1 / (δ : ℝ)) / 4) :=
          mul_le_mul_of_nonneg_left h_bounded_scaling_eq h_pow_bound_4.le
      _ = -((R ^ 2) ^ (L * q + ρ) / (4 * δ)) := by ring
      _ ≤ -((R ^ 2) ^ (L * q + ρ) * R ^ ε / (4 * δ * 3 ^ (Module.finrank ℚ K * h))) := by
          rw [neg_le_neg_iff, div_le_div_iff₀ (mul_pos (mul_pos (by norm_num : (0 : ℝ) < 4) h_delta_nonneg_2)
            (pow_pos (by norm_num : (0 : ℝ) < 3) _)) (mul_pos (by norm_num : (0 : ℝ) < 4) h_delta_nonneg_2)]
          nlinarith
      _ = -(R ^ (2 * (L * q + ρ) + ε)) / denominator_bound_exponential_and_computability_lemmas n (Module.finrank ℚ K) h := by
          rw [h_integral, pow_add, pow_mul]; ring

end bounded_height_framework.diophantine_approximation_bounds_2.matrix_rank_height_property
