import Mathlib
import Proofs.holomorphic_domain_equivalence
set_option autoImplicit false
noncomputable section
namespace almost_complex_lattice_automorphic.matrix_determinant_diophantine_approximation
open Matrix Complex
open W hiding exists_good_decomposition_basis_existence_decomposition all_decomposable bounded_element_approximation parametric_transfer_property bounded_element_norm_inequality step_5_property morphism_data_spectral_diophantine_framework existence_of_galois_span_family dimension_bound_statement linear_independence_span_bound transfer_property_matrix_determinant_diophantine_approximation extension_rank_statement main_hypothesis_bundle_patching_and_fixed_points algebraic_closure derivation_galois_valuation_integrality projections_sum_norm_bound norm_lower_bound_polynomial_coefficients jet_extension_local
open matrix_entrywise_analytic_complex_structure_analytic_matrices (shift_le_out integer_cast_bound_at_level uniformly_expressible_family inner_product_of_Z_up proj_second_component)
open MeasureTheory Metric

theorem kernel_pos_def (D : data_bundle_almost_complex_lattice_automorphic) {x : vec_2 D.n ℝ} (hx : x ∈ D.X) : (D.real_quadratic_operator x).PosDef := by
  have h1 : x ∈ special_mu_set D.L := connectedComponentIn_subset (special_mu_set D.L) D.y₀ hx
  simp only [special_mu_set, Set.mem_ofPred_eq] at h1
  exact h1.2

theorem bilinear_form_nonneg_matrix_determinant_diophantine_approximation (D : data_bundle_almost_complex_lattice_automorphic) {x : vec_2 D.n ℝ} (hx : x ∈ D.X) (v : vec_2 D.n ℝ) : 0 ≤ evaluation_norm_bound D x v := by
  have h := (kernel_pos_def D hx).posSemidef.dotProduct_mulVec_nonneg v
  simpa [evaluation_norm_bound] using h

theorem bilinear_form_neg_symm (D : data_bundle_almost_complex_lattice_automorphic) (y v : vec_2 D.n ℝ) : evaluation_norm_bound D y (-v) = evaluation_norm_bound D y v := by
  simp [evaluation_norm_bound, Matrix.mulVec_neg]

theorem bilinear_form_scalar_kernel (D : data_bundle_almost_complex_lattice_automorphic) (y v : vec_2 D.n ℝ) (l : ℝ) : v ⬝ᵥ (l • D.real_quadratic_operator y) *ᵥ v = l * evaluation_norm_bound D y v := by
  have e : (l • D.real_quadratic_operator y) *ᵥ v = l • (D.real_quadratic_operator y *ᵥ v) := by
    ext i; simp [Matrix.mulVec, dotProduct, Finset.mul_sum, mul_assoc]
  rw [e, dotProduct_smul, smul_eq_mul, evaluation_norm_bound]

theorem packing_bound_nearby_points (n_param_2 : packing_bound) (D : data_bundle_almost_complex_lattice_automorphic) {x : vec_2 D.n ℝ} (hx : x ∈ D.X) (c₀ : ℕ)
    (hcomp : ∀ y ∈ D.X, ∀ v, evaluation_norm_bound D y v ≤ (1 + √(coercion_difference D x y)) ^ c₀ * evaluation_norm_bound D x v)
    {δ r A : ℝ} (hδ : 0 < δ) (hr : 0 ≤ r) (hA : 1 ≤ A) (r_le_a_prime : (1 + √r) ^ c₀ * r / δ ≤ A)
    (s : Finset (vec_2 D.n ℝ)) (hs : ∀ y ∈ s, y ∈ D.X ∧ ∀ y' ∈ s, y ≠ y' → δ ≤ coercion_difference D y y') :
    ((s.filter (fun y => coercion_difference D x y ≤ r)).card : ℝ) ≤ (3 * A) ^ D.n := by
  set l : ℝ := (1 + √r) ^ c₀ / δ with hl
  have h_last_bound_4 : 0 < l := by rw [hl]; positivity
  set s' := (s.filter (fun y => coercion_difference D x y ≤ r)).image (fun y => y - x) with hs'
  have hcard : s'.card = (s.filter (fun y => coercion_difference D x y ≤ r)).card :=
    Finset.card_image_of_injective _ sub_left_injective
  have hP : (s'.card : ℝ) ≤ (2 * √(l * r) + 1) ^ D.n := by
    apply n_param_2 D.n (l • D.real_quadratic_operator x) (√(l * r)) s' ((kernel_pos_def D hx).smul h_last_bound_4) (Real.sqrt_nonneg _)
    intro v boolean_component_weight
    simp only [hs', Finset.mem_image, Finset.mem_filter] at boolean_component_weight
    obtain ⟨y, ⟨hy, hyr⟩, rfl⟩ := boolean_component_weight
    constructor
    · rw [bilinear_form_scalar_kernel, Real.sq_sqrt (mul_nonneg h_last_bound_4.le hr)]
      exact mul_le_mul_of_nonneg_left hyr h_last_bound_4.le
    · intro w hw hvw
      simp only [hs', Finset.mem_image, Finset.mem_filter] at hw
      obtain ⟨y', ⟨hy', h_cast_eq_2⟩, rfl⟩ := hw
      have kernel_nonzero : y ≠ y' := fun h => hvw (by rw [h])
      have hsep : δ ≤ coercion_difference D y y' := (hs y hy).2 y' hy' kernel_nonzero
      have h_dist := (hs y hy).1
      have hc := hcomp y h_dist (y' - y)
      have hsub : y - x - (y' - x) = -(y' - y) := by abel
      rw [hsub, bilinear_form_scalar_kernel, bilinear_form_neg_symm]
      have hmono : (1 + √(coercion_difference D x y)) ^ c₀ ≤ (1 + √r) ^ c₀ := by
        apply pow_le_pow_left₀ (by positivity)
        have := Real.sqrt_le_sqrt hyr
        linarith
      have quadratic_form_real_part_nonnegativity := bilinear_form_nonneg_matrix_determinant_diophantine_approximation D hx (y' - y)
      rw [hl, div_mul_eq_mul_div, le_div_iff₀ hδ, one_mul]
      calc δ ≤ evaluation_norm_bound D y (y' - y) := hsep
        _ ≤ (1 + √(coercion_difference D x y)) ^ c₀ * evaluation_norm_bound D x (y' - y) := hc
        _ ≤ (1 + √r) ^ c₀ * evaluation_norm_bound D x (y' - y) := mul_le_mul_of_nonneg_right hmono quadratic_form_real_part_nonnegativity
  rw [← hcard]
  refine hP.trans ?_
  apply pow_le_pow_left₀ (by positivity)
  have h1 : l * r ≤ A := by
    rw [hl]
    calc (1 + √r) ^ c₀ / δ * r = (1 + √r) ^ c₀ * r / δ := by ring
      _ ≤ A := r_le_a_prime
  have h2 : √(l * r) ≤ A := by
    calc √(l * r) ≤ √(A ^ 2) := Real.sqrt_le_sqrt (by nlinarith)
      _ = A := Real.sqrt_sq (by linarith)
  linarith

theorem binomial_coefficient_bound_matrix_determinant_diophantine_approximation (m q : ℕ) {u : ℝ} (hu : 0 ≤ u) : (m.choose q : ℝ) * u ^ q ≤ (1 + u) ^ m := by
  by_cases hq : q ≤ m
  · rw [add_comm, add_pow]
    have hmem : q ∈ Finset.range (m + 1) := Finset.mem_range.2 (by omega)
    have h := Finset.single_le_sum (f := fun i => u ^ i * 1 ^ (m - i) * (m.choose i : ℝ))
      (fun i _ => by positivity) hmem
    calc (m.choose q : ℝ) * u ^ q = u ^ q * 1 ^ (m - q) * (m.choose q : ℝ) := by rw [one_pow, mul_one, mul_comm]
      _ ≤ _ := h
  · rw [Nat.choose_eq_zero_of_lt (by omega)]
    simp only [Nat.cast_zero, zero_mul]
    positivity

theorem polynomial_growth_bound_matrix_determinant_diophantine_approximation (q c₀ k j : ℕ) (hc₀ : 0 < c₀) (hk : 8 * q ≤ k) (truncated_lemma : 8 ≤ k) :
    ((j : ℝ) + 1) ^ q ≤ 2 ^ (q + 1) * (8 * (c₀ : ℝ)) ^ q * (q.factorial : ℝ) *
      (1 + (j : ℝ) / ((k : ℝ) * c₀)) ^ (k / 4) := by
  set m := k / 4 with hm
  set u : ℝ := (j : ℝ) / ((k : ℝ) * c₀) with hu
  have h_k_pos : (0 : ℝ) < k := by exact_mod_cast (by omega : 0 < k)
  have h_c0_pos : (0 : ℝ) < c₀ := by exact_mod_cast hc₀
  have hu0 : 0 ≤ u := by rw [hu]; positivity
  have z_sub_x_ne_zero : k ≤ 8 * (m + 1 - q) := by omega
  have k_le_m_bound : (k : ℝ) ≤ 8 * ((m + 1 - q : ℕ) : ℝ) := by exact_mod_cast z_sub_x_ne_zero
  have hch := Nat.pow_le_choose (α := ℝ) q m
  have hfac : (0 : ℝ) < q.factorial := by exact_mod_cast Nat.factorial_pos q
  rw [div_le_iff₀ hfac] at hch
  have nat_degree_le_k : (k : ℝ) ^ q ≤ 8 ^ q * ((m.choose q : ℝ) * q.factorial) := by
    have h1 : (k : ℝ) ^ q ≤ (8 * ((m + 1 - q : ℕ) : ℝ)) ^ q := pow_le_pow_left₀ h_k_pos.le k_le_m_bound q
    calc (k : ℝ) ^ q ≤ (8 * ((m + 1 - q : ℕ) : ℝ)) ^ q := h1
      _ = 8 ^ q * ((m + 1 - q : ℕ) : ℝ) ^ q := by rw [mul_pow]
      _ ≤ 8 ^ q * ((m.choose q : ℝ) * q.factorial) := by gcongr
  have h_binomial_expansion := binomial_coefficient_bound_matrix_determinant_diophantine_approximation m q hu0
  have house_one_le_one_house_function_and_theta_polynomials : 1 ≤ (1 + u) ^ m := one_le_pow₀ (by linarith)
  have h_j_in_q : (j : ℝ) ^ q = ((k : ℝ) * c₀) ^ q * u ^ q := by
    rw [hu, ← mul_pow]
    congr 1
    field_simp
  have hK0 : (j : ℝ) ^ q ≤ (8 * (c₀ : ℝ)) ^ q * q.factorial * (1 + u) ^ m := by
    rw [h_j_in_q]
    calc ((k : ℝ) * c₀) ^ q * u ^ q = (k : ℝ) ^ q * ((c₀ : ℝ) ^ q * u ^ q) := by ring
      _ ≤ (8 ^ q * ((m.choose q : ℝ) * q.factorial)) * ((c₀ : ℝ) ^ q * u ^ q) :=
          mul_le_mul_of_nonneg_right nat_degree_le_k (by positivity)
      _ = (8 * (c₀ : ℝ)) ^ q * q.factorial * ((m.choose q : ℝ) * u ^ q) := by ring
      _ ≤ (8 * (c₀ : ℝ)) ^ q * q.factorial * (1 + u) ^ m :=
          mul_le_mul_of_nonneg_left h_binomial_expansion (by positivity)
  have hj2 : ((j : ℝ) + 1) ^ q ≤ 2 ^ q * (1 + (j : ℝ) ^ q) := by
    rcases Nat.eq_zero_or_pos j with h | h
    · subst h
      have h0 : (0 : ℝ) ≤ (0 : ℝ) ^ q := by positivity
      have h2 : (1 : ℝ) ≤ 2 ^ q := one_le_pow₀ (by norm_num)
      simp only [Nat.cast_zero, zero_add, one_pow]
      nlinarith
    · have hj1 : (1 : ℝ) ≤ j := by exact_mod_cast h
      calc ((j : ℝ) + 1) ^ q ≤ (2 * (j : ℝ)) ^ q := pow_le_pow_left₀ (by positivity) (by linarith) q
        _ = 2 ^ q * (j : ℝ) ^ q := by ring
        _ ≤ 2 ^ q * (1 + (j : ℝ) ^ q) := by
          have : (0:ℝ) ≤ 2 ^ q := by positivity
          nlinarith
  have hK1 : (1 : ℝ) ≤ (8 * (c₀ : ℝ)) ^ q * q.factorial := by
    have hc1 : (1 : ℝ) ≤ c₀ := by exact_mod_cast hc₀
    have a : (1 : ℝ) ≤ (8 * (c₀ : ℝ)) ^ q := one_le_pow₀ (by linarith)
    have b : (1 : ℝ) ≤ q.factorial := by exact_mod_cast Nat.one_le_iff_ne_zero.2 (Nat.factorial_ne_zero q)
    nlinarith
  have hX : 0 ≤ (1 + u) ^ m := by positivity
  have h_two_q_le_exp : (0 : ℝ) ≤ 2 ^ q := by positivity
  have h3 : (1 + u) ^ m ≤ (8 * (c₀ : ℝ)) ^ q * q.factorial * (1 + u) ^ m := by nlinarith
  have h4 : ((j : ℝ) + 1) ^ q ≤ 2 ^ q * ((1 + u) ^ m + (8 * (c₀ : ℝ)) ^ q * q.factorial * (1 + u) ^ m) :=
    hj2.trans (mul_le_mul_of_nonneg_left (by linarith) h_two_q_le_exp)
  have h5 := mul_le_mul_of_nonneg_left h3 h_two_q_le_exp
  rw [pow_succ]
  nlinarith

theorem sum_inverse_square_bound_matrix_determinant_diophantine_approximation (S : Finset ℕ) : ∑ j ∈ S, 1 / ((j : ℝ) + 1) ^ 2 ≤ 2 := by
  obtain ⟨N, hN⟩ : ∃ N, S ⊆ Finset.range N :=
    ⟨S.sup id + 1, fun j hj => Finset.mem_range.2 (Nat.lt_succ_of_le (Finset.le_sup (f := id) hj))⟩
  have hS : S.image (fun j : ℕ => j + 1) ⊆ Finset.Ioo 0 (N + 1) := by
    intro i hi
    simp only [Finset.mem_image] at hi
    obtain ⟨j, hj, rfl⟩ := hi
    have := Finset.mem_range.1 (hN hj)
    simp only [Finset.mem_Ioo]
    omega
  have hsum := sum_Ioo_inv_sq_le (α := ℝ) 0 (N + 1)
  have e2 : (2 : ℝ) / (((0 : ℕ) : ℝ) + 1) = 2 := by norm_num
  calc ∑ j ∈ S, 1 / ((j : ℝ) + 1) ^ 2 = ∑ i ∈ S.image (fun j : ℕ => j + 1), ((i : ℝ) ^ 2)⁻¹ := by
        rw [Finset.sum_image (fun a _ b _ h => Nat.add_right_cancel h)]
        refine Finset.sum_congr rfl (fun j _ => ?_)
        rw [one_div]
        push_cast
        ring
    _ ≤ ∑ i ∈ Finset.Ioo 0 (N + 1), ((i : ℝ) ^ 2)⁻¹ :=
        Finset.sum_le_sum_of_subset_of_nonneg hS (fun _ _ _ => by positivity)
    _ ≤ 2 := by linarith

def decay_factor_matrix_determinant_diophantine_approximation (k c₀ m j : ℕ) : ℝ := 1 / (1 + (j : ℝ) / ((k : ℝ) * c₀)) ^ m

theorem covering_sum_bound (k_div_r_nonneg : domain_regular_axiom) (n_param_2 : packing_bound) (n c₀ c : ℕ) (hc₀ : 0 < c₀)
    (hN : ∀ D : data_bundle_almost_complex_lattice_automorphic, D.n ≤ n → ∀ x ∈ D.X, ∀ y ∈ D.X, 0 < t_pow_r_eq D x y ∧ t_pow_r_eq D x y * (1 + coercion_difference D y x / c₀) ≤ 1 ∧
      (∀ v, evaluation_norm_bound D x v ≤ (1 + √(coercion_difference D y x)) ^ c₀ * evaluation_norm_bound D y v))
    (hc1 : c₀ ≤ c) (norm_inv_two_complex_le_one : 8 * ((c₀ + 1) * n + 2) ≤ c) (hc3 : n ≤ c) (h_c_sq_bound : 8 ≤ c)
    (h_applied_10 : 2 * (2 ^ ((c₀ + 1) * n + 2 + 1) * (8 * (c₀ : ℝ)) ^ ((c₀ + 1) * n + 2) *
      ((((c₀ + 1) * n + 2).factorial : ℕ) : ℝ)) * ((3 : ℝ) * 3 ^ c₀) ^ n ≤ c) :
    ∀ D : data_bundle_almost_complex_lattice_automorphic, D.n ≤ n → ∀ (δ R : ℝ) (k : ℕ) (s : Finset (vec_2 D.n ℝ)), ∀ x ∈ D.X, 0 < δ → δ ≤ 1 → 0 ≤ R → c ≤ k →
      (∀ y ∈ s, y ∈ D.X ∧ R ≤ coercion_difference D x y ∧ ∀ y' ∈ s, y ≠ y' → δ ≤ coercion_difference D y y') →
        ∑ y ∈ s, √(t_pow_r_eq D x y ^ k) ≤ c * (1 + 1 / (k * δ)) ^ c / (1 + R / c) ^ (k / 4) := by
  intro D h_clearable_product δ R k s x hx hδ hδ1 hR h_pair_elim hs
  set q := (c₀ + 1) * n + 2 with hq
  set m := k / 4 with hm
  set K : ℝ := 2 ^ (q + 1) * (8 * (c₀ : ℝ)) ^ q * ((q.factorial : ℕ) : ℝ) with hK
  set mu_prime_at_base : ℝ := (3 : ℝ) * 3 ^ c₀ with h_e_eq_zero
  have deriv_integrability : 2 * K * mu_prime_at_base ^ n ≤ (c : ℝ) := h_applied_10
  have truncated_lemma : 8 ≤ k := by omega
  have nat_degree_le_k : 8 * q ≤ k := by omega
  have h_k_pos : (0 : ℝ) < k := by exact_mod_cast (by omega : 0 < k)
  have c0_pos : (0 : ℝ) < c₀ := by exact_mod_cast hc₀
  have hcc : (c₀ : ℝ) ≤ c := by exact_mod_cast hc1
  have h_basis_ext : (0 : ℝ) < c := by linarith
  set T : ℝ := 1 + 1 / (k * δ) with hT
  have analytic_approx_3 : 1 ≤ T := by
    have : 0 ≤ 1 / ((k : ℝ) * δ) := by positivity
    rw [hT]; linarith
  set b : ℝ := 1 + R / c with hb
  have hb1 : 1 ≤ b := by
    have : 0 ≤ R / (c : ℝ) := by positivity
    rw [hb]; linarith
  have corollary_Q : 0 < b := by linarith
  have h_convex_bound : ∀ y ∈ s, √(t_pow_r_eq D x y ^ k) ≤ 1 / b ^ m * (1 / (1 + coercion_difference D x y / c₀) ^ m) := by
    intro y hy
    obtain ⟨h_dist, r_eq_aeval_ratio, -⟩ := hs y hy
    obtain ⟨h_delta_bound_3, rho_cont_diff, -⟩ := hN D h_clearable_product x hx y h_dist
    have hsym : coercion_difference D y x = coercion_difference D x y := ((k_div_r_nonneg D y h_dist).2.2.1 x hx).2.2.1
    rw [hsym] at rho_cont_diff
    have h_dist_uniform_avg : 0 ≤ coercion_difference D x y := bilinear_form_nonneg_matrix_determinant_diophantine_approximation D hx _
    set a : ℝ := 1 + coercion_difference D x y / c₀ with ha
    have hba : b ≤ a := by
      rw [hb, ha]
      have : R / (c : ℝ) ≤ coercion_difference D x y / c₀ := by
        calc R / (c : ℝ) ≤ R / c₀ := by gcongr
          _ ≤ coercion_difference D x y / c₀ := by gcongr
      linarith
    have imaginary_part_inequality : 1 ≤ a := le_trans hb1 hba
    have ha0 : 0 < a := by linarith
    have house_pow_le_pow_house : (b ^ m * a ^ m) ^ 2 ≤ a ^ k := by
      calc (b ^ m * a ^ m) ^ 2 ≤ (a ^ m * a ^ m) ^ 2 := by gcongr
        _ = a ^ (4 * m) := by ring
        _ ≤ a ^ k := pow_le_pow_right₀ imaginary_part_inequality (by omega)
    have hP : 0 < (b ^ m * a ^ m) ^ 2 := by positivity
    have hrk : t_pow_r_eq D x y ^ k ≤ 1 / (b ^ m * a ^ m) ^ 2 := by
      rw [le_div_iff₀ hP]
      calc t_pow_r_eq D x y ^ k * (b ^ m * a ^ m) ^ 2 ≤ t_pow_r_eq D x y ^ k * a ^ k := by gcongr
        _ = (t_pow_r_eq D x y * a) ^ k := (mul_pow _ _ _).symm
        _ ≤ 1 := pow_le_one₀ (by positivity) rho_cont_diff
    calc √(t_pow_r_eq D x y ^ k) ≤ √((1 / (b ^ m * a ^ m)) ^ 2) := by
          rw [_root_.one_div_pow]; exact Real.sqrt_le_sqrt hrk
      _ = 1 / (b ^ m * a ^ m) := Real.sqrt_sq (by positivity)
      _ = 1 / b ^ m * (1 / a ^ m) := by rw [one_div_mul_one_div]
  have submean_ineq : ∀ y ∈ s, 1 / (1 + coercion_difference D x y / c₀) ^ m ≤ decay_factor_matrix_determinant_diophantine_approximation k c₀ m (⌊(k : ℝ) * coercion_difference D x y⌋₊) := by
    intro y hy
    have h_dist_uniform_avg : 0 ≤ coercion_difference D x y := bilinear_form_nonneg_matrix_determinant_diophantine_approximation D hx _
    have hfl := Nat.floor_le (mul_nonneg h_k_pos.le h_dist_uniform_avg)
    unfold decay_factor_matrix_determinant_diophantine_approximation
    apply one_div_le_one_div_of_le (by positivity)
    apply pow_le_pow_left₀ (by positivity)
    have : (⌊(k : ℝ) * coercion_difference D x y⌋₊ : ℝ) / (k * c₀) ≤ coercion_difference D x y / c₀ := by
      rw [div_le_div_iff₀ (by positivity) c0_pos]
      nlinarith
    linarith
  have hcomp : ∀ y ∈ D.X, ∀ v, evaluation_norm_bound D y v ≤ (1 + √(coercion_difference D x y)) ^ c₀ * evaluation_norm_bound D x v :=
    fun y hy v => (hN D h_clearable_product y hy x hx).2.2 v
  have hs' : ∀ y ∈ s, y ∈ D.X ∧ ∀ y' ∈ s, y ≠ y' → δ ≤ coercion_difference D y y' :=
    fun y hy => ⟨(hs y hy).1, (hs y hy).2.2⟩
  have hper : ∀ j : ℕ, ((s.filter (fun y => ⌊(k : ℝ) * coercion_difference D x y⌋₊ = j)).card : ℝ) * decay_factor_matrix_determinant_diophantine_approximation k c₀ m j ≤
      mu_prime_at_base ^ n * T ^ n * K * (1 / ((j : ℝ) + 1) ^ 2) := by
    intro j
    have hw1 : (1 : ℝ) ≤ (j : ℝ) + 1 := by
      have : (0 : ℝ) ≤ j := Nat.cast_nonneg j
      linarith
    have hw0 : (0 : ℝ) < (j : ℝ) + 1 := by linarith
    have hr0 : (0 : ℝ) ≤ ((j : ℝ) + 1) / k := by positivity
    have hA1 : (1 : ℝ) ≤ 3 ^ c₀ * ((j : ℝ) + 1) ^ (c₀ + 1) * T := by
      have h1 : (1 : ℝ) ≤ 3 ^ c₀ := one_le_pow₀ (by norm_num)
      have h2 : (1 : ℝ) ≤ ((j : ℝ) + 1) ^ (c₀ + 1) := one_le_pow₀ hw1
      exact one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le h1 h2) analytic_approx_3
    have r_le_a_prime : (1 + √(((j : ℝ) + 1) / k)) ^ c₀ * (((j : ℝ) + 1) / k) / δ ≤
        3 ^ c₀ * ((j : ℝ) + 1) ^ (c₀ + 1) * T := by
      have from_membership : (1 : ℝ) ≤ k := by exact_mod_cast (by omega : 1 ≤ k)
      have hrw : ((j : ℝ) + 1) / k ≤ (j : ℝ) + 1 := by
        rw [div_le_iff₀ h_k_pos]; nlinarith
      set r : ℝ := ((j : ℝ) + 1) / k with hr
      have hsq : √r ≤ 1 + r := by nlinarith [Real.sq_sqrt hr0, Real.sqrt_nonneg r]
      have h1 : 1 + √r ≤ 3 * ((j : ℝ) + 1) := by linarith
      have h2 : (1 + √r) ^ c₀ ≤ 3 ^ c₀ * ((j : ℝ) + 1) ^ c₀ := by
        rw [← mul_pow]; exact pow_le_pow_left₀ (by positivity) h1 c₀
      have h3 : r / δ ≤ ((j : ℝ) + 1) * T := by
        have e : r / δ = ((j : ℝ) + 1) * (1 / (k * δ)) := by rw [hr, div_div, mul_one_div]
        rw [e]
        apply mul_le_mul_of_nonneg_left _ hw0.le
        rw [hT]; linarith
      rw [mul_div_assoc]
      calc (1 + √r) ^ c₀ * (r / δ) ≤ (3 ^ c₀ * ((j : ℝ) + 1) ^ c₀) * (((j : ℝ) + 1) * T) :=
            mul_le_mul h2 h3 (by positivity) (by positivity)
        _ = 3 ^ c₀ * ((j : ℝ) + 1) ^ (c₀ + 1) * T := by ring
    have fiber_count_indexed := packing_bound_nearby_points n_param_2 D hx c₀ hcomp hδ hr0 hA1 r_le_a_prime s hs'
    have hsub : s.filter (fun y => ⌊(k : ℝ) * coercion_difference D x y⌋₊ = j) ⊆
        s.filter (fun y => coercion_difference D x y ≤ ((j : ℝ) + 1) / k) := by
      intro y hy
      rw [Finset.mem_filter] at hy ⊢
      refine ⟨hy.1, ?_⟩
      have hlt := Nat.lt_floor_add_one ((k : ℝ) * coercion_difference D x y)
      rw [hy.2] at hlt
      rw [le_div_iff₀ h_k_pos, mul_comm]
      exact hlt.le
    have h_geom_decay_ne_zero : ((s.filter (fun y => ⌊(k : ℝ) * coercion_difference D x y⌋₊ = j)).card : ℝ) ≤
        (mu_prime_at_base * ((j : ℝ) + 1) ^ (c₀ + 1) * T) ^ n := by
      calc ((s.filter (fun y => ⌊(k : ℝ) * coercion_difference D x y⌋₊ = j)).card : ℝ)
          ≤ ((s.filter (fun y => coercion_difference D x y ≤ ((j : ℝ) + 1) / k)).card : ℝ) := by
            exact_mod_cast Finset.card_le_card hsub
        _ ≤ (3 * (3 ^ c₀ * ((j : ℝ) + 1) ^ (c₀ + 1) * T)) ^ D.n := fiber_count_indexed
        _ ≤ (3 * (3 ^ c₀ * ((j : ℝ) + 1) ^ (c₀ + 1) * T)) ^ n := pow_le_pow_right₀ (by linarith) h_clearable_product
        _ = (mu_prime_at_base * ((j : ℝ) + 1) ^ (c₀ + 1) * T) ^ n := by rw [h_e_eq_zero]; ring
    have coefficients_realizable_as_mvpolynomials := polynomial_growth_bound_matrix_determinant_diophantine_approximation q c₀ k j hc₀ nat_degree_le_k truncated_lemma
    rw [← hm] at coefficients_realizable_as_mvpolynomials
    have hX : 0 < (1 + (j : ℝ) / ((k : ℝ) * c₀)) ^ m := by positivity
    have v_le_bound_expr : ((j : ℝ) + 1) ^ ((c₀ + 1) * n) / (1 + (j : ℝ) / ((k : ℝ) * c₀)) ^ m ≤
        K / ((j : ℝ) + 1) ^ 2 := by
      rw [div_le_div_iff₀ hX (by positivity), ← pow_add]
      exact coefficients_realizable_as_mvpolynomials
    unfold decay_factor_matrix_determinant_diophantine_approximation
    calc ((s.filter (fun y => ⌊(k : ℝ) * coercion_difference D x y⌋₊ = j)).card : ℝ) *
          (1 / (1 + (j : ℝ) / ((k : ℝ) * c₀)) ^ m)
        ≤ (mu_prime_at_base * ((j : ℝ) + 1) ^ (c₀ + 1) * T) ^ n * (1 / (1 + (j : ℝ) / ((k : ℝ) * c₀)) ^ m) :=
          mul_le_mul_of_nonneg_right h_geom_decay_ne_zero (by positivity)
      _ = mu_prime_at_base ^ n * T ^ n * (((j : ℝ) + 1) ^ ((c₀ + 1) * n) / (1 + (j : ℝ) / ((k : ℝ) * c₀)) ^ m) := by
          rw [mul_pow, mul_pow, ← pow_mul]; ring
      _ ≤ mu_prime_at_base ^ n * T ^ n * (K / ((j : ℝ) + 1) ^ 2) := by gcongr
      _ = mu_prime_at_base ^ n * T ^ n * K * (1 / ((j : ℝ) + 1) ^ 2) := by ring
  have hsum : ∑ y ∈ s, √(t_pow_r_eq D x y ^ k) ≤ 1 / b ^ m * (mu_prime_at_base ^ n * T ^ n * K * 2) := by
    have h_min_spec : ∀ j, 0 ≤ decay_factor_matrix_determinant_diophantine_approximation k c₀ m j := fun j => by unfold decay_factor_matrix_determinant_diophantine_approximation; positivity
    calc ∑ y ∈ s, √(t_pow_r_eq D x y ^ k)
        ≤ ∑ y ∈ s, 1 / b ^ m * decay_factor_matrix_determinant_diophantine_approximation k c₀ m (⌊(k : ℝ) * coercion_difference D x y⌋₊) :=
          Finset.sum_le_sum (fun y hy => (h_convex_bound y hy).trans
            (mul_le_mul_of_nonneg_left (submean_ineq y hy) (by positivity)))
      _ = 1 / b ^ m * ∑ y ∈ s, decay_factor_matrix_determinant_diophantine_approximation k c₀ m (⌊(k : ℝ) * coercion_difference D x y⌋₊) := by rw [Finset.mul_sum]
      _ = 1 / b ^ m * ∑ j ∈ s.image (fun y => ⌊(k : ℝ) * coercion_difference D x y⌋₊),
            ((s.filter (fun y => ⌊(k : ℝ) * coercion_difference D x y⌋₊ = j)).card : ℝ) * decay_factor_matrix_determinant_diophantine_approximation k c₀ m j := by
          rw [Finset.sum_comp (decay_factor_matrix_determinant_diophantine_approximation k c₀ m) (fun y => ⌊(k : ℝ) * coercion_difference D x y⌋₊)]
          simp only [nsmul_eq_mul]
      _ ≤ 1 / b ^ m * ∑ j ∈ s.image (fun y => ⌊(k : ℝ) * coercion_difference D x y⌋₊),
            mu_prime_at_base ^ n * T ^ n * K * (1 / ((j : ℝ) + 1) ^ 2) := by
          apply mul_le_mul_of_nonneg_left _ (by positivity)
          exact Finset.sum_le_sum (fun j _ => hper j)
      _ = 1 / b ^ m * (mu_prime_at_base ^ n * T ^ n * K *
            ∑ j ∈ s.image (fun y => ⌊(k : ℝ) * coercion_difference D x y⌋₊), 1 / ((j : ℝ) + 1) ^ 2) := by
          simp only [Finset.mul_sum]
      _ ≤ 1 / b ^ m * (mu_prime_at_base ^ n * T ^ n * K * 2) := by
          have h0 : 0 ≤ mu_prime_at_base ^ n * T ^ n * K := by positivity
          have h1 := sum_inverse_square_bound_matrix_determinant_diophantine_approximation (s.image (fun y => ⌊(k : ℝ) * coercion_difference D x y⌋₊))
          gcongr
  calc ∑ y ∈ s, √(t_pow_r_eq D x y ^ k) ≤ 1 / b ^ m * (mu_prime_at_base ^ n * T ^ n * K * 2) := hsum
    _ = (2 * K * mu_prime_at_base ^ n) * T ^ n / b ^ m := by ring
    _ ≤ c * T ^ c / b ^ m := by
        have h2 : T ^ n ≤ T ^ c := pow_le_pow_right₀ analytic_approx_3 hc3
        gcongr

theorem main_implication_chain_consequence_matrix_determinant_diophantine_approximation : main_implication_chain_2_matrix_determinant_diophantine_approximation_3 := by
  intro k_div_r_nonneg ackermann_growth n_param_2 n
  obtain ⟨c₀, hc₀, hN⟩ := ackermann_growth n
  set LT_condition_structure : ℝ := 2 * (2 ^ ((c₀ + 1) * n + 2 + 1) * (8 * (c₀ : ℝ)) ^ ((c₀ + 1) * n + 2) *
      ((((c₀ + 1) * n + 2).factorial : ℕ) : ℝ)) * ((3 : ℝ) * 3 ^ c₀) ^ n with hCf
  refine ⟨c₀ + 8 * ((c₀ + 1) * n + 2) + n + 8 + ⌈LT_condition_structure⌉₊, by omega, ?_⟩
  apply covering_sum_bound k_div_r_nonneg n_param_2 n c₀ _ hc₀
    (fun D hD x hx y hy => ⟨(hN D hD x hx y hy).1, (hN D hD x hx y hy).2.1, (hN D hD x hx y hy).2.2.2.1⟩)
    (by omega) (by omega) (by omega) (by omega)
  have h1 := Nat.le_ceil LT_condition_structure
  have h2 : ((⌈LT_condition_structure⌉₊ : ℕ) : ℝ) ≤ ((c₀ + 8 * ((c₀ + 1) * n + 2) + n + 8 + ⌈LT_condition_structure⌉₊ : ℕ) : ℝ) := by
    exact_mod_cast (by omega)
  linarith

end almost_complex_lattice_automorphic.matrix_determinant_diophantine_approximation
