module
public import Proofs.abc_bounded_height_conjecture

@[expose] public section

namespace valuation_height_bounds_3

open NumberField IsDedekindDomain Module Polynomial diophantine_approximation_height_bounds

def eval_two_var_poly {R : Type} [CommRing R] (n : ℕ) (f : R[X]) (x z : R) : R :=
  ∑ i ∈ Finset.range (n + 1), f.coeff i * x ^ i * z ^ (n - i)

noncomputable def root_count_with_degree_correction {R : Type} [CommRing R] (K : Type) [Field K] [Algebra R K]
    (n : ℕ) (f : R[X]) : ℕ :=
  (f.rootSet K).ncard + if f.natDegree < n then 1 else 0

def elliptic_curve_height_bound_valuation_height_bounds_5_2 : Prop :=
  ∃ c : ℝ, ∀ A B x y : ℤ, 4 * A ^ 3 + 27 * B ^ 2 ≠ 0 → y ^ 2 = x ^ 3 + A * x + B →
    ∀ H : ℝ, |(A : ℝ)| ≤ H → |(B : ℝ)| ≤ H →
      Real.log (max |(x : ℝ)| 1) ≤ c * Real.log (max H 2)

def binary_form_height_bound_valuation_height_bounds_5 : Prop :=
  ∀ n : ℕ, 3 ≤ n → ∃ c : ℝ, ∀ f : ℤ[X], f.natDegree ≤ n → 3 ≤ root_count_with_degree_correction ℂ n f →
    ∀ (H : ℝ) (m x y : ℤ), (∀ i, |(f.coeff i : ℝ)| ≤ H) → m ≠ 0 → eval_two_var_poly n f x y = m →
      Real.log (max |(x : ℝ)| |(y : ℝ)|) ≤ c * Real.log (max (max H |(m : ℝ)|) 2)

def binary_form_S_unit_height_bound : Prop :=
  ∀ n : ℕ, 3 ≤ n → ∃ c : ℝ, ∀ f : ℤ[X], f.natDegree ≤ n → 3 ≤ root_count_with_degree_correction ℂ n f →
    ∀ (H : ℝ) (S : Finset ℕ), (∀ p ∈ S, p.Prime) → ∀ m u x y : ℤ, (∀ i, |(f.coeff i : ℝ)| ≤ H) →
      m ≠ 0 → u ≠ 0 → (∀ p ∈ u.natAbs.primeFactors, p ∈ S) → IsCoprime x y →
      eval_two_var_poly n f x y = m * u →
      Real.log (max |(x : ℝ)| |(y : ℝ)|) ≤
        c * (Real.log (max (max H |(m : ℝ)|) 2) + ∑ p ∈ S, Real.log p)

def power_value_exponent_bound : Prop :=
  ∀ f : ℤ[X], 2 ≤ (f.rootSet ℂ).ncard →
    ∃ c : ℕ, ∀ (x y : ℤ) (m : ℕ), 2 ≤ |y| → f.eval x = y ^ m → m ≤ c

def implies_elliptic_height_bound : Prop := separating_polynomial_property_bounded_degree_variety_conjectures → elliptic_curve_height_bound_valuation_height_bounds_5_2

def conjecture_a_implies_b_valuation_height_bounds_5_2 : Prop := separating_polynomial_property_bounded_degree_variety_conjectures → binary_form_height_bound_valuation_height_bounds_5

def conjecture_a_implies_c : Prop := separating_polynomial_property_bounded_degree_variety_conjectures → binary_form_S_unit_height_bound

def conjecture_a_implies_d : Prop := separating_polynomial_property_bounded_degree_variety_conjectures → power_value_exponent_bound

section Field

variable {F : Type} [Field F] [NumberField F]

noncomputable def instance_local_height_subadditivity (S : Finset (HeightOneSpectrum (𝓞 F))) : ℝ :=
  (∑ v ∈ S, Real.log (Ideal.absNorm v.asIdeal : ℝ)) / finrank ℚ F

def integral_outside_set (S : Finset (HeightOneSpectrum (𝓞 F))) (x : F) : Prop :=
  ∀ v ∉ S, v.valuation F x ≤ 1

def unit_outside_set (S : Finset (HeightOneSpectrum (𝓞 F))) (x : F) : Prop :=
  x ≠ 0 ∧ ∀ v ∉ S, v.valuation F x = 1

def rth_power_unit_outside_set (S : Finset (HeightOneSpectrum (𝓞 F))) (r : ℕ) (z : F) : Prop :=
  ∀ v ∉ S, ∃ w : F, w ≠ 0 ∧ v.valuation F (z / w ^ r) = 1

def one_unit_outside_set (S : Finset (HeightOneSpectrum (𝓞 F))) (x y z : F) : Prop :=
  ∀ v ∉ S, v.valuation F x = 1 ∨ v.valuation F y = 1 ∨ v.valuation F z = 1

noncomputable def poly_height (f : F[X]) : ℝ :=
  ∑ i ∈ Finset.range (f.natDegree + 1), ht (f.coeff i)

end Field

def bezout_height_bound (d : ℕ) (c : ℝ) : Prop :=
  ∀ (F : Type) [Field F] [NumberField F], finrank ℚ F = d →
    ∀ (S : Finset (HeightOneSpectrum (𝓞 F))) (a b u v : F), a ≠ 0 → b ≠ 0 →
      unit_outside_set S u → unit_outside_set S v → a * u + b * v = 1 →
      ht u ≤ c * (1 + ht a + ht b + Real.log |(discr F : ℝ)| + instance_local_height_subadditivity S)

def uniform_bezout_bound_exists : Prop := ∀ d, ∃ c, bezout_height_bound d c

def conjecture_bezout_from_uniform_height : Prop := uniform_bounded_height 1 → uniform_bezout_bound_exists

def power_integral_point_height_bound (d k : ℕ) (M : Set ℕ) (c : ℝ) : Prop :=
  ∀ (F : Type) [Field F] [NumberField F], finrank ℚ F = d →
    ∀ f : F[X], f.Monic → f.natDegree = k → Squarefree f → (∀ i, IsIntegral ℤ (f.coeff i)) →
    ∀ (S : Finset (HeightOneSpectrum (𝓞 F))) (m : ℕ) (x y : F), m ∈ M →
      integral_outside_set S x → integral_outside_set S y → y ^ m = f.eval x →
      ht x ≤ c * (1 + poly_height f + Real.log |(discr F : ℝ)| + instance_local_height_subadditivity S)

def height_bound_squarefree_roots : Prop :=
  (∀ d k, 2 ≤ k → ∃ c, power_integral_point_height_bound d k {m | 3 ≤ m} c) ∧
    (∀ d k, 3 ≤ k → ∃ c, power_integral_point_height_bound d k {2} c)

def conjecture_power_bound_from_parametrization : Prop := separating_polynomial_property_bounded_degree_variety_conjectures → height_bound_squarefree_roots

def rat_approximation_height_bound_valuation_height_bounds_5 (d n : ℕ) (ε c : ℝ) : Prop :=
  ∀ (F : Type) [Field F] [NumberField F], finrank ℚ F = d →
    ∀ f : F[X], f.natDegree ≤ n → 3 ≤ root_count_with_degree_correction (AlgebraicClosure F) n f →
      (∀ i, IsIntegral ℤ (f.coeff i)) →
    ∀ (S : Finset (HeightOneSpectrum (𝓞 F))) (μ w x z : F), μ ≠ 0 → unit_outside_set S w → z ≠ 0 →
      integral_outside_set S x → integral_outside_set S z → eval_two_var_poly n f x z = μ * w →
      ht (x / z) ≤ (1 + ε) * (instance_local_height_subadditivity S + ht μ) +
        c * (1 + poly_height f + Real.log |(discr F : ℝ)|)

def uniform_height_bound_conjecture_valuation_height_bounds_5 : Prop := ∀ d n : ℕ, ∀ ε : ℝ, 3 ≤ n → 0 < ε → ∃ c, rat_approximation_height_bound_valuation_height_bounds_5 d n ε c

def parametrization_bound_implies_uniform_height_bound : Prop := separating_polynomial_property_bounded_degree_variety_conjectures → uniform_height_bound_conjecture_valuation_height_bounds_5

def height_bound_three_term_superelliptic (d : ℕ) (K : ℝ) : Prop :=
  ∀ (F : Type) [Field F] [NumberField F], finrank ℚ F = d →
    ∀ (S : Finset (HeightOneSpectrum (𝓞 F))) (a b c x y z : F) (p q r : ℕ),
      a ≠ 0 → b ≠ 0 → c ≠ 0 → x ≠ 0 → y ≠ 0 → z ≠ 0 → 0 < p → 0 < q → 0 < r →
      (1 : ℝ) / p + 1 / q + 1 / r < 1 →
      integral_outside_set S x → integral_outside_set S y → integral_outside_set S z → one_unit_outside_set S x y z →
      a * x ^ p + b * y ^ q = c * z ^ r →
      ht (a * x ^ p / (c * z ^ r)) ≤
        K * (1 + ht a + ht b + ht c + Real.log |(discr F : ℝ)| + instance_local_height_subadditivity S)

def three_term_height_bound_exists : Prop := ∀ d, ∃ K, height_bound_three_term_superelliptic d K

def bounded_height_one_fiftieth_implies_three_term_bound : Prop := uniform_bounded_height (1 / 50) → three_term_height_bound_exists

def perfect_power_decomposition : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] (S : Finset (HeightOneSpectrum (𝓞 F))) (r : ℕ) (z : F),
    1 ≤ r → z ≠ 0 → rth_power_unit_outside_set S r z →
    ∃ k e : F, e ≠ 0 ∧ z = k * e ^ r ∧ IsIntegral ℤ k ∧
      ht k ≤ ((r : ℝ) - 1) * instance_local_height_subadditivity S + 2 * r * (1 + Real.log |(discr F : ℝ)|)

def discriminant_bound_adjoin : Prop :=
  ∀ (F L : Type) [Field F] [NumberField F] [Field L] [NumberField L] [Algebra F L] (ρ : L),
    IntermediateField.adjoin F ({ρ} : Set L) = ⊤ →
    Real.log |(discr L : ℝ)| ≤ finrank F L * Real.log |(discr F : ℝ)| +
      2 * finrank ℚ F * (finrank F L : ℝ) ^ 2 * ((finrank ℚ F * finrank F L + 1) * ht ρ + 1)

def valuation_extension_one_implies_bezout_height_bound : Prop := ∀ (d : ℕ) (A : ℝ), tale_point_data d 1 A → bezout_height_bound d (|A| + 5)

def height_bound_cubic_root (d : ℕ) (c : ℝ) : Prop :=
  ∀ (F : Type) [Field F] [NumberField F], finrank ℚ F = d →
    ∀ (S : Finset (HeightOneSpectrum (𝓞 F))) (a e₁ e₂ e₃ x y : F), a ≠ 0 →
      IsIntegral ℤ e₁ → IsIntegral ℤ e₂ → IsIntegral ℤ e₃ → e₁ ≠ e₂ → e₁ ≠ e₃ → e₂ ≠ e₃ →
      integral_outside_set S x → integral_outside_set S y → y ^ 2 = a * ((x - e₁) * (x - e₂) * (x - e₃)) →
      ht x ≤ c * (1 + ht a + ht e₁ + ht e₂ + ht e₃ + Real.log |(discr F : ℝ)| + instance_local_height_subadditivity S)

def height_bound_triple_square (d : ℕ) (c : ℝ) : Prop :=
  ∀ (F : Type) [Field F] [NumberField F], finrank ℚ F = d →
    ∀ (S : Finset (HeightOneSpectrum (𝓞 F))) (e₁ e₂ e₃ x α₁ α₂ α₃ : F),
      IsIntegral ℤ e₁ → IsIntegral ℤ e₂ → IsIntegral ℤ e₃ → e₁ ≠ e₂ → e₁ ≠ e₃ → e₂ ≠ e₃ →
      integral_outside_set S α₁ → integral_outside_set S α₂ → integral_outside_set S α₃ →
      α₁ ^ 2 = x - e₁ → α₂ ^ 2 = x - e₂ → α₃ ^ 2 = x - e₃ →
      ht x ≤ c * (1 + ht e₁ + ht e₂ + ht e₃ + Real.log |(discr F : ℝ)| + instance_local_height_subadditivity S)

def bezout_bound_implies_triple_square_height_bound : Prop := uniform_bezout_bound_exists → ∀ d, ∃ c, height_bound_triple_square d c

def triple_square_implies_cubic_root_bound : Prop :=
  perfect_power_decomposition → discriminant_bound_adjoin → (∀ d, ∃ c, height_bound_triple_square d c) → ∀ d, ∃ c, height_bound_cubic_root d c

def cubic_root_implies_general_k_bound : Prop :=
  perfect_power_decomposition → discriminant_bound_adjoin → (∀ d, ∃ c, height_bound_cubic_root d c) →
    ∀ d k, 3 ≤ k → ∃ c, power_integral_point_height_bound d k {2} c

def height_bound_two_mth_power_diff (d : ℕ) (c : ℝ) : Prop :=
  ∀ (F : Type) [Field F] [NumberField F], finrank ℚ F = d →
    ∀ (S : Finset (HeightOneSpectrum (𝓞 F))) (m : ℕ) (e₁ e₂ x : F), 3 ≤ m →
      IsIntegral ℤ e₁ → IsIntegral ℤ e₂ → e₁ ≠ e₂ → integral_outside_set S x → x ≠ e₁ → x ≠ e₂ →
      rth_power_unit_outside_set S m (x - e₁) → rth_power_unit_outside_set S m (x - e₂) →
      ht x ≤ c * (1 + ht e₁ + ht e₂ + Real.log |(discr F : ℝ)| + instance_local_height_subadditivity S)

def valuation_extension_quarter_implies_two_mth_power_bound : Prop := ∀ (d : ℕ) (A : ℝ), tale_point_data d (1 / 4) A → height_bound_two_mth_power_diff d (20 * |A| + 100)

def two_power_implies_general_k_bound_valuation_height_bounds_5_2 : Prop :=
  discriminant_bound_adjoin → (∀ d, ∃ c, height_bound_two_mth_power_diff d c) →
    ∀ d k, 2 ≤ k → ∃ c, power_integral_point_height_bound d k {m | 3 ≤ m} c

def discriminant_bound_implies_parametrization_height_bound : Prop := discriminant_bound_adjoin → parametrization_bound_implies_uniform_height_bound

def valuation_extension_one_fiftieth_implies_three_term_superelliptic_bound : Prop := ∀ (d : ℕ) (A : ℝ), tale_point_data d (1 / 50) A → height_bound_three_term_superelliptic d (1000 * |A| + 5000)

def existence_implies_elliptic_curve_height_bound : Prop := (∃ c, power_integral_point_height_bound 1 3 {2} c) → elliptic_curve_height_bound_valuation_height_bounds_5_2

def rational_approximation_implies_binary_form_height_bound : Prop := (∀ n : ℕ, 3 ≤ n → ∃ c, rat_approximation_height_bound_valuation_height_bounds_5 1 n 1 c) → binary_form_height_bound_valuation_height_bounds_5

def rational_approximation_implies_binary_form_S_unit_height_bound : Prop := (∀ n : ℕ, 3 ≤ n → ∃ c, rat_approximation_height_bound_valuation_height_bounds_5 1 n 1 c) → binary_form_S_unit_height_bound

def discriminant_and_power_diff_bound_implies_power_value_exponent_bound : Prop := discriminant_bound_adjoin → (∀ d, ∃ c, height_bound_two_mth_power_diff d c) → power_value_exponent_bound

theorem bezout_valuation_implies_bezout_conjecture (h : valuation_extension_one_implies_bezout_height_bound) : conjecture_bezout_from_uniform_height := fun hU d => by
  obtain ⟨A, hA⟩ := hU d
  exact ⟨_, h d A hA⟩

theorem multi_hypothesis_implies_power_bound_conjecture (h1 : perfect_power_decomposition) (h2 : discriminant_bound_adjoin) (h3 : valuation_extension_one_implies_bezout_height_bound)
    (h3a : bezout_bound_implies_triple_square_height_bound) (h4 : triple_square_implies_cubic_root_bound) (h5 : cubic_root_implies_general_k_bound)
    (reduction_coordinate_height_dichotomy : valuation_extension_quarter_implies_two_mth_power_bound) (h7 : two_power_implies_general_k_bound_valuation_height_bounds_5_2) : conjecture_power_bound_from_parametrization := fun hU =>
  ⟨h7 h2 (fun d => by
      obtain ⟨A, hA⟩ := hU (1 / 4) (by norm_num) d
      exact ⟨_, reduction_coordinate_height_dichotomy d A hA⟩),
    h5 h1 h2 (h4 h1 h2 (h3a (bezout_valuation_implies_bezout_conjecture h3 (hU 1 one_pos))))⟩

theorem multi_hypothesis_plus_existence_implies_elliptic_height_bound (h1 : perfect_power_decomposition) (h2 : discriminant_bound_adjoin) (h3 : valuation_extension_one_implies_bezout_height_bound)
    (h3a : bezout_bound_implies_triple_square_height_bound) (h4 : triple_square_implies_cubic_root_bound) (h5 : cubic_root_implies_general_k_bound)
    (reduction_coordinate_height_dichotomy : valuation_extension_quarter_implies_two_mth_power_bound) (h7 : two_power_implies_general_k_bound_valuation_height_bounds_5_2) (z_sub_x_ne_zero : existence_implies_elliptic_curve_height_bound) :
    implies_elliptic_height_bound := fun hU =>
  z_sub_x_ne_zero ((multi_hypothesis_implies_power_bound_conjecture h1 h2 h3 h3a h4 h5 reduction_coordinate_height_dichotomy h7 hU).2 1 3 le_rfl)

theorem discriminant_and_implication_a_implies_uniform_height_bound (h2 : discriminant_bound_adjoin) (h : discriminant_bound_implies_parametrization_height_bound) :
    parametrization_bound_implies_uniform_height_bound := h h2

theorem discriminant_bound_implies_binary_form_height_bound (h2 : discriminant_bound_adjoin) (h : discriminant_bound_implies_parametrization_height_bound) (hd : rational_approximation_implies_binary_form_height_bound) :
    conjecture_a_implies_b_valuation_height_bounds_5_2 := fun hU => hd (fun n hn => h h2 hU 1 n 1 hn one_pos)

theorem discriminant_bound_implies_s_unit_binary_form_height_bound (h2 : discriminant_bound_adjoin) (h : discriminant_bound_implies_parametrization_height_bound)
    (hd : rational_approximation_implies_binary_form_S_unit_height_bound) : conjecture_a_implies_c := fun hU => hd (fun n hn => h h2 hU 1 n 1 hn one_pos)

theorem nested_implication_power_value_exponent_bound (h2 : discriminant_bound_adjoin) (reduction_coordinate_height_dichotomy : valuation_extension_quarter_implies_two_mth_power_bound)
    (hd : discriminant_and_power_diff_bound_implies_power_value_exponent_bound) : conjecture_a_implies_d := fun hU => hd h2 (fun d => by
  obtain ⟨A, hA⟩ := hU (1 / 4) (by norm_num) d
  exact ⟨_, reduction_coordinate_height_dichotomy d A hA⟩)

theorem divisor_bound_implies_three_term_superelliptic_height_bound (h : valuation_extension_one_fiftieth_implies_three_term_superelliptic_bound) : bounded_height_one_fiftieth_implies_three_term_bound := fun hU d => by
  obtain ⟨A, hA⟩ := hU d
  exact ⟨_, h d A hA⟩

end valuation_height_bounds_3
