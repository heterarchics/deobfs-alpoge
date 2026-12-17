import Proofs.theta_series_quadratic_forms_5
import Proofs.deformation_positive_definite
import Proofs.gaussian_fourier_approx

set_option autoImplicit false

noncomputable section
namespace matrix_quadratic_form_bounds.noetherian_fiberwise_analysis
open Matrix Complex vanishing_ideal_cone_geometry

variable {g : ℕ}

theorem left_kernel_equivalence {n : Type} (τ : valuation_ring_structure g) (Z : Matrix (fin_g_coproduct g) n ℂ) : tau_matrix τ * Z = 0 ↔ lie_ideal_dimension_bounds τ * Z = 0 := by
  have e1 : lie_ideal_dimension_bounds τ = fromRows (1 : valuation_ring_structure g) (0 : valuation_ring_structure g) * tau_matrix τ := by
    simp [lie_ideal_dimension_bounds, tau_matrix, fromRows_mul_fromCols]
  have e2 : tau_matrix τ = fromCols (1 : valuation_ring_structure g) (0 : valuation_ring_structure g) * lie_ideal_dimension_bounds τ := by
    simp [lie_ideal_dimension_bounds, tau_matrix, fromCols_mul_fromBlocks]
  exact ⟨fun h => by rw [e1, Matrix.mul_assoc, h, Matrix.mul_zero],
    fun h => by rw [e2, Matrix.mul_assoc, h, Matrix.mul_zero]⟩

theorem right_kernel_equivalence {n : Type} (τ : valuation_ring_structure g) (Z : Matrix n (fin_g_coproduct g) ℂ) :
    Z * extract_row_from_torus τ = 0 ↔ Z * (1 - lie_ideal_dimension_bounds τ) = 0 := by
  have e0 : 1 - lie_ideal_dimension_bounds τ = fromBlocks 0 τ 0 1 := by
    rw [sub_eq_iff_eq_add, ← fromBlocks_one, lie_ideal_dimension_bounds, fromBlocks_add]
    simp
  have e1 : 1 - lie_ideal_dimension_bounds τ = extract_row_from_torus τ * fromCols (0 : valuation_ring_structure g) (1 : valuation_ring_structure g) := by
    rw [e0, extract_row_from_torus, fromRows_mul_fromCols]
    simp
  have e2 : extract_row_from_torus τ = (1 - lie_ideal_dimension_bounds τ) * fromRows (0 : valuation_ring_structure g) (1 : valuation_ring_structure g) := by
    rw [e0, extract_row_from_torus, fromBlocks_mul_fromRows]
    simp
  exact ⟨fun h => by rw [e1, ← Matrix.mul_assoc, h, Matrix.zero_mul],
    fun h => by rw [e2, ← Matrix.mul_assoc, h, Matrix.zero_mul]⟩

theorem step_decomposition_iff (v : indexed_function g ℂ) (τ : valuation_ring_structure g) : good_matrix_predicate v τ ↔ peirce_condition (matrix_linear_map_from_coefficients fun e => v e.1 e.2) (lie_ideal_dimension_bounds τ) := by
  have h : ∀ Y : real_matrix g ℂ, tau_matrix τ * Y * extract_row_from_torus τ = 0 ↔ lie_ideal_dimension_bounds τ * Y * (1 - lie_ideal_dimension_bounds τ) = 0 := fun Y => by
    rw [right_kernel_equivalence, Matrix.mul_assoc, left_kernel_equivalence, Matrix.mul_assoc]
  refine forall_congr' fun Y => ?_
  rw [h, h, left_kernel_equivalence, left_kernel_equivalence, right_kernel_equivalence, right_kernel_equivalence]
  rfl

theorem analytic_interpolation (ha : analytic_multivariate_series) (M : ℕ) (hM : 0 < M) {K : ℕ} (w : Fin K → Fin g → ℤ)
    (hw : ∀ j a, ((2 * M : ℕ) : ℤ) ∣ w j a) {c : ℝ} (hc : 0 < c) (i : extended_index_type_sieve_bilinear_intersection_axioms g M) :
    ∃ F : (Fin K → ℂ) → ℂ, (∀ ζ, F (root_of_unity_map ζ) = rational_theta_series M (moment_matrix w ζ) i) ∧
      ∀ q ∈ closure (root_of_unity_map '' {ζ | main_arithmetic_geometry_results c (moment_matrix w ζ)}), AnalyticAt ℂ F q := by
  let a : Fin g → ℚ := fun j => -(((i (.inr j) : ℕ) : ℚ) / M)
  let b : Fin g → ℚ := fun j => ((i (.inl j) : ℕ) : ℚ) / M
  obtain ⟨F, h1, h2⟩ := ValuationDivisibilityCondition.gauss_norm ha M hM w hw (fun j => ((i (.inr j) : ℕ) : ℤ))
    (fun n => ex ((∑ j, (n j + a j) * b j - (∑ j, a j * b j) / 2 : ℚ) : ℂ)) (fun n => by
      generalize (∑ j, (n j + a j) * b j - (∑ j, a j * b j) / 2 : ℚ) = x
      rw [ex, Complex.norm_exp]
      simp) c hc
  refine ⟨F, fun ζ => (h1 ζ).trans (tsum_congr fun n => ?_), h2⟩
  simp only [ex, ← Complex.exp_add]
  congr 1
  simp only [a, b, dotProduct, sub_eq_add_neg]
  push_cast
  ring

theorem scaling_preserves_condition_analytic_germ_subspace {c : ℝ} (hc : 0 < c) {τ : valuation_ring_structure g} (h : hermite_reduction_conditions c τ) : good_basis_data c c⁻¹ (c * c) τ := by
  obtain ⟨h1, h2, h3, h4, h5⟩ := h
  refine ⟨h1.1, fun a b => (h5 a b).trans (by norm_num), fun m => le_trans ?_ (h4 m),
    fun a => (τ a a).im, fun a => hc.trans_le (h2 a), fun a b => ?_, fun m => (h4 m).trans_eq ?_⟩
  · rw [mul_assoc, Finset.mul_sum]
    exact mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun a _ =>
      mul_le_mul_of_nonneg_right (h2 a) (sq_nonneg _)) hc.le
  · rw [le_inv_mul_iff₀ hc]
    exact h3 a b
  · simp only [dotProduct, mulVec, Matrix.map_apply, Finset.mul_sum, mul_assoc]

theorem bilinear_form_of_function_equivalence (d : doubled_fin_pair g → ℂ) (τ : valuation_ring_structure g) :
    good_matrix_predicate (Matrix.of fun x y => d (x, y)) τ ↔ peirce_condition (matrix_linear_map_from_coefficients d) (lie_ideal_dimension_bounds τ) := step_decomposition_iff _ _

theorem bilinear_form_integer_cast_equivalence (v : indexed_function g ℤ) (τ : valuation_ring_structure g) :
    good_matrix_predicate (v.map (Int.cast : ℤ → ℂ)) τ ↔ peirce_condition (matrix_linear_map_from_coefficients fun e => ((v e.1 e.2 : ℤ) : ℂ)) (lie_ideal_dimension_bounds τ) :=
  step_decomposition_iff _ _

theorem analytic_path_existence_analytic_germ_subspace (Q : valuation_ring_structure g → Prop) (v : indexed_function g ℤ) (p : valuation_ring_structure g)
    (h : uniformizer_structure (fun d τ => Q τ ∧ peirce_condition (matrix_linear_map_from_coefficients d) (lie_ideal_dimension_bounds τ)) (fun e => v e.1 e.2) p) :
    ∃ (τ : ℂ → valuation_ring_structure g) (w : ℂ → indexed_function g ℂ),
      germ_structure_main_theorem τ ∧ structure_differentiable_at_zero (zero_adjoined_range w) ∧ τ 0 = p ∧ w 0 = v.map (Int.cast : ℤ → ℂ) ∧ is_algebraically_dependent 1 (zero_adjoined_range w) ∧
        ∀ t ∈ Metric.ball (0 : ℂ) 1, (τ t ∈ symm_implies g ∧ Q (τ t)) ∧ good_matrix_predicate (w t) (τ t) := by
  obtain ⟨τ, d, h1, h2, h3, h4, h5, reduction_coordinate_height_dichotomy, h7⟩ := h
  have he : zero_adjoined_range (fun t => Matrix.of fun x y => d t (x, y)) = d := rfl
  refine ⟨τ, fun t => Matrix.of fun x y => d t (x, y),
    ⟨fun q => h1 q.1 q.2, fun t ht => ⟨(h7 t ht).1, (h7 t ht).2.1⟩, h5⟩, ?_, h3, ?_, ?_,
    fun t ht => ⟨⟨⟨(h7 t ht).1, (h7 t ht).2.1⟩, (h7 t ht).2.2.1⟩,
      (bilinear_form_of_function_equivalence (d t) (τ t)).2 (h7 t ht).2.2.2⟩⟩
  · rw [he]
    exact h2
  · ext x y
    exact congrFun h4 (x, y)
  · rw [he]
    intro j
    obtain ⟨H, hH, hz⟩ := reduction_coordinate_height_dichotomy (j 0) (j 1)
    refine ⟨H, hH, fun t ht => ?_⟩
    have : (fun i => d t (j i)) = ![d t (j 0), d t (j 1)] := by
      funext i
      fin_cases i <;> rfl
    rw [this]
    exact hz t ht

theorem analytic_extension_of_multivariate_polynomial (ha : analytic_multivariate_series) (M : ℕ) (hM : 0 < M) {K : ℕ} (w : Fin K → Fin g → ℤ)
    (hw : ∀ j a, ((2 * M : ℕ) : ℤ) ∣ w j a) {c : ℝ} (hc : 0 < c) (P : MvPolynomial (extended_index_type_sieve_bilinear_intersection_axioms g M) ℂ) :
    ∃ F : (Fin K → ℂ) → ℂ, (∀ ζ, F (root_of_unity_map ζ) = MvPolynomial.eval (rational_theta_series M (moment_matrix w ζ)) P) ∧
      ∀ q ∈ closure (root_of_unity_map '' {ζ | main_arithmetic_geometry_results c (moment_matrix w ζ)}), AnalyticAt ℂ F q := by
  choose F h1 h2 using analytic_interpolation ha M hM w hw hc
  refine ⟨fun x => MvPolynomial.eval (fun j => F j x) P, fun ζ => ?_,
    fun q hq => analytic_at_mv_poly_eval F q (fun j => h2 j q hq) _⟩
  exact congrArg (fun x => MvPolynomial.eval x P) (funext fun j => h1 j ζ)

theorem schmidt_subspace_pigeonhole (h0 : main_subspace_theorem_statement) (hch : local_analytic_covering) (ha : analytic_multivariate_series) (M : ℕ) (hM : 0 < M) {α : Type} [Fintype α]
    (β : Type) [Fintype β] (P : α → MvPolynomial (extended_index_type_sieve_bilinear_intersection_axioms g M) ℂ) {c ε : ℝ} (hc : 0 < c) (hε : 0 < ε) :
    ∃ C : ℝ, ∀ (a : β → α → ℂ) (V : Set (valuation_ring_structure g)),
      V = {τ ∈ symm_implies g | ∀ k, ∑ i, a k i * MvPolynomial.eval (rational_theta_series M τ) (P i) = 0} →
      ∀ (T : ℝ) (S : Finset (valuation_ring_structure g)) (v : valuation_ring_structure g → indexed_function g ℤ), 1 ≤ T →
      (∀ p ∈ S, p ∈ V ∧ hermite_reduction_conditions c p ∧ good_matrix_predicate ((v p).map (Int.cast : ℤ → ℂ)) p ∧
        ∀ a b, |(v p a b : ℝ)| ≤ T) →
      C * T ^ ε < S.card → ∃ p ∈ S, ∃ p' ∈ S, ∃ (τ : ℂ → valuation_ring_structure g) (w : ℂ → indexed_function g ℂ),
        germ_structure_main_theorem τ ∧ structure_differentiable_at_zero (zero_adjoined_range w) ∧ τ 0 = p ∧ w 0 = (v p').map (Int.cast : ℤ → ℂ) ∧ is_algebraically_dependent 1 (zero_adjoined_range w) ∧
          ∀ t ∈ Metric.ball (0 : ℂ) 1, τ t ∈ V ∧ good_matrix_predicate (w t) (τ t) := by
  obtain ⟨C, hC⟩ := analytic_extension_on_divisible_lattice h0 hch β (fun i τ => MvPolynomial.eval (rational_theta_series M τ) (P i)) hε (2 * M)
    (by omega) c⁻¹ hc (mul_pos hc hc)
    (fun K w hw i => analytic_extension_of_multivariate_polynomial ha M hM w hw (mul_pos hc hc) (P i))
  refine ⟨C, fun a V hV T S v hT hS hcard => ?_⟩
  have hV' : ∀ τ, τ ∈ V ↔ τ ∈ symm_implies g ∧ ∀ k, ∑ i, a k i * MvPolynomial.eval (rational_theta_series M τ) (P i) = 0 :=
    fun τ => by rw [hV]; rfl
  obtain ⟨p, hp, p', hp', hD⟩ := hC a T S (fun p e => v p e.1 e.2) hT
    (fun p hp => ⟨scaling_preserves_condition_analytic_germ_subspace hc (hS p hp).2.1, ((hV' p).1 (hS p hp).1).2,
      (bilinear_form_integer_cast_equivalence (v p) p).1 (hS p hp).2.2.1, fun e => (hS p hp).2.2.2 e.1 e.2⟩) hcard
  obtain ⟨τ, w, h1, h2, h3, h4, h5, reduction_coordinate_height_dichotomy⟩ := analytic_path_existence_analytic_germ_subspace
    (fun τ => ∀ k, ∑ i, a k i * MvPolynomial.eval (rational_theta_series M τ) (P i) = 0) (v p') p hD
  exact ⟨p, hp, p', hp', τ, w, h1, h2, h3, h4, h5, fun t ht => ⟨(hV' _).2 (reduction_coordinate_height_dichotomy t ht).1, (reduction_coordinate_height_dichotomy t ht).2⟩⟩

theorem main_theorem_37 (h0 : main_subspace_theorem_statement) (hch : local_analytic_covering) (ha : analytic_multivariate_series) : matrix_quadratic_form_bounds.countable_fields := by
  intro g
  refine ⟨1, one_pos, fun M hM _ V c ε ⟨𝒯, h_tower_exists, hV⟩ hc hε => ?_⟩
  obtain ⟨n, P, hP⟩ := finite_generator_ideal_of_variety {Q : MvPolynomial (extended_index_type_sieve_bilinear_intersection_axioms g M) ℂ |
    (fun τ => MvPolynomial.eval (rational_theta_series M τ) Q) ∈ 𝒯}
  obtain ⟨C, hC⟩ := schmidt_subspace_pigeonhole h0 hch ha M hM (Fin n) P hc hε
  refine ⟨C, hC (fun k i => if k = i then 1 else 0) V ?_⟩
  rw [hV]
  ext τ
  refine and_congr_right fun _ => ?_
  simp only [ite_mul, one_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, if_true, hP]
  refine ⟨fun h Q hQ => h _ hQ, fun h f hf => ?_⟩
  obtain ⟨k, Q, -, -, rfl⟩ := h_tower_exists hf
  exact h Q hf

end matrix_quadratic_form_bounds.noetherian_fiberwise_analysis
