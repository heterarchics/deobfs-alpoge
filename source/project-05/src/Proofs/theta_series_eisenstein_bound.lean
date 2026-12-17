import Proofs.finite_order_roots
import Proofs.block_det_phase_relation

section

open multivariate_polynomial_homogeneous.gaussian_sum_identities
namespace matrix_quadratic_forms

open Matrix Complex bounded_height_framework.gaussian_theta_transformations

variable {g M : ℕ} {Ω : Matrix (Fin g) (Fin g) ℂ} {P Q : matrix_vector_pair g}

private theorem theta_series_term_bound (h : (Ω.map im).PosDef) (b : phase_space_pair (Fin g))
    (m : List (Fin g)) (ρ : ℝ) :
    ∃ ε > 0, ∃ K : ℝ, ∀ W : Matrix (Fin g) (Fin g) ℂ, (∀ i j, ‖W i j - Ω i j‖ ≤ ε) → ∀ z : Fin g →
      ℂ, ‖z‖ ≤ ρ → ∀ l,
      ‖(m.map (shifted_polynomial_map b l)).prod * (complex_exponential_factor (2 * (shifted_polynomial_map b l ⬝ᵥ z)) * term W b l)‖ ≤ K * Real.exp
        (-∑ i, |(l i : ℝ)|) := by
  obtain ⟨ε, hε, K, hK⟩ := term_decay_bound h b (m.length + Real.pi * (2 * ρ))
  obtain ⟨K', hK'⟩ := product_term_growth_bound b m
  refine ⟨ε, hε, |K'| * Real.exp (Real.pi * (2 * ρ) * ∑ i, |b.1 i|) * K, fun W hW z hz l => ?_⟩
  have h1 : ‖shifted_polynomial_map b l ⬝ᵥ z‖ ≤ ρ * ∑ i, (|b.1 i| + |(l i : ℝ)|) := by
    rw [Finset.mul_sum]
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ => ?_)
    rw [norm_mul, mul_comm, add_comm]
    exact mul_le_mul ((norm_le_pi_norm z i).trans hz) ((norm_add_le _ _).trans (by
      simp)) (norm_nonneg _)
      ((norm_nonneg z).trans hz)
  have h2 : ‖complex_exponential_factor (2 * (shifted_polynomial_map b l ⬝ᵥ z))‖ ≤
      Real.exp (Real.pi * (2 * ρ) * ∑ i, |b.1 i|) * Real.exp (Real.pi * (2 * ρ) * ∑ i,
        |(l i : ℝ)|) := by
    rw [← Real.exp_add, complex_exp_norm_gaussian_sum_identities, ← mul_add, ← Finset.sum_add_distrib, mul_assoc, ← mul_neg]
    gcongr
    refine (neg_le_abs _).trans ((abs_im_le_norm _).trans ?_)
    rw [norm_mul, mul_assoc, Complex.norm_two]
    gcongr
  have h3 := (hK' l).trans (mul_le_mul_of_nonneg_right (le_abs_self K') (Real.exp_pos _).le)
  rw [mul_assoc]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (hK W hW l) (by positivity))
  rw [norm_mul, norm_mul, add_mul, Real.exp_add]
  exact (mul_le_mul h3 (mul_le_mul_of_nonneg_right h2 (norm_nonneg _)) (by positivity) (by
    positivity)).trans_eq
    (by ring)

private theorem theta_series_expansion_matrix_quadratic_forms_6 (z : Fin g → ℂ) (b : pair_of_fin_functions (Fin g) M) :
    theta_series_shifted_gaussian_theta_transformations M Ω z b =
    phase_root_of_unity b * ∑' l, complex_exponential_factor (2 * (shifted_polynomial_map (scale_lattice_point b) l ⬝ᵥ z)) * term Ω
      (scale_lattice_point b) l := by
  rw [theta_series_shifted_gaussian_theta_transformations, ← tsum_mul_left]
  refine tsum_congr fun l => ?_
  have e : (fun j => (l j : ℂ) + ((b.1 j : ℕ) : ℂ) / M) = shifted_polynomial_map (scale_lattice_point b) l := by
    funext j; simp [shifted_polynomial_map, scale_lattice_point]
  have e' : 2 * (shifted_polynomial_map (scale_lattice_point b) l ⬝ᵥ fun j =>
    z j + ((b.2 j : ℕ) : ℂ) / M) = embed_real_to_complex_gaussian_sum_identities (scale_lattice_point b).1 ⬝ᵥ embed_real_to_complex_gaussian_sum_identities
      (scale_lattice_point b).2 +
      2 * (shifted_polynomial_map (scale_lattice_point b) l ⬝ᵥ z) + (fun i =>
        2 * (l i : ℂ) + (scale_lattice_point b).1 i) ⬝ᵥ embed_real_to_complex_gaussian_sum_identities (scale_lattice_point b).2 := by
    simp only [dotProduct, shifted_polynomial_map, embed_real_to_complex_gaussian_sum_identities, scale_lattice_point, Finset.mul_sum,
      ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun i _ => by push_cast; ring
  simp only [e]
  rw [phase_root_of_unity, term, ← is_additive_to_multiplicative, ← is_additive_to_multiplicative, complex_exponential_factor]
  congr 1
  linear_combination Real.pi * I * e'

private theorem theta_series_derivative_matrix_quadratic_forms_3 (h : (Ω.map im).PosDef) (D : Matrix (Fin g) (Fin g) ℂ)
    (z w : Fin g → ℂ)
    (b : pair_of_fin_functions (Fin g) M) : HasDerivAt (fun s : ℂ => theta_series_shifted_gaussian_theta_transformations M (Ω + s • D) (z + s • w) b)
      (phase_root_of_unity b * (Real.pi * I * ∑' l,
        (shifted_polynomial_map (scale_lattice_point b) l ⬝ᵥ D *ᵥ shifted_polynomial_map (scale_lattice_point b) l + 2 *
        (shifted_polynomial_map (scale_lattice_point b) l ⬝ᵥ w)) *
        (complex_exponential_factor (2 * (shifted_polynomial_map (scale_lattice_point b) l ⬝ᵥ z)) * term Ω (scale_lattice_point b) l)))
          0 := by
  obtain ⟨ε, hε, K, hK⟩ := theta_series_term_bound h (scale_lattice_point b) [] (‖z‖ + ‖w‖)
  have e (s : ℂ) (l) :
    complex_exponential_factor (2 * (shifted_polynomial_map (scale_lattice_point b) l ⬝ᵥ (z + s • w))) * term (Ω + s • D)
    (scale_lattice_point b) l =
      complex_exponential_factor (s * (shifted_polynomial_map (scale_lattice_point b) l ⬝ᵥ D *ᵥ shifted_polynomial_map (scale_lattice_point b) l + 2 *
        (shifted_polynomial_map (scale_lattice_point b) l ⬝ᵥ w))) *
        (complex_exponential_factor (2 * (shifted_polynomial_map (scale_lattice_point b) l ⬝ᵥ z)) * term Ω
          (scale_lattice_point b) l) := by
    simp only [term, ← is_additive_to_multiplicative, add_mulVec, smul_mulVec, dotProduct_add, dotProduct_smul,
      smul_eq_mul]
    congr 1
    ring
  have h0 : 0 < ∑ p : Fin g × Fin g, ‖D p.1 p.2‖ + 1 := by positivity
  simp only [theta_series_expansion_matrix_quadratic_forms_6, e]
  refine (series_derivative_at_zero (lt_min one_pos (div_pos hε h0))
    (summable_exp_neg_abs_sum.mul_left K) fun l s hs => ?_).const_mul _
  rw [mem_ball_zero_iff, lt_min_iff, lt_div_iff₀ h0] at hs
  rw [← e]
  simpa only [List.map_nil, List.prod_nil, one_mul] using hK (Ω + s • D) (fun i j => by
    have := Finset.single_le_sum (f := fun p : Fin g × Fin g => ‖D p.1 p.2‖) (fun _ _ =>
      norm_nonneg _)
      (Finset.mem_univ (i, j))
    rw [Matrix.add_apply, add_sub_cancel_left, Matrix.smul_apply, norm_smul]
    exact (mul_le_mul_of_nonneg_left (by linarith) (norm_nonneg s)).trans hs.2.le) (z + s • w)
    ((norm_add_le _ _).trans (by
      rw [norm_smul]
      exact add_le_add_right (mul_le_of_le_one_left (norm_nonneg w) hs.1.le) _)) l

private theorem theta_series_directional_deriv_ratio (h : (Ω.map im).PosDef) (z : Fin g →
    ℂ) (b : pair_of_fin_functions (Fin g) M) (e : Bool)
    (p : upper_triangle_indices g) :
      deriv (fun s : ℂ => theta_series_shifted_gaussian_theta_transformations M (Ω + s • symmetric_single_entry_matrix p) z b) 0 / (2 * Real.pi * I) =
      phase_root_of_unity b * weighted_series_sum e Ω z (scale_lattice_point b) (.inr p) := by
  have form (x : Fin g → ℂ) : x ⬝ᵥ symmetric_single_entry_matrix p *ᵥ x = 2 * (x p.1.1 * x p.1.2) := by
    simp [symmetric_single_entry_matrix, add_mulVec, single_mulVec, dotProduct, Function.update_apply, mul_add,
      Finset.sum_add_distrib]
    ring
  have h1 := (theta_series_derivative_matrix_quadratic_forms_3 h (symmetric_single_entry_matrix p) z 0 b).deriv
  simp only [form, smul_zero, add_zero, dotProduct_zero, mul_zero, mul_assoc (2 : ℂ),
    tsum_mul_left] at h1
  have h2 : (Real.pi : ℂ) ≠ 0 := ofReal_ne_zero.2 Real.pi_ne_zero
  simp only [h1, weighted_series_sum, basis_expansion_function]
  field_simp

theorem theta_series_summability_3 (h : (Ω.map im).PosDef) (e : Bool) (z : Fin g →
    ℂ) (b : phase_space_pair (Fin g)) (t : extended_index_type_matrix_quadratic_forms_3 g) :
    Summable fun l =>
      ‖basis_expansion_function e (shifted_polynomial_map b l) t * (complex_exponential_factor (2 * (shifted_polynomial_map b l ⬝ᵥ z)) * term Ω b l)‖ := by
  have key (m : List (Fin g)) :
      Summable fun l =>
        ‖(m.map (shifted_polynomial_map b l)).prod * (complex_exponential_factor (2 * (shifted_polynomial_map b l ⬝ᵥ z)) * term Ω b l)‖ := by
    obtain ⟨ε, hε, K, hK⟩ := theta_series_term_bound h b m ‖z‖
    exact (summable_exp_neg_abs_sum.mul_left K).of_nonneg_of_le (fun _ => norm_nonneg _)
      (hK Ω (fun _ _ => by simpa using hε.le) z le_rfl)
  rcases t with (e' | j) | p
  · by_cases q : e' = e
    · simpa only [basis_expansion_function, ite_eq_left q, List.map_nil, List.prod_nil] using key []
    · simpa only [basis_expansion_function, ite_eq_right q, zero_mul, norm_zero] using summable_zero
  · cases e
    · simp [basis_expansion_function]
    · simpa [basis_expansion_function] using key [j]
  · simpa [basis_expansion_function] using key [p.1.1, p.1.2]

theorem theta_series_lattice_shift_matrix_quadratic_forms_3 (e : Bool) (z : Fin g → ℂ) (b : phase_space_pair (Fin g))
    (l : (Fin g → ℤ) × (Fin g → ℤ)) :
    weighted_series_sum e Ω z (b + cast_integer_to_real_pair l) = complex_exponential_factor ((l.1 ⬝ᵥ l.2 : ℤ) + symplectic_form_gaussian_sum_identities b
      (cast_integer_to_real_pair l)) • weighted_series_sum e Ω z b := by
  funext t
  rw [Pi.smul_apply, smul_eq_mul, weighted_series_sum, weighted_series_sum, ← (Equiv.addRight l.1).tsum_eq (fun n =>
    basis_expansion_function e (shifted_polynomial_map b n) t * (complex_exponential_factor (2 * (shifted_polynomial_map b n ⬝ᵥ z)) * term Ω b n)),
      ← tsum_mul_left]
  refine tsum_congr fun n => ?_
  have e₁ : shifted_polynomial_map (b + cast_integer_to_real_pair l) n = shifted_polynomial_map b (n + l.1) := by
    funext i; simp [shifted_polynomial_map, cast_integer_to_real_pair]; ring
  have e₂ : (fun i => 2 * (n i : ℂ) + (b + cast_integer_to_real_pair l).1 i) ⬝ᵥ embed_real_to_complex_gaussian_sum_identities
    (b + cast_integer_to_real_pair l).2 =
      ((l.1 ⬝ᵥ l.2 : ℤ) + symplectic_form_gaussian_sum_identities b (cast_integer_to_real_pair l)) + (fun i =>
        2 * ((n + l.1) i : ℂ) + b.1 i) ⬝ᵥ embed_real_to_complex_gaussian_sum_identities b.2 +
        2 * (n ⬝ᵥ l.2 : ℤ) := by
    simp only [dotProduct, symplectic_form_gaussian_sum_identities, embed_real_to_complex_gaussian_sum_identities, cast_integer_to_real_pair, Prod.fst_add, Prod.snd_add,
      Pi.add_apply]
    push_cast
    simp only [Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun i _ => by ring
  rw [Equiv.coe_addRight, term, term, e₁, e₂, ← add_assoc, is_additive_to_multiplicative _ (2 * _),
    complex_exp_even_integer, mul_one,
    add_left_comm, is_additive_to_multiplicative]
  ring

theorem eisenstein_series_inl (h : valid_kahler_potential P.1) (b : pair_of_fin_functions (Fin g) M) :
    witt_vector_component M P (.inl b) = phase_root_of_unity b • weighted_series_sum false P.1 0 (scale_lattice_point b) := by
  funext t
  rw [Pi.smul_apply, smul_eq_mul]
  rcases t with (e | j) | p
  · cases e <;> simp [witt_vector_component, evaluation_map_matrix_quadratic_forms, weighted_series_sum, basis_expansion_function, theta_series_zero_linear_term, theta_series_expansion_matrix_quadratic_forms_6]
  · simp [witt_vector_component, evaluation_map_matrix_quadratic_forms, weighted_series_sum, basis_expansion_function]
  · exact theta_series_directional_deriv_ratio h.2 0 b false p

theorem eisenstein_series_inr (h : valid_kahler_potential P.1) (b : pair_of_fin_functions (Fin g) M) :
    witt_vector_component M P (.inr b) = phase_root_of_unity b • weighted_series_sum true P.1 P.2 (scale_lattice_point b) := by
  funext t
  rw [Pi.smul_apply, smul_eq_mul]
  rcases t with (e | j) | p
  · cases e <;> simp [witt_vector_component, evaluation_map_matrix_quadratic_forms, weighted_series_sum, basis_expansion_function, theta_series_expansion_matrix_quadratic_forms_6]
  · have h1 := (theta_series_derivative_matrix_quadratic_forms_3 h.2 0 P.2 (Pi.single j 1) b).deriv
    simp only [smul_zero, add_zero, zero_mulVec, dotProduct_zero, zero_add, dotProduct_single,
      mul_one,
      mul_assoc (2 : ℂ), tsum_mul_left, ← Pi.single_smul', smul_eq_mul] at h1
    have h2 : (Real.pi : ℂ) ≠ 0 := ofReal_ne_zero.2 Real.pi_ne_zero
    simp only [witt_vector_component, evaluation_map_matrix_quadratic_forms, Sum.elim_inr, h1, weighted_series_sum, basis_expansion_function, ite_true]
    field_simp
  · exact theta_series_directional_deriv_ratio h.2 P.2 b true p

theorem has_deriv_at_shifted_sum (h : valid_kahler_potential P.1) (b : pair_of_fin_functions (Fin g) M) (w : Fin g →
    ℂ) :
    HasDerivAt (fun t : ℂ => theta_series_shifted_gaussian_theta_transformations M P.1 (P.2 + t • w) b)
      (2 * Real.pi * I * ∑ j, witt_vector_component M P (.inr b) (.inl (.inr j)) * w j) 0 := by
  have h1 := theta_series_derivative_matrix_quadratic_forms_3 h.2 0 P.2 w b
  simp only [smul_zero, add_zero, zero_mulVec, dotProduct_zero, zero_add, mul_assoc (2 : ℂ),
    tsum_mul_left] at h1
  convert h1 using 1
  have h2 := hasSum_sum (s := Finset.univ) fun j _ =>
    (theta_series_summability_3 h.2 true P.2 (scale_lattice_point b)
      (.inl (.inr j))).of_norm.hasSum.mul_right (w j)
  have h3 : ∑' l,
    shifted_polynomial_map (scale_lattice_point b) l ⬝ᵥ w *
    (complex_exponential_factor (2 * (shifted_polynomial_map (scale_lattice_point b) l ⬝ᵥ P.2)) * term P.1 (scale_lattice_point b) l) =
      ∑ j, weighted_series_sum true P.1 P.2 (scale_lattice_point b) (.inl (.inr j)) * w j := by
    refine Eq.trans (tsum_congr fun l => ?_) h2.tsum_eq
    rw [dotProduct, Finset.sum_mul]
    exact Finset.sum_congr rfl fun j _ => by simp only [basis_expansion_function, ite_true]; ring
  simp only [h3, eisenstein_series_inr h, Pi.smul_apply, smul_eq_mul, mul_assoc, ← Finset.mul_sum]
  ring

end matrix_quadratic_forms

end

section

open multivariate_polynomial_homogeneous.gaussian_sum_identities
namespace matrix_quadratic_forms

open Matrix Complex bounded_height_framework.gaussian_theta_transformations multivariable_power_series_bounds

variable {g M : ℕ}

private noncomputable def shifted_nat_abs_squared_finsupp (k : ℤ) (v : Fin g → ℤ) : Sym2 (Fin g) ⊕ Fin g →₀ ℕ :=
  Finsupp.equivFunOnFinite.symm (Sum.elim (sym2_nat_abs_sq v) fun i => (v i + k).natAbs ^ 2)

private theorem natAbs_le_degree_of_shifted_finsupp (k : ℤ) (v : Fin g → ℤ) (i : Fin g) :
    (v i).natAbs ≤ (shifted_nat_abs_squared_finsupp k v).degree := by
  refine le_trans ?_ (Finsupp.le_degree (.inl s(i, i)) _)
  change _ ≤ (v i + v i).natAbs ^ 2
  exact le_trans (by omega) (Nat.le_self_pow two_ne_zero _)

private theorem term_rewrite_identity (e : Bool) (b : pair_of_fin_functions (Fin g) M) {l v : Fin g → ℤ}
    (h : ∀ i, M * shifted_polynomial_map (scale_lattice_point b) l i = v i) (ξ : Sym2 (Fin g) ⊕ Fin g → ℂ) :
    (if e then multivariable_exponential_character (sym2_finsupp_zero_or_m_sq g M) ξ else 1) *
      (complex_exponential_factor (2 * (shifted_polynomial_map (scale_lattice_point b) l ⬝ᵥ if e then (construct_lattice_from_symmetric_data M ξ).2 else 0)) *
        term (construct_lattice_from_symmetric_data M ξ).1 (scale_lattice_point b) l) =
      complex_exponential_factor ((fun i => 2 * (l i : ℂ) + (scale_lattice_point b).1 i) ⬝ᵥ embed_real_to_complex_gaussian_sum_identities
        (scale_lattice_point b).2) *
        multivariable_exponential_character (shifted_nat_abs_squared_finsupp (if e then M else 0) v) ξ := by
  have h1 : ∀ k : ℤ, ∑ s, shifted_nat_abs_squared_finsupp k v s * ξ s =
      shifted_polynomial_map (scale_lattice_point b) l ⬝ᵥ scaled_symmetric_matrix M (ξ ∘ .inl) *ᵥ shifted_polynomial_map
        (scale_lattice_point b) l + ∑ i, (v i + k) ^ 2 * ξ (.inr i) := fun k => by
    rw [Fintype.sum_sum_type, bilinear_form_expansion_matrix_quadratic_forms h]
    refine congrArg₂ _ rfl (Finset.sum_congr rfl fun i _ => ?_)
    change (((v i + k).natAbs ^ 2 : ℕ) : ℂ) * _ = _
    rw [← Int.cast_natCast, Nat.cast_pow, Int.natAbs_sq]
    push_cast
    rfl
  have h2 : shifted_polynomial_map (scale_lattice_point b) l ⬝ᵥ (construct_lattice_from_symmetric_data M ξ).1 *ᵥ shifted_polynomial_map
    (scale_lattice_point b) l =
      shifted_polynomial_map (scale_lattice_point b) l ⬝ᵥ scaled_symmetric_matrix M (ξ ∘ .inl) *ᵥ shifted_polynomial_map
        (scale_lattice_point b) l + ∑ i, (v i : ℂ) ^ 2 * ξ (.inr i) := by
    simp only [construct_lattice_from_symmetric_data, add_mulVec, dotProduct_add, ← h]
    refine congrArg₂ _ rfl (Finset.sum_congr rfl fun i _ => ?_)
    rw [mulVec_diagonal]
    ring
  rw [term, h2, multivariable_exponential_character, multivariable_exponential_character, h1]
  cases e with
  | false =>
    simp only [complex_exponential_factor, Bool.false_eq_true, ite_false, dotProduct_zero, ← exp_add, Int.cast_zero,
      one_mul]
    congr 1
    simp only [add_zero]
    ring
  | true =>
    have h3 : ∑ i, (v i + M : ℂ) ^ 2 * ξ (.inr i) = ∑ i, (v i : ℂ) ^ 2 * ξ (.inr i) +
        2 * (shifted_polynomial_map (scale_lattice_point b) l ⬝ᵥ (construct_lattice_from_symmetric_data M ξ).2) + ∑ s,
          sym2_finsupp_zero_or_m_sq g M s * ξ s := by
      simp only [Fintype.sum_sum_type, sym2_finsupp_zero_or_m_sq, construct_lattice_from_symmetric_data, dotProduct, ← h,
        Finset.mul_sum,
        Finsupp.coe_equivFunOnFinite_symm, Sum.elim_inl, Sum.elim_inr, Pi.zero_apply, Nat.cast_zero,
          zero_mul,
        Finset.sum_const_zero, zero_add, ← Finset.sum_add_distrib, Nat.cast_pow]
      exact Finset.sum_congr rfl fun i _ => by ring
    simp only [complex_exponential_factor, ite_true, ← exp_add, Int.cast_natCast, h3]
    congr 1
    ring

private theorem bounded_growth_of_product (e : Bool) (b : pair_of_fin_functions (Fin g) M) (t : extended_index_type_matrix_quadratic_forms_3 g)
    {c : ℂ} {A : ℕ}
    {p : (Fin g → ℤ) → ℤ} (hp : ∀ v n, (∀ i, (v i).natAbs ≤ n) → (p v).natAbs ≤ (n + 2) ^ A)
    (hw : ∀ (v : Fin g → ℤ) (x : Fin g → ℂ), (∀ i, M * x i = v i) → c * basis_expansion_function e x t = p v) :
    bounded_order_power_series_expansion {ξ | valid_kahler_potential (construct_lattice_from_symmetric_data M ξ).1} (A + 2 * g) fun ξ =>
      (if e then multivariable_exponential_character (sym2_finsupp_zero_or_m_sq g M) ξ else 1) *
        (c * weighted_series_sum e (construct_lattice_from_symmetric_data M ξ).1 (if e then (construct_lattice_from_symmetric_data M ξ).2 else 0)
          (scale_lattice_point b) t) := by
  let v : (Fin g → ℤ) → Fin g → ℤ := fun l i => M * l i + (b.1 i : ℕ)
  have boolean_component_weight : ∀ l i, (M : ℂ) * shifted_polynomial_map (scale_lattice_point b) l i = v l i := fun l i => by
    have : (M : ℂ) ≠ 0 := Nat.cast_ne_zero.2 (b.1 i).pos.ne'
    simp only [shifted_polynomial_map, scale_lattice_point, v]
    push_cast
    field_simp
  have log_height_bound : ∀ ξ l,
    p (v l) * complex_exponential_factor ((fun i => 2 * (l i : ℂ) + (scale_lattice_point b).1 i) ⬝ᵥ embed_real_to_complex_gaussian_sum_identities
    (scale_lattice_point b).2) *
      multivariable_exponential_character (shifted_nat_abs_squared_finsupp (if e then M else 0) (v l)) ξ =
      (if e then multivariable_exponential_character (sym2_finsupp_zero_or_m_sq g M) ξ else 1) *
        (c * (basis_expansion_function e (shifted_polynomial_map (scale_lattice_point b) l) t *
        (complex_exponential_factor (2 * (shifted_polynomial_map (scale_lattice_point b) l ⬝ᵥ if e then (construct_lattice_from_symmetric_data M ξ).2 else 0)) *
          term (construct_lattice_from_symmetric_data M ξ).1 (scale_lattice_point b) l))) := fun ξ l => by
    rw [mul_assoc, ← term_rewrite_identity e b (boolean_component_weight l), ← hw _ _ (boolean_component_weight l)]
    ring
  simp only [weighted_series_sum, ← tsum_mul_left, ← log_height_bound]
  refine summable_series_growth_bound (fun l => ?_) (fun d => ?_) fun ξ hξ => ?_
  · refine ((is_sum_of_finite_order_roots.valuation_int_cast (p (v l))).mul (.is_of_fin_order_one (finite_order_quadratic_form b l))).mono ?_
    exact (mul_one _).trans_le (hp _ _ (natAbs_le_degree_of_shifted_finsupp _ (v l)))
  · obtain ⟨s, hs, hl⟩ := bounded_integer_vector_finiteness b d.degree
    exact ⟨s, hs, fun l e => hl l fun i => e ▸ natAbs_le_degree_of_shifted_finsupp _ (v l) i⟩
  · simp only [log_height_bound]
    exact ((theta_series_summability_3 hξ.2 e _ (scale_lattice_point b) t).of_norm.mul_left _).mul_left
      _

private theorem surjective_phase_structure.bounded_growth_with_right_condition (hM : M ≠ 0) (s : surjective_phase_structure g M)
    (r : doubled_state_space g M)
    (t : extended_index_type_matrix_quadratic_forms_3 g) {c : ℂ} {A : ℕ} {p : (Fin g → ℤ) → ℤ}
    (hp : ∀ v n, (∀ i, (v i).natAbs ≤ n) → (p v).natAbs ≤ (n + 2) ^ A)
    (hw : ∀ (v : Fin g → ℤ) (x : Fin g → ℂ), (∀ i, M * x i = v i) →
      c * basis_expansion_function r.isRight x t = p v) :
    bounded_order_power_series_expansion {ξ | valid_kahler_potential (construct_lattice_from_symmetric_data M ξ).1} (A + 2 * g) fun ξ =>
      (if r.isRight then multivariable_exponential_character (sym2_finsupp_zero_or_m_sq g M) ξ else 1) *
        (c * s.prodLift_x (construct_lattice_from_symmetric_data M ξ) r t) := by
  have h1 : IsOfFinOrder (s.phase r) :=
    isOfFinOrder_iff_pow_eq_one.2 ⟨_, by positivity, s.root_of_unity_inner_product r⟩
  have h2 (b : pair_of_fin_functions (Fin g) M) : IsOfFinOrder (phase_root_of_unity b) :=
    isOfFinOrder_iff_pow_eq_one.2 ⟨_, by positivity, phase_is_root_of_unity b⟩
  cases r with
  | inl b =>
    refine (((bounded_growth_of_product false (s.left b) t hp hw).is_of_fin_order_mul_const (h2 (s.left b))).is_of_fin_order_mul_const
      h1).congr
      fun ξ hξ => ?_
    simp only [prodLift_x, Sum.map_inl, eisenstein_series_inl hξ, Pi.smul_apply, smul_eq_mul, Sum.isRight_inl,
      Bool.false_eq_true,
      ite_false]
    ring
  | inr b =>
    refine (((bounded_growth_of_product true (s.right b) t hp hw).is_of_fin_order_mul_const (h2 (s.right b))).is_of_fin_order_mul_const
      h1).congr
      fun ξ hξ => ?_
    simp only [prodLift_x, Sum.map_inr, eisenstein_series_inr hξ, Pi.smul_apply, smul_eq_mul, Sum.isRight_inr,
      ite_true]
    ring

theorem surjective_phase_structure.bounded_growth_base_case (hM : M ≠ 0) (s : surjective_phase_structure g M)
    (r : doubled_state_space g M) (e : Bool) :
    bounded_order_power_series_expansion {ξ | valid_kahler_potential (construct_lattice_from_symmetric_data M ξ).1} (2 * g) fun ξ =>
      (if r.isRight then multivariable_exponential_character (sym2_finsupp_zero_or_m_sq g M) ξ else 1) * s.prodLift_x (construct_lattice_from_symmetric_data M ξ) r
        (.inl (.inl e)) := by
  have key := s.bounded_growth_with_right_condition hM r (.inl (.inl e)) (c := 1) (A := 0) (p := fun _ =>
    if e = r.isRight then 1 else 0)
    (fun _ _ _ => by split_ifs <;> simp) fun _ _ _ => by simp [basis_expansion_function]
  simpa only [one_mul, zero_add] using key

private theorem surjective_phase_structure.bounded_growth_scaled_by_M_sq (hM : M ≠ 0) (s : surjective_phase_structure g M)
    (r : doubled_state_space g M)
    (t : extended_index_type_matrix_quadratic_forms_3 g) :
      bounded_order_power_series_expansion {ξ | valid_kahler_potential (construct_lattice_from_symmetric_data M ξ).1} (M ^ 2 + M + 2 + 2 * g) fun ξ =>
      (if r.isRight then multivariable_exponential_character (sym2_finsupp_zero_or_m_sq g M) ξ else 1) *
        (M ^ 2 * s.prodLift_x (construct_lattice_from_symmetric_data M ξ) r t) := by
  rcases t with (e | j) | q
  · refine (s.bounded_growth_with_right_condition hM r _ (A := M ^ 2) (p := fun _ => if e = r.isRight then M ^ 2 else 0)
      (fun _ n _ => ?_) fun _ _ _ => by simp [basis_expansion_function]).mono (by omega)
    split_ifs
    · rw [Int.natAbs_pow, Int.natAbs_natCast]
      exact (Nat.lt_pow_self (by omega)).le
    · exact Nat.zero_le _
  · refine (s.bounded_growth_with_right_condition hM r _ (A := M + 1) (p := fun v => if r.isRight then M * v j else 0)
      (fun v n h => ?_) fun v x h => ?_).mono (by omega)
    · split_ifs
      · rw [Int.natAbs_mul, Int.natAbs_natCast, pow_succ]
        exact Nat.mul_le_mul (Nat.lt_pow_self (by omega)).le ((h j).trans (Nat.le_add_right _ _))
      · exact Nat.zero_le _
    · simp only [basis_expansion_function]
      split_ifs
      · rw [Int.cast_mul, ← h, Int.cast_natCast]
        ring
      · simp
  · refine (s.bounded_growth_with_right_condition hM r _ (A := 2) (p := fun v => v q.1.1 * v q.1.2) (fun v n h => ?_)
      fun v x h => ?_).mono (by omega)
    · rw [Int.natAbs_mul, sq]
      exact Nat.mul_le_mul ((h _).trans (Nat.le_add_right _ _)) ((h _).trans (Nat.le_add_right _ _))
    · simp only [basis_expansion_function, Int.cast_mul, ← h]
      ring

theorem surjective_phase_structure.bounded_growth_determinant_product (hM : M ≠ 0) (s : surjective_phase_structure g M) {ι : Type}
    [Fintype ι]
    [DecidableEq ι] (f : ι → doubled_state_space g M) (u : ι → extended_index_type_matrix_quadratic_forms_3 g) :
    bounded_order_power_series_expansion {ξ | valid_kahler_potential (construct_lattice_from_symmetric_data M ξ).1}
      (4 * (Fintype.card ι * (M ^ 2 + M + 2 + 2 * g +
      Fintype.card (Sym2 (Fin g) ⊕ Fin g)) + (Fintype.card ι).factorial + Fintype.card
        (Sym2 (Fin g) ⊕ Fin g))) fun ξ =>
      multivariable_exponential_character (sym2_finsupp_zero_or_m_sq g M) ξ ^ (4 * (Finset.univ.filter fun i =>
        (f i).isRight).card) *
        ((M ^ (8 * Fintype.card ι) : ℕ) * (of fun i j =>
          s.prodLift_x (construct_lattice_from_symmetric_data M ξ) (f i) (u j)).det ^ 4) := by
  have det_bound_divisibility := bounded_order_power_series_expansion.det (F := fun ξ => of fun i j =>
    (if (f i).isRight then multivariable_exponential_character (sym2_finsupp_zero_or_m_sq g M) ξ
    else 1) * (M ^ 2 * s.prodLift_x (construct_lattice_from_symmetric_data M ξ) (f i) (u j))) fun i j =>
      s.bounded_growth_scaled_by_M_sq hM (f i) (u j)
  refine (det_bound_divisibility.pow 4).congr fun ξ _ => ?_
  have e : (of fun i j => (M : ℂ) ^ 2 * s.prodLift_x (construct_lattice_from_symmetric_data M ξ) (f i) (u j)) =
      (M : ℂ) ^ 2 • of fun i j => s.prodLift_x (construct_lattice_from_symmetric_data M ξ) (f i) (u j) := rfl
  refine (congrArg (· ^ 4) (det_mul_column _ (of fun i j =>
    (M : ℂ) ^ 2 * s.prodLift_x (construct_lattice_from_symmetric_data M ξ) (f i) (u j)))).trans ?_
  rw [e, det_smul, Finset.prod_ite, Finset.prod_const_one, Finset.prod_const]
  push_cast
  ring

end matrix_quadratic_forms

end
