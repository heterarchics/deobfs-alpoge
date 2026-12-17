import Proofs.complex_slice_analyticity
import Proofs.complex_exp_properties
import Proofs.empty_module_placeholder_2

section

open multivariate_polynomial_homogeneous.gaussian_sum_identities
namespace matrix_quadratic_forms

open MvPolynomial NumberField Height Module Matrix

section
variable {ν : Type} [Fintype ν] [DecidableEq ν]

noncomputable def eval_quadratic_form_on_lattice (M : ℕ) (Ω : Matrix ν ν ℂ) (b : pair_of_fin_functions ν M) : ℂ :=
  gauss_sum_shifted Ω (scale_lattice_point b)

noncomputable def gaussian_sum_kernel (Ω : Matrix ν ν ℂ) (a : phase_space_pair ν) (j : Option ν) : ℂ :=
  ∑' l : ν → ℤ, j.elim 1 (fun i => (l i : ℂ) + a.1 i) *
    complex_exponential_factor ((fun i => (l i : ℂ) + a.1 i) ⬝ᵥ Ω *ᵥ (fun i => (l i : ℂ) + a.1 i) + (fun i =>
      2 * (l i : ℂ) + a.1 i) ⬝ᵥ embed_real_to_complex_gaussian_sum_identities a.2)

noncomputable def param_matrix (N : ℕ) (Ω : Matrix ν ν ℂ) (a : phase_space_pair ν) :
    Matrix (pair_of_fin_functions ν N) (Option ν) ℂ :=
  of fun b j => complex_exponential_factor (symplectic_form_gaussian_sum_identities (scale_lattice_point b) a) * gaussian_sum_kernel Ω
    (a + scale_lattice_point b) j

noncomputable def lift_to_away_den (N : ℕ) (Ω : Matrix ν ν ℂ) (a : phase_space_pair ν) (b : pair_of_fin_functions ν N) : ℂ :=
  param_matrix N Ω a b none

noncomputable def construction_of_derivation (N : ℕ) (Ω : Matrix ν ν ℂ) (a : phase_space_pair ν) (I : Option ν →
    pair_of_fin_functions ν N) : ℂ :=
  ((param_matrix N Ω a).submatrix I id).det

noncomputable def scaled_lattice_vector_matrix_quadratic_forms_3 (M : ℕ) (l : (ν → ℤ) × (ν → ℤ)) : phase_space_pair ν :=
  (M : ℝ)⁻¹ • cast_integer_to_real_pair l

end

def lifts_to_algebra_hom {L ι : Type} [Field L] (i : L →+* ℂ) (y : ι → L) (v : ι → ℂ) : Prop :=
  ∃ κ : ℂ, κ ≠ 0 ∧ v = κ • (i ∘ y)

structure height_data_structure_matrix_quadratic_forms (g M : ℕ) (L : Type) [Field L] where
  Ω : Matrix (Fin g) (Fin g) ℂ
  i : L →+* ℂ
  y : pair_of_fin_functions (Fin g) M → L
  symmetric_implies : valid_kahler_potential Ω
  root : ∃ ζ, i ζ = complex_exponential_factor (1 / M ^ 2)
  polarization_condition_dual_rational_subgroup : lifts_to_algebra_hom i y (eval_quadratic_form_on_lattice M Ω)

def log_height_bound_matrix_quadratic_forms_4 (g M : ℕ) (C : ℕ → ℕ) : Prop :=
  ∀ (L : Type) [Field L] [NumberField L] (z : height_data_structure_matrix_quadratic_forms g M L),
  logHeight z.y ≤ C (finrank ℚ L) * (1 + Real.log |(discr L : ℝ)|)

def height_bound_family (M : ℕ → ℕ) (C : ℕ → ℕ → ℕ) : Prop := ∀ g, M g ≠ 0 ∧ 8 ∣ M g ∧ log_height_bound_matrix_quadratic_forms_4 g (M g) (C g)

def nonvanishing_submatrix_det (g N : ℕ) : Prop :=
  ∀ Ω : Matrix (Fin g) (Fin g) ℂ, valid_kahler_potential Ω → ∀ a, construction_of_derivation N Ω a ≠ 0

def schmidt_blow_up_height_bound (g N M c : ℕ) : Prop :=
  ∀ (L : Type) [Field L] [NumberField L] (z : height_data_structure_matrix_quadratic_forms g M L) l w,
  lifts_to_algebra_hom z.i w (construction_of_derivation N z.Ω (scaled_lattice_vector_matrix_quadratic_forms_3 M l)) →
    (g + 2) * logHeight z.y ≤ logHeight w + c * finrank ℚ L

def computable_good_parameters : Prop := ∃ (N : ℕ → ℕ) (c : ℕ → ℕ → ℕ), Computable N ∧ Computable₂ c ∧
  ∀ g, N g ≠ 0 ∧ 8 ∣ N g ∧ nonvanishing_submatrix_det g (N g) ∧ ∀ M ≠ 0, N g ∣ M → schmidt_blow_up_height_bound g (N g) M (c g M)

def homogeneous_polynomial_derivative_vanishing : Prop :=
  ∀ (g N k : ℕ) (Ω : Matrix (Fin g) (Fin g) ℂ) (Q : MvPolynomial (pair_of_fin_functions (Fin g) N) ℂ),
  valid_kahler_potential Ω →
  Q.IsHomogeneous k → (∀ a, eval (lift_to_away_den N Ω a) Q = 0) →
    ∀ a j, ∑ b, eval (lift_to_away_den N Ω a) (pderiv b Q) * param_matrix N Ω a b j = 0

def height_preserving_approximation : Prop :=
  ∀ (g N M : ℕ) (L : Type) [Field L] [NumberField L] (z : height_data_structure_matrix_quadratic_forms g M L), M ≠ 0 → N ∣ M →
  ∀ l, ∃ x, lifts_to_algebra_hom z.i x (lift_to_away_den N z.Ω (scaled_lattice_vector_matrix_quadratic_forms_3 M l)) ∧ logHeight x ≤ logHeight z.y

def weighted_homogeneous_nonvanishing_matrix_quadratic_forms_4 : Prop := ∀ (g N M k r : ℕ) (Ω : Matrix (Fin g) (Fin g) ℂ)
  (S : Finset (MvPolynomial (Fin r × pair_of_fin_functions (Fin g) N) ℂ)), valid_kahler_potential Ω → Even N → M ≠ 0 →
    N * k.factorial ∣ M →
  ∑ H ∈ S, H.totalDegree ≤ k →
  (∀ H ∈ S, (∃ d : Fin r → ℕ, H.IsWeightedHomogeneous (fun v => Pi.single v.1 1) d) ∧
    ∃ a : Fin r → phase_space_pair (Fin g), eval (fun v => lift_to_away_den N Ω (a v.1) v.2) H ≠ 0) →
  ∃ l : Fin r → _, ∀ H ∈ S, eval (fun v => lift_to_away_den N Ω (scaled_lattice_vector_matrix_quadratic_forms_3 M (l v.1)) v.2) H ≠ 0

def spec_map_vanishing (k : ℕ → ℕ → ℕ) : Prop :=
  ∀ (g N M : ℕ) (L : Type) [Field L] [NumberField L] (z : height_data_structure_matrix_quadratic_forms g M L),
  Even N → nonvanishing_submatrix_det g N → M ≠ 0 → N * (k g N).factorial ∣ M →
  ∃ (f : Option (Fin g) → pair_of_fin_functions (Fin g) N) (d : ℕ) (ρ : pair_of_fin_functions (Fin g) N →
    (Fin d → Option (Option (Fin g))) → L), d ≤ k g N ∧
    (∀ (Q : MvPolynomial (Option (Fin g)) ℂ) n, Q.IsHomogeneous n →
      (∀ a, eval (lift_to_away_den N z.Ω a ∘ f) Q = 0) → Q = 0) ∧
    logHeight (fun s : _ × _ => ρ s.1 s.2) ≤ k g N * (logHeight z.y + finrank ℚ L) ∧
    ∀ b ∉ Set.range f, let Q : MvPolynomial _ ℂ := ∑ m, C (z.i (ρ b m)) * ∏ j, X ((m j).elim b f)
      (∀ a, eval (lift_to_away_den N z.Ω a) Q = 0) ∧ ∃ a, eval (lift_to_away_den N z.Ω a) (pderiv b Q) ≠ 0

def dual_extension_main_theorem : Prop := ∀ (e : ℕ → ℕ) (k : ℕ → ℕ → ℕ), ∃ m r : ℕ → ℕ → ℕ,
  (Computable e → Computable₂ k → Computable₂ m ∧ Computable₂ r) ∧ ∀ C, elimination_height_bounds.growth_valuation_discriminant_bounds e C →
    homogeneous_polynomial_derivative_vanishing →
    height_preserving_approximation → weighted_homogeneous_nonvanishing_matrix_quadratic_forms_4 → spec_map_vanishing k → ∀ g N c, N ≠ 0 → Even N → nonvanishing_submatrix_det g N →
      schmidt_blow_up_height_bound g N (N * (m g N + 1)) c →
        log_height_bound_matrix_quadratic_forms_4 g (N * (m g N + 1)) fun d => r g N * (c + 1) * d + ∑ n ∈ Finset.range (r g N), C n d

def conjecture_composite_statement : Prop := ∀ e C, elimination_height_bounds.growth_valuation_discriminant_bounds e C →
  (∃ M C', height_bound_family M C' ∧ (Computable₂ C → ∀ g, Computable (C' g))) ∧
    (Computable e → Computable₂ C → ∃ M C', Computable M ∧ Computable₂ C' ∧ height_bound_family M C')

end matrix_quadratic_forms

end

section

open multivariate_polynomial_homogeneous.gaussian_sum_identities
namespace matrix_quadratic_forms

open Matrix Complex Topology

variable {ν : Type} [Fintype ν] [DecidableEq ν] {Ω : Matrix ν ν ℂ}

def shifted_polynomial_map (a : phase_space_pair ν) (l : ν → ℤ) (i : ν) : ℂ := (l i : ℂ) + a.1 i

noncomputable def term (Ω : Matrix ν ν ℂ) (a : phase_space_pair ν) (l : ν → ℤ) : ℂ :=
  complex_exponential_factor (shifted_polynomial_map a l ⬝ᵥ Ω *ᵥ shifted_polynomial_map a l + (fun i => 2 * (l i : ℂ) + a.1 i) ⬝ᵥ embed_real_to_complex_gaussian_sum_identities a.2)

omit [DecidableEq ν] in
theorem series_expansion_identity (a : phase_space_pair ν) (j : Option ν) :
    gaussian_sum_kernel Ω a j = ∑' l, j.elim 1 (shifted_polynomial_map a l) * term Ω a l := rfl

omit [DecidableEq ν] in
theorem term_norm_formula (a : phase_space_pair ν) (l : ν → ℤ) : ‖term Ω a l‖ =
    Real.exp (-(Real.pi * ((fun i => (l i : ℝ) + a.1 i) ⬝ᵥ Ω.map im *ᵥ fun i =>
      (l i : ℝ) + a.1 i))) := by
  have e : shifted_polynomial_map a l = embed_real_to_complex_gaussian_sum_identities fun i => (l i : ℝ) + a.1 i := by
    funext i; simp [shifted_polynomial_map, embed_real_to_complex_gaussian_sum_identities]
  have e' : (fun i => 2 * (l i : ℂ) + a.1 i) = embed_real_to_complex_gaussian_sum_identities fun i => 2 * (l i : ℝ) + a.1 i := by
    funext i; simp [embed_real_to_complex_gaussian_sum_identities]
  rw [term, complex_exp_norm_gaussian_sum_identities, e, e', complex_map_dot_product, add_im, ofReal_im, add_zero,
    dot_product_im_of_real_complex, imag_part_omega_map]

omit [DecidableEq ν] in
theorem term_decay_bound (h : (Ω.map im).PosDef) (a : phase_space_pair ν) (R : ℝ) :
    ∃ ε > 0, ∃ K : ℝ, ∀ W : Matrix ν ν ℂ,
    (∀ i j, ‖W i j - Ω i j‖ ≤ ε) → ∀ l : ν → ℤ,
      Real.exp (R * ∑ i, |(l i : ℝ)|) * ‖term W a l‖ ≤ K * Real.exp (-∑ i, |(l i : ℝ)|) := by
  obtain ⟨c, c0, hc⟩ := posdef_l1_squared_bound h
  refine ⟨c / 2, by
    positivity, Real.exp ((|R| + 1) * ∑ i, |a.1 i| + (|R| + 1) ^ 2 / (4 * c)), fun W hW l => ?_⟩
  rw [term_norm_formula, ← Real.exp_add, ← Real.exp_add, Real.exp_le_exp]
  set x : ν → ℝ := fun i => (l i : ℝ) + a.1 i with hx
  have h1 := hc x
  have h2 : |x ⬝ᵥ (W.map im - Ω.map im) *ᵥ x| ≤ c / 2 * (∑ i, |x i|) * ∑ i, |x i| := by
    refine dot_product_bound_by_linf _ _ fun i => ?_
    change |(W.map im - Ω.map im) i ⬝ᵥ x| ≤ _
    rw [dotProduct_comm]
    exact dot_product_bound_by_linf _ _ fun j => (abs_im_le_norm (W i j - Ω i j)).trans (hW i j)
  have h3 : ∑ i, |(l i : ℝ)| ≤ ∑ i, |x i| + ∑ i, |a.1 i| := by
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_le_sum fun i _ => by simpa [hx] using abs_sub (x i) (a.1 i)
  have t0 : 0 ≤ ∑ i, |(l i : ℝ)| := Finset.sum_nonneg fun _ _ => abs_nonneg _
  rw [sub_mulVec, dotProduct_sub] at h2
  generalize ∑ i, |x i| = s at h1 h2 h3
  have h4 : (|R| + 1) * s - (|R| + 1) ^ 2 / (4 * c) ≤ c * s ^ 2 := by
    have : 0 ≤ (2 * c * s - (|R| + 1)) ^ 2 / (4 * c) := by positivity
    have e : (2 * c * s - (|R| + 1)) ^ 2 / (4 * c) =
      c * s ^ 2 - (|R| + 1) * s + (|R| + 1) ^ 2 / (4 * c) := by field_simp; ring
    linarith
  have h5 : c / 2 * s ^ 2 ≤ x ⬝ᵥ W.map im *ᵥ x := by nlinarith [(abs_le.1 h2).1]
  have reduction_coordinate_height_dichotomy := mul_le_mul Real.two_le_pi h5 (by positivity) Real.pi_pos.le
  have h7 := mul_le_mul_of_nonneg_left h3 (show 0 ≤ |R| + 1 by positivity)
  have z_sub_x_ne_zero := mul_le_mul_of_nonneg_right (le_abs_self R) t0
  linarith

omit [DecidableEq ν] in
theorem product_term_growth_bound (a : phase_space_pair ν) (m : List ν) : ∃ K : ℝ, ∀ l : ν → ℤ,
    ‖(m.map (shifted_polynomial_map a l)).prod‖ ≤ K * Real.exp (m.length * ∑ i, |(l i : ℝ)|) := by
  induction m with
  | nil => exact ⟨1, by simp⟩
  | cons i m ih =>
    obtain ⟨K, hK⟩ := ih
    refine ⟨(1 + |a.1 i|) * K, fun l => ?_⟩
    have t0 : 0 ≤ ∑ i, |(l i : ℝ)| := Finset.sum_nonneg fun _ _ => abs_nonneg _
    have h1 : |(l i : ℝ)| ≤ ∑ i, |(l i : ℝ)| :=
      Finset.single_le_sum (f := fun i => |(l i : ℝ)|) (fun _ _ => abs_nonneg _) (Finset.mem_univ i)
    have h2 := Real.add_one_le_exp (∑ i, |(l i : ℝ)|)
    have h3 : ‖shifted_polynomial_map a l i‖ ≤ (1 + |a.1 i|) * Real.exp (∑ i, |(l i : ℝ)|) := by
      refine (norm_add_le _ _).trans ?_
      rw [norm_intCast, norm_real, Real.norm_eq_abs]
      nlinarith [abs_nonneg (a.1 i)]
    rw [List.map_cons, List.prod_cons, norm_mul, List.length_cons, Nat.cast_succ,
      add_mul (m.length : ℝ), one_mul,
      Real.exp_add]
    exact (mul_le_mul h3 (hK l) (norm_nonneg _) (by positivity)).trans_eq (by ring)

theorem summable_product_times_term (h : (Ω.map im).PosDef) (a : phase_space_pair ν) (m : List ν) :
    Summable fun l => ‖(m.map (shifted_polynomial_map a l)).prod * term Ω a l‖ := by
  obtain ⟨K, hK⟩ := product_term_growth_bound a m
  obtain ⟨ε, ε0, K', hK'⟩ := term_decay_bound h a m.length
  refine (summable_exp_neg_abs_sum.mul_left (|K| * K')).of_nonneg_of_le (fun _ =>
    norm_nonneg _) fun l => ?_
  rw [norm_mul, mul_assoc]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (hK' Ω (fun i j => by
    simpa using ε0.le) l) (abs_nonneg K))
  rw [← mul_assoc]
  exact mul_le_mul_of_nonneg_right ((hK l).trans
    (mul_le_mul_of_nonneg_right (le_abs_self K) (Real.exp_pos _).le)) (norm_nonneg _)

theorem summable_single_term_times_term (h : (Ω.map im).PosDef) (a : phase_space_pair ν) (j : Option ν) :
    Summable fun l => ‖j.elim 1 (shifted_polynomial_map a l) * term Ω a l‖ := by
  simpa using summable_product_times_term h a j.toList |>.congr fun l => by cases j <;> simp

omit [DecidableEq ν] in
theorem theta_none_identity (h : Ω.IsSymm) (a : phase_space_pair ν) : gaussian_sum_kernel Ω a none = gauss_sum_shifted Ω a := by
  rw [series_expansion_identity, gauss_sum_shifted, gauss_sum_theta, ← tsum_mul_left]
  refine tsum_congr fun l => ?_
  have e : shifted_polynomial_map a l = (fun i => (l i : ℂ)) + embed_real_to_complex_gaussian_sum_identities a.1 := rfl
  have e' : (fun i => 2 * (l i : ℂ) + a.1 i) = (fun i => (l i : ℂ)) + (fun i =>
    (l i : ℂ)) + embed_real_to_complex_gaussian_sum_identities a.1 := by
    funext i; simp [embed_real_to_complex_gaussian_sum_identities, two_mul]
  rw [Option.elim_none, one_mul, term, ← is_additive_to_multiplicative, e, e']
  simp only [shifted_momentum, two_smul, mulVec_add, dotProduct_add, add_dotProduct]
  rw [symmetric_bilinear_form_swap h (embed_real_to_complex_gaussian_sum_identities a.1) (fun i => (l i : ℂ))]
  congr 1
  ring

omit [DecidableEq ν] in
theorem theta_shift_law (a : phase_space_pair ν) (l : (ν → ℤ) × (ν → ℤ)) (j : Option ν) :
    gaussian_sum_kernel Ω (a + cast_integer_to_real_pair l) j = complex_exponential_factor ((l.1 ⬝ᵥ l.2 : ℤ) + symplectic_form_gaussian_sum_identities a
      (cast_integer_to_real_pair l)) * gaussian_sum_kernel Ω a j := by
  rw [series_expansion_identity, series_expansion_identity, ← (Equiv.addRight l.1).tsum_eq (fun n =>
    j.elim 1 (shifted_polynomial_map a n) * term Ω a n), ← tsum_mul_left]
  refine tsum_congr fun n => ?_
  have e : shifted_polynomial_map (a + cast_integer_to_real_pair l) n = shifted_polynomial_map a (n + l.1) := by
    funext i; simp [shifted_polynomial_map, cast_integer_to_real_pair]; ring
  have e' : (fun i => 2 * (n i : ℂ) + (a + cast_integer_to_real_pair l).1 i) ⬝ᵥ embed_real_to_complex_gaussian_sum_identities
    (a + cast_integer_to_real_pair l).2 =
      ((l.1 ⬝ᵥ l.2 : ℤ) + symplectic_form_gaussian_sum_identities a (cast_integer_to_real_pair l)) + (fun i =>
        2 * ((n + l.1) i : ℂ) + a.1 i) ⬝ᵥ embed_real_to_complex_gaussian_sum_identities a.2 +
        2 * (n ⬝ᵥ l.2 : ℤ) := by
    simp only [dotProduct, symplectic_form_gaussian_sum_identities, embed_real_to_complex_gaussian_sum_identities, cast_integer_to_real_pair, Prod.fst_add, Prod.snd_add,
      Pi.add_apply]
    push_cast
    simp only [Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun i _ => by ring
  rw [Equiv.coe_addRight, term, term, e, e', mul_left_comm, ← is_additive_to_multiplicative, ← add_assoc,
    is_additive_to_multiplicative _ (2 * _),
    complex_exp_even_integer, mul_one, add_left_comm]

end matrix_quadratic_forms

end

section

open multivariate_polynomial_homogeneous.analytic_divisibility_contour multivariate_polynomial_homogeneous.gaussian_sum_identities
namespace matrix_quadratic_forms

open Matrix Complex Topology

variable {ν : Type} [Fintype ν] [DecidableEq ν] {Ω : Matrix ν ν ℂ}

theorem theta_analytic_on {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [FiniteDimensional ℂ E] {U : Set E}
    (hU : IsOpen U) {W : E → Matrix ν ν ℂ} (hW : ∀ i j, DifferentiableOn ℂ (fun u => W u i j) U)
    (h : ∀ u ∈ U, ((W u).map im).PosDef) (a : phase_space_pair ν) (j : Option ν) :
      AnalyticOnNhd ℂ (fun u => gaussian_sum_kernel (W u) a j) U := by
  simp only [series_expansion_identity]
  refine analytic_on_nhd_of_summable_series hU (fun l =>
    DifferentiableOn.const_mul (complex_exp_differentiable_gaussian_sum_identities.comp_differentiableOn ?_) _) fun u hu => ?_
  · simp only [dotProduct, mulVec]
    exact (DifferentiableOn.fun_sum fun i _ => DifferentiableOn.const_mul
      (DifferentiableOn.fun_sum fun j _ => (hW i j).mul_const _) _).add_const _
  · obtain ⟨ε, hε, K, hK⟩ := term_decay_bound (h u hu) a j.toList.length
    obtain ⟨K', hK'⟩ := product_term_growth_bound a j.toList
    have h1 : ∀ᶠ x in 𝓝 u, ∀ i j, ‖W x i j - W u i j‖ ≤ ε := by
      simp only [Filter.eventually_all]
      intro i j
      filter_upwards [Metric.tendsto_nhds.1 ((hW i j).continuousOn.continuousAt
        (hU.mem_nhds hu)).tendsto ε hε]
        with x hx using ((dist_eq_norm _ _).symm.trans_lt hx).le
    refine ⟨fun l => |K'| * (K * Real.exp (-∑ i, |(l i : ℝ)|)),
      (summable_exp_neg_abs_sum.mul_left _).mul_left _, ?_⟩
    filter_upwards [h1] with x hx l
    have h2 : ‖j.elim 1 (shifted_polynomial_map a l)‖ ≤ |K'| * Real.exp (j.toList.length * ∑ i, |(l i : ℝ)|) :=
      (le_of_eq (by cases j <;> simp)).trans ((hK' l).trans (by gcongr; exact le_abs_self _))
    rw [norm_mul]
    exact (mul_le_mul_of_nonneg_right h2 (norm_nonneg _)).trans
      ((mul_assoc _ _ _).trans_le (mul_le_mul_of_nonneg_left (hK _ hx l) (abs_nonneg _)))

theorem series_derivative_at_zero {ι : Type} {c t : ι → ℂ} {u : ι →
    ℝ} {r : ℝ} (hr : 0 < r) (hu : Summable u)
    (hb : ∀ l, ∀ s ∈ Metric.ball (0 : ℂ) r, ‖complex_exponential_factor (s * c l) * t l‖ ≤ u l) :
    HasDerivAt (fun s => ∑' l, complex_exponential_factor (s * c l) * t l) (Real.pi * I * ∑' l, c l * t l) 0 := by
  have hd : ∀ l, DifferentiableOn ℂ (fun s => complex_exponential_factor (s * c l) * t l) (Metric.ball 0 r) := fun l =>
    ((complex_exp_differentiable_gaussian_sum_identities.comp (by fun_prop)).mul_const _).differentiableOn
  have h1 := (differentiableOn_tsum_of_summable_norm hu hd Metric.isOpen_ball hb).differentiableAt
    (Metric.ball_mem_nhds 0 hr)
  have h2 := hasSum_deriv_of_summable_norm hu hd Metric.isOpen_ball hb (Metric.mem_ball_self hr)
  have h3 : ∀ l, deriv (fun s => complex_exponential_factor (s * c l) * t l) 0 = Real.pi * I * (c l * t l) :=
    fun l => by
    have := ((((hasDerivAt_id (0 : ℂ)).mul_const (c l)).const_mul (Real.pi * I)).cexp.mul_const
      (t l)).deriv
    simpa [complex_exponential_factor, mul_assoc] using this
  simp only [h3] at h2
  rw [← tsum_mul_left, h2.tsum_eq]
  exact h1.hasDerivAt

theorem theta_directional_derivative (h : (Ω.map im).PosDef) (D : Matrix ν ν ℂ) (a : phase_space_pair ν) :
    HasDerivAt (fun s : ℂ => gaussian_sum_kernel (Ω + s • D) a none)
      (Real.pi * I * ∑' l, (shifted_polynomial_map a l ⬝ᵥ D *ᵥ shifted_polynomial_map a l) * term Ω a l) 0 := by
  obtain ⟨ε, hε, K, hK⟩ := term_decay_bound h a 0
  have e : ∀ (s : ℂ) l, term (Ω + s • D) a l = complex_exponential_factor (s * (shifted_polynomial_map a l ⬝ᵥ D *ᵥ shifted_polynomial_map a l)) * term
    Ω a l := fun s l => by
    rw [term, term, ← is_additive_to_multiplicative, add_mulVec, smul_mulVec, dotProduct_add, dotProduct_smul,
      smul_eq_mul]
    congr 1
    ring
  have h0 : 0 < ∑ p : ν × ν, ‖D p.1 p.2‖ + 1 := by positivity
  simp only [series_expansion_identity, Option.elim, one_mul, e]
  refine series_derivative_at_zero (div_pos hε h0) (summable_exp_neg_abs_sum.mul_left K) fun l s hs =>
    ?_
  rw [mem_ball_zero_iff, lt_div_iff₀ h0] at hs
  simpa [e] using hK (Ω + s • D) (fun i j => by
    have := Finset.single_le_sum (f := fun p : ν × ν => ‖D p.1 p.2‖) (fun _ _ =>
      norm_nonneg _) (Finset.mem_univ (i, j))
    rw [Matrix.add_apply, add_sub_cancel_left, Matrix.smul_apply, norm_smul]
    exact (mul_le_mul_of_nonneg_left (by linarith) (norm_nonneg s)).trans hs.le) l

theorem theta_quadratic_identity (h : Ω.IsSymm) (c a : phase_space_pair ν) :
    gauss_kernel_twist 1 c (gauss_sum_shifted Ω) a =
    complex_exponential_factor (embed_real_to_complex_gaussian_sum_identities a.1 ⬝ᵥ shifted_momentum Ω a) * ∑' l,
      complex_exponential_factor (2 * (shifted_polynomial_map c l ⬝ᵥ shifted_momentum Ω a)) * term Ω c l := by
  rw [gauss_kernel_twist, ← theta_none_identity h, series_expansion_identity, ← tsum_mul_left, ← tsum_mul_left]
  refine tsum_congr fun l => ?_
  have e₁ : shifted_polynomial_map (a + c) l = embed_real_to_complex_gaussian_sum_identities a.1 + shifted_polynomial_map c l :=
    funext fun i => by simp [shifted_polynomial_map, embed_real_to_complex_gaussian_sum_identities]; ring
  have e₂ : ∀ b : phase_space_pair ν,
    (fun i => 2 * (l i : ℂ) + b.1 i) = 2 • shifted_polynomial_map b l - embed_real_to_complex_gaussian_sum_identities b.1 := fun b =>
    funext fun i => by simp [shifted_polynomial_map, embed_real_to_complex_gaussian_sum_identities]; ring
  rw [term, term, e₂, e₂, e₁]
  simp only [Option.elim, one_mul, ← is_additive_to_multiplicative, symplectic_form_gaussian_sum_identities, shifted_momentum, ofReal_sub,
    ← complex_map_dot_product, ofReal_one,
    Prod.fst_add, Prod.snd_add, complex_map_additive, mulVec_add, add_dotProduct, dotProduct_add,
      two_smul, sub_dotProduct,
    symmetric_bilinear_form_swap h (embed_real_to_complex_gaussian_sum_identities a.1) (shifted_polynomial_map c l),
      dotProduct_comm (embed_real_to_complex_gaussian_sum_identities c.2)]
  congr 1
  ring

theorem cosine_series_derivative (h : (Ω.map im).PosDef) (c : phase_space_pair ν) (z : ν → ℂ) :
    HasDerivAt (fun s : ℂ => ∑' l, complex_exponential_factor (s * (2 * (shifted_polynomial_map c l ⬝ᵥ z))) * term Ω c l)
      (2 * Real.pi * I * ((fun i => gaussian_sum_kernel Ω c (some i)) ⬝ᵥ z)) 0 := by
  obtain ⟨ε, hε, K, hK⟩ := term_decay_bound h c (Real.pi * (2 * ‖z‖))
  have h1 := series_derivative_at_zero (c := fun l => 2 * (shifted_polynomial_map c l ⬝ᵥ z)) (t := term Ω c) one_pos
    ((summable_exp_neg_abs_sum.mul_left K).mul_left (Real.exp (Real.pi * (2 * ‖z‖) * ∑ i,
      |c.1 i|))) fun l s hs => by
      refine le_trans ?_ (mul_le_mul_of_nonneg_left (hK Ω (fun _ _ => by
        simpa using hε.le) l) (Real.exp_pos _).le)
      rw [norm_mul, ← mul_assoc (Real.exp _), ← Real.exp_add, complex_exp_norm_gaussian_sum_identities, ← mul_add,
        ← Finset.sum_add_distrib,
        mul_assoc, ← mul_neg]
      gcongr
      have h2 : ‖shifted_polynomial_map c l ⬝ᵥ z‖ ≤ ‖z‖ * ∑ i, (|c.1 i| + |(l i : ℝ)|) := by
        rw [Finset.mul_sum]
        refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ => ?_)
        rw [norm_mul, mul_comm, add_comm]
        exact mul_le_mul (norm_le_pi_norm z i) ((norm_add_le _ _).trans (by
          simp)) (norm_nonneg _) (norm_nonneg _)
      refine (neg_le_abs _).trans ((abs_im_le_norm _).trans ?_)
      rw [norm_mul, norm_mul, mul_assoc, Complex.norm_two]
      exact (mul_le_of_le_one_left (by positivity) (mem_ball_zero_iff.1 hs).le).trans (by gcongr)
  convert h1 using 1
  have h3 : HasSum (fun l => ∑ i, shifted_polynomial_map c l i * term Ω c l * z i) ((fun i =>
    gaussian_sum_kernel Ω c (some i)) ⬝ᵥ z) :=
    hasSum_sum fun i _ => (summable_single_term_times_term h c (some i)).of_norm.hasSum.mul_right _
  rw [← h3.tsum_eq, mul_comm 2, mul_right_comm _ 2, mul_assoc _ 2, ← tsum_mul_left (a := 2)]
  congr 2
  funext l
  rw [dotProduct, mul_assoc, Finset.sum_mul]
  exact congrArg _ (Finset.sum_congr rfl fun i _ => by ring)

theorem theta_real_directional_derivative (h : valid_kahler_potential Ω) (c a : phase_space_pair ν) :
    HasDerivAt (fun t : ℝ => gauss_kernel_twist 1 c (gauss_sum_shifted Ω) (t • a))
    (2 * Real.pi * I * ((fun i => gaussian_sum_kernel Ω c (some i)) ⬝ᵥ shifted_momentum Ω a)) 0 := by
  have h1 : HasDerivAt (fun s : ℂ => complex_exponential_factor (s * s * (embed_real_to_complex_gaussian_sum_identities a.1 ⬝ᵥ shifted_momentum Ω a))) 0
    0 := by
    simpa [complex_exponential_factor] using ((((hasDerivAt_id' (0 : ℂ)).mul (hasDerivAt_id' 0)).mul_const
      (embed_real_to_complex_gaussian_sum_identities a.1 ⬝ᵥ shifted_momentum Ω a)).const_mul
      (Real.pi * I)).cexp
  have h2 := HasDerivAt.comp_ofReal (z := 0) (h1.mul (cosine_series_derivative h.2 c (shifted_momentum Ω a)))
  convert h2 using 1
  · funext t
    simp only [theta_quadratic_identity h.1, bilinear_form_smul_gaussian_sum_identities, Prod.smul_fst, complex_map_smul,
      smul_dotProduct, dotProduct_smul,
      smul_eq_mul, Pi.mul_apply, mul_assoc, mul_left_comm (t : ℂ) 2]
  · simp [complex_exponential_factor]

end matrix_quadratic_forms

end
