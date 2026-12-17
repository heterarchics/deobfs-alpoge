module
public import Proofs.filtered_submodule_degree
public import Proofs.gaussian_theta_growth_bounds
public import Proofs.gamma_root_of_unity_action
public import Proofs.shifted_lattice_config
import Proofs.theta_series_decay
import Proofs.matrix_shift_nonvanishing
public import Proofs.gaussian_theta_good_pair

@[expose] public section

noncomputable section

namespace bounded_height_framework_2.gaussian_theta_transformations

open Matrix Complex

variable {g : ℕ}

open bounded_height_framework_2.base_hypotheses_spectral_sl2_analytic_3

open Filter Topology

private theorem mvpolynomial_aeval_first_component {σ : Type} (v : σ → localized_ring_gaussian_theta_transformations g) (P : MvPolynomial σ ℂ) (x : invertible_matrix_opens g) :
    (MvPolynomial.aeval v P).1 x = MvPolynomial.eval (fun i => (v i).1 x) P := by
  change smooth_function_subalgebra_ring_localization_derivation.pullback_section_to_ring x (MvPolynomial.aeval v P) = _
  rw [← AlgHom.comp_apply, MvPolynomial.comp_aeval]
  rfl

private theorem finite_product_first_component {ι : Type} (s : Finset ι) (F : ι → localized_ring_gaussian_theta_transformations g) (x : invertible_matrix_opens g) :
    (∏ i ∈ s, F i).1 x = ∏ i ∈ s, (F i).1 x :=
  map_prod (smooth_function_subalgebra_ring_localization_derivation.pullback_section_to_ring x) F s

private theorem membership_implies_top_level_condition {M : ℕ} (hM : 0 < M) {F : localized_ring_gaussian_theta_transformations g}
    (hF : F ∈ adjoin_theta_series_subalgebra g M) : admissible_series_representability ⊤ M F := by
  unfold adjoin_theta_series_subalgebra at hF
  induction hF using Algebra.adjoin_induction with
  | mem F hF => exact (member_of_family_satisfies_property hM (subalgebra_contains_target g M hF)).mono le_top
  | algebraMap r => exact admissible_algebra_map M (Subfield.mem_top r)
  | add F G _ _ hF hG => exact hF.add hG
  | mul F G _ _ hF hG => exact hF.mul hG

private theorem admissible_series_representability.congruence_implies_same_evaluation {L : Subfield ℂ} {M : ℕ} (hM : M ≠ 0) {F : localized_ring_gaussian_theta_transformations g}
    (hF : admissible_series_representability L M F) {x y : invertible_matrix_opens g} (h0 : y.1 none = x.1 none)
    (hs : ∀ p, ∃ n : ℤ, y.1 (some p) = x.1 (some p) + n * (M : ℂ) ^ 2) : F.1 y = F.1 x := by
  obtain ⟨ι, d, m, a, -, -, -, hF⟩ := hF
  choose n hn using hs
  have hM2 : (M : ℂ) ^ 2 ≠ 0 := pow_ne_zero _ (Nat.cast_ne_zero.2 hM)
  have ht : ∀ i, theta_exponential_factor M (d i) (m i) y.1 = theta_exponential_factor M (d i) (m i) x.1 := by
    intro i
    have hsum : ∑ p, (m i p : ℂ) * y.1 (some p) / (M : ℂ) ^ 2 =
        ∑ p, (m i p : ℂ) * x.1 (some p) / (M : ℂ) ^ 2 + ((∑ p, m i p * n p : ℤ) : ℂ) := by
      push_cast
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun p _ => ?_
      rw [hn p]
      field_simp
    rw [theta_exponential_factor, theta_exponential_factor, h0, hsum, mul_add, exp_add,
      mul_comm (2 * (Real.pi : ℂ) * I) ((∑ p, m i p * n p : ℤ) : ℂ), exp_int_mul_two_pi_mul_I, mul_one]
  have h1 := (hF y).1
  simp only [ht] at h1
  exact h1.unique (hF x).1

private theorem automorphism_data_structure.surj_map_onto_fiber {M : ℕ} (Γ : automorphism_data_structure g M) {F : localized_ring_gaussian_theta_transformations g}
    (hF : F ∈ adjoin_theta_series_subalgebra g M) : ∃ G ∈ adjoin_theta_series_subalgebra g M, Γ.comap_alg_hom G = F := by
  unfold adjoin_theta_series_subalgebra at hF ⊢
  induction hF using Algebra.adjoin_induction with
  | mem F hF =>
    obtain ⟨S, hS, h_finite_dim_field⟩ := galois_finite_orbit_existence hF
    obtain ⟨G, hG, h_option_equiv_eq⟩ := h_finite_dim_field Γ
    exact ⟨G, Algebra.subset_adjoin (hS G hG), h_option_equiv_eq⟩
  | algebraMap r => exact ⟨algebraMap ℂ (localized_ring_gaussian_theta_transformations g) r, Subalgebra.algebraMap_mem _ r, Γ.comap_alg_hom.commutes r⟩
  | add F G _ _ hF hG =>
    obtain ⟨F', hF', rfl⟩ := hF
    obtain ⟨G', hG', rfl⟩ := hG
    exact ⟨F' + G', add_mem hF' hG', map_add _ _ _⟩
  | mul F G _ _ hF hG =>
    obtain ⟨F', hF', rfl⟩ := hF
    obtain ⟨G', hG', rfl⟩ := hG
    exact ⟨F' * G', mul_mem hF' hG', map_mul _ _ _⟩

private theorem automorphism_data_structure.map_eq_implies_eq {M : ℕ} (hM : 0 < M) {Γ Γ' : automorphism_data_structure g M}
    (h : Γ.gamma_to_reduced_data = Γ'.gamma_to_reduced_data) {F : localized_ring_gaussian_theta_transformations g} (hF : F ∈ adjoin_theta_series_subalgebra g M) :
    Γ.comap_alg_hom F = Γ'.comap_alg_hom F := by
  have hle : adjoin_theta_series_subalgebra g M ≤ Γ.comap_alg_hom.equalizer Γ'.comap_alg_hom :=
    Algebra.adjoin_le fun G hG => (AlgHom.mem_equalizer _ _ _).2 (Γ.gamma_action_agrees_on_module hM h hG)
  exact (AlgHom.mem_equalizer _ _ _).1 (hle hF)

private theorem norm_eq_one_gaussian_theta_transformations (M : ℕ) : ‖root_of_unity_exponential M‖ = 1 := by
  have h : 2 * Real.pi * I / (8 * (M : ℂ) ^ 2) = ((2 * Real.pi / (8 * (M : ℝ) ^ 2) : ℝ) : ℂ) * I := by
    push_cast
    ring
  rw [root_of_unity_exponential, h, norm_exp_ofReal_mul_I]

private theorem norm_map_eval_identity {M : ℕ} (Γ : automorphism_data_structure g M) (x : invertible_matrix_opens g) (a : derivation_rank_kernel_structure g M) :
    ‖(theta_series_with_characteristic M a).1 x‖ = ‖Γ.map x.1 none‖ * ‖theta_series_zero_linear_term M (Γ.act (matrix_from_extended_function x.1)) (Γ.perm a)‖ := by
  have h := congrArg (fun H : localized_ring_gaussian_theta_transformations g => H.1 x) (Γ.eisenstein_series_perm_formula a)
  change (theta_series_with_characteristic M a).1 x = root_of_unity_exponential M ^ Γ.exponent a * (theta_series_with_characteristic M (Γ.perm a)).1 ⟨Γ.map x.1, Γ.mapsTo x.2⟩
    at h
  rw [h, eval_of_single_coefficient, norm_mul, norm_mul, norm_pow, norm_eq_one_gaussian_theta_transformations, one_pow, one_mul]
  change ‖Γ.map x.1 none‖ * ‖theta_series_zero_linear_term M (matrix_from_extended_function (Γ.map x.1)) (Γ.perm a)‖ = _
  rw [Γ.matrix_commutes x]

private theorem im_map_congruence {x y : extended_domain_as_option g → ℂ} (h : ∀ p, (y (some p)).im = (x (some p)).im) :
    (matrix_from_extended_function y).map Complex.im = (matrix_from_extended_function x).map Complex.im := by
  ext i j
  simp only [Matrix.map_apply, matrix_from_extended_function, matrix_entry_formula_gaussian_theta_transformations_3]
  split_ifs <;> simp [h]

private theorem im_bound_by_diagonal (v : extended_domain_as_option g → ℂ) (p : upper_triangle_indices g) :
    |(v (some p)).im| ≤ |(matrix_from_extended_function v p.1.1 p.1.2).im| := by
  rw [matrix_from_extended_function, matrix_entry_formula_gaussian_theta_transformations_3, dite_eq_left p.2]
  split_ifs with h
  · have hp : (⟨(p.1.2, p.1.1), h⟩ : upper_triangle_indices g) = p :=
      Subtype.ext (Prod.ext (le_antisymm h p.2) (le_antisymm h p.2).symm)
    rw [hp, Complex.add_im, ← two_mul, abs_mul, abs_two]
    linarith [abs_nonneg (v (some p)).im]
  · simp

private theorem im_bound_by_trace_over_c {c : ℝ} (hc : 0 < c) {v : extended_domain_as_option g → ℂ} (ratio_le_sum_cross : positive_definite_imaginary_bound c (matrix_from_extended_function v))
    (p : upper_triangle_indices g) : |(v (some p)).im| ≤ trace_imaginary (matrix_from_extended_function v) / c := by
  rw [le_div_iff₀ hc]
  calc |(v (some p)).im| * c ≤ |(matrix_from_extended_function v p.1.1 p.1.2).im| * c :=
        mul_le_mul_of_nonneg_right (im_bound_by_diagonal v p) hc.le
    _ = c * |(matrix_from_extended_function v p.1.1 p.1.2).im| := mul_comm _ _
    _ ≤ (matrix_from_extended_function v p.1.1 p.1.1).im := ratio_le_sum_cross.2.2.2 _ _
    _ ≤ trace_imaginary (matrix_from_extended_function v) := Finset.single_le_sum (f := fun j => (matrix_from_extended_function v j j).im)
        (fun j _ => hc.le.trans (ratio_le_sum_cross.2.2.1 j)) (Finset.mem_univ _)

private def positive_definite_set_gaussian_theta_transformations (c : ℝ) : Set (extended_domain_as_option g → ℂ) :=
  {y | (∀ v : Fin g → ℝ, c * ∑ j, (matrix_from_extended_function y).map Complex.im j j * v j ^ 2 ≤
      v ⬝ᵥ (matrix_from_extended_function y).map Complex.im *ᵥ v) ∧ ∀ j, c ≤ (matrix_from_extended_function y).map Complex.im j j}

private theorem matrix_entry_continuous_gaussian_theta_transformations (i j : Fin g) :
    Continuous fun y : extended_domain_as_option g → ℂ => matrix_from_extended_function y i j := by
  simp only [matrix_from_extended_function, matrix_from_symmetric_function, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul]
  fun_prop

private theorem positive_definite_set_is_closed (c : ℝ) : IsClosed (positive_definite_set_gaussian_theta_transformations (g := g) c) := by
  simp only [positive_definite_set_gaussian_theta_transformations, Set.ofPred_and, Set.ofPred_forall]
  refine (isClosed_iInter fun v => isClosed_le ?_ ?_).inter
    (isClosed_iInter fun j => isClosed_le continuous_const ?_)
  · simp only [Matrix.map_apply]
    exact continuous_const.mul (continuous_finsetSum _ fun j _ =>
      (Complex.continuous_im.comp (matrix_entry_continuous_gaussian_theta_transformations j j)).mul continuous_const)
  · have he : (fun y : extended_domain_as_option g → ℂ => v ⬝ᵥ (matrix_from_extended_function y).map Complex.im *ᵥ v) =
        fun y => ∑ p, (y (some p)).im * (2 * (v p.1.1 * v p.1.2)) :=
      funext fun y => imaginary_part_quadratic_form_real _ v
    rw [he]
    fun_prop
  · exact Complex.continuous_im.comp (matrix_entry_continuous_gaussian_theta_transformations j j)

private theorem positive_definite_implies_gaussian_theta_transformations {c : ℝ} (hc : 0 < c) {y : extended_domain_as_option g → ℂ} (hy : y ∈ positive_definite_set_gaussian_theta_transformations c) :
    symmetric_positive_definite_complex_matrix (matrix_from_extended_function y) := by
  refine (positive_definite_characterization _).2 fun v ratio_le_sum_cross => ?_
  obtain ⟨j, hj⟩ := Function.ne_iff.1 ratio_le_sum_cross
  have hpos : 0 < ∑ i, v i ^ 2 := lt_of_lt_of_le (lt_of_le_of_ne (sq_nonneg _) (Ne.symm (pow_ne_zero 2 hj))) (Finset.single_le_sum
    (f := fun i => v i ^ 2) (fun i _ => sq_nonneg _) (Finset.mem_univ j))
  have h1 : c * ∑ i, v i ^ 2 ≤ ∑ i, (matrix_from_extended_function y).map Complex.im i i * v i ^ 2 := by
    rw [Finset.mul_sum]
    exact Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_right (hy.2 i) (sq_nonneg _)
  have h2 : 0 < v ⬝ᵥ (matrix_from_extended_function y).map Complex.im *ᵥ v :=
    (mul_pos hc (mul_pos hc hpos)).trans_le ((mul_le_mul_of_nonneg_left h1 hc.le).trans (hy.1 v))
  exact h2.trans_eq (imaginary_part_quadratic_form_real _ v)

private def reduce_real_part_mod_M_sq (M : ℕ) (v : extended_domain_as_option g → ℂ) : extended_domain_as_option g → ℂ :=
  fun o => o.elim (v none) fun p => v (some p) - ((⌊(v (some p)).re / (M : ℝ) ^ 2⌋ * (M : ℝ) ^ 2 : ℝ) : ℂ)

private theorem reduce_preserves_imaginary_part (M : ℕ) (v : extended_domain_as_option g → ℂ) (p : upper_triangle_indices g) :
    (reduce_real_part_mod_M_sq M v (some p)).im = (v (some p)).im := by
  simp only [reduce_real_part_mod_M_sq, Option.elim_some, Complex.sub_im, Complex.ofReal_im, sub_zero]

private theorem reduce_differs_by_integer_multiple (M : ℕ) (v : extended_domain_as_option g → ℂ) (p : upper_triangle_indices g) :
    ∃ n : ℤ, reduce_real_part_mod_M_sq M v (some p) = v (some p) + n * (M : ℂ) ^ 2 :=
  ⟨-⌊(v (some p)).re / (M : ℝ) ^ 2⌋, by simp only [reduce_real_part_mod_M_sq, Option.elim_some]; push_cast; ring⟩

private theorem reduce_real_part_bounded {M : ℕ} (hM : 0 < M) (v : extended_domain_as_option g → ℂ) (p : upper_triangle_indices g) :
    |(reduce_real_part_mod_M_sq M v (some p)).re| ≤ (M : ℝ) ^ 2 := by
  have hP : (0 : ℝ) < (M : ℝ) ^ 2 := by positivity
  have h1 := mul_le_mul_of_nonneg_right (Int.floor_le ((v (some p)).re / (M : ℝ) ^ 2)) hP.le
  have h2 := mul_lt_mul_of_pos_right (Int.lt_floor_add_one ((v (some p)).re / (M : ℝ) ^ 2)) hP
  have e : (v (some p)).re / (M : ℝ) ^ 2 * (M : ℝ) ^ 2 = (v (some p)).re := div_mul_cancel₀ _ hP.ne'
  have hasFDeriv_re_of_hasDerivAt : (reduce_real_part_mod_M_sq M v (some p)).re =
      (v (some p)).re - ⌊(v (some p)).re / (M : ℝ) ^ 2⌋ * (M : ℝ) ^ 2 := by
    simp only [reduce_real_part_mod_M_sq, Option.elim_some, Complex.sub_re, Complex.ofReal_re]
  rw [hasFDeriv_re_of_hasDerivAt, abs_le]
  constructor <;> nlinarith

private theorem reduce_preserves_membership (M : ℕ) {v : extended_domain_as_option g → ℂ} (ratio_le_sum_cross : v ∈ invertible_matrix_opens g) :
    reduce_real_part_mod_M_sq M v ∈ invertible_matrix_opens g := by
  have hv' : symmetric_positive_definite_complex_matrix (matrix_from_extended_function v) := ratio_le_sum_cross
  change symmetric_positive_definite_complex_matrix (matrix_from_extended_function (reduce_real_part_mod_M_sq M v))
  exact ⟨symmetric_matrix_construction_is_symmetric _, by rw [im_map_congruence (reduce_preserves_imaginary_part M v)]; exact hv'.2⟩

private theorem bounded_roots_bounded_below {e : ℕ → ℕ → ℂ} {u : ℕ → ℂ} {E : ℕ → ℂ} {d : ℕ}
    (hrel : ∀ n, ∑ j ∈ Finset.range (d + 1), e n j * u n ^ j = 0)
    (he : ∀ j, Tendsto (fun n => e n j) atTop (𝓝 (E j))) (hE : E 0 ≠ 0) {R : ℝ}
    (hu : ∀ᶠ n in atTop, ‖u n‖ ≤ R) : ∃ L : ℝ, 0 < L ∧ ∀ᶠ n in atTop, L ≤ ‖u n‖ := by
  set R' := max R 0
  set K := ∑ j ∈ Finset.range d, (‖E (j + 1)‖ + 1) * R' ^ j + 1
  have hR' : 0 ≤ R' := le_max_right _ _
  have hK0 : 0 < K := by positivity
  have h_e_eq_zero : 0 < ‖E 0‖ := norm_pos_iff.2 hE
  refine ⟨‖E 0‖ / 2 / K, by positivity, ?_⟩
  have hb : ∀ᶠ n in atTop, ∀ j ∈ Finset.range d, ‖e n (j + 1)‖ ≤ ‖E (j + 1)‖ + 1 :=
    (eventually_all_finset _).2 fun j _ =>
      ((he (j + 1)).norm.eventually_lt_const (lt_add_one _)).mono fun n h => h.le
  have h0 : ∀ᶠ n in atTop, ‖E 0‖ / 2 < ‖e n 0‖ := (he 0).norm.eventually_const_lt (by linarith)
  filter_upwards [hu, hb, h0] with n h_product_bound_5 number_field_height_bound_main h_norm_lower
  have hsplit := hrel n
  rw [Finset.sum_range_succ', pow_zero, mul_one] at hsplit
  have heq : e n 0 = -(u n * ∑ j ∈ Finset.range d, e n (j + 1) * u n ^ j) := by
    rw [Finset.mul_sum, eq_neg_iff_add_eq_zero, add_comm, ← hsplit]
    congr 1
    exact Finset.sum_congr rfl fun j _ => by ring
  have hsum : ‖∑ j ∈ Finset.range d, e n (j + 1) * u n ^ j‖ ≤ K := by
    calc _ ≤ ∑ j ∈ Finset.range d, ‖e n (j + 1)‖ * ‖u n‖ ^ j :=
          (norm_sum_le _ _).trans (le_of_eq (by simp only [norm_mul, norm_pow]))
      _ ≤ ∑ j ∈ Finset.range d, (‖E (j + 1)‖ + 1) * R' ^ j :=
          Finset.sum_le_sum fun j hj => mul_le_mul (number_field_height_bound_main j hj)
            (pow_le_pow_left₀ (norm_nonneg _) (h_product_bound_5.trans (le_max_left _ _)) j) (by positivity) (by positivity)
      _ ≤ K := le_add_of_nonneg_right zero_le_one
  rw [div_le_iff₀ hK0]
  calc ‖E 0‖ / 2 ≤ ‖e n 0‖ := h_norm_lower.le
    _ = ‖u n‖ * ‖∑ j ∈ Finset.range d, e n (j + 1) * u n ^ j‖ := by rw [heq, norm_neg, norm_mul]
    _ ≤ ‖u n‖ * K := mul_le_mul_of_nonneg_left hsum (norm_nonneg _)


theorem integral_frame_structure.nonzero_poly_implies_subsequence_convergence {M : ℕ} {c : ℝ} (hL : good_pair_condition_gaussian_theta_transformations_3 g c M) :
    ∀ N : integral_frame_structure g M, ∃ δ₀ : MvPolynomial (extended_domain_as_option g) ℂ, δ₀ ≠ 0 ∧
      ∀ w₀ : extended_domain_as_option g → ℂ, MvPolynomial.eval w₀ δ₀ ≠ 0 → ∀ x : ℕ → invertible_matrix_opens g,
        Filter.Tendsto (fun k i => (N.eval_2 i).1 (x k)) Filter.atTop (nhds w₀) →
        ∃ (x₀ : invertible_matrix_opens g) (φ : ℕ → ℕ), StrictMono φ ∧ ∀ F ∈ adjoin_theta_series_subalgebra g M,
          Filter.Tendsto (fun k => F.1 (x (φ k))) Filter.atTop (nhds (F.1 x₀)) := by
  have hc := hL.good_pair_c_positive
  have omega1_relation := hL.to_nat_primrec
  have h4 := hL.four_divides_M
  have h_main_bound_3 : uniform_density_condition g M c := hL.good_pair_subproperty le_rfl
  have hdom := matrix_vector_lower_bound omega1_relation hL.prop_gives_prop_M
  obtain ⟨c₀, hc₀⟩ : ∃ c₀ : ℝ, c₀ = 1 / 2 := ⟨_, rfl⟩
  have c_nonneg_x : 0 < c₀ := by rw [hc₀]; norm_num
  have halg := integral_frame_structure.algebraic_over_adjoin_gaussian_theta_transformations hL
  obtain ⟨is_zariski_closed_up_to_degree, c', hc', pred_trace⟩ := exponential_decay_estimate g hc
  intro N
  obtain ⟨t₀, ht₀⟩ := positive_definite_set_nonempty (g := g)
  obtain ⟨σ₀, h_convolution, h_nonvanishing_10⟩ := matrix_embedding_nonvanishing omega1_relation h4 ht₀
  obtain ⟨χ, hχ⟩ : ∃ χ : localized_ring_gaussian_theta_transformations g, χ = ∏ s, theta_series_with_characteristic M (σ₀ s) := ⟨_, rfl⟩
  have h_embed_exists : χ ≠ 0 := by
    obtain ⟨x₁, hx₁, hκ⟩ := extend_invertible_matrix ht₀ 1
    intro h0
    have h1 : χ.1 x₁ = product_theta_series_over_sigma M (matrix_from_symmetric_function t₀) σ₀ := by
      rw [hχ, finite_product_first_component, product_theta_series_over_sigma]
      refine Finset.prod_congr rfl fun s _ => ?_
      rw [eval_of_single_coefficient, hκ, hx₁, one_mul]
    rw [h0] at h1
    exact h_nonvanishing_10 h1.symm
  have comp_ring_hom_eq_2 : χ ∈ adjoin_theta_series_subalgebra g M :=
    hχ ▸ prod_mem fun s _ => Algebra.subset_adjoin (eisenstein_series_in_lattice M (σ₀ s))
  obtain ⟨q, zero_character_bounded_denominator, hq⟩ := (halg N χ comp_ring_hom_eq_2).exists_nonzero_coeff_and_aeval_eq_zero
    (mem_nonZeroDivisors_of_ne_zero h_embed_exists)
  have hP : ∀ j, ∃ P : MvPolynomial (extended_domain_as_option g) ℂ, MvPolynomial.aeval N.eval_2 P = (q.coeff j : localized_ring_gaussian_theta_transformations g) := by
    intro j
    exact (AlgHom.mem_range _).1 ((Algebra.adjoin_range_eq_range_aeval ℂ N.eval_2).le (q.coeff j).2)
  choose P hP using hP
  refine ⟨P 0, fun h0 => zero_character_bounded_denominator (Subtype.ext ?_), fun w₀ hw₀ x hx => ?_⟩
  · rw [← hP 0, h0, map_zero]
    rfl
  have hrel : ∀ n, ∑ j ∈ Finset.range (q.natDegree + 1),
      MvPolynomial.eval (fun i => (N.eval_2 i).1 (x n)) (P j) * χ.1 (x n) ^ j = 0 := by
    intro n
    have h1 : smooth_function_subalgebra_ring_localization_derivation.pullback_section_to_ring (x n) (Polynomial.aeval χ q) = 0 := by rw [hq, map_zero]
    rw [Polynomial.aeval_eq_sum_range, map_sum] at h1
    rw [← h1]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Subalgebra.smul_def, smul_eq_mul, map_mul, map_pow, ← hP j]
    change _ = (MvPolynomial.aeval N.eval_2 (P j)).1 (x n) * χ.1 (x n) ^ j
    rw [mvpolynomial_aeval_first_component]
  have he : ∀ j, Tendsto (fun n => MvPolynomial.eval (fun i => (N.eval_2 i).1 (x n)) (P j)) atTop
      (𝓝 (MvPolynomial.eval w₀ (P j))) := fun j => ((MvPolynomial.continuous_eval (P j)).tendsto w₀).comp hx
  obtain ⟨h_chart_nonvanishing, h_norm_bound_14⟩ := N.norm_bound_exists_gaussian_theta_transformations
  obtain ⟨A, hA⟩ : ∃ A : ℝ, A = max h_chart_nonvanishing 0 * (‖w₀‖ + 1) := ⟨_, rfl⟩
  have h_poly_coeff_nonneg : 0 ≤ A := hA ▸ mul_nonneg (le_max_right _ _) (by positivity)
  have hθ : ∀ᶠ n in atTop, ‖fun a => (theta_series_with_characteristic M a).1 (x n)‖ ≤ A :=
    (hx.norm.eventually_lt_const (lt_add_one _)).mono fun n hn => hA ▸
      (h_norm_bound_14 (x n)).trans ((mul_le_mul_of_nonneg_right (le_max_left _ _) (norm_nonneg _)).trans
        (mul_le_mul_of_nonneg_left hn.le (le_max_right _ _)))
  have h_chi : ∀ y : invertible_matrix_opens g,
      ‖χ.1 y‖ ≤ ‖fun a => (theta_series_with_characteristic M a).1 y‖ ^ Fintype.card (derivation_rank_kernel_structure g 2) := by
    intro y
    rw [hχ, finite_product_first_component, norm_prod, ← Finset.card_univ, ← Finset.prod_const]
    exact Finset.prod_le_prod₀ (fun _ _ => norm_nonneg _) fun s _ =>
      norm_le_pi_norm (fun a => (theta_series_with_characteristic M a).1 y) (σ₀ s)
  obtain ⟨L, hL, struct_factor_bound_def⟩ := bounded_roots_bounded_below (e := fun n j => MvPolynomial.eval (fun i => (N.eval_2 i).1 (x n)) (P j))
    (u := fun n => χ.1 (x n)) (E := fun j => MvPolynomial.eval w₀ (P j)) hrel he hw₀
    (hθ.mono fun n hn => (h_chi (x n)).trans (pow_le_pow_left₀ (norm_nonneg _) hn _))
  choose witness_5 h_witness_115 using fun n => h_main_bound_3 _ (x n).2
  have hSn : ∀ n, positive_definite_imaginary_bound c (matrix_from_extended_function ((witness_5 n).map (x n).1)) := fun n => by
    rw [(witness_5 n).matrix_commutes (x n)]
    exact h_witness_115 n
  obtain ⟨K, hK⟩ : ∃ K : ℝ, K = (A / c₀) ^ Fintype.card (derivation_rank_kernel_structure g 2) * is_zariski_closed_up_to_degree := ⟨_, rfl⟩
  obtain ⟨T₀, hT₀⟩ : ∃ T₀ : ℝ, T₀ = -Real.log (L / K) / c' := ⟨_, rfl⟩
  have cone_satisfaction_2 : ∀ n, ‖fun a => (theta_series_with_characteristic M a).1 (x n)‖ ≤ A → L ≤ ‖χ.1 (x n)‖ →
      ‖(witness_5 n).map (x n).1 none‖ ≤ A / c₀ ∧ trace_imaginary (matrix_from_extended_function ((witness_5 n).map (x n).1)) ≤ T₀ := by
    intro n hAn struct_factor_bound_def
    obtain ⟨a, ha⟩ := hdom _ (hSn n)
    rw [← hc₀] at ha
    have hκ : ‖(witness_5 n).map (x n).1 none‖ ≤ A / c₀ := by
      rw [le_div_iff₀ c_nonneg_x]
      have h1 := norm_map_eval_identity (witness_5 n) (x n) ((witness_5 n).perm.symm a)
      rw [Equiv.apply_symm_apply, ← (witness_5 n).matrix_commutes (x n)] at h1
      calc ‖(witness_5 n).map (x n).1 none‖ * c₀ ≤
            ‖(witness_5 n).map (x n).1 none‖ * ‖theta_series_zero_linear_term M (matrix_from_extended_function ((witness_5 n).map (x n).1)) a‖ :=
            mul_le_mul_of_nonneg_left ha (norm_nonneg _)
        _ = ‖(theta_series_with_characteristic M ((witness_5 n).perm.symm a)).1 (x n)‖ := h1.symm
        _ ≤ ‖fun a => (theta_series_with_characteristic M a).1 (x n)‖ := norm_le_pi_norm (fun a => (theta_series_with_characteristic M a).1 (x n)) _
        _ ≤ A := hAn
    refine ⟨hκ, ?_⟩
    obtain ⟨σ', hσ'⟩ : ∃ σ' : derivation_rank_kernel_structure g 2 → derivation_rank_kernel_structure g M,
        σ' = fun s => (witness_5 n).perm (σ₀ ((witness_5 n).rank_kernel_perm.symm s)) := ⟨_, rfl⟩
    have h_quadrant_cond : section_satisfies_quadrant_condition σ' := fun s => by
      have h1 := (witness_5 n).perm_preserves_quadrant _ _ (h_convolution ((witness_5 n).rank_kernel_perm.symm s))
      rw [Equiv.apply_symm_apply] at h1
      rw [hσ']
      exact h1
    have h_apply_13 : ‖χ.1 (x n)‖ = ‖(witness_5 n).map (x n).1 none‖ ^ Fintype.card (derivation_rank_kernel_structure g 2) *
        ‖product_theta_series_over_sigma M (matrix_from_extended_function ((witness_5 n).map (x n).1)) σ'‖ := by
      rw [hχ, finite_product_first_component, norm_prod, product_theta_series_over_sigma, norm_prod, (witness_5 n).matrix_commutes (x n), hσ']
      simp only [norm_map_eval_identity (witness_5 n) (x n)]
      rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ]
      congr 1
      exact (Equiv.prod_comp (witness_5 n).rank_kernel_perm.symm fun s =>
        ‖theta_series_zero_linear_term M ((witness_5 n).act (matrix_from_extended_function (x n).1)) ((witness_5 n).perm (σ₀ s))‖).symm
    have hLK : L ≤ K * Real.exp (-c' * trace_imaginary (matrix_from_extended_function ((witness_5 n).map (x n).1))) := by
      calc L ≤ ‖χ.1 (x n)‖ := struct_factor_bound_def
        _ = _ := h_apply_13
        _ ≤ (A / c₀) ^ Fintype.card (derivation_rank_kernel_structure g 2) *
              (is_zariski_closed_up_to_degree * Real.exp (-c' * trace_imaginary (matrix_from_extended_function ((witness_5 n).map (x n).1)))) :=
            mul_le_mul (pow_le_pow_left₀ (norm_nonneg _) hκ _) (pred_trace M omega1_relation h4 _ (hSn n) σ' h_quadrant_cond) (norm_nonneg _)
              (pow_nonneg (div_nonneg h_poly_coeff_nonneg c_nonneg_x.le) _)
        _ = _ := by rw [hK, mul_assoc]
    have hK0 : 0 < K := by
      by_contra hK0
      replace hK0 := not_lt.1 hK0
      nlinarith [Real.exp_pos (-c' * trace_imaginary (matrix_from_extended_function ((witness_5 n).map (x n).1)))]
    have nonvanishing_log_representation : Real.log (L / K) ≤ -c' * trace_imaginary (matrix_from_extended_function ((witness_5 n).map (x n).1)) := by
      rw [Real.log_le_iff_le_exp (div_pos hL hK0), div_le_iff₀ hK0, mul_comm]
      exact hLK
    rw [hT₀, le_div_iff₀ hc']
    calc trace_imaginary (matrix_from_extended_function ((witness_5 n).map (x n).1)) * c' =
          -(-c' * trace_imaginary (matrix_from_extended_function ((witness_5 n).map (x n).1))) := by ring
      _ ≤ -Real.log (L / K) := neg_le_neg nonvanishing_log_representation
  obtain ⟨y, hy⟩ : ∃ y : ℕ → extended_domain_as_option g → ℂ, ∀ n, y n = reduce_real_part_mod_M_sq M ((witness_5 n).map (x n).1) :=
    ⟨_, fun _ => rfl⟩
  have y_in_invertible_opens : ∀ n, y n ∈ invertible_matrix_opens g := fun n => by
    rw [hy n]
    exact reduce_preserves_membership M ((witness_5 n).mapsTo (x n).2)
  obtain ⟨iterated_deriv_bound, h_bound_69⟩ : ∃ iterated_deriv_bound : ℝ, iterated_deriv_bound = A / c₀ + (M : ℝ) ^ 2 + |T₀| / c := ⟨_, rfl⟩
  have h_chart_def : 0 ≤ A / c₀ := div_nonneg h_poly_coeff_nonneg c_nonneg_x.le
  have h_continuous_6 : 0 ≤ |T₀| / c := div_nonneg (abs_nonneg _) hc.le
  have hyb : ∀ n, ‖fun a => (theta_series_with_characteristic M a).1 (x n)‖ ≤ A → L ≤ ‖χ.1 (x n)‖ →
      y n ∈ Metric.closedBall 0 iterated_deriv_bound := by
    intro n hAn struct_factor_bound_def
    obtain ⟨hκ, hT⟩ := cone_satisfaction_2 n hAn struct_factor_bound_def
    rw [mem_closedBall_zero_iff, pi_norm_le_iff_of_nonneg (by rw [h_bound_69]; positivity)]
    intro o
    cases o with
    | none =>
      rw [hy n]
      calc ‖reduce_real_part_mod_M_sq M ((witness_5 n).map (x n).1) none‖ = ‖(witness_5 n).map (x n).1 none‖ := rfl
        _ ≤ A / c₀ := hκ
        _ ≤ iterated_deriv_bound := by
          rw [h_bound_69, add_assoc]
          exact le_add_of_nonneg_right (by positivity)
    | some p =>
      rw [hy n]
      calc ‖reduce_real_part_mod_M_sq M ((witness_5 n).map (x n).1) (some p)‖ ≤
            |(reduce_real_part_mod_M_sq M ((witness_5 n).map (x n).1) (some p)).re| +
              |(reduce_real_part_mod_M_sq M ((witness_5 n).map (x n).1) (some p)).im| := Complex.norm_le_abs_re_add_abs_im _
        _ ≤ (M : ℝ) ^ 2 + |T₀| / c := by
          refine add_le_add (reduce_real_part_bounded omega1_relation _ p) ?_
          rw [reduce_preserves_imaginary_part]
          exact (im_bound_by_trace_over_c hc (hSn n) p).trans
            (div_le_div_of_nonneg_right (hT.trans (le_abs_self _)) hc.le)
        _ ≤ iterated_deriv_bound := by
          rw [h_bound_69, add_assoc]
          exact le_add_of_nonneg_left h_chart_def
  have : NeZero (8 * M ^ 2) := ⟨by positivity⟩
  obtain ⟨key, v_le_bound_expr⟩ := Finite.exists_infinite_fiber fun n => (witness_5 n).gamma_to_reduced_data
  have hinf : {n | (witness_5 n).gamma_to_reduced_data = key}.Infinite := Set.infinite_coe_iff.1 v_le_bound_expr
  obtain ⟨φ₁, hφ₁, h_infinite_extraction⟩ := extraction_of_frequently_atTop (Nat.frequently_atTop_iff_infinite.2 hinf)
  have h_c_prime_4 : ∀ k, (witness_5 (φ₁ k)).gamma_to_reduced_data = (witness_5 (φ₁ 0)).gamma_to_reduced_data := fun k => (h_infinite_extraction k).trans (h_infinite_extraction 0).symm
  have aeval_homogeneous_scaling_independence_valuation : ∀ᶠ n in atTop, y n ∈ Metric.closedBall 0 iterated_deriv_bound := (hθ.and struct_factor_bound_def).mono fun n hn => hyb n hn.1 hn.2
  obtain ⟨y₀, -, ψ, hψ, hlim⟩ := tendsto_subseq_of_frequently_bounded (x := fun k => y (φ₁ k))
    Metric.isBounded_closedBall (hφ₁.tendsto_atTop.eventually aeval_homogeneous_scaling_independence_valuation).frequently
  have hyS : ∀ n, y n ∈ positive_definite_set_gaussian_theta_transformations c := by
    intro n
    have hS := hSn n
    have hasFDeriv_im_of_hasDerivAt : (matrix_from_extended_function (y n)).map Complex.im = (matrix_from_extended_function ((witness_5 n).map (x n).1)).map Complex.im :=
      im_map_congruence fun p => by rw [hy n, reduce_preserves_imaginary_part]
    refine ⟨fun v => ?_, fun j => ?_⟩ <;> rw [hasFDeriv_im_of_hasDerivAt]
    · exact hS.2.1 v
    · exact hS.2.2.1 j
  have hy₀ : y₀ ∈ invertible_matrix_opens g := positive_definite_implies_gaussian_theta_transformations hc
    ((positive_definite_set_is_closed c).mem_of_tendsto hlim (Eventually.of_forall fun k => hyS _))
  obtain ⟨x₀, hx₀, map_commutes_homogeneous_component_linear_forms_and_integrality_conditions⟩ := (witness_5 (φ₁ 0)).surjOn hy₀
  refine ⟨⟨x₀, hx₀⟩, φ₁ ∘ ψ, hφ₁.comp hψ, fun F hF => ?_⟩
  obtain ⟨F', h_fiber_preimage, hF'⟩ := (witness_5 (φ₁ 0)).surj_map_onto_fiber hF
  have h_membership_cond := membership_implies_top_level_condition omega1_relation h_fiber_preimage
  have complex_sign_to_zmod2 : ∀ k, F.1 (x ((φ₁ ∘ ψ) k)) = F'.1 ⟨y (φ₁ (ψ k)), y_in_invertible_opens _⟩ := by
    intro k
    rw [← hF', automorphism_data_structure.map_eq_implies_eq omega1_relation (h_c_prime_4 (ψ k)).symm h_fiber_preimage]
    change F'.1 ⟨(witness_5 (φ₁ (ψ k))).map (x (φ₁ (ψ k))).1, (witness_5 (φ₁ (ψ k))).mapsTo (x (φ₁ (ψ k))).2⟩ = _
    refine (h_membership_cond.congruence_implies_same_evaluation omega1_relation.ne' ?_ fun p => ?_).symm
    · change y (φ₁ (ψ k)) none = _
      rw [hy]
      rfl
    · change ∃ n : ℤ, y (φ₁ (ψ k)) (some p) = _
      rw [hy]
      exact reduce_differs_by_integer_multiple M _ p
  have val_is_zero : F.1 ⟨x₀, hx₀⟩ = F'.1 ⟨y₀, hy₀⟩ := by
    rw [← hF']
    change F'.1 ⟨(witness_5 (φ₁ 0)).map x₀, (witness_5 (φ₁ 0)).mapsTo hx₀⟩ = _
    exact congrArg F'.1 (Subtype.ext map_commutes_homogeneous_component_linear_forms_and_integrality_conditions)
  rw [val_is_zero]
  refine (tendsto_congr complex_sign_to_zmod2).2 ?_
  exact ((smooth_function_subalgebra_ring_localization_derivation.continuous_2 F').tendsto _).comp
    ((tendsto_subtype_rng (f := fun k => (⟨y (φ₁ (ψ k)), y_in_invertible_opens _⟩ : invertible_matrix_opens g)) (x := ⟨y₀, hy₀⟩)).2 hlim)


theorem integral_frame_structure.divisible_M_subsequence_convergence (h : global_uniform_bound_gaussian_theta_transformations) (g : ℕ) : ∃ M₀ : ℕ, ∀ M : ℕ, M₀ ≤ M → 0 < M →
    4 ∣ M → ∀ N : integral_frame_structure g M, ∃ δ₀ : MvPolynomial (extended_domain_as_option g) ℂ, δ₀ ≠ 0 ∧
      ∀ w₀ : extended_domain_as_option g → ℂ, MvPolynomial.eval w₀ δ₀ ≠ 0 → ∀ x : ℕ → invertible_matrix_opens g,
        Filter.Tendsto (fun k i => (N.eval_2 i).1 (x k)) Filter.atTop (nhds w₀) →
        ∃ (x₀ : invertible_matrix_opens g) (φ : ℕ → ℕ), StrictMono φ ∧ ∀ F ∈ adjoin_theta_series_subalgebra g M,
          Filter.Tendsto (fun k => F.1 (x (φ k))) Filter.atTop (nhds (F.1 x₀)) := by
  obtain ⟨c, M₀, h_continuous_bound⟩ := prop_holds_for_divisible_M h g
  exact ⟨M₀, fun M hM omega1_relation h4 =>
    integral_frame_structure.nonzero_poly_implies_subsequence_convergence (h_continuous_bound M hM omega1_relation h4)⟩

end bounded_height_framework_2.gaussian_theta_transformations
