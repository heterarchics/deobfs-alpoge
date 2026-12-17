import Proofs.relation_composition_lattice
import Proofs.exponential_decay_analytic_bounds

section

open multivariate_polynomial_homogeneous.gaussian_sum_identities
namespace matrix_quadratic_forms

open Height Module

def height_bound_property_matrix_quadratic_forms_3 (g N c : ℕ) : Prop :=
  ∀ (L : Type) [Field L] [NumberField L] (i : L →+* ℂ) (Ω : Matrix (Fin g) (Fin g) ℂ)
  (a : phase_space_pair (Fin g)) y x w, valid_kahler_potential Ω → lifts_to_algebra_hom i y (eval_quadratic_form_on_lattice N Ω) →
    lifts_to_algebra_hom i x (lift_to_away_den N Ω a) →
    lifts_to_algebra_hom i w (construction_of_derivation N Ω a) →
      (g + 1) * logHeight x + logHeight y ≤ logHeight w + c * finrank ℚ L

def witt_vector_bound : Prop := ∃ c : ℕ → ℕ → ℕ, Computable₂ c ∧ ∀ g N : ℕ, 2 * def_factorial_power_bound g ≤ N → 4 ∣ N →
    height_bound_property_matrix_quadratic_forms_3 g N (c g N)

end matrix_quadratic_forms

end

section

open multivariate_polynomial_homogeneous.gaussian_sum_identities
namespace matrix_quadratic_forms

open Matrix Complex bounded_height_framework.gaussian_theta_transformations

variable {g N : ℕ}

private theorem inv_nat_lagrange_rewrite {Ω : Matrix (Fin g) (Fin g) ℂ} (h : valid_kahler_potential Ω)
    (a b : phase_space_pair (Fin g)) (l : Fin g → ℤ) :
    complex_exponential_factor (2 * (shifted_polynomial_map b l ⬝ᵥ shifted_momentum Ω a)) * term Ω b l =
      complex_exponential_factor (-(embed_real_to_complex_gaussian_sum_identities a.1 ⬝ᵥ shifted_momentum Ω a)) * complex_exponential_factor (symplectic_form_gaussian_sum_identities b a) * term Ω
        (a + b) l := by
  rw [mul_assoc, theta_function_shift_identity_matrix_quadratic_forms_3 h.1, ← mul_assoc, ← is_additive_to_multiplicative, neg_add_cancel, complex_exp_zero, one_mul]

private theorem pairing_inr_inl_inl_formula {Ω : Matrix (Fin g) (Fin g) ℂ} (h : valid_kahler_potential Ω)
    (a : phase_space_pair (Fin g)) (b : pair_of_fin_functions (Fin g) N) :
    witt_vector_component N (Ω, shifted_momentum Ω a) (.inr b) (.inl (.inl true)) =
      complex_exponential_factor (-(embed_real_to_complex_gaussian_sum_identities a.1 ⬝ᵥ shifted_momentum Ω a)) * phase_root_of_unity b * param_matrix N Ω a b none := by
  simp only [eisenstein_series_inr (P := (Ω, shifted_momentum Ω a)) h, Pi.smul_apply, smul_eq_mul, weighted_series_sum,
    basis_expansion_function, inv_nat_lagrange_rewrite h, param_matrix,
    of_apply, series_expansion_identity, Option.elim_none, ite_true, one_mul, tsum_mul_left]
  ring

private theorem pairing_inr_inr_formula {Ω : Matrix (Fin g) (Fin g) ℂ} (h : valid_kahler_potential Ω)
    (a : phase_space_pair (Fin g)) (b : pair_of_fin_functions (Fin g) N)
    (j : Fin g) : witt_vector_component N (Ω, shifted_momentum Ω a) (.inr b) (.inl (.inr j)) =
      complex_exponential_factor (-(embed_real_to_complex_gaussian_sum_identities a.1 ⬝ᵥ shifted_momentum Ω a)) * phase_root_of_unity b *
        (param_matrix N Ω a b (some j) - a.1 j * param_matrix N Ω a b none) := by
  have e : ∑' l, shifted_polynomial_map (scale_lattice_point b) l j * term Ω (a + scale_lattice_point b) l =
      gaussian_sum_kernel Ω (a + scale_lattice_point b) (some j) - a.1 j * gaussian_sum_kernel Ω
        (a + scale_lattice_point b) none := by
    rw [series_expansion_identity, series_expansion_identity, ← tsum_mul_left,
      ← (summable_single_term_times_term h.2 _ _).of_norm.tsum_sub
      ((summable_single_term_times_term h.2 _ _).of_norm.mul_left _)]
    refine tsum_congr fun l => ?_
    simp only [shifted_polynomial_map, Option.elim, Prod.fst_add, Pi.add_apply, ofReal_add]
    ring
  simp only [eisenstein_series_inr (P := (Ω, shifted_momentum Ω a)) h, Pi.smul_apply, smul_eq_mul, weighted_series_sum,
    basis_expansion_function, inv_nat_lagrange_rewrite h, param_matrix,
    of_apply, ite_true, mul_left_comm (shifted_polynomial_map _ _ _), tsum_mul_left, e]
  ring

theorem determinant_proportionality_factor {Ω : Matrix (Fin g) (Fin g) ℂ} (h : valid_kahler_potential Ω)
    (a : phase_space_pair (Fin g)) : ∃ d : ℂ, 1 ≤ ‖d‖ ∧
    (∀ b : pair_of_fin_functions (Fin g) N,
      theta_series_shifted_gaussian_theta_transformations N Ω (shifted_momentum Ω a) b = d * phase_root_of_unity b * lift_to_away_den N Ω a b) ∧
      ∀ f, witt_determinant_matrix_quadratic_forms N f (Ω, shifted_momentum Ω a) = d ^ (g + 1) * (∏ i,
        phase_root_of_unity (f i)) * construction_of_derivation N Ω a f := by
  refine ⟨complex_exponential_factor (-(embed_real_to_complex_gaussian_sum_identities a.1 ⬝ᵥ shifted_momentum Ω a)), ?_, fun b => ?_, fun f => ?_⟩
  · rw [complex_exp_norm_gaussian_sum_identities, shifted_momentum, dotProduct_add, complex_map_dot_product, neg_im, add_im,
      ofReal_im, add_zero, dot_product_im_of_real_complex,
      imag_part_omega_map, mul_neg, neg_neg, Real.one_le_exp_iff]
    exact mul_nonneg Real.pi_pos.le (by simpa using h.2.posSemidef.dotProduct_mulVec_nonneg a.1)
  · exact pairing_inr_inl_inl_formula h a b
  · rw [witt_determinant_matrix_quadratic_forms, construction_of_derivation,
      show complex_exponential_factor (-(embed_real_to_complex_gaussian_sum_identities a.1 ⬝ᵥ shifted_momentum Ω a)) ^ (g + 1) * ∏ i, phase_root_of_unity (f i) =
      ∏ i, complex_exponential_factor (-(embed_real_to_complex_gaussian_sum_identities a.1 ⬝ᵥ shifted_momentum Ω a)) * phase_root_of_unity (f i) by
        simp [Finset.prod_mul_distrib], ← det_mul_column,
      ← det_transpose, ← det_transpose (of _)]
    refine det_eq_of_forall_row_eq_smul_add_const (fun t => t.elim 0 fun j =>
      -(a.1 j : ℂ)) none rfl fun t i => ?_
    cases t with
    | none => simpa [lift_to_away_den] using pairing_inr_inl_inl_formula h a (f i)
    | some j =>
      simp only [transpose_apply, of_apply, submatrix_apply, Option.elim_some, id, pairing_inr_inr_formula h]
      ring

theorem exponential_lower_bound_on_norm (hN : 2 * def_factorial_power_bound g ≤ N) : ∃ r c : ℝ, 0 < c ∧
    4 ^ g * r < Real.pi / (32 * (g + 1).factorial) ∧ ∀ P : matrix_vector_pair g, hermite_reduction_conditions P.1 →
      ∃ f, c * Real.exp (-(r * trace_imaginary P.1)) ≤ ‖witt_determinant_matrix_quadratic_forms N f P‖ ^ 4 := by
  have L₀ : (0 : ℝ) < def_factorial_power_bound g := by
    unfold def_factorial_power_bound
    positivity
  have hN' : 2 * (def_factorial_power_bound g : ℝ) ≤ N := by exact_mod_cast hN
  have N₀ : (0 : ℝ) < N := by linarith
  refine ⟨4 * (4 * Real.pi * (g + 1) * g ^ 2 / N ^ 2), (1 / (2 * N ^ g)) ^ 4, by positivity,
    lt_of_le_of_lt ?_ (factorial_growth_dominates_polynomial g), fun P hP => ?_⟩
  · rw [Fintype.card_fin]
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    rw [← mul_div_assoc, div_le_div_iff₀ (by positivity) (by positivity), mul_comm 4, mul_assoc]
    exact mul_le_mul_of_nonneg_left (by nlinarith) (by positivity)
  obtain ⟨E, hE⟩ := hP.symmetric_implies.hermitian_positive_definite_diagonalization
  obtain ⟨a, ha⟩ := E.surjective P.2
  obtain ⟨d, d₁, -, hd⟩ := determinant_proportionality_factor (N := N) hP.symmetric_implies a
  obtain ⟨f, hf⟩ := hP.approximation_lower_bound_exp (N := N) (by omega) a
  refine ⟨f, ?_⟩
  have e : ‖witt_determinant_matrix_quadratic_forms N f P‖ = ‖d‖ ^ (g + 1) * ‖determinant_of_submatrix P.1 fun i =>
    a + scale_lattice_point (f i)‖ := by
    have e₁ : construction_of_derivation N P.1 a f = (∏ i, complex_exponential_factor (symplectic_form_gaussian_sum_identities (scale_lattice_point (f i)) a)) *
      determinant_of_submatrix P.1 fun i => a + scale_lattice_point (f i) :=
      det_mul_column _ _
    rw [show P = (P.1, shifted_momentum P.1 a) by rw [← hE, ha], hd, e₁]
    simp [phase_root_of_unity, complex_map_dot_product, complex_exp_norm_gaussian_sum_identities]
  rw [mul_assoc 4, ← mul_neg, show (4 : ℝ) * _ = (4 : ℕ) * _ from rfl, Real.exp_nat_mul, ← mul_pow,
    e]
  refine pow_le_pow_left₀ (by positivity) ?_ _
  rw [one_div, inv_mul_le_iff₀ (by positivity)]
  exact hf.trans (mul_le_mul_of_nonneg_left (le_mul_of_one_le_left (norm_nonneg _) (one_le_pow₀ d₁))
    (by positivity))

end matrix_quadratic_forms

end

section

open multivariate_polynomial_homogeneous.gaussian_sum_identities
namespace matrix_quadratic_forms

open Matrix Complex bounded_height_framework.gaussian_theta_transformations multivariable_power_series_bounds

variable {g N : ℕ}

private theorem finite_subtypes_card_bound (hN : N ≠ 0) (p : surjective_phase_structure g N → Prop) :
    Finite {s // p s} ∧ Nat.card {s // p s} ≤ (N ^ (2 * g) * (4 * N ^ 2)) ^ (2 * N ^ (2 * g)) := by
  have h : 0 < 4 * N ^ 2 := by positivity
  let f : {s // p s} → doubled_state_space g N → pair_of_fin_functions (Fin g) N × Polynomial.nthRootsFinset (4 * N ^ 2)
    (1 : ℂ) := fun s b =>
    (b.elim s.1.left s.1.right,
      ⟨s.1.phase b, (Polynomial.mem_nthRootsFinset h 1).2 (s.1.root_of_unity_inner_product b)⟩)
  have inj : Function.Injective f := fun s t e => Subtype.ext <| surjective_phase_structure.ext
    (funext fun b => congrArg Prod.fst (congrFun e (.inl b))) (funext fun b =>
      congrArg Prod.fst (congrFun e (.inr b)))
    (funext fun b => congrArg (·.2.1) (congrFun e b))
  refine ⟨.of_injective f inj, (Nat.card_le_card_of_injective f inj).trans ?_⟩
  have e : Nat.card (pair_of_fin_functions (Fin g) N) = N ^ (2 * g) := by simp [two_mul, pow_add]
  rw [Nat.card_fun, Nat.card_prod, Nat.card_sum, e, Nat.card_eq_finsetCard, ← two_mul]
  gcongr
  exact (Multiset.toFinset_card_le _).trans (Polynomial.card_nthRoots _ _)

private theorem norm_equality_via_map (hM : N ≠ 0) (s : surjective_phase_structure g N) (P : matrix_vector_pair g)
    (r : doubled_state_space g N)
    (t : extended_index_type_matrix_quadratic_forms_3 g) : ‖s.prodLift_x P r t‖ = ‖witt_vector_component N P (r.map s.left s.right) t‖ := by
  rw [surjective_phase_structure.prodLift_x, Pi.smul_apply, norm_smul,
    norm_eq_one_of_pow_eq_one (s.root_of_unity_inner_product r) (by positivity),
    one_mul]

private theorem matrix_norm_equality (hM : N ≠ 0) {Ω : Matrix (Fin g) (Fin g) ℂ}
    (h : valid_kahler_potential Ω) (b : pair_of_fin_functions (Fin g) N) :
    ‖theta_series_zero_linear_term N Ω b‖ = ‖gauss_sum_shifted Ω (scale_lattice_point b)‖ := by
  rw [auxiliary_function_symm h.1, norm_mul, norm_eq_one_of_pow_eq_one (phase_is_root_of_unity b) (by
    positivity),
    one_mul]

private theorem norm_equality_inl_case_matrix_quadratic_forms_3 (hM : N ≠ 0) (s : surjective_phase_structure g N) {P : matrix_vector_pair g}
    (h : valid_kahler_potential P.1)
    (a : pair_of_fin_functions (Fin g) N) :
      ‖s.prodLift_x P (.inl a) (.inl (.inl false))‖ = ‖gauss_sum_shifted P.1 (scale_lattice_point (s.left a))‖ :=
  (norm_equality_via_map hM s P (.inl a) (.inl (.inl false))).trans (matrix_norm_equality hM h (s.left a))

private theorem derivative_root_of_unity_scaling {F : ℂ → ℂ} {η c x : ℂ} {n : ℕ} (hn : n ≠ 0) (hη : η ^ n = 1)
    (h : HasDerivAt (fun t => η * F t) (c * (η * x)) 0) : HasDerivAt F (c * x) 0 := by
  have h0 : η ≠ 0 := fun e => by simp [e, hn] at hη
  simpa only [mul_left_comm c, inv_mul_cancel_left₀ h0] using h.const_mul η⁻¹

theorem existence_of_structured_family_matrix_quadratic_forms (hN : 2 * def_factorial_power_bound g ≤ N) (h₂ : Even N) :
    ∃ (S : Type) (_ : Fintype S)
    (X : schmidt_structure_multivariable_power_series_bounds (Sym2 (Fin g) ⊕ Fin g) (pair_of_fin_functions (Fin g) N) (pair_of_fin_functions (Fin g) N)
      (Option (Fin g) → pair_of_fin_functions (Fin g) N) S 8
      (4 * (g + 1))) (r t : ℝ), X.field_extension_data (complex_bound_g_N g N) ∧ 4 ^ g * r < t ∧
      (∀ χ, covering_condition_matrix_quadratic_forms_3 χ → X.base_exponential_decay χ t) ∧ X.good_state_structure r ∧
      ∃ (s : S) (n : ℂ), ∀ P : matrix_vector_pair g, valid_kahler_potential P.1 → ∃ ξ ∈ X.domain,
        X.base s ξ = theta_series_zero_linear_term N P.1 ∧
        X.fibre s ξ = theta_series_shifted_gaussian_theta_transformations N P.1 P.2 ∧ X.form s ξ = fun f =>
          n * witt_determinant_matrix_quadratic_forms N f P ^ 4 := by
  have hL : def_factorial_power_bound g ≤ N := by omega
  have hM : N ≠ 0 := (lt_of_lt_of_le (by unfold def_factorial_power_bound; positivity) hL).ne'
  obtain ⟨fin, card⟩ := finite_subtypes_card_bound (g := g) hM surjective_phase_structure.bidirectional_relation
  let := Fintype.ofFinite {s : surjective_phase_structure g N // s.bidirectional_relation}
  obtain ⟨o, o₁, o₂⟩ := surjective_phase_structure.exists_special_relation (g := g) (M := N)
  obtain ⟨pair_relation_def, hR⟩ := nonzero_discriminant_and_specialization g
  have hC := main_norm_bound_matrix_quadratic_forms g hM (mul_ne_zero two_ne_zero pair_relation_def)
  obtain ⟨n, hn⟩ : ∃ n, n = N ^ (8 * Fintype.card (Option (Fin g))) := ⟨_, rfl⟩
  let W (s : surjective_phase_structure g N) (P : matrix_vector_pair g) (f : Option (Fin g) →
    pair_of_fin_functions (Fin g) N) : ℂ :=
    (of fun i t : Option (Fin g) => s.prodLift_x P (.inr (f i)) (.inl (t.elim (.inl true) .inr))).det
  have c₁ : Fintype.card (Sym2 (Fin g) ⊕ Fin g) ≤ (g + 2) ^ 2 := by
    have := Fintype.card_le_of_surjective _ (Sym2.mk_surjective (α := Fin g))
    rw [Fintype.card_prod, Fintype.card_fin] at this
    rw [Fintype.card_sum, Fintype.card_fin]
    nlinarith
  have c₂ : Fintype.card (pair_of_fin_functions (Fin g) N) = N ^ (2 * g) := by simp [two_mul, pow_add]
  have c₃ : N ^ (2 * g) ≤ N ^ (2 * g * (g + 1)) := Nat.pow_le_pow_right hM.bot_lt (by nlinarith)
  have ex : ∀ (s : surjective_phase_structure g N) f, bounded_order_power_series_expansion {ξ | valid_kahler_potential (construct_lattice_from_symmetric_data N ξ).1}
    (complex_bound_g_N g N) fun ξ =>
      multivariable_exponential_character (sym2_finsupp_zero_or_m_sq g N) ξ ^ (4 * (g + 1)) * (n * W s (construct_lattice_from_symmetric_data N ξ) f ^ 4) :=
        fun s f => by
    have k := s.bounded_growth_determinant_product hM (fun i => .inr (f i)) fun t => .inl (t.elim (.inl true) .inr)
    rw [← hn] at k
    simp only [Sum.isRight_inr, Finset.filter_true, Finset.card_univ, Fintype.card_option,
      Fintype.card_fin] at k
    refine k.mono (le_trans ?_ (show 4 * ((g + 2) * (N ^ 2 + N + 2 + 2 * g + (g + 2) ^ 2) +
      (g + 1).factorial) ≤ _ by
      unfold complex_bound_g_N; omega))
    nlinarith [Nat.mul_le_mul_left (g + 1) c₁]
  have up : ∀ (s : surjective_phase_structure g N) ξ, bounded_below_structure N (2 * factorial_bound_g g) (construct_lattice_from_symmetric_data N ξ) →
      (∀ r t, ‖s.prodLift_x (construct_lattice_from_symmetric_data N ξ) r t‖ ≤ complex_bound_g_N g N) ∧
        ∀ f, ‖n * W s (construct_lattice_from_symmetric_data N ξ) f ^ 4‖ ≤ complex_bound_g_N g N := fun s ξ hξ => by
    have k := fun r t =>
      (norm_equality_via_map hM s _ r t).trans_le (hC _ (bounded_below_structure.sign_of_bool (mul_ne_zero two_ne_zero pair_relation_def) hξ) hξ _ _)
    have le : n * ((g + 1).factorial * (3 ^ ((g + 4) * (2 * factorial_bound_g g)) * 4 ^ g) ^ (g +
      1)) ^ 4 ≤ complex_bound_g_N g N := by
      rw [hn, Fintype.card_option, Fintype.card_fin]
      exact Nat.le_add_left _ _
    generalize 3 ^ ((g + 4) * (2 * factorial_bound_g g)) * 4 ^ g = C at k le
    refine ⟨fun r t => (k r t).trans (Nat.cast_le.2 (le_trans ?_ le)), fun f =>
      le_trans ?_ (Nat.cast_le.2 le)⟩
    · exact (((Nat.le_self_pow g.succ_ne_zero C).trans (Nat.le_mul_of_pos_left _
        (g + 1).factorial_pos)).trans
        (Nat.le_self_pow four_ne_zero _)).trans (Nat.le_mul_of_pos_left _
          (hn ▸ pow_pos hM.bot_lt _))
    · rw [norm_mul, norm_pow, Complex.norm_natCast]
      push_cast
      gcongr
      exact (det_le (abv := NormedField.toAbsoluteValue ℂ) fun i j => k _ _).trans_eq (by simp)
  have both : ∀ {s t : surjective_phase_structure g N} {P Q Z}, s.perm_preserves_agreement_sets P Q → t.perm_preserves_agreement_sets P Z → ∃ c d : ℂ,
    c ≠ 0 ∧ d ≠ 0 ∧
      (fun a => s.prodLift_x Q (.inl a) (.inl (.inl false))) = c • (fun a =>
        t.prodLift_x Z (.inl a) (.inl (.inl false))) ∧
      (fun b => s.prodLift_x Q (.inr b) (.inl (.inl true))) = d • (fun b =>
        t.prodLift_x Z (.inr b) (.inl (.inl true))) ∧
      (fun f => n * W s Q f ^ 4) = (c ^ 8 * d ^ (4 * (g + 1))) • fun f => n * W t Z f ^ 4 := by
    rintro s t P Q Z ⟨c, d, hc, hd, h₁⟩ ⟨c', d', hc', hd', h₃⟩
    refine ⟨c' / c, d' / d, div_ne_zero hc' hc, div_ne_zero hd' hd, funext fun a => ?_,
      funext fun b => ?_,
      funext fun f => ?_⟩
    · have e : c * _ = c' * _ := (h₁.gen_element_of_index_schanuel_main_existence (.inl a) false).symm.trans (h₃.gen_element_of_index_schanuel_main_existence (.inl a) false)
      rw [Pi.smul_apply, smul_eq_mul, div_mul_eq_mul_div, ← e, mul_div_cancel_left₀ _ hc]
    · have e : d * _ = d' * _ := (h₁.gen_element_of_index_schanuel_main_existence (.inr b) true).symm.trans (h₃.gen_element_of_index_schanuel_main_existence (.inr b) true)
      rw [Pi.smul_apply, smul_eq_mul, div_mul_eq_mul_div, ← e, mul_div_cancel_left₀ _ hd]
    · rw [Pi.smul_apply, smul_eq_mul, mul_left_comm, div_pow, div_pow, div_mul_div_comm,
        div_mul_eq_mul_div,
        ← h₃.lead_from_matrix f, h₁.lead_from_matrix f,
          mul_div_cancel_left₀ _ (mul_ne_zero (pow_ne_zero _ hc) (pow_ne_zero _ hd))]
  let X : schmidt_structure_multivariable_power_series_bounds (Sym2 (Fin g) ⊕ Fin g) (pair_of_fin_functions (Fin g) N) (pair_of_fin_functions (Fin g) N)
    (Option (Fin g) → pair_of_fin_functions (Fin g) N)
      {s : surjective_phase_structure g N // s.bidirectional_relation} 8 (4 * (g + 1)) :=
    { domain := {ξ | valid_kahler_potential (construct_lattice_from_symmetric_data N ξ).1}
      reduced := {ξ | reduced_nonnegative_structure N (construct_lattice_from_symmetric_data N ξ)}
      base := fun s ξ a => s.1.prodLift_x (construct_lattice_from_symmetric_data N ξ) (.inl a) (.inl (.inl false))
      fibre := fun s ξ b => s.1.prodLift_x (construct_lattice_from_symmetric_data N ξ) (.inr b) (.inl (.inl true))
      form := fun s ξ f => n * W s.1 (construct_lattice_from_symmetric_data N ξ) f ^ 4
      denominator := sym2_finsupp_zero_or_m_sq g N
      size := fun ξ => trace_imaginary (construct_lattice_from_symmetric_data N ξ).1
      isOpen := positivity_set_is_open_matrix_quadratic_forms_3
      isPreconnected := positivity_set_is_preconnected_matrix_quadratic_forms_3
      h_reduced_subset := fun ξ hξ => (reduced_nonnegative_structure.reduced hξ).symmetric_implies
      floor_scaled_value_in_interval := fun ξ hξ t ht => positivity_preserved_under_upward_shift_matrix_quadratic_forms_3 hξ ht
      bounded_expansion_exists := fun s a => ⟨_, by simpa using s.1.bounded_growth_base_case hM (.inl a) false⟩
      h_bounded_order_expansion := fun s b => ⟨_, by simpa using s.1.bounded_growth_base_case hM (.inr b) true⟩
      scaled_bounded := fun s f => ⟨_, ex s.1 f⟩
      conjugate := fun s s' ξ hξ => by
        obtain ⟨P, h₁, h₃⟩ := s.2.2 _ hξ
        obtain ⟨Q, k₁, k₃⟩ := s'.2.1 P h₁
        obtain ⟨index_map_2, rfl⟩ := surjective_onto_symmetric hM k₁.1
        exact ⟨index_map_2, k₁, both h₃ k₃⟩
      reduce := fun s ξ hξ => by
        obtain ⟨P, h₁, h₃⟩ := s.2.2 _ hξ
        obtain ⟨t, Q, k₁, k₂, k₃⟩ := pair_solution_exists hM h₂ h₁
        obtain ⟨index_map_2, rfl⟩ := surjective_onto_symmetric hM k₂.reduced.symm
        exact ⟨⟨t, k₁⟩, index_map_2, k₂, both h₃ k₃⟩
      upper := ⟨N ^ 2 * (4 * g + 8) * factorial_bound_g g, complex_bound_g_N g N,
        {ξ | bounded_below_structure N (2 * factorial_bound_g g) (construct_lattice_from_symmetric_data N ξ)}, fun ξ hξ =>
          (hR N hM _ hξ).predicate_doubling pair_relation_def,
        fun ξ hξ => bounded_below_structure.sign_of_bool (mul_ne_zero two_ne_zero pair_relation_def) hξ, fun ξ hξ B hB t ht =>
          (hR N hM _ hξ).shift pair_relation_def hB ht,
        fun s ξ hξ => ⟨fun _ => (up s.1 ξ hξ).1 _ _, fun _ => (up s.1 ξ hξ).1 _ _, (up s.1 ξ hξ).2⟩⟩
      lower := fun s ξ hξ => by
        obtain ⟨a, ha⟩ := (reduced_nonnegative_structure.reduced hξ).existence_large_norm_shift hL
        obtain ⟨b, hb⟩ := reduced_nonnegative_structure.existence_large_norm_shift hξ hL
        obtain ⟨a, rfl⟩ := s.1.left_surjective a
        obtain ⟨b, rfl⟩ := s.1.right_surjective b
        exact ⟨⟨a, ha.trans_eq (norm_equality_inl_case_matrix_quadratic_forms_3 hM _ (reduced_nonnegative_structure.reduced hξ).symmetric_implies a).symm⟩, b,
          hb.trans_eq (norm_equality_via_map hM s.1 (construct_lattice_from_symmetric_data N ξ) (.inr b) (.inl (.inl true))).symm⟩
      compact := fun t => by
        obtain ⟨K, k₁, k₂, k₃⟩ := compact_sublevel_set_matrix_quadratic_forms (g := g) hM t
        exact ⟨_, preimage_of_compact_is_compact_matrix_quadratic_forms_2 hM k₁, fun ξ hξ => k₂ _ hξ, fun ξ hξ h =>
          k₃ _ hξ h⟩
      reduced_bound := fun s ξ hξ c d v hc hd => by
        have h4 : 4 * N ^ 2 ≠ 0 := by positivity
        simp only [map_add_smul_linearity] at hc hd
        refine map_injective_when_M_nonzero hM
          ((reduced_nonnegative_structure.reduced hξ).derivative_eigenvalue_implies_zero hL
          (map_output_is_symmetric v) (c := c) (d := d) (fun b => ?_) fun b => ?_)
        · obtain ⟨a, rfl⟩ := s.1.left_surjective b
          exact derivative_root_of_unity_scaling h4 (s.1.root_of_unity_inner_product (.inl a)) (hc a)
        · obtain ⟨a, rfl⟩ := s.1.right_surjective b
          exact derivative_root_of_unity_scaling h4 (s.1.root_of_unity_inner_product (.inr a)) (hd a) }
  obtain ⟨r, c, hc, hr, low⟩ := exponential_lower_bound_on_norm hN
  have two : (g + 2) ^ 2 + 2 * g ≤ complex_bound_g_N g N := le_trans (by nlinarith [Nat.zero_le (N ^ 2 + N)])
    (show 4 * ((g + 2) * (N ^ 2 + N + 2 + 2 * g + (g + 2) ^ 2)) ≤ _ by unfold complex_bound_g_N; omega)
  have sized : X.field_extension_data (complex_bound_g_N g N) :=
    { card := ⟨by omega, by unfold complex_bound_g_N; omega, by unfold complex_bound_g_N; omega, by
        rw [Fintype.card_fun, c₂, Fintype.card_option, Fintype.card_fin, ← pow_mul,
          complex_bound_g_N]; omega, by
        rw [← Nat.card_eq_fintype_card, complex_bound_g_N]; omega⟩
      degree := le_trans (b := g * N ^ 2) (by simp [X, sym2_finsupp_zero_or_m_sq, Finsupp.degree_eq_sum])
        (by unfold complex_bound_g_N; omega)
      base := fun s a => by
        simpa using (s.1.bounded_growth_base_case hM (.inl a) false).mono (B := complex_bound_g_N g N) (by omega)
      fibre := fun s b => by
        simpa using (s.1.bounded_growth_base_case hM (.inr b) true).mono (B := complex_bound_g_N g N) (by omega)
      form := fun s f => ex s.1 f
      upper := fun ξ hξ B hB t ht => by
        have k := (hR N hM _ hξ).shift pair_relation_def (le_trans (by unfold complex_bound_g_N; omega) hB) ht
        exact ⟨bounded_below_structure.sign_of_bool (mul_ne_zero two_ne_zero pair_relation_def) k, fun s =>
          ⟨fun _ => (up s.1 _ k).1 _ _, fun _ => (up s.1 _ k).1 _ _, (up s.1 _ k).2⟩⟩ }
  refine ⟨_, _, X, r, _, sized, hr, fun χ hχ => ⟨12 ^ (2 * (g + 1).factorial * g), fun s ξ hξ =>
    ?_⟩,
    ⟨c, hc, fun s ξ hξ => ?_⟩, ⟨o, o₁⟩, n, fun P hP => ?_⟩
  · obtain ⟨a, ha⟩ := s.1.symmetric_approximation_existence χ hχ (scaled_lattice_vector_matrix_quadratic_forms_3 4 (1, 0)) ⟨_, sub_zero _⟩
    exact ⟨a, (norm_equality_inl_case_matrix_quadratic_forms_3 hM _ (reduced_nonnegative_structure.reduced hξ).symmetric_implies _).trans_le
      ((reduced_nonnegative_structure.reduced hξ).hermite_lattice_point_norm_bound ha)⟩
  · obtain ⟨f, hf⟩ := low _ (reduced_nonnegative_structure.reduced hξ)
    obtain ⟨f, rfl⟩ := s.1.right_surjective.comp_left f
    refine ⟨f, hf.trans ?_⟩
    have e : W s.1 (construct_lattice_from_symmetric_data N ξ) f =
        (∏ i, s.1.phase (.inr (f i))) * witt_determinant_matrix_quadratic_forms N (s.1.right ∘ f) (construct_lattice_from_symmetric_data N ξ) :=
          det_mul_column _ _
    change _ ≤ ‖n * W s.1 (construct_lattice_from_symmetric_data N ξ) f ^ 4‖
    rw [e, norm_mul, norm_pow, norm_mul, norm_prod, Complex.norm_natCast,
      Finset.prod_eq_one fun i _ => norm_eq_one_of_pow_eq_one (s.1.root_of_unity_inner_product _) (by
        positivity), one_mul]
    exact le_mul_of_one_le_left (by
      positivity) (Nat.one_le_cast.2 (hn ▸ Nat.pos_of_ne_zero (pow_ne_zero _ hM)))
  · obtain ⟨ξ, rfl⟩ := surjective_onto_symmetric hM hP.1
    refine ⟨ξ, hP, ?_, ?_, ?_⟩ <;> simp only [X, W, o₂] <;> rfl

end matrix_quadratic_forms

end
