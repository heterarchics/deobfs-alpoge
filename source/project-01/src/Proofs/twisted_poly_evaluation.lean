module
public import Proofs.shifted_box_lattice_injectivity
import Proofs.gauss_summability_theta_2

public section

noncomputable section

namespace bounded_height_framework_2.gaussian_theta_transformations.twisted_poly_eval

open MeasureTheory MvPolynomial gaussian_integral_analysis

section Realize

variable {g M : ℕ} {L : Type} [Field L] {F : Type} [Field F] [Algebra L F]
  {ρ : MvPolynomial (derivation_rank_kernel_structure g M) L →ₐ[L] F} {s : L →+* ℂ}
  {τ : Matrix (Fin g) (Fin g) ℂ} {σ : derivation_rank_kernel_structure g M ≃ derivation_rank_kernel_structure g M}
  {ε : derivation_rank_kernel_structure g M → ℂ}

private theorem eval_hom_eq_custom_eval (P : MvPolynomial (derivation_rank_kernel_structure g M) L)
    (z : Fin g → ℂ) :
    MvPolynomial.eval₂Hom ((Pi.constRingHom (Fin g → ℂ) ℂ).comp s)
      (fun c z => ε c * theta_series_with_shift_gaussian_theta_transformations_3 M τ z (σ c)) P z = twisted_polynomial_eval s τ σ ε P z := by
  have h2 := MvPolynomial.eval₂_comp_left (Pi.evalRingHom (fun _ : Fin g → ℂ => ℂ) z)
    ((Pi.constRingHom (Fin g → ℂ) ℂ).comp s) (fun c z => ε c * theta_series_with_shift_gaussian_theta_transformations_3 M τ z (σ c)) P
  have h3 : (Pi.evalRingHom (fun _ : Fin g → ℂ => ℂ) z).comp
      ((Pi.constRingHom (Fin g → ℂ) ℂ).comp s) = s := RingHom.ext fun _ => rfl
  rw [h3] at h2
  exact h2

private theorem custom_eval_mul (P Q : MvPolynomial (derivation_rank_kernel_structure g M) L)
    (z : Fin g → ℂ) :
    twisted_polynomial_eval s τ σ ε (P * Q) z =
      twisted_polynomial_eval s τ σ ε P z * twisted_polynomial_eval s τ σ ε Q z := by
  simp [twisted_polynomial_eval, MvPolynomial.eval₂_mul]

private theorem custom_eval_add (P Q : MvPolynomial (derivation_rank_kernel_structure g M) L)
    (z : Fin g → ℂ) :
    twisted_polynomial_eval s τ σ ε (P + Q) z =
      twisted_polynomial_eval s τ σ ε P z + twisted_polynomial_eval s τ σ ε Q z := by
  simp [twisted_polynomial_eval, MvPolynomial.eval₂_add]

private theorem custom_eval_vanishes_on_kernel
    (existence_of_differentiable_determinant_function : RingHom.ker ρ = evaluation_ideal_gaussian_theta_transformations_4 L s τ M σ ε)
    {P : MvPolynomial (derivation_rank_kernel_structure g M) L} (h : ρ P = 0) (z : Fin g → ℂ) :
    twisted_polynomial_eval s τ σ ε P z = 0 := by
  have hP : P ∈ evaluation_ideal_gaussian_theta_transformations_4 L s τ M σ ε := by
    rw [← existence_of_differentiable_determinant_function]
    exact h
  have h1 := congrFun (RingHom.mem_ker.1 hP) z
  rw [← eval_hom_eq_custom_eval]
  exact h1

private theorem custom_eval_differentiable (hτ : symmetric_positive_definite_complex_matrix τ)
    (P : MvPolynomial (derivation_rank_kernel_structure g M) L) :
    Differentiable ℂ (twisted_polynomial_eval s τ σ ε P) := by
  induction P using MvPolynomial.induction_on with
  | C a =>
    have : twisted_polynomial_eval s τ σ ε (MvPolynomial.C a) = fun _ => s a :=
      funext fun z => by simp [twisted_polynomial_eval]
    rw [this]
    exact differentiable_const _
  | add p q hp hq =>
    have : twisted_polynomial_eval s τ σ ε (p + q) =
        fun z => twisted_polynomial_eval s τ σ ε p z + twisted_polynomial_eval s τ σ ε q z :=
      funext fun z => custom_eval_add p q z
    rw [this]
    exact hp.add hq
  | mul_X p c hp =>
    have : twisted_polynomial_eval s τ σ ε (p * MvPolynomial.X c) =
        fun z => twisted_polynomial_eval s τ σ ε p z * (ε c * theta_series_with_shift_gaussian_theta_transformations_3 M τ z (σ c)) := by
      funext z
      rw [custom_eval_mul]
      simp [twisted_polynomial_eval]
    rw [this]
    exact hp.mul ((differentiable_const _).mul (differentiability_of_complex_matrix_function hτ.2 (σ c)))

private theorem custom_eval_respects_kernel_eq
    (existence_of_differentiable_determinant_function : RingHom.ker ρ = evaluation_ideal_gaussian_theta_transformations_4 L s τ M σ ε)
    {P Q : MvPolynomial (derivation_rank_kernel_structure g M) L} (h : ρ P = ρ Q) (z : Fin g → ℂ) :
    twisted_polynomial_eval s τ σ ε P z = twisted_polynomial_eval s τ σ ε Q z := by
  have h0 : ρ (P - Q) = 0 := by rw [map_sub, h, sub_self]
  have h1 := custom_eval_vanishes_on_kernel existence_of_differentiable_determinant_function h0 z
  simp only [twisted_polynomial_eval, MvPolynomial.eval₂_sub] at h1 ⊢
  exact sub_eq_zero.1 h1

private theorem custom_eval_nonzero_ae (hτ : symmetric_positive_definite_complex_matrix τ)
    (existence_of_differentiable_determinant_function : RingHom.ker ρ = evaluation_ideal_gaussian_theta_transformations_4 L s τ M σ ε)
    {P : MvPolynomial (derivation_rank_kernel_structure g M) L} (h : ρ P ≠ 0) :
    ∀ᵐ z, twisted_polynomial_eval s τ σ ε P z ≠ 0 := by
  refine nonvanishing_differentiable_ae (custom_eval_differentiable hτ P) ?_
  by_contra cubic_diophantine_bound_for_helper_fn
  push Not at cubic_diophantine_bound_for_helper_fn
  apply h
  have hP : P ∈ evaluation_ideal_gaussian_theta_transformations_4 L s τ M σ ε := by
    rw [evaluation_ideal_gaussian_theta_transformations_4, RingHom.mem_ker]
    funext z
    rw [eval_hom_eq_custom_eval]
    exact cubic_diophantine_bound_for_helper_fn z
  rw [← existence_of_differentiable_determinant_function] at hP
  exact hP

private theorem integral_element_is_rational_function (hM : 0 < M) (k : intermediate_field_from_ratio hM ρ) :
    ∃ P Q : MvPolynomial (derivation_rank_kernel_structure g M) L, ρ Q ≠ 0 ∧ (k : F) = ρ P / ρ Q := by
  obtain ⟨k, hk⟩ := k
  simp only
  induction hk using IntermediateField.adjoin_induction with
  | mem x hx =>
    obtain ⟨c, rfl⟩ := hx
    by_cases h0 : ρ (MvPolynomial.X (fun _ => ⟨0, hM⟩, fun _ => ⟨0, hM⟩)) = 0
    · exact ⟨0, 1, by simp, by simp [h0]⟩
    · exact ⟨MvPolynomial.X c, _, h0, rfl⟩
  | algebraMap x => exact ⟨MvPolynomial.C x, 1, by simp, by simp⟩
  | add x y _ _ hx hy =>
    obtain ⟨P, Q, hQ, rfl⟩ := hx
    obtain ⟨P', Q', hQ', rfl⟩ := hy
    exact ⟨P * Q' + P' * Q, Q * Q', by simp [hQ, hQ'], by
      rw [div_add_div _ _ hQ hQ']; simp only [map_add, map_mul]; ring⟩
  | inv x _ hx =>
    obtain ⟨P, Q, hQ, rfl⟩ := hx
    by_cases hP : ρ P = 0
    · exact ⟨0, 1, by simp, by simp [hP]⟩
    · exact ⟨Q, P, hP, by rw [inv_div]⟩
  | mul x y _ _ hx hy =>
    obtain ⟨P, Q, hQ, rfl⟩ := hx
    obtain ⟨P', Q', hQ', rfl⟩ := hy
    exact ⟨P * P', Q * Q', by simp [hQ, hQ'], by rw [map_mul, map_mul, mul_div_mul_comm]⟩

private theorem integral_element_is_rational_function_pair (hM : 0 < M) (k : intermediate_field_from_ratio hM ρ) :
    ∃ PQ : MvPolynomial (derivation_rank_kernel_structure g M) L × MvPolynomial (derivation_rank_kernel_structure g M) L,
      ρ PQ.2 ≠ 0 ∧ (k : F) = ρ PQ.1 / ρ PQ.2 := by
  obtain ⟨P, Q, hQ, hk⟩ := integral_element_is_rational_function hM k
  exact ⟨(P, Q), hQ, hk⟩

private theorem eval_quotient_almost_everywhere (hτ : symmetric_positive_definite_complex_matrix τ)
    (existence_of_differentiable_determinant_function : RingHom.ker ρ = evaluation_ideal_gaussian_theta_transformations_4 L s τ M σ ε) {k : F}
    {P Q : MvPolynomial (derivation_rank_kernel_structure g M) L} (hQ : ρ Q ≠ 0) (hk : k = ρ P / ρ Q) :
    ∀ᵐ z, twisted_rational_eval s τ σ ε ρ k z =
        twisted_polynomial_eval s τ σ ε P z / twisted_polynomial_eval s τ σ ε Q z ∧
      DifferentiableAt ℂ (twisted_rational_eval s τ σ ε ρ k) z := by
  have hex : ∃ PQ : MvPolynomial (derivation_rank_kernel_structure g M) L × MvPolynomial (derivation_rank_kernel_structure g M) L,
      ρ PQ.2 ≠ 0 ∧ k = ρ PQ.1 / ρ PQ.2 := ⟨(P, Q), hQ, hk⟩
  obtain ⟨h_mv_poly_pair, h_log_height_nonneg_2, transition_matrix_existence, h_sum_elim_eq⟩ : ∃ h_mv_poly_pair : MvPolynomial (derivation_rank_kernel_structure g M) L ×
      MvPolynomial (derivation_rank_kernel_structure g M) L, ρ h_mv_poly_pair.2 ≠ 0 ∧ k = ρ h_mv_poly_pair.1 / ρ h_mv_poly_pair.2 ∧
      twisted_rational_eval s τ σ ε ρ k = fun z =>
        twisted_polynomial_eval s τ σ ε h_mv_poly_pair.1 z / twisted_polynomial_eval s τ σ ε h_mv_poly_pair.2 z :=
    ⟨hex.choose, hex.choose_spec.1, hex.choose_spec.2, by
      funext z
      rw [twisted_rational_eval, dite_eq_left_of_eq_true (eq_true hex)]⟩
  have h_shift_degree_eq : ρ (h_mv_poly_pair.1 * Q) = ρ (P * h_mv_poly_pair.2) := by
    rw [map_mul, map_mul]
    exact (div_eq_div_iff h_log_height_nonneg_2 hQ).1 (transition_matrix_existence.symm.trans hk)
  have hP0 := custom_eval_differentiable (s := s) (σ := σ) (ε := ε) hτ h_mv_poly_pair.1
  have h_degree_bound_8 := custom_eval_differentiable (s := s) (σ := σ) (ε := ε) hτ h_mv_poly_pair.2
  filter_upwards [custom_eval_nonzero_ae hτ existence_of_differentiable_determinant_function h_log_height_nonneg_2,
    custom_eval_nonzero_ae hτ existence_of_differentiable_determinant_function hQ] with z norm_nonneg_z hz
  rw [h_sum_elim_eq]
  refine ⟨?_, ?_⟩
  · have h1 := custom_eval_respects_kernel_eq existence_of_differentiable_determinant_function h_shift_degree_eq z
    rw [custom_eval_mul, custom_eval_mul] at h1
    rw [div_eq_div_iff norm_nonneg_z hz]
    exact h1
  · simp only [div_eq_mul_inv]
    exact (hP0 z).fun_mul ((h_degree_bound_8 z).fun_inv norm_nonneg_z)

private theorem fg_subalgebra_of_number_field_is_countable [NumberField L] {K : Type} [Field K] [Algebra L K]
    (R : Subalgebra L K) (hR : R.FG) : Countable R := by
  have : Countable L := Countable.of_equiv _ (Module.finBasis ℚ L).equivFun.toEquiv.symm
  obtain ⟨t, rfl⟩ := hR
  rw [Algebra.adjoin_eq_range]
  exact (MvPolynomial.aeval _).rangeRestrict_surjective.countable

private theorem eval_is_ring_hom_ae [NumberField L] (hM : 0 < M) (hτ : symmetric_positive_definite_complex_matrix τ)
    (existence_of_differentiable_determinant_function : RingHom.ker ρ = evaluation_ideal_gaussian_theta_transformations_4 L s τ M σ ε)
    (R : Subalgebra L (intermediate_field_from_ratio hM ρ)) (hR : R.FG) :
    ∀ᵐ z, (∀ a b : R, twisted_rational_eval s τ σ ε ρ (((a * b : R) : intermediate_field_from_ratio hM ρ) : F) z =
        twisted_rational_eval s τ σ ε ρ ((a : intermediate_field_from_ratio hM ρ) : F) z *
          twisted_rational_eval s τ σ ε ρ ((b : intermediate_field_from_ratio hM ρ) : F) z) ∧
      (∀ a b : R, twisted_rational_eval s τ σ ε ρ (((a + b : R) : intermediate_field_from_ratio hM ρ) : F) z =
        twisted_rational_eval s τ σ ε ρ ((a : intermediate_field_from_ratio hM ρ) : F) z +
          twisted_rational_eval s τ σ ε ρ ((b : intermediate_field_from_ratio hM ρ) : F) z) ∧
      (∀ a : L, twisted_rational_eval s τ σ ε ρ
        (((algebraMap L R a : R) : intermediate_field_from_ratio hM ρ) : F) z = s a) ∧
      (∀ a : R, a ≠ 0 → twisted_rational_eval s τ σ ε ρ ((a : intermediate_field_from_ratio hM ρ) : F) z ≠ 0) ∧
      (∀ a : R, DifferentiableAt ℂ
        (twisted_rational_eval s τ σ ε ρ ((a : intermediate_field_from_ratio hM ρ) : F)) z) := by
  have : Countable L := Countable.of_equiv _ (Module.finBasis ℚ L).equivFun.toEquiv.symm
  have : Countable R := fg_subalgebra_of_number_field_is_countable R hR
  choose PQ pq_witness hPQ using fun a : R => integral_element_is_rational_function_pair hM (a : intermediate_field_from_ratio hM ρ)
  have h1 : ∀ᵐ z, ∀ a : R, (twisted_rational_eval s τ σ ε ρ ((a : intermediate_field_from_ratio hM ρ) : F) z =
        twisted_polynomial_eval s τ σ ε (PQ a).1 z / twisted_polynomial_eval s τ σ ε (PQ a).2 z ∧
      DifferentiableAt ℂ (twisted_rational_eval s τ σ ε ρ ((a : intermediate_field_from_ratio hM ρ) : F)) z) ∧
      twisted_polynomial_eval s τ σ ε (PQ a).2 z ≠ 0 ∧
      (ρ (PQ a).1 ≠ 0 → twisted_polynomial_eval s τ σ ε (PQ a).1 z ≠ 0) := by
    refine ae_all_iff.2 fun a => ?_
    by_cases hP : ρ (PQ a).1 = 0
    · filter_upwards [eval_quotient_almost_everywhere hτ existence_of_differentiable_determinant_function (pq_witness a) (hPQ a),
        custom_eval_nonzero_ae hτ existence_of_differentiable_determinant_function (pq_witness a)] with z hz hz'
      exact ⟨hz, hz', fun h => absurd hP h⟩
    · filter_upwards [eval_quotient_almost_everywhere hτ existence_of_differentiable_determinant_function (pq_witness a) (hPQ a),
        custom_eval_nonzero_ae hτ existence_of_differentiable_determinant_function (pq_witness a),
        custom_eval_nonzero_ae hτ existence_of_differentiable_determinant_function hP] with z hz hz' h_trace_eq_3
      exact ⟨hz, hz', fun _ => h_trace_eq_3⟩
  have h2 : ∀ᵐ z, ∀ a b : R,
      twisted_rational_eval s τ σ ε ρ (((a * b : R) : intermediate_field_from_ratio hM ρ) : F) z =
        twisted_polynomial_eval s τ σ ε ((PQ a).1 * (PQ b).1) z /
          twisted_polynomial_eval s τ σ ε ((PQ a).2 * (PQ b).2) z := by
    refine ae_all_iff.2 fun a => ae_all_iff.2 fun b => ?_
    refine (eval_quotient_almost_everywhere hτ existence_of_differentiable_determinant_function (P := (PQ a).1 * (PQ b).1) ?_ ?_).mono fun z hz => hz.1
    · rw [map_mul]
      exact mul_ne_zero (pq_witness a) (pq_witness b)
    · rw [map_mul, map_mul, ← div_mul_div_comm, ← hPQ a, ← hPQ b]
      rfl
  have h3 : ∀ᵐ z, ∀ a b : R,
      twisted_rational_eval s τ σ ε ρ (((a + b : R) : intermediate_field_from_ratio hM ρ) : F) z =
        twisted_polynomial_eval s τ σ ε ((PQ a).1 * (PQ b).2 + (PQ a).2 * (PQ b).1) z /
          twisted_polynomial_eval s τ σ ε ((PQ a).2 * (PQ b).2) z := by
    refine ae_all_iff.2 fun a => ae_all_iff.2 fun b => ?_
    refine (eval_quotient_almost_everywhere hτ existence_of_differentiable_determinant_function
      (P := (PQ a).1 * (PQ b).2 + (PQ a).2 * (PQ b).1) ?_ ?_).mono fun z hz => hz.1
    · rw [map_mul]
      exact mul_ne_zero (pq_witness a) (pq_witness b)
    · rw [map_add, map_mul, map_mul, map_mul, ← div_add_div _ _ (pq_witness a) (pq_witness b), ← hPQ a,
        ← hPQ b]
      rfl
  have h4 : ∀ᵐ z, ∀ a : L, twisted_rational_eval s τ σ ε ρ
      (((algebraMap L R a : R) : intermediate_field_from_ratio hM ρ) : F) z = s a := by
    refine ae_all_iff.2 fun a => ?_
    have hC : ρ (MvPolynomial.C a) = algebraMap L F a := ρ.commutes a
    refine (eval_quotient_almost_everywhere hτ existence_of_differentiable_determinant_function
      (k := (((algebraMap L R a : R) : intermediate_field_from_ratio hM ρ) : F)) (P := MvPolynomial.C a)
      (Q := 1) (by simp) ?_).mono
      fun z hz => ?_
    · rw [hC, map_one, div_one]
      rfl
    · rw [hz.1]
      simp [twisted_polynomial_eval]
  filter_upwards [h1, h2, h3, h4] with z h1 h2 h3 h4
  refine ⟨fun a b => ?_, fun a b => ?_, h4, fun a ha => ?_, fun a => (h1 a).1.2⟩
  · rw [h2 a b, (h1 a).1.1, (h1 b).1.1, custom_eval_mul, custom_eval_mul,
      div_mul_div_comm]
  · rw [h3 a b, (h1 a).1.1, (h1 b).1.1, custom_eval_add, custom_eval_mul,
      custom_eval_mul, custom_eval_mul, div_add_div _ _ (h1 a).2.1 (h1 b).2.1]
  · rw [(h1 a).1.1]
    refine div_ne_zero ((h1 a).2.2 fun h0 => ha ?_) (h1 a).2.1
    have h5 : ((a : intermediate_field_from_ratio hM ρ) : F) = 0 := by rw [hPQ a, h0, zero_div]
    apply Subtype.ext
    apply Subtype.ext
    exact h5

private theorem eval_div_ae (hM : 0 < M) (hτ : symmetric_positive_definite_complex_matrix τ)
    (existence_of_differentiable_determinant_function : RingHom.ker ρ = evaluation_ideal_gaussian_theta_transformations_4 L s τ M σ ε) (a b : intermediate_field_from_ratio hM ρ) :
    ∀ᵐ z, twisted_rational_eval s τ σ ε ρ ((a / b : intermediate_field_from_ratio hM ρ) : F) z =
      twisted_rational_eval s τ σ ε ρ (a : F) z / twisted_rational_eval s τ σ ε ρ (b : F) z := by
  obtain ⟨⟨valuation_derivation_degree, h_degree_bound_43⟩, hQa, ha⟩ := integral_element_is_rational_function_pair hM a
  obtain ⟨⟨polynomially_bounded_transcendence_valuation_bounds, algebraic_closure_Q_galois_stabilizer_arithmetic⟩, hQb, hb⟩ := integral_element_is_rational_function_pair hM b
  dsimp only at hQa ha hQb hb
  by_cases hPb : ρ polynomially_bounded_transcendence_valuation_bounds = 0
  · have corollary_Q : (b : F) = 0 := by rw [hb, hPb, zero_div]
    have hab : ((a / b : intermediate_field_from_ratio      hM ρ) : F) = ρ 0 / ρ 1 := by
      rw [IntermediateField.coe_div,  corollary_Q, div_zero, map_zero, zero_div]
    filter_upwards [eval_quotient_almost_everywhere           hτ existence_of_differentiable_determinant_function (by simp) hab,
      eval_quotient_almost_everywhere hτ existence_of_differentiable_determinant_function hQb          hb] with z hz hzb
    rw [hz.1, hzb.1, custom_eval_vanishes_on_kernel          existence_of_differentiable_determinant_function hPb z]
    simp [twisted_polynomial_eval]
  · have hab : ((a / b : intermediate_field_from_ratio hM ρ) : F) = ρ (valuation_derivation_degree * algebraic_closure_Q_galois_stabilizer_arithmetic) / ρ (h_degree_bound_43 * polynomially_bounded_transcendence_valuation_bounds) := by
      rw [IntermediateField.coe_div, ha, hb, map_mul, map_mul, div_div_div_eq]
    filter_upwards [eval_quotient_almost_everywhere hτ existence_of_differentiable_determinant_function (by rw [map_mul]; exact mul_ne_zero hQa hPb) hab,
      eval_quotient_almost_everywhere hτ existence_of_differentiable_determinant_function hQa ha, eval_quotient_almost_everywhere hτ existence_of_differentiable_determinant_function hQb hb]
      with z hz hza hzb
    rw [hz.1, hza.1, hzb.1, custom_eval_mul, custom_eval_mul, div_div_div_eq]

end Realize

theorem l2_norm_integral_bound {g M : ℕ} (hM : 0 < M) {L : Type} [Field L]
    [NumberField L] {F : Type} [Field F] [Algebra L F]
    {ρ : MvPolynomial (derivation_rank_kernel_structure g M) L →ₐ[L] F} {s : L →+* ℂ}
    {τ : Matrix (Fin g) (Fin g) ℂ} {σ : derivation_rank_kernel_structure g M ≃ derivation_rank_kernel_structure g M}
    {ε : derivation_rank_kernel_structure g M → ℂ} (m : transcendence_basis_data_gaussian_theta_transformations L (intermediate_field_from_ratio hM ρ) g) (hτ : symmetric_positive_definite_complex_matrix τ)
    (existence_of_differentiable_determinant_function : RingHom.ker ρ = evaluation_ideal_gaussian_theta_transformations_4 L s τ M σ ε)
    (hsep : injectivity_on_shifted_box hM ρ s τ σ ε) :
    ∫⁻ z in shifted_box_set τ M, (‖twisted_jacobian_determinant_eval hM m s τ σ ε z‖₊ : ENNReal) ^ 2 ≤ m.embedding_weight_integral s := by
  have := m.isFractionRing
  choose p q _ hpq using fun c' : derivation_rank_kernel_structure g M =>
    IsFractionRing.div_surjective (A := m.ring) (normalized_evaluation hM ρ c')
  have log_height_division_bound : ∀ c', ∀ᵐ z, twisted_rational_eval s τ σ ε ρ (ρ (X c') / ρ (X (zero_cocycle hM))) z =
      twisted_rational_eval s τ σ ε ρ ((p c' : intermediate_field_from_ratio hM ρ) : F) z /
        twisted_rational_eval s τ σ ε ρ ((q c' : intermediate_field_from_ratio hM ρ) : F) z := by
    intro c'
    filter_upwards [eval_div_ae hM hτ existence_of_differentiable_determinant_function (p c' : intermediate_field_from_ratio hM ρ) (q c')] with z hz
    have e : ρ (X c') / ρ (X (zero_cocycle hM)) =
        (((p c' : intermediate_field_from_ratio hM ρ) / (q c' : intermediate_field_from_ratio hM ρ) :
          intermediate_field_from_ratio hM ρ) : F) := by
      rw [← (show ((normalized_evaluation hM ρ c' : intermediate_field_from_ratio hM ρ) : F) =
        ρ (X c') / ρ (X (zero_cocycle hM)) from rfl), ← hpq c']
      rfl
    rw [e]
    exact hz
  have cubic_diophantine_bound_for_helper_fn := (eval_is_ring_hom_ae hM hτ existence_of_differentiable_determinant_function m.ring m.fg_property).and (ae_all_iff.2 log_height_division_bound)
  obtain ⟨v, ratio_le_sum_cross, h_matrix_identity⟩ := cubic_diophantine_bound_for_helper_fn.exists_mem
  obtain ⟨Z, morphism_evaluation_at_points, h_separation_7⟩ := hsep
  have valuation_subring_integral : volume (toMeasurable volume vᶜ ∪ toMeasurable volume Z) = 0 := by
    rw [measure_union_null_iff, measure_toMeasurable, measure_toMeasurable]
    exact ⟨mem_ae_iff.1 ratio_le_sum_cross, morphism_evaluation_at_points⟩
  set e_two_arg_function := shifted_box_set τ M \ (toMeasurable volume vᶜ ∪ toMeasurable volume Z) with h_poly_coeff_nonneg
  have h_diff_measurable : MeasurableSet e_two_arg_function := (set_is_measurable_gaussian_integral_analysis hτ M).diff
    ((measurableSet_toMeasurable _ _).union (measurableSet_toMeasurable _ _))
  let x : (Fin g → ℂ) → (Fin g → ℂ) := fun z j =>
    twisted_rational_eval s τ σ ε ρ ((m.coord j : intermediate_field_from_ratio hM ρ) : F) z
  let f_z : (Fin g → ℂ) → ℂ := fun z =>
    (Matrix.of fun j k : Fin g => fderiv ℂ (fun w => x w j) z (Pi.single k 1)).det
  have h_measurable_5 : Measurable f_z := by
    have he : ∀ j k : Fin g, Measurable fun z => fderiv ℂ (fun w => x w j) z (Pi.single k 1) :=
      fun j k => measurable_fderiv_apply_const ℂ _ _
    have det_bound_divisibility : f_z = fun z => ∑ π : Equiv.Perm (Fin g), (Equiv.Perm.sign π : ℤ) •
        ∏ i, fderiv ℂ (fun w => x w (π i)) z (Pi.single i 1) := by
      funext z
      simp only [f_z, Matrix.det_apply, Matrix.of_apply, Units.smul_def]
    rw [det_bound_divisibility]
    refine Finset.measurable_sum _ fun π _ => ?_
    exact (Finset.measurable_prod _ fun i _ => he (π i) i).const_smul _
  set A := e_two_arg_function ∩ f_z ⁻¹' {0}ᶜ with hA
  have h_key_result : MeasurableSet A := h_diff_measurable.inter (h_measurable_5 (measurableSet_singleton 0).compl)
  have coefficients_in_valuation : ∀ z ∈ e_two_arg_function, z ∈ v := fun z hz => by
    by_contra h
    exact hz.2 (Or.inl (subset_toMeasurable _ _ h))
  have shift_span_pair_third : ∀ z ∈ A, z ∈ v := fun z hz => coefficients_in_valuation z hz.1
  have h_extra_40 : ∀ z ∈ A, z ∈ shifted_box_set τ M \ Z := fun z hz =>
    ⟨hz.1.1, fun h => hz.1.2 (Or.inr (subset_toMeasurable _ _ h))⟩
  let φ : ∀ z, z ∈ A → (m.ring →+* ℂ) := fun z hz =>
    { toFun := fun a => twisted_rational_eval s τ σ ε ρ ((a : intermediate_field_from_ratio hM ρ) : F) z
      map_one' := by simpa using (h_matrix_identity z (shift_span_pair_third z hz)).1.2.2.1 1
      map_mul' := (h_matrix_identity z (shift_span_pair_third z hz)).1.1
      map_zero' := by simpa using (h_matrix_identity z (shift_span_pair_third z hz)).1.2.2.1 0
      map_add' := (h_matrix_identity z (shift_span_pair_third z hz)).1.2.1 }
  let emb : ∀ X : Fin g → ℂ, {z // z ∈ A ∧ x z = X} →
      {φ : m.ring →+* ℂ // φ.comp (algebraMap L m.ring) = s ∧ ∀ j, φ (m.coord j) = X j} :=
    fun X z => ⟨φ z.1 z.2.1, RingHom.ext fun a => (h_matrix_identity _ (shift_span_pair_third _ z.2.1)).1.2.2.1 a,
      fun j => congrFun z.2.2 j⟩
  have hinj : ∀ X, Function.Injective (emb X) := by
    intro X z z' h
    have hφ : φ z.1 z.2.1 = φ z'.1 z'.2.1 := congrArg Subtype.val h
    by_contra kernel_nonzero
    obtain ⟨c', hc'⟩ := h_separation_7 z.1 (h_extra_40 _ z.2.1) z'.1 (h_extra_40 _ z'.2.1)
      (fun e => kernel_nonzero (Subtype.ext e))
    apply hc'
    rw [(h_matrix_identity _ (shift_span_pair_third _ z.2.1)).2 c', (h_matrix_identity _ (shift_span_pair_third _ z'.2.1)).2 c']
    exact congrArg₂ (· / ·) (RingHom.congr_fun hφ (p c')) (RingHom.congr_fun hφ (q c'))
  have hdx : ∀ z ∈ A, ∀ j, DifferentiableAt ℂ (fun w => x w j) z := fun z hz j =>
    (h_matrix_identity _ (shift_span_pair_third _ hz)).1.2.2.2.2 (m.coord j)
  have hfd : ∀ z ∈ A, HasFDerivWithinAt x ((fderiv ℂ x z).restrictScalars ℝ) A z :=
    fun z hz => ((differentiableAt_pi.2 (hdx z hz)).hasFDerivAt.restrictScalars ℝ).hasFDerivWithinAt
  have h_det_factorization : ∀ z ∈ A, ((fderiv ℂ x z).restrictScalars ℝ).det = Complex.normSq (f_z z) := by
    intro z hz
    have h_fderiv_pi : fderiv ℂ x z = ContinuousLinearMap.pi fun j => fderiv ℂ (fun w => x w j) z :=
      fderiv_pi (hdx z hz)
    rw [real_determinant_of_complex_linear_map, h_fderiv_pi]
    rfl
  have group_convolution_form : ∀ z, twisted_jacobian_determinant_eval hM m s τ σ ε z =
      twisted_rational_eval s τ σ ε ρ ((m.coeff : intermediate_field_from_ratio hM ρ) : F) z * f_z z :=
    fun z => rfl
  have h_det_ne_zero_17 : ∀ z ∈ A, ((fderiv ℂ x z).restrictScalars ℝ).det ≠ 0 := by
    intro z hz h0
    rw [h_det_factorization z hz, Complex.normSq_eq_zero] at h0
    exact hz.2 h0
  have key : ∀ f d : ℂ, ENNReal.ofReal |Complex.normSq d| * (‖f‖₊ : ENNReal) ^ 2 =
      (‖f * d‖₊ : ENNReal) ^ 2 := by
    intro f d
    rw [abs_of_nonneg (Complex.normSq_nonneg d), Complex.normSq_eq_norm_sq, nnnorm_mul,
      ENNReal.coe_mul, mul_pow, mul_comm, ENNReal.ofReal_pow (norm_nonneg _),
      ofReal_norm]
    rfl
  calc ∫⁻ z in shifted_box_set τ M, (‖twisted_jacobian_determinant_eval hM m s τ σ ε z‖₊ : ENNReal) ^ 2
      = ∫⁻ z in e_two_arg_function, (‖twisted_jacobian_determinant_eval hM m s τ σ ε z‖₊ : ENNReal) ^ 2 :=
        (setLIntegral_congr (sdiff_null_ae_eq_self valuation_subring_integral)).symm
    _ = ∫⁻ z in e_two_arg_function, A.indicator (fun z => (‖twisted_jacobian_determinant_eval hM m s τ σ ε z‖₊ : ENNReal) ^ 2) z := by
        refine setLIntegral_congr_fun h_diff_measurable fun z hz => ?_
        by_cases h_z_in_analytic : z ∈ A
        · rw [Set.indicator_of_mem h_z_in_analytic]
        · rw [Set.indicator_of_notMem h_z_in_analytic]
          have h0 : f_z z = 0 := by
            by_contra h
            exact h_z_in_analytic ⟨hz, h⟩
          rw [group_convolution_form, h0, mul_zero]
          simp
    _ ≤ ∫⁻ z, A.indicator (fun z => (‖twisted_jacobian_determinant_eval hM m s τ σ ε z‖₊ : ENNReal) ^ 2) z :=
        setLIntegral_le_lintegral _ _
    _ = ∫⁻ z in A, (‖twisted_jacobian_determinant_eval hM m s τ σ ε z‖₊ : ENNReal) ^ 2 := lintegral_indicator h_key_result _
    _ = ∫⁻ z in A, ENNReal.ofReal |((fderiv ℂ x z).restrictScalars ℝ).det| *
        (‖twisted_rational_eval s τ σ ε ρ ((m.coeff : intermediate_field_from_ratio hM ρ) : F) z‖₊ : ENNReal) ^ 2 := by
        refine setLIntegral_congr_fun h_key_result fun z hz => ?_
        rw [h_det_factorization z hz, key, ← group_convolution_form]
    _ ≤ ∫⁻ X, ∑' z : {z // z ∈ A ∧ x z = X},
        (‖twisted_rational_eval s τ σ ε ρ ((m.coeff : intermediate_field_from_ratio hM ρ) : F) z‖₊ : ENNReal) ^ 2 :=
      change_of_variables_inequality_gaussian_integral_analysis volume h_key_result hfd h_det_ne_zero_17 _
    _ ≤ m.embedding_weight_integral s := by
      unfold transcendence_basis_data_gaussian_theta_transformations.embedding_weight_integral
      exact lintegral_mono fun X =>
        ENNReal.tsum_comp_le_tsum_of_injective (hinj X) fun φ => (‖φ.1 m.coeff‖₊ : ENNReal) ^ 2

end bounded_height_framework_2.gaussian_theta_transformations.twisted_poly_eval
