module
public import Proofs.shifted_box_lattice_injectivity
import Proofs.gauss_summability_theta_2
import Proofs.gauss_exponential_summability
import Proofs.theta_kernel_periodicity
import Proofs.twisted_poly_evaluation

public section

noncomputable section

namespace bounded_height_framework_2.gaussian_theta_transformations

open MeasureTheory MvPolynomial gaussian_integral_analysis Filter Topology gaussian_summability_theta_differentiability
  theta_kernel_quasi_periodicity twisted_poly_eval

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

private theorem fderiv_differentiable (hτ : symmetric_positive_definite_complex_matrix τ)
    (P : MvPolynomial (derivation_rank_kernel_structure g M) L) (v : Fin g → ℂ) :
    Differentiable ℂ fun z => fderiv ℂ (twisted_polynomial_eval s τ σ ε P) z v := by
  induction P using MvPolynomial.induction_on with
  | C a =>
    have : twisted_polynomial_eval s τ σ ε (MvPolynomial.C a) = fun _ => s a :=
      funext fun z => by simp [twisted_polynomial_eval]
    have h0 : (fun z => fderiv ℂ (fun _ : Fin g → ℂ => s a) z v) = fun _ => 0 :=
      funext fun z => by simp
    rw [this, h0]
    exact differentiable_const _
  | add p q hp hq =>
    have : twisted_polynomial_eval s τ σ ε (p + q) =
        fun z => twisted_polynomial_eval s τ σ ε p z + twisted_polynomial_eval s τ σ ε q z :=
      funext fun z => custom_eval_add p q z
    have e : (fun z => fderiv ℂ (twisted_polynomial_eval s τ σ ε (p + q)) z v) = fun z =>
        fderiv ℂ (twisted_polynomial_eval s τ σ ε p) z v +
          fderiv ℂ (twisted_polynomial_eval s τ σ ε q) z v := by
      funext z
      rw [this, fderiv_fun_add (custom_eval_differentiable hτ p z)
        (custom_eval_differentiable hτ q z)]
      rfl
    rw [e]
    exact hp.add hq
  | mul_X p c hp =>
    have hθ : Differentiable ℂ fun z => theta_series_with_shift_gaussian_theta_transformations_3 M τ z (σ c) :=
      differentiability_of_complex_matrix_function hτ.2 (σ c)
    have hh : Differentiable ℂ fun z => ε c * theta_series_with_shift_gaussian_theta_transformations_3 M τ z (σ c) :=
      (differentiable_const _).mul hθ
    have : twisted_polynomial_eval s τ σ ε (p * MvPolynomial.X c) =
        fun z => twisted_polynomial_eval s τ σ ε p z * (ε c * theta_series_with_shift_gaussian_theta_transformations_3 M τ z (σ c)) := by
      funext z
      rw [custom_eval_mul]
      simp [twisted_polynomial_eval]
    have e : (fun z => fderiv ℂ (twisted_polynomial_eval s τ σ ε (p * MvPolynomial.X c)) z v) =
        fun z => twisted_polynomial_eval s τ σ ε p z *
            (ε c * fderiv ℂ (fun w => theta_series_with_shift_gaussian_theta_transformations_3 M τ w (σ c)) z v) +
          ε c * theta_series_with_shift_gaussian_theta_transformations_3 M τ z (σ c) * fderiv ℂ (twisted_polynomial_eval s τ σ ε p) z v := by
      funext z
      rw [this, fderiv_fun_mul (custom_eval_differentiable hτ p z) (hh z),
        fderiv_const_mul (hθ z)]
      simp
    rw [e]
    exact ((custom_eval_differentiable hτ p).mul
      ((differentiable_const _).mul (theta_series_differentiable_gaussian_summability_theta_differentiability hτ.2 (σ c) v))).add
      (hh.mul hp)

private theorem non_kernel_implies_nonvanishing
    (existence_of_differentiable_determinant_function : RingHom.ker ρ = evaluation_ideal_gaussian_theta_transformations_4 L s τ M σ ε)
    {P : MvPolynomial (derivation_rank_kernel_structure g M) L} (h : ρ P ≠ 0) :
    ∃ z, twisted_polynomial_eval s τ σ ε P z ≠ 0 := by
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

private theorem custom_eval_nonzero_ae (hτ : symmetric_positive_definite_complex_matrix τ)
    (existence_of_differentiable_determinant_function : RingHom.ker ρ = evaluation_ideal_gaussian_theta_transformations_4 L s τ M σ ε)
    {P : MvPolynomial (derivation_rank_kernel_structure g M) L} (h : ρ P ≠ 0) :
    ∀ᵐ z, twisted_polynomial_eval s τ σ ε P z ≠ 0 :=
  nonvanishing_differentiable_ae (custom_eval_differentiable hτ P)
    (non_kernel_implies_nonvanishing existence_of_differentiable_determinant_function h)

private theorem custom_eval_respects_kernel_eq
    (existence_of_differentiable_determinant_function : RingHom.ker ρ = evaluation_ideal_gaussian_theta_transformations_4 L s τ M σ ε)
    {P Q : MvPolynomial (derivation_rank_kernel_structure g M) L} (h : ρ P = ρ Q) (z : Fin g → ℂ) :
    twisted_polynomial_eval s τ σ ε P z = twisted_polynomial_eval s τ σ ε Q z := by
  have h0 : ρ (P - Q) = 0 := by rw [map_sub, h, sub_self]
  have h1 := custom_eval_vanishes_on_kernel existence_of_differentiable_determinant_function h0 z
  simp only [twisted_polynomial_eval, MvPolynomial.eval₂_sub] at h1 ⊢
  exact sub_eq_zero.1 h1

variable (s τ σ ε) in
private def homogeneous_degree_gaussian_theta_transformations (d : ℕ) (P : MvPolynomial (derivation_rank_kernel_structure g M) L) : Prop :=
  ∀ z w : Fin g → ℂ, ∀ E : ℂ, (∀ c, theta_series_with_shift_gaussian_theta_transformations_3 M τ w c = E * theta_series_with_shift_gaussian_theta_transformations_3 M τ z c) →
    twisted_polynomial_eval s τ σ ε P w = E ^ d * twisted_polynomial_eval s τ σ ε P z

private theorem const_is_homogeneous_zero (a : L) : homogeneous_degree_gaussian_theta_transformations s τ σ ε 0 (MvPolynomial.C a) :=
  fun z w E _ => by simp [twisted_polynomial_eval]

private theorem one_is_homogeneous_zero_gaussian_theta_transformations : homogeneous_degree_gaussian_theta_transformations s τ σ ε 0 (1 : MvPolynomial _ L) :=
  fun z w E _ => by simp [twisted_polynomial_eval]

private theorem zero_is_homogeneous_any (d : ℕ) :
    homogeneous_degree_gaussian_theta_transformations s τ σ ε d (0 : MvPolynomial (derivation_rank_kernel_structure g M) L) :=
  fun z w E _ => by simp [twisted_polynomial_eval]

private theorem variable_is_homogeneous_one (c : derivation_rank_kernel_structure g M) :
    homogeneous_degree_gaussian_theta_transformations s τ σ ε 1 (MvPolynomial.X c : MvPolynomial _ L) :=
  fun z w E hE => by simp only [twisted_polynomial_eval, eval₂_X, hE]; ring

private theorem homogeneous_degree_gaussian_theta_transformations.mul {d d' : ℕ} {P P' : MvPolynomial (derivation_rank_kernel_structure g M) L}
    (h : homogeneous_degree_gaussian_theta_transformations s τ σ ε d P) (h' : homogeneous_degree_gaussian_theta_transformations s τ σ ε d' P') :
    homogeneous_degree_gaussian_theta_transformations s τ σ ε (d + d') (P * P') := fun z w E hE => by
  rw [custom_eval_mul, custom_eval_mul, h z w E hE, h' z w E hE]
  ring

private theorem homogeneous_degree_gaussian_theta_transformations.add {d : ℕ} {P P' : MvPolynomial (derivation_rank_kernel_structure g M) L}
    (h : homogeneous_degree_gaussian_theta_transformations s τ σ ε d P) (h' : homogeneous_degree_gaussian_theta_transformations s τ σ ε d P') :
    homogeneous_degree_gaussian_theta_transformations s τ σ ε d (P + P') := fun z w E hE => by
  rw [custom_eval_add, custom_eval_add, h z w E hE, h' z w E hE]
  ring

private theorem rational_function_homogeneous_ratio (hM : 0 < M) (k : intermediate_field_from_ratio hM ρ) :
    ∃ (A B : MvPolynomial (derivation_rank_kernel_structure g M) L) (d : ℕ), ρ B ≠ 0 ∧ (k : F) = ρ A / ρ B ∧
      homogeneous_degree_gaussian_theta_transformations s τ σ ε d A ∧ homogeneous_degree_gaussian_theta_transformations s τ σ ε d B := by
  obtain ⟨k, hk⟩ := k
  simp only
  induction hk using IntermediateField.adjoin_induction with
  | mem x hx =>
    obtain ⟨c, rfl⟩ := hx
    by_cases h0 : ρ (MvPolynomial.X (fun _ => ⟨0, hM⟩, fun _ => ⟨0, hM⟩)) = 0
    · exact ⟨0, 1, 0, by simp, by simp [h0], zero_is_homogeneous_any 0, one_is_homogeneous_zero_gaussian_theta_transformations⟩
    · exact ⟨MvPolynomial.X c, _, 1, h0, rfl, variable_is_homogeneous_one c, variable_is_homogeneous_one _⟩
  | algebraMap x =>
    exact ⟨MvPolynomial.C x, 1, 0, by simp, by simp, const_is_homogeneous_zero x, one_is_homogeneous_zero_gaussian_theta_transformations⟩
  | add x y _ _ hx hy =>
    obtain ⟨P, Q, d, hQ, rfl, hP1, h_q_plus_one_bound⟩ := hx
    obtain ⟨P', Q', d', hQ', rfl, hP2, card_lower_bound_3⟩ := hy
    refine ⟨P * Q' + P' * Q, Q * Q', d + d', by simp [hQ, hQ'], by
      rw [div_add_div _ _ hQ hQ']; simp only [map_add, map_mul]; ring, ?_, h_q_plus_one_bound.mul card_lower_bound_3⟩
    refine (hP1.mul card_lower_bound_3).add ?_
    rw [add_comm]
    exact hP2.mul h_q_plus_one_bound
  | inv x _ hx =>
    obtain ⟨P, Q, d, hQ, rfl, hP1, h_q_plus_one_bound⟩ := hx
    by_cases hP : ρ P = 0
    · exact ⟨0, 1, 0, by simp, by simp [hP], zero_is_homogeneous_any 0, one_is_homogeneous_zero_gaussian_theta_transformations⟩
    · exact ⟨Q, P, d, hP, by rw [inv_div], h_q_plus_one_bound, hP1⟩
  | mul x y _ _ hx hy =>
    obtain ⟨P, Q, d, hQ, rfl, hP1, h_q_plus_one_bound⟩ := hx
    obtain ⟨P', Q', d', hQ', rfl, hP2, card_lower_bound_3⟩ := hy
    exact ⟨P * P', Q * Q', d + d', by simp [hQ, hQ'], by rw [map_mul, map_mul, mul_div_mul_comm],
      hP1.mul hP2, h_q_plus_one_bound.mul card_lower_bound_3⟩

private theorem exists_mvpoly_ratio_representing_k (hM : 0 < M) (k : intermediate_field_from_ratio hM ρ) :
    ∃ A B : MvPolynomial (derivation_rank_kernel_structure g M) L, ρ B ≠ 0 ∧ (k : F) = ρ A / ρ B ∧
      twisted_rational_eval s τ σ ε ρ (k : F) =
        fun z => twisted_polynomial_eval s τ σ ε A z / twisted_polynomial_eval s τ σ ε B z := by
  obtain ⟨P, Q, _, hQ, hk, -, -⟩ := rational_function_homogeneous_ratio (s := s) (τ := τ) (σ := σ) (ε := ε) hM k
  have hex : ∃ PQ : MvPolynomial (derivation_rank_kernel_structure g M) L × MvPolynomial (derivation_rank_kernel_structure g M) L,
      ρ PQ.2 ≠ 0 ∧ (k : F) = ρ PQ.1 / ρ PQ.2 := ⟨(P, Q), hQ, hk⟩
  refine ⟨hex.choose.1, hex.choose.2, hex.choose_spec.1, hex.choose_spec.2, ?_⟩
  funext z
  rw [twisted_rational_eval, dite_eq_left_of_eq_true (eq_true hex)]

private theorem aeball_invariance_under_lattice_shift (hM : 0 < M) (hτ : symmetric_positive_definite_complex_matrix τ)
    (existence_of_differentiable_determinant_function : RingHom.ker ρ = evaluation_ideal_gaussian_theta_transformations_4 L s τ M σ ε) (k : intermediate_field_from_ratio hM ρ)
    (p q : Fin g → ℤ) :
    ∀ᵐ z, (fun w => twisted_rational_eval s τ σ ε ρ (k : F) (w + scaled_integer_combination τ M p q)) =ᶠ[𝓝 z]
      twisted_rational_eval s τ σ ε ρ (k : F) := by
  obtain ⟨P, Q, hQ, hk, h_sum_elim_eq⟩ :=
    exists_mvpoly_ratio_representing_k (s := s) (τ := τ) (σ := σ) (ε := ε) hM k
  obtain ⟨A, B, d, hB, hk', hA, hBs⟩ :=
    rational_function_homogeneous_ratio (s := s) (τ := τ) (σ := σ) (ε := ε) hM k
  set v := scaled_integer_combination τ M p q
  have h_shift_degree_eq : ∀ w, twisted_polynomial_eval s τ σ ε P w * twisted_polynomial_eval s τ σ ε B w =
      twisted_polynomial_eval s τ σ ε A w * twisted_polynomial_eval s τ σ ε Q w := by
    intro w
    have h1 : ρ (P * B) = ρ (A * Q) := by
      rw [map_mul, map_mul]
      exact (div_eq_div_iff hQ hB).1 (hk.symm.trans hk')
    have h2 := custom_eval_respects_kernel_eq existence_of_differentiable_determinant_function h1 w
    rwa [custom_eval_mul, custom_eval_mul] at h2
  have hq_exists := custom_eval_differentiable (s := s) (σ := σ) (ε := ε) hτ Q
  have h_l1_norm_height := custom_eval_differentiable (s := s) (σ := σ) (ε := ε) hτ B
  have term_ikugne : Differentiable ℂ (twisted_polynomial_eval s τ σ ε Q ∘ fun z => z + v) :=
    hq_exists.comp (differentiable_id.add_const v)
  have h_q_exists_7 : ∀ᵐ z, twisted_polynomial_eval s τ σ ε Q (z + v) ≠ 0 := by
    refine nonvanishing_differentiable_ae term_ikugne ?_
    obtain ⟨z, hz⟩ := non_kernel_implies_nonvanishing existence_of_differentiable_determinant_function hQ
    exact ⟨z - v, by simpa using hz⟩
  filter_upwards [custom_eval_nonzero_ae hτ existence_of_differentiable_determinant_function hQ, h_q_exists_7,
    custom_eval_nonzero_ae hτ existence_of_differentiable_determinant_function hB] with z coordinate_satisfies_H hz2 hz3
  have hU : IsOpen ({w | twisted_polynomial_eval s τ σ ε Q w ≠ 0} ∩
      ({w | twisted_polynomial_eval s τ σ ε Q (w + v) ≠ 0} ∩ {w | twisted_polynomial_eval s τ σ ε B w ≠ 0})) :=
    (isOpen_ne_fun hq_exists.continuous continuous_const).inter
      ((isOpen_ne_fun term_ikugne.continuous continuous_const).inter
        (isOpen_ne_fun h_l1_norm_height.continuous continuous_const))
  filter_upwards [hU.mem_nhds ⟨coordinate_satisfies_H, hz2, hz3⟩] with w hw
  obtain ⟨hw1, exists_lift_with_decomposition, h_decomp_7⟩ := hw
  obtain ⟨E, hE, h_special_derivation⟩ := theta_function_quasi_periodicity hτ.1 hM p q w
  have h_submodule_le := hA w (w + v) E h_special_derivation
  have bdd_above_witness := hBs w (w + v) E h_special_derivation
  have disc_formula : E ^ d ≠ 0 := pow_ne_zero _ hE
  rw [h_sum_elim_eq]
  simp only
  rw [div_eq_div_iff exists_lift_with_decomposition hw1]
  have c1 := h_shift_degree_eq w
  have c2 := h_shift_degree_eq (w + v)
  rw [h_submodule_le, bdd_above_witness] at c2
  apply mul_left_cancel₀ (mul_ne_zero disc_formula h_decomp_7)
  linear_combination (twisted_polynomial_eval s τ σ ε Q w) * c2 -
    (E ^ d * twisted_polynomial_eval s τ σ ε Q (w + v)) * c1

end Realize

private theorem fderiv_quotient_rule_gaussian_theta_transformations_3 {g : ℕ} {A B : (Fin g → ℂ) → ℂ} (hA : Differentiable ℂ A)
    (hB : Differentiable ℂ B) {z : Fin g → ℂ} (hz : B z ≠ 0) (v : Fin g → ℂ) :
    fderiv ℂ (fun w => A w / B w) z v * B z ^ 2 =
      fderiv ℂ A z v * B z - A z * fderiv ℂ B z v := by
  have hR : DifferentiableAt ℂ (fun w => A w / B w) z := by
    simp only [div_eq_mul_inv]
    exact (hA z).fun_mul ((hB z).fun_inv hz)
  have aeval_homogeneous_scaling_independence_valuation : (fun w => A w / B w * B w) =ᶠ[𝓝 z] A :=
    (hB.continuous.continuousAt.eventually_ne hz).mono fun w hw => div_mul_cancel₀ (A w) hw
  have h1 : fderiv ℂ (fun w => A w / B w * B w) z = fderiv ℂ A z := aeval_homogeneous_scaling_independence_valuation.fderiv_eq
  rw [fderiv_fun_mul hR (hB z)] at h1
  have h2 := congrArg (fun T : (Fin g → ℂ) →L[ℂ] ℂ => T v) h1
  simp only [add_apply, smul_apply, smul_eq_mul] at h2
  rw [← h2]
  field_simp
  ring

private theorem differentiable_finset_prod_gaussian_theta_transformations {g : ℕ} {ι : Type} (u : Finset ι)
    (f : ι → (Fin g → ℂ) → ℂ) (h : ∀ i, Differentiable ℂ (f i)) :
    Differentiable ℂ fun z => ∏ i ∈ u, f i z := by
  classical
  induction u using Finset.induction_on with
  | empty =>
    simp only [Finset.prod_empty]
    exact differentiable_const _
  | insert a u ha ih =>
    simp only [Finset.prod_insert ha]
    exact (h a).mul ih

private theorem differentiable_matrix_determinant {g : ℕ} {N : (Fin g → ℂ) → Matrix (Fin g) (Fin g) ℂ}
    (h : ∀ j k, Differentiable ℂ fun z => N z j k) : Differentiable ℂ fun z => (N z).det := by
  simp only [Matrix.det_apply']
  exact Differentiable.fun_sum fun π _ => (differentiable_const _).mul
    (differentiable_finset_prod_gaussian_theta_transformations Finset.univ (fun i z => N z (π i) i) fun i => h _ _)

theorem meromorphic_representation_with_periodicity_gaussian_theta_transformations_3 : meromorphic_representation_with_periodicity_gaussian_theta_transformations_2 := by
  intro g M hM L _ _ F _ _ ρ s τ σ ε m hτ _ existence_of_differentiable_determinant_function hsep hreg
  choose A B hB hk h_sum_elim_eq using fun k : intermediate_field_from_ratio hM ρ =>
    exists_mvpoly_ratio_representing_k (s := s) (τ := τ) (σ := σ) (ε := ε) hM k
  let T := twisted_polynomial_eval s τ σ ε
  have h_poly_ideal : ∀ P, Differentiable ℂ (T P) := fun P => custom_eval_differentiable hτ P
  let f : intermediate_field_from_ratio hM ρ := m.coeff
  let x : Fin g → intermediate_field_from_ratio hM ρ := fun j => m.coord j
  let D : (Fin g → ℂ) → Matrix (Fin g) (Fin g) ℂ := fun z => Matrix.of fun j k =>
    fderiv ℂ (T (A (x j))) z (Pi.single k 1) * T (B (x j)) z -
      T (A (x j)) z * fderiv ℂ (T (B (x j))) z (Pi.single k 1)
  let fixed_point_automorphism : (Fin g → ℂ) → ℂ := fun z => T (A f) z * (D z).det
  let state_machine_mono : (Fin g → ℂ) → ℂ := fun z => T (B f) z * ∏ j, T (B (x j)) z ^ 2
  have h_divides_2 : Differentiable ℂ fixed_point_automorphism := (h_poly_ideal _).mul (differentiable_matrix_determinant fun j k =>
    ((fderiv_differentiable hτ _ _).mul (h_poly_ideal _)).sub
      ((h_poly_ideal _).mul (fderiv_differentiable hτ _ _)))
  have hq_exists : Differentiable ℂ state_machine_mono :=
    (h_poly_ideal _).mul (differentiable_finset_prod_gaussian_theta_transformations Finset.univ
      (fun j z => T (B (x j)) z ^ 2) fun j => (h_poly_ideal _).pow 2)
  have cone_satisfaction_2 : ∀ᵐ z, T (B f) z ≠ 0 ∧ ∀ j, T (B (x j)) z ≠ 0 :=
    (custom_eval_nonzero_ae hτ existence_of_differentiable_determinant_function (hB f)).and
      (ae_all_iff.2 fun j => custom_eval_nonzero_ae hτ existence_of_differentiable_determinant_function (hB (x j)))
  have h_diff_determinant : ∀ᵐ z, state_machine_mono z ≠ 0 ∧ twisted_jacobian_determinant_eval hM m s τ σ ε z = fixed_point_automorphism z / state_machine_mono z := by
    filter_upwards [cone_satisfaction_2] with z hz
    have H_product_rule : ∏ j, T (B (x j)) z ^ 2 ≠ 0 :=
      Finset.prod_ne_zero_iff.2 fun j _ => pow_ne_zero _ (hz.2 j)
    refine ⟨mul_ne_zero hz.1 H_product_rule, ?_⟩
    have hDz : D z = Matrix.of fun j k => T (B (x j)) z ^ 2 *
        fderiv ℂ (twisted_rational_eval s τ σ ε ρ ((x j : intermediate_field_from_ratio hM ρ) : F)) z
          (Pi.single k 1) := by
      ext j k
      simp only [D, Matrix.of_apply]
      rw [h_sum_elim_eq (x j), mul_comm (T (B (x j)) z ^ 2),
        fderiv_quotient_rule_gaussian_theta_transformations_3 (h_poly_ideal _) (h_poly_ideal _) (hz.2 j)]
    have group_convolution_form : twisted_jacobian_determinant_eval hM m s τ σ ε z =
        twisted_rational_eval s τ σ ε ρ ((f : intermediate_field_from_ratio hM ρ) : F) z *
          (Matrix.of fun j k : Fin g =>
            fderiv ℂ (twisted_rational_eval s τ σ ε ρ ((x j : intermediate_field_from_ratio hM ρ) : F)) z
              (Pi.single k 1)).det := rfl
    have det_bound_divisibility : (Matrix.of fun j k => T (B (x j)) z ^ 2 *
        fderiv ℂ (twisted_rational_eval s τ σ ε ρ ((x j : intermediate_field_from_ratio hM ρ) : F)) z
          (Pi.single k 1)).det = (∏ j, T (B (x j)) z ^ 2) *
        (Matrix.of fun j k : Fin g =>
          fderiv ℂ (twisted_rational_eval s τ σ ε ρ ((x j : intermediate_field_from_ratio hM ρ) : F)) z
            (Pi.single k 1)).det := by
      rw [← Matrix.det_mul_column]
      simp only [Matrix.of_apply]
    have hb := hz.1
    simp only [fixed_point_automorphism, state_machine_mono]
    rw [group_convolution_form, hDz, det_bound_divisibility, h_sum_elim_eq f]
    have hp := H_product_rule
    simp only [T] at hb hp ⊢
    field_simp
  have hper : ∀ p q : Fin g → ℤ, ∀ᵐ z, twisted_jacobian_determinant_eval hM m s τ σ ε (z + scaled_integer_combination τ M p q) =
      twisted_jacobian_determinant_eval hM m s τ σ ε z := by
    intro p q
    filter_upwards [aeball_invariance_under_lattice_shift hM hτ existence_of_differentiable_determinant_function f p q,
      ae_all_iff.2 fun j => aeball_invariance_under_lattice_shift hM hτ existence_of_differentiable_determinant_function (x j) p q]
      with z hz h_val_cj_eq_cprime
    simp only [twisted_jacobian_determinant_eval]
    rw [← hz.eq_of_nhds]
    congr 2
    ext j k
    simp only [Matrix.of_apply]
    rw [← fderiv_comp_add_right, (h_val_cj_eq_cprime j).fderiv_eq]
  have hquot : ∀ p q : Fin g → ℤ, ∀ᵐ z, state_machine_mono z ≠ 0 ∧ state_machine_mono (z + scaled_integer_combination τ M p q) ≠ 0 ∧
      fixed_point_automorphism (z + scaled_integer_combination τ M p q) / state_machine_mono (z + scaled_integer_combination τ M p q) =
        fixed_point_automorphism z / state_machine_mono z := by
    intro p q
    have pred_trace := (measurePreserving_add_right volume
      (scaled_integer_combination τ M p q)).quasiMeasurePreserving.ae h_diff_determinant
    filter_upwards [h_diff_determinant, pred_trace, hper p q] with z h1 h2 h3
    exact ⟨h1.1, h2.1, by rw [← h2.2, ← h1.2, h3]⟩
  refine ⟨fixed_point_automorphism, state_machine_mono, h_divides_2, hq_exists, h_diff_determinant.mono fun z hz => hz.1, h_diff_determinant.mono fun z hz => hz.2,
    fun p q => ?_, fun K hK => ?_⟩
  · filter_upwards [hquot p q] with z hz
    exact (div_eq_div_iff hz.2.1 hz.1).1 hz.2.2
  · refine periodic_function_compact_integral_finite hτ hM
      (fun p q => (hquot p q).mono fun z hz => by simp only [hz.2.2]) ?_ hK
    calc ∫⁻ z in shifted_box_set τ M, (‖fixed_point_automorphism z / state_machine_mono z‖₊ : ENNReal) ^ 2
        = ∫⁻ z in shifted_box_set τ M, (‖twisted_jacobian_determinant_eval hM m s τ σ ε z‖₊ : ENNReal) ^ 2 :=
          lintegral_congr_ae (ae_restrict_of_ae (h_diff_determinant.mono fun z hz => by simp only [hz.2]))
      _ ≤ m.embedding_weight_integral s := l2_norm_integral_bound hM m hτ existence_of_differentiable_determinant_function hsep
      _ < ⊤ := (hreg s).2

end bounded_height_framework_2.gaussian_theta_transformations
