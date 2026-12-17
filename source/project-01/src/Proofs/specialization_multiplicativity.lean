module
public import Proofs.gaussian_theta_kernel_transfer
import Proofs.gauss_summability_theta_2

@[expose] public section

noncomputable section

namespace bounded_height_framework_2.gaussian_theta_transformations.specialization_evaluation

open MeasureTheory MvPolynomial gaussian_integral_analysis Filter Topology

section Values

variable {g M : ℕ} {L : Type} [Field L] {F : Type} [Field F] [Algebra L F]
  {ρ : MvPolynomial (derivation_rank_kernel_structure g M) L →ₐ[L] F} {s : L →+* ℂ}
  {τ : Matrix (Fin g) (Fin g) ℂ} {σ : derivation_rank_kernel_structure g M ≃ derivation_rank_kernel_structure g M}
  {ε : derivation_rank_kernel_structure g M → ℂ}

theorem eval_hom_eq_custom_eval (P : MvPolynomial (derivation_rank_kernel_structure g M) L)
    (z : Fin g → ℂ) :
    MvPolynomial.eval₂Hom ((Pi.constRingHom (Fin g → ℂ) ℂ).comp s)
      (fun c z => ε c * theta_series_with_shift_gaussian_theta_transformations_3 M τ z (σ c)) P z = twisted_polynomial_eval s τ σ ε P z := by
  have h2 := MvPolynomial.eval₂_comp_left (Pi.evalRingHom (fun _ : Fin g → ℂ => ℂ) z)
    ((Pi.constRingHom (Fin g → ℂ) ℂ).comp s) (fun c z => ε c * theta_series_with_shift_gaussian_theta_transformations_3 M τ z (σ c)) P
  have h3 : (Pi.evalRingHom (fun _ : Fin g → ℂ => ℂ) z).comp
      ((Pi.constRingHom (Fin g → ℂ) ℂ).comp s) = s := RingHom.ext fun _ => rfl
  rw [h3] at h2
  exact h2

theorem custom_eval_mul (P Q : MvPolynomial (derivation_rank_kernel_structure g M) L)
    (z : Fin g → ℂ) :
    twisted_polynomial_eval s τ σ ε (P * Q) z =
      twisted_polynomial_eval s τ σ ε P z * twisted_polynomial_eval s τ σ ε Q z := by
  simp [twisted_polynomial_eval, MvPolynomial.eval₂_mul]

theorem custom_eval_add (P Q : MvPolynomial (derivation_rank_kernel_structure g M) L)
    (z : Fin g → ℂ) :
    twisted_polynomial_eval s τ σ ε (P + Q) z =
      twisted_polynomial_eval s τ σ ε P z + twisted_polynomial_eval s τ σ ε Q z := by
  simp [twisted_polynomial_eval, MvPolynomial.eval₂_add]

theorem custom_eval_vanishes_on_kernel
    (existence_of_differentiable_determinant_function : RingHom.ker ρ = evaluation_ideal_gaussian_theta_transformations_4 L s τ M σ ε)
    {P : MvPolynomial (derivation_rank_kernel_structure g M) L} (h : ρ P = 0) (z : Fin g → ℂ) :
    twisted_polynomial_eval s τ σ ε P z = 0 := by
  have hP : P ∈ evaluation_ideal_gaussian_theta_transformations_4 L s τ M σ ε := by
    rw [← existence_of_differentiable_determinant_function]
    exact h
  have h1 := congrFun (RingHom.mem_ker.1 hP) z
  rw [← eval_hom_eq_custom_eval]
  exact h1

theorem custom_eval_differentiable (hτ : symmetric_positive_definite_complex_matrix τ)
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

theorem custom_eval_respects_kernel_eq
    (existence_of_differentiable_determinant_function : RingHom.ker ρ = evaluation_ideal_gaussian_theta_transformations_4 L s τ M σ ε)
    {P Q : MvPolynomial (derivation_rank_kernel_structure g M) L} (h : ρ P = ρ Q) (z : Fin g → ℂ) :
    twisted_polynomial_eval s τ σ ε P z = twisted_polynomial_eval s τ σ ε Q z := by
  have h0 : ρ (P - Q) = 0 := by rw [map_sub, h, sub_self]
  have h1 := custom_eval_vanishes_on_kernel existence_of_differentiable_determinant_function h0 z
  simp only [twisted_polynomial_eval, MvPolynomial.eval₂_sub] at h1 ⊢
  exact sub_eq_zero.1 h1

theorem custom_eval_nonzero_ae (hτ : symmetric_positive_definite_complex_matrix τ)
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

def domain_set_def (s : L →+* ℂ) (τ : Matrix (Fin g) (Fin g) ℂ)
    (σ : derivation_rank_kernel_structure g M ≃ derivation_rank_kernel_structure g M) (ε : derivation_rank_kernel_structure g M → ℂ)
    (ρ : MvPolynomial (derivation_rank_kernel_structure g M) L →ₐ[L] F) (k : F) : Set (Fin g → ℂ) :=
  {u | ∃ AB : MvPolynomial (derivation_rank_kernel_structure g M) L × MvPolynomial (derivation_rank_kernel_structure g M) L,
    ρ AB.2 ≠ 0 ∧ k = ρ AB.1 / ρ AB.2 ∧ twisted_polynomial_eval s τ σ ε AB.2 u ≠ 0}

open Classical in
def rational_eval_def (s : L →+* ℂ) (τ : Matrix (Fin g) (Fin g) ℂ)
    (σ : derivation_rank_kernel_structure g M ≃ derivation_rank_kernel_structure g M) (ε : derivation_rank_kernel_structure g M → ℂ)
    (ρ : MvPolynomial (derivation_rank_kernel_structure g M) L →ₐ[L] F) (k : F) (u : Fin g → ℂ) : ℂ :=
  if h : u ∈ domain_set_def s τ σ ε ρ k then
    twisted_polynomial_eval s τ σ ε h.choose.1 u / twisted_polynomial_eval s τ σ ε h.choose.2 u
  else 0

theorem rational_eval_consistent (existence_of_differentiable_determinant_function : RingHom.ker ρ = evaluation_ideal_gaussian_theta_transformations_4 L s τ M σ ε)
    {k : F} {A B : MvPolynomial (derivation_rank_kernel_structure g M) L} (hB : ρ B ≠ 0) (hk : k = ρ A / ρ B)
    {u : Fin g → ℂ} (h_bounded_6 : twisted_polynomial_eval s τ σ ε B u ≠ 0) :
    rational_eval_def s τ σ ε ρ k u = twisted_polynomial_eval s τ σ ε A u / twisted_polynomial_eval s τ σ ε B u := by
  have hu : u ∈ domain_set_def s τ σ ε ρ k := ⟨(A, B), hB, hk, h_bounded_6⟩
  rw [rational_eval_def, dite_eq_left hu]
  obtain ⟨hB', hk', choose_spec_third⟩ := hu.choose_spec
  have h_shift_degree_eq : ρ (hu.choose.1 * B) = ρ (A * hu.choose.2) := by
    rw [map_mul, map_mul]
    exact (div_eq_div_iff hB' hB).1 (hk'.symm.trans hk)
  have h1 := custom_eval_respects_kernel_eq existence_of_differentiable_determinant_function h_shift_degree_eq u
  rw [custom_eval_mul, custom_eval_mul] at h1
  rw [div_eq_div_iff choose_spec_third h_bounded_6]
  exact h1

theorem nonzero_eval_set_open (hτ : symmetric_positive_definite_complex_matrix τ)
    (B : MvPolynomial (derivation_rank_kernel_structure g M) L) :
    IsOpen {u | twisted_polynomial_eval s τ σ ε B u ≠ 0} :=
  isOpen_ne_fun (custom_eval_differentiable hτ B).continuous continuous_const

theorem domain_set_open (hτ : symmetric_positive_definite_complex_matrix τ) (k : F) :
    IsOpen (domain_set_def s τ σ ε ρ k) := by
  rw [isOpen_iff_mem_nhds]
  rintro u ⟨AB, hB, hk, h_bounded_6⟩
  exact Filter.mem_of_superset ((nonzero_eval_set_open hτ AB.2).mem_nhds h_bounded_6)
    fun v ratio_le_sum_cross => ⟨AB, hB, hk, ratio_le_sum_cross⟩

theorem eval_quotient_local_form (hτ : symmetric_positive_definite_complex_matrix τ)
    (existence_of_differentiable_determinant_function : RingHom.ker ρ = evaluation_ideal_gaussian_theta_transformations_4 L s τ M σ ε)
    {k : F} {A B : MvPolynomial (derivation_rank_kernel_structure g M) L} (hB : ρ B ≠ 0) (hk : k = ρ A / ρ B)
    {u : Fin g → ℂ} (h_bounded_6 : twisted_polynomial_eval s τ σ ε B u ≠ 0) :
    rational_eval_def s τ σ ε ρ k =ᶠ[𝓝 u]
      fun v => twisted_polynomial_eval s τ σ ε A v / twisted_polynomial_eval s τ σ ε B v := by
  filter_upwards [(nonzero_eval_set_open hτ B).mem_nhds h_bounded_6] with v ratio_le_sum_cross
  exact rational_eval_consistent existence_of_differentiable_determinant_function hB hk ratio_le_sum_cross

theorem eval_of_quotient_differentiable (hτ : symmetric_positive_definite_complex_matrix τ)
    (existence_of_differentiable_determinant_function : RingHom.ker ρ = evaluation_ideal_gaussian_theta_transformations_4 L s τ M σ ε) {k : F} {u : Fin g → ℂ}
    (hu : u ∈ domain_set_def s τ σ ε ρ k) :
    DifferentiableAt ℂ (rational_eval_def s τ σ ε ρ k) u := by
  obtain ⟨⟨A, B⟩, hB, hk, h_bounded_6⟩ := hu
  have hd : DifferentiableAt ℂ
      (fun v => twisted_polynomial_eval s τ σ ε A v / twisted_polynomial_eval s τ σ ε B v) u := by
    simp only [div_eq_mul_inv]
    exact ((custom_eval_differentiable hτ A) u).fun_mul
      (((custom_eval_differentiable hτ B) u).fun_inv h_bounded_6)
  exact hd.congr_of_eventuallyEq (eval_quotient_local_form hτ existence_of_differentiable_determinant_function hB hk h_bounded_6)

theorem eval_exists_common_denominator (hτ : symmetric_positive_definite_complex_matrix τ)
    (existence_of_differentiable_determinant_function : RingHom.ker ρ = evaluation_ideal_gaussian_theta_transformations_4 L s τ M σ ε) {k : F}
    (hex : ∃ PQ : MvPolynomial (derivation_rank_kernel_structure g M) L × MvPolynomial (derivation_rank_kernel_structure g M) L,
      ρ PQ.2 ≠ 0 ∧ k = ρ PQ.1 / ρ PQ.2) :
    ∃ Q : MvPolynomial (derivation_rank_kernel_structure g M) L, (∀ᵐ u, twisted_polynomial_eval s τ σ ε Q u ≠ 0) ∧
      ∀ u, twisted_polynomial_eval s τ σ ε Q u ≠ 0 →
        twisted_rational_eval s τ σ ε ρ k =ᶠ[𝓝 u] rational_eval_def s τ σ ε ρ k := by
  refine ⟨hex.choose.2, custom_eval_nonzero_ae hτ existence_of_differentiable_determinant_function hex.choose_spec.1, fun u hu => ?_⟩
  have h_sum_elim_eq : twisted_rational_eval s τ σ ε ρ k = fun v =>
      twisted_polynomial_eval s τ σ ε hex.choose.1 v / twisted_polynomial_eval s τ σ ε hex.choose.2 v := by
    funext v
    rw [twisted_rational_eval, dite_eq_left hex]
  rw [h_sum_elim_eq]
  exact (eval_quotient_local_form hτ existence_of_differentiable_determinant_function hex.choose_spec.1 hex.choose_spec.2 hu).symm

theorem eval_algebra_map (existence_of_differentiable_determinant_function : RingHom.ker ρ = evaluation_ideal_gaussian_theta_transformations_4 L s τ M σ ε)
    (a : L) (u : Fin g → ℂ) :
    u ∈ domain_set_def s τ σ ε ρ (algebraMap L F a) ∧
      rational_eval_def s τ σ ε ρ (algebraMap L F a) u = s a := by
  have h1 : ρ 1 ≠ 0 := by
    rw [map_one]
    exact one_ne_zero
  have hk : algebraMap L F a = ρ (C a) / ρ 1 := by
    rw [map_one, div_one, ← MvPolynomial.algebraMap_eq, AlgHom.commutes]
  have hu : twisted_polynomial_eval s τ σ ε (1 : MvPolynomial (derivation_rank_kernel_structure g M) L) u ≠ 0 := by
    simp [twisted_polynomial_eval]
  refine ⟨⟨(C a, 1), h1, hk, hu⟩, ?_⟩
  rw [rational_eval_consistent existence_of_differentiable_determinant_function h1 hk hu]
  simp [twisted_polynomial_eval]

theorem eval_add_specialization_evaluation (existence_of_differentiable_determinant_function : RingHom.ker ρ = evaluation_ideal_gaussian_theta_transformations_4 L s τ M σ ε) {a b : F}
    {u : Fin g → ℂ} (ha : u ∈ domain_set_def s τ σ ε ρ a) (hb : u ∈ domain_set_def s τ σ ε ρ b) :
    u ∈ domain_set_def s τ σ ε ρ (a + b) ∧
      rational_eval_def s τ σ ε ρ (a + b) u =
        rational_eval_def s τ σ ε ρ a u + rational_eval_def s τ σ ε ρ b u := by
  obtain ⟨⟨A, B⟩, hB, hk, h_bounded_6⟩ := ha
  obtain ⟨⟨A', B'⟩, hB', hk', choose_spec_third⟩ := hb
  dsimp only at hB hk h_bounded_6 hB' hk' choose_spec_third
  have etale_lifting_3 : ρ (B * B') ≠ 0 := by
    rw [map_mul]
    exact mul_ne_zero hB hB'
  have transfer_prop_a : a + b = ρ (A * B' + B * A') / ρ (B * B') := by
    rw [hk, hk', div_add_div _ _ hB hB', map_add, map_mul, map_mul, map_mul]
  have eval_ne_zero_2 : twisted_polynomial_eval s τ σ ε (B * B') u ≠ 0 := by
    rw [custom_eval_mul]
    exact mul_ne_zero h_bounded_6 choose_spec_third
  refine ⟨⟨(A * B' + B * A', B * B'), etale_lifting_3, transfer_prop_a, eval_ne_zero_2⟩, ?_⟩
  rw [rational_eval_consistent existence_of_differentiable_determinant_function etale_lifting_3 transfer_prop_a eval_ne_zero_2, rational_eval_consistent existence_of_differentiable_determinant_function hB hk h_bounded_6,
    rational_eval_consistent existence_of_differentiable_determinant_function hB' hk' choose_spec_third, custom_eval_add, custom_eval_mul,
    custom_eval_mul, custom_eval_mul, div_add_div _ _ h_bounded_6 choose_spec_third]

theorem eval_mul_specialization_evaluation (existence_of_differentiable_determinant_function : RingHom.ker ρ = evaluation_ideal_gaussian_theta_transformations_4 L s τ M σ ε) {a b : F}
    {u : Fin g → ℂ} (ha : u ∈ domain_set_def s τ σ ε ρ a) (hb : u ∈ domain_set_def s τ σ ε ρ b) :
    u ∈ domain_set_def s τ σ ε ρ (a * b) ∧
      rational_eval_def s τ σ ε ρ (a * b) u =
        rational_eval_def s τ σ ε ρ a u * rational_eval_def s τ σ ε ρ b u := by
  obtain ⟨⟨A, B⟩, hB, hk, h_bounded_6⟩ := ha
  obtain ⟨⟨A', B'⟩, hB', hk', choose_spec_third⟩ := hb
  dsimp only at hB hk h_bounded_6 hB' hk' choose_spec_third
  have etale_lifting_3 : ρ (B * B') ≠ 0 := by
    rw [map_mul]
    exact mul_ne_zero hB hB'
  have transfer_prop_a : a * b = ρ (A * A') / ρ (B * B') := by
    rw [hk, hk', div_mul_div_comm, map_mul, map_mul]
  have eval_ne_zero_2 : twisted_polynomial_eval s τ σ ε (B * B') u ≠ 0 := by
    rw [custom_eval_mul]
    exact mul_ne_zero h_bounded_6 choose_spec_third
  refine ⟨⟨(A * A', B * B'), etale_lifting_3, transfer_prop_a, eval_ne_zero_2⟩, ?_⟩
  rw [rational_eval_consistent existence_of_differentiable_determinant_function etale_lifting_3 transfer_prop_a eval_ne_zero_2, rational_eval_consistent existence_of_differentiable_determinant_function hB hk h_bounded_6,
    rational_eval_consistent existence_of_differentiable_determinant_function hB' hk' choose_spec_third, custom_eval_mul, custom_eval_mul,
    div_mul_div_comm]

theorem eval_adjoin_closure {hM : 0 < M}
    (existence_of_differentiable_determinant_function : RingHom.ker ρ = evaluation_ideal_gaussian_theta_transformations_4 L s τ M σ ε)
    {T : Set (intermediate_field_from_ratio hM ρ)} {u : Fin g → ℂ}
    (hT : ∀ k ∈ T, u ∈ domain_set_def s τ σ ε ρ (k : F)) {k : intermediate_field_from_ratio hM ρ}
    (hk : k ∈ Algebra.adjoin L T) : u ∈ domain_set_def s τ σ ε ρ (k : F) := by
  induction hk using Algebra.adjoin_induction with
  | mem x hx => exact hT x hx
  | algebraMap a => exact (eval_algebra_map existence_of_differentiable_determinant_function a u).1
  | add x y _ _ hx hy => exact (eval_add_specialization_evaluation existence_of_differentiable_determinant_function hx hy).1
  | mul x y _ _ hx hy => exact (eval_mul_specialization_evaluation existence_of_differentiable_determinant_function hx hy).1

def eval_ring_hom_specialization_evaluation {hM : 0 < M} (existence_of_differentiable_determinant_function : RingHom.ker ρ = evaluation_ideal_gaussian_theta_transformations_4 L s τ M σ ε)
    (m : transcendence_basis_data_gaussian_theta_transformations L (intermediate_field_from_ratio hM ρ) g) (u : Fin g → ℂ)
    (hu : ∀ r : m.ring, u ∈ domain_set_def s τ σ ε ρ ((r : intermediate_field_from_ratio hM ρ) : F)) :
    m.ring →+* ℂ where
  toFun r := rational_eval_def s τ σ ε ρ ((r : intermediate_field_from_ratio hM ρ) : F) u
  map_one' := by
    have h := (eval_algebra_map existence_of_differentiable_determinant_function (1 : L) u).2
    simp only [map_one] at h
    exact h
  map_mul' x y := (eval_mul_specialization_evaluation existence_of_differentiable_determinant_function (hu x) (hu y)).2
  map_zero' := by
    have h := (eval_algebra_map existence_of_differentiable_determinant_function (0 : L) u).2
    simp only [map_zero] at h
    exact h
  map_add' x y := (eval_add_specialization_evaluation existence_of_differentiable_determinant_function (hu x) (hu y)).2

theorem eval_ring_hom_extends_s {hM : 0 < M}
    (existence_of_differentiable_determinant_function : RingHom.ker ρ = evaluation_ideal_gaussian_theta_transformations_4 L s τ M σ ε)
    (m : transcendence_basis_data_gaussian_theta_transformations L (intermediate_field_from_ratio hM ρ) g) (u : Fin g → ℂ)
    (hu : ∀ r : m.ring, u ∈ domain_set_def s τ σ ε ρ ((r : intermediate_field_from_ratio hM ρ) : F)) :
    (eval_ring_hom_specialization_evaluation existence_of_differentiable_determinant_function m u hu).comp (algebraMap L m.ring) = s :=
  RingHom.ext fun a => (eval_algebra_map existence_of_differentiable_determinant_function a u).2

end Values

section Points

variable {g M : ℕ} {L : Type} [Field L] {F : Type} [Field F] [Algebra L F]
  {ρ : MvPolynomial (derivation_rank_kernel_structure g M) L →ₐ[L] F} {s : L →+* ℂ}
  {τ : Matrix (Fin g) (Fin g) ℂ} {σ : derivation_rank_kernel_structure g M ≃ derivation_rank_kernel_structure g M}
  {ε : derivation_rank_kernel_structure g M → ℂ}

theorem homogeneous_eval2_scaling {S : Type} [CommSemiring S] (f : L →+* S) {d : ℕ}
    {B : MvPolynomial (derivation_rank_kernel_structure g M) L} (hB : B.IsHomogeneous d) (a : S)
    (x : derivation_rank_kernel_structure g M → S) :
    eval₂ f (fun c => a * x c) B = a ^ d * eval₂ f x B := by
  rw [eval₂_eq', eval₂_eq', Finset.mul_sum]
  refine Finset.sum_congr rfl fun e he => ?_
  have total_coeff_degree : ∑ i, e i = d := by
    rw [← Finsupp.degree_eq_sum]
    by_contra h
    exact (mem_support_iff.mp he) (hB.coeff_eq_zero h)
  simp only [mul_pow, Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum, total_coeff_degree]
  ring

def presentation_to_field_alg_hom {hM : 0 < M} (m : transcendence_basis_data_gaussian_theta_transformations L (intermediate_field_from_ratio hM ρ) g) :
    m.ring →ₐ[L] F :=
  (intermediate_field_from_ratio hM ρ).val.comp m.ring.val

theorem presentation_to_field_injective {hM : 0 < M}
    (m : transcendence_basis_data_gaussian_theta_transformations L (intermediate_field_from_ratio hM ρ) g) : Function.Injective (presentation_to_field_alg_hom m) :=
  Subtype.val_injective.comp Subtype.val_injective

theorem aeval_presentation_homogeneous {hM : 0 < M}
    {m : transcendence_basis_data_gaussian_theta_transformations L (intermediate_field_from_ratio hM ρ) g} (hm : ∀ c, normalized_evaluation hM ρ c ∈ m.ring)
    {d : ℕ} {B : MvPolynomial (derivation_rank_kernel_structure g M) L} (hB : B.IsHomogeneous d) :
    presentation_to_field_alg_hom m (aeval (fun c => (⟨normalized_evaluation hM ρ c, hm c⟩ : m.ring)) B) =
      ρ B / ρ (X (zero_cocycle hM)) ^ d := by
  rw [← AlgHom.comp_apply, MvPolynomial.comp_aeval]
  have ht : (fun c => presentation_to_field_alg_hom m (⟨normalized_evaluation hM ρ c, hm c⟩ : m.ring)) =
      fun c => (ρ (X (zero_cocycle hM)))⁻¹ * ρ (X c) := by
    funext c
    exact div_eq_inv_mul _ _
  rw [ht, aeval_def, homogeneous_eval2_scaling _ hB, ← aeval_def, inv_pow, inv_mul_eq_div]
  congr 1
  exact (DFunLike.congr_fun (aeval_unique ρ) B).symm

theorem kernel_element_maps_to_zero {hM : 0 < M}
    {m : transcendence_basis_data_gaussian_theta_transformations L (intermediate_field_from_ratio hM ρ) g} (hm : ∀ c, normalized_evaluation hM ρ c ∈ m.ring)
    (log_height_rational_bound : ∀ P ∈ RingHom.ker ρ, aeval (fun c => normalized_evaluation hM ρ c) P = 0)
    {P : MvPolynomial (derivation_rank_kernel_structure g M) L} (hP : P ∈ RingHom.ker ρ) :
    aeval (fun c => (⟨normalized_evaluation hM ρ c, hm c⟩ : m.ring)) P = 0 := by
  apply Subtype.val_injective
  have h := DFunLike.congr_fun (MvPolynomial.comp_aeval
    (f := fun c => (⟨normalized_evaluation hM ρ c, hm c⟩ : m.ring)) m.ring.val) P
  rw [ZeroMemClass.coe_zero]
  exact h.trans (log_height_rational_bound P hP)

theorem eval_empty_index_trivial_specialization_evaluation [IsEmpty (Fin g)] (z : Fin g → ℂ)
    (c : derivation_rank_kernel_structure g M) : theta_series_with_shift_gaussian_theta_transformations_3 M τ z c = 1 := by
  rw [theta_series_with_shift_gaussian_theta_transformations_3, tsum_eq_single 0 fun n hn => absurd (Subsingleton.elim n 0) hn]
  simp [dotProduct]

theorem rho_X_nonzero (hM : 0 < M)
    (existence_of_differentiable_determinant_function : RingHom.ker ρ = evaluation_ideal_gaussian_theta_transformations_4 L s τ M σ ε) (hε : ∀ c, ‖ε c‖ = 1)
    (m : transcendence_basis_data_gaussian_theta_transformations L (intermediate_field_from_ratio hM ρ) g) : ρ (X (zero_cocycle hM)) ≠ 0 := by
  intro h0
  have hbot : ∀ k : intermediate_field_from_ratio hM ρ, ∃ a : L, algebraMap L _ a = k := by
    intro k
    have hle : intermediate_field_from_ratio hM ρ ≤ ⊥ := by
      rw [intermediate_field_from_ratio, IntermediateField.adjoin_le_iff]
      rintro _ ⟨c, rfl⟩
      have k_nonneg_2 : ρ (X (fun _ => ⟨0, hM⟩, fun _ => ⟨0, hM⟩)) = 0 := h0
      simp only [k_nonneg_2, div_zero]
      exact zero_mem _
    obtain ⟨a, ha⟩ := IntermediateField.mem_bot.1 (hle k.2)
    exact ⟨a, Subtype.ext ha⟩
  have hempty : IsEmpty (Fin g) := ⟨fun j => by
    obtain ⟨a, ha⟩ := hbot (m.coord j)
    apply m.isTranscendenceBasis.1.transcendental j
    rw [← ha]
    exact isAlgebraic_algebraMap a⟩
  have h1 := custom_eval_vanishes_on_kernel (σ := σ) (ε := ε) existence_of_differentiable_determinant_function h0 0
  rw [twisted_polynomial_eval, eval₂_X, eval_empty_index_trivial_specialization_evaluation, mul_one] at h1
  have h2 := hε (zero_cocycle hM)
  rw [h1, norm_zero] at h2
  exact zero_ne_one h2

theorem existence_of_special_element_in_set (hM : 0 < M) (hτ : symmetric_positive_definite_complex_matrix τ)
    (hshift : lattice_cover_condition) (periodicity_condition : periodicity_up_to_scalar_gaussian_theta_transformations)
    (existence_of_differentiable_determinant_function : RingHom.ker ρ = evaluation_ideal_gaussian_theta_transformations_4 L s τ M σ ε)
    (log_height_rational_bound : ∀ P ∈ RingHom.ker ρ, aeval (fun c => normalized_evaluation hM ρ c) P = 0)
    (himage : kernel_span_condition ρ s τ σ ε) {m : transcendence_basis_data_gaussian_theta_transformations L (intermediate_field_from_ratio hM ρ) g}
    (eventually_near_zero : good_module_element hM m) (h_log_height_nonneg_4 : ρ (X (zero_cocycle hM)) ≠ 0)
    (φ : m.ring →+* ℂ) (hφ : φ.comp (algebraMap L m.ring) = s) :
    ∃ u ∈ shifted_box_set τ M, ∀ r : m.ring,
      u ∈ domain_set_def s τ σ ε ρ ((r : intermediate_field_from_ratio hM ρ) : F) ∧
        φ r = rational_eval_def s τ σ ε ρ ((r : intermediate_field_from_ratio hM ρ) : F) u := by
  set w := ρ (X (zero_cocycle hM)) with hw
  let t : derivation_rank_kernel_structure g M → m.ring := fun c => ⟨normalized_evaluation hM ρ c, eventually_near_zero.1 c⟩
  let p : derivation_rank_kernel_structure g M → ℂ := fun c => φ (t c)
  have hφa : ∀ P, φ (aeval t P) = eval₂ s p P := by
    intro P
    rw [aeval_def, eval₂_comp_left, hφ]
    rfl
  have height_of_finite_family_nonneg : t (zero_cocycle hM) = 1 := by
    apply presentation_to_field_injective m
    rw [map_one]
    exact div_self h_log_height_nonneg_4
  have hp0 : p ≠ 0 := by
    intro h
    have h1 := congrFun h (zero_cocycle hM)
    simp only [p, height_of_finite_family_nonneg, map_one, Pi.zero_apply] at h1
    exact one_ne_zero h1
  have h_eval_ker_zero : ∀ P ∈ RingHom.ker ρ, eval₂ s p P = 0 := by
    intro P hP
    rw [← hφa, kernel_element_maps_to_zero eventually_near_zero.1 log_height_rational_bound hP, map_zero]
  obtain ⟨z, κ, hκ, hpz⟩ := himage p hp0 h_eval_ker_zero
  obtain ⟨a, b, hab⟩ := hshift g M τ hM hτ z
  obtain ⟨e, he, h_pos_im⟩ := periodicity_condition g M τ σ ε hM hτ z a b
  refine ⟨z + scaled_integer_combination τ M a b, hab, fun r => ?_⟩
  set u := z + scaled_integer_combination τ M a b with hu
  have h_selector_def : p = fun c => (κ * e⁻¹) * twisted_eval_gaussian_theta_transformations M τ σ ε u c := by
    funext c
    have h1 := congrFun hpz c
    have h2 := congrFun h_pos_im c
    simp only [Pi.smul_apply, smul_eq_mul] at h1 h2
    rw [h1, h2, mul_assoc κ, inv_mul_cancel_left₀ he]
  have complex_sign_to_zmod2 : ∀ {d : ℕ} {A : MvPolynomial (derivation_rank_kernel_structure g M) L}, A.IsHomogeneous d →
      eval₂ s p A = (κ * e⁻¹) ^ d * twisted_polynomial_eval s τ σ ε A u := by
    intro d A hA
    rw [h_selector_def, homogeneous_eval2_scaling s hA]
    rfl
  obtain ⟨d, A, B, hA, hB, rho_le_iterate, hr, β, hβ, h_final_2⟩ := eventually_near_zero.2 (r : intermediate_field_from_ratio hM ρ) r.2
  have h_wd_eq : w ^ d ≠ 0 := pow_ne_zero _ h_log_height_nonneg_4
  have hBt : presentation_to_field_alg_hom m (aeval t B) = ρ B / w ^ d := aeval_presentation_homogeneous eventually_near_zero.1 hB
  have h_extra_37 : presentation_to_field_alg_hom m (aeval t A) = ρ A / w ^ d := aeval_presentation_homogeneous eventually_near_zero.1 hA
  have hinv : aeval t B * (⟨β, hβ⟩ : m.ring) = 1 := by
    apply presentation_to_field_injective m
    rw [map_mul, map_one, hBt]
    change ρ B / w ^ d * ((β : intermediate_field_from_ratio hM ρ) : F) = 1
    rw [h_final_2, ← hw]
    field_simp
  have h_ih_result_3 : r * aeval t B = aeval t A := by
    apply presentation_to_field_injective m
    rw [map_mul, hBt, h_extra_37]
    change ((r : intermediate_field_from_ratio hM ρ) : F) * (ρ B / w ^ d) = ρ A / w ^ d
    rw [hr]
    field_simp
  have h_bound_on_o : φ (aeval t B) ≠ 0 := by
    intro h
    have h1 := congrArg φ hinv
    rw [map_mul, h, zero_mul, map_one] at h1
    exact zero_ne_one h1
  have h_bounded_6 : twisted_polynomial_eval s τ σ ε B u ≠ 0 := by
    intro h
    apply h_bound_on_o
    rw [hφa, complex_sign_to_zmod2 hB, h, mul_zero]
  have hk : (κ * e⁻¹) ^ d ≠ 0 := pow_ne_zero _ (mul_ne_zero hκ (inv_ne_zero he))
  have h_adjoin_ratio : φ r = twisted_polynomial_eval s τ σ ε A u / twisted_polynomial_eval s τ σ ε B u := by
    have h1 := congrArg φ h_ih_result_3
    rw [map_mul, hφa, hφa, complex_sign_to_zmod2 hB, complex_sign_to_zmod2 hA] at h1
    rw [eq_div_iff h_bounded_6]
    apply mul_left_cancel₀ hk
    linear_combination h1
  exact ⟨⟨(A, B), rho_le_iterate, hr, h_bounded_6⟩, by rw [h_adjoin_ratio, rational_eval_consistent existence_of_differentiable_determinant_function rho_le_iterate hr h_bounded_6]⟩

end Points

end bounded_height_framework_2.gaussian_theta_transformations.specialization_evaluation
