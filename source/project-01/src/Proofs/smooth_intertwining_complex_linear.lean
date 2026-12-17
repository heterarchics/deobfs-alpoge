import Proofs.manifold_chart_structure
set_option autoImplicit false

noncomputable section
open Filter Topology Metric Complex MeasureTheory UniformSpace
open Matrix hiding vec
open scoped ContDiff ComplexOrder InnerProductSpace
open derivation_frame_existence derivation_frame_existence.spectral_sl2_analytic

namespace ideal_saturation_main_theorems.spectral_sl2_analytic.smooth_coefficients_and_intertwining
variable {n : ℕ} {V : Type} [NormedAddCommGroup V] [NormedSpace ℂ V] (G : clifford_module_structure n V)

theorem q_top_top_eq_one : G.q G.top G.top = 1 := G.q_top_top_eq_one
theorem well_defined_ae {f f' : E n → V} {y : E n} (h : f =ᶠ[𝓝 y] f') : G.b_evaluation f y = G.b_evaluation f' y := by
  simp only [clifford_module_structure.b_evaluation, power_basis_from_adjoin, h.fderiv_eq]
theorem well_defined_smooth_coefficients_and_intertwining {X Y : E n →L[ℝ] E n} (h : P_monotone_decreasing X = P_monotone_decreasing Y) : G.a_component X = G.a_component Y := by
  simp only [clifford_module_structure.a_component, h]
theorem sub_chart_transition_complex_linear_maps (X Y : E n →L[ℝ] E n) : P_monotone_decreasing (X - Y) = P_monotone_decreasing X - P_monotone_decreasing Y := by
  unfold P_monotone_decreasing
  rw [ContinuousLinearMap.sub_comp, ContinuousLinearMap.comp_sub, ← smul_sub]
  congr 1
  abel
theorem sub_linear_smooth_coefficients_and_intertwining_3 (X Y : E n →L[ℝ] E n) : G.a_component (X - Y) = G.a_component X - G.a_component Y := by
  simp only [clifford_module_structure.a_component, sub_chart_transition_complex_linear_maps, ContinuousLinearMap.comp_sub, map_sub, sub_mul, Finset.sum_sub_distrib]
theorem cont_diff_comp_complex_linear (A : V →L[ℂ] V) {F : E n → V} {y : E n} (h : ContDiffAt ℝ ∞ F y) : ContDiffAt ℝ ∞ (fun z => A (F z)) y :=
  (A.restrictScalars ℝ).contDiff.contDiffAt.comp y h
theorem cont_diff_comp_complex_linear_to_complex (A : V →L[ℂ] ℂ) {F : E n → V} {y : E n} (h : ContDiffAt ℝ ∞ F y) : ContDiffAt ℝ ∞ (fun z => A (F z)) y :=
  (A.restrictScalars ℝ).contDiff.contDiffAt.comp y h
theorem cont_diff_bilinear_pairing (eval_shift_hom : ∀ w, G.term_inv w = ∑ j, w j • G.a' j) {W : E n → E n} {F : E n → V} {y : E n} (hW : ContDiffAt ℝ ∞ W y)
    (hF : ContDiffAt ℝ ∞ F y) : ContDiffAt ℝ ∞ (fun z => G.term_inv (W z) (F z)) y := by
  have : (fun z => G.term_inv (W z) (F z)) = fun z => ∑ j, W z j • G.a' j (F z) := funext fun z => by
    rw [eval_shift_hom]
    simp
  rw [this]
  exact ContDiffAt.sum fun j _ => (contDiffAt_pi.1 hW j).smul (cont_diff_comp_complex_linear _ hF)
theorem smul_linear_smooth_coefficients_and_intertwining (eval_shift_hom : ∀ w, G.term_inv w = ∑ j, w j • G.a' j) (c : ℂ) (w : E n) : G.term_inv (c • w) = c • G.term_inv w := by
  rw [eval_shift_hom, eval_shift_hom, Finset.smul_sum]
  exact Finset.sum_congr rfl fun j _ => mul_smul c (w j) _

def prime_subgroup (k : Fin n) : (E n →L[ℝ] ℂ) →ₗ[ℂ] ℂ where
  toFun D := (1 / 2 : ℂ) * (D (Pi.single k 1) + I * D (Pi.single k I))
  map_add' D D' := by
    change (1 / 2 : ℂ) * ((D _ + D' _) + I * (D _ + D' _)) = _
    ring
  map_smul' c D := by
    change (1 / 2 : ℂ) * (c * D _ + I * (c * D _)) = c * _
    ring
theorem bprime_of_eq_partial_deriv {φ : E n → ℂ} {D : E n →L[ℝ] ℂ} {y : E n} (h : HasFDerivAt φ D y) (k : Fin n) : power_basis_from_adjoin k φ y = prime_subgroup k D := by
  rw [← h.fderiv]
  rfl
theorem complex_derivative_component_complex_map_zero (D : E n →L[ℂ] ℂ) (k : Fin n) : prime_subgroup k (D.restrictScalars ℝ) = 0 := by
  have : (Pi.single k I : E n) = I • (Pi.single k 1 : E n) := by rw [← Pi.single_smul, smul_eq_mul, mul_one]
  change (1 / 2 : ℂ) * (D (Pi.single k 1) + I * D (Pi.single k I)) = 0
  rw [this, map_smul, smul_eq_mul]
  linear_combination (1 / 2 * D (Pi.single k 1)) * I_mul_I
theorem complex_derivative_product_rule_smooth_coefficients_and_intertwining {φ : E n → ℂ} {θ u : E n → E n} {y : E n} (hφ : DifferentiableAt ℝ φ y) (hθ : DifferentiableAt ℝ θ y)
    (hu : DifferentiableAt ℂ u y) (k : Fin n) :
    power_basis_from_adjoin k (fun z => φ z - ∑ j, θ z j * u z j) y = power_basis_from_adjoin k φ y - ∑ j, u y j * power_basis_from_adjoin k (fun z => θ z j) y := by
  have h1 := fun j => (differentiableAt_pi.1 hθ j).hasFDerivAt
  have h2 := fun j => (differentiableAt_pi.1 hu j).hasFDerivAt.restrictScalars ℝ
  have h3 := hφ.hasFDerivAt.sub (HasFDerivAt.fun_sum (u := Finset.univ) fun j _ => (h1 j).mul (h2 j))
  refine (bprime_of_eq_partial_deriv h3 k).trans ?_
  rw [map_sub, map_sum, bprime_of_eq_partial_deriv hφ.hasFDerivAt]
  congr 1
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [map_add, map_smul, map_smul, complex_derivative_component_complex_map_zero, smul_zero, zero_add, bprime_of_eq_partial_deriv (h1 j), smul_eq_mul]

variable [FiniteDimensional ℂ V]

theorem is_unit_of_is_unit_submodule (H : clifford_module_axioms) {u v : Fin n → ℂ} {c : ℂ} (hc : c ≠ 0)
    (e : ∑ k, u k • G.b k (c • G.top) = ∑ k, v k • G.b k (c • G.top)) (l : Fin n) : u l = v l := by
  obtain ⟨eval_shift_hom, -, -, -, -, -, -, -, -, -, cyclic_shift_option, -, -⟩ := H n V G
  have local_pairing_log : ∀ k, G.q G.top (G.b' l (G.b k G.top)) = if k = l then 1 else 0 := fun k => by
    have : G.b k (G.b' l G.top) + G.b' l (G.b k G.top) = ((1 / 2 : ℂ) * (starRingEnd ℂ ((Pi.single l 1 : E n) k) +
        I * starRingEnd ℂ (I * (Pi.single l 1 : E n) k))) • G.top :=
      congrArg (fun A : V →L[ℂ] V => A G.top) (eval_shift_hom (conjugate_clm (eval_composed_with_w_is_zero k)) (Pi.single l 1)).2.1
    rw [(cyclic_shift_option l).2, map_zero, zero_add] at this
    rw [this, map_smul, q_top_top_eq_one, smul_eq_mul, mul_one, Pi.single_apply]
    split_ifs
    · rw [mul_one, map_one, conj_I]
      linear_combination (-1 / 2) * I_mul_I
    · simp
  have := congrArg (fun u => G.q G.top (G.b' l u)) e
  simp only [map_sum, map_smul, local_pairing_log, smul_eq_mul, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ,
    if_true] at this
  exact mul_right_cancel₀ hc this
theorem operator_L_expansion (H : eigenspace_decomposition_axioms) (g : sq_matrix n) (w : E n) (c : ℂ) :
    I • G.L g (G.term_inv w (c • G.top)) = ∑ k, (∑ j, w j * g j k) • G.b k (c • G.top) := by
  obtain ⟨-, -, -, -, -, -, -, h_final_3⟩ := H n V G
  rw [map_smul, map_smul, h_final_3, smul_smul, smul_smul, show I * c * -I = c by linear_combination (-c) * I_mul_I,
    Finset.smul_sum]
  exact Finset.sum_congr rfl fun k _ => by rw [map_smul, smul_comm]
theorem linear_combination_in_basis_span (A1 : spectral_decomposition_axioms) (H : clifford_module_axioms) (H' : eigenspace_decomposition_axioms) (u : Fin n → ℂ) (c : ℂ) :
    probability_x n 1 (G.N - G.h) (∑ k, u k • G.b k (c • G.top)) = ∑ k, u k • G.b k (c • G.top) ∧
      probability_x n 0 (G.N + G.h) (∑ k, u k • G.b k (c • G.top)) = ∑ k, u k • G.b k (c • G.top) := by
  obtain ⟨-, -, -, -, -, -, wt, -, -, -, cyclic_shift_option, -, -⟩ := H n V G
  obtain ⟨subring_of_pairs, -, p0, h_nonvanishing_13, -⟩ := H' n V G
  have bound_n_H : ∀ k, probability_x n 1 (G.N - G.h) (G.b k G.top) = G.b k G.top := fun k => by
    have period_matrix_col1 : weight_data (G.N - G.h) (G.b k) (-2) := by
      have h1 := (wt k).2.1
      have h2 := (wt k).2.2.2.2.2.1
      unfold weight_data at h1 h2 ⊢
      rw [sub_mul, mul_sub, show (-2 : ℂ) = -1 - 1 by norm_num, sub_smul, ← h1, ← h2]
      abel
    have e : probability_x n 1 (G.N - G.h) (G.b k G.top) = G.b k (probability_x n 0 (G.N - G.h) G.top) :=
      congrArg (fun A : V →L[ℂ] V => A G.top) ((((A1 _ n (G.N - G.h)).2.2.1 subring_of_pairs).2.2.2.2.2.2.1 _ period_matrix_col1).2.1 0)
    rw [e, (p0 _).2 fun j => (cyclic_shift_option j).2]
  have a_anticommutes_with_b : ∀ j k, G.a j (G.b k G.top) = 0 := fun j k => by
    have : G.a j (G.b k G.top) + G.b k (G.a j G.top) = 0 :=
      congrArg (fun A : V →L[ℂ] V => A G.top) (G.e_anticommutation (eval_composed_with_w_is_zero j) (conjugate_clm (eval_composed_with_w_is_zero k)))
    rwa [(cyclic_shift_option j).1, map_zero, add_zero] at this
  exact ⟨by simp only [map_sum, map_smul, bound_n_H],
    (h_nonvanishing_13 _).2 fun j => by simp only [map_sum, map_smul, a_anticommutes_with_b, smul_zero, Finset.sum_const_zero]⟩

variable {G} {Z : compact_riemannian_manifold_data n} (K : cone_data_transcendence_cone_existence G Z) (H : full_hypotheses) {c : refined_local_solution_data n Z.M} (hc : complex_differentiable_chart c) {y : E n} (hy : y ∈ c.target)
include H hc hy

theorem sum_is_type_fn (s : K.S) : ContDiffAt ℝ ∞ (G.rep (K.ι s) c) y :=
  (((H.D2 n V G Z).2.2.1 _ ((K.range _).1 ⟨s, rfl⟩)).2 c ((H.D1 n Z).1 c hc).1 y hy).1
theorem eq_rep_composed (s : K.S) : G.b_evaluation (G.rep (K.ι s) c) y = G.rep (K.ι (K.P.d_minus s)) c y :=
  ((H.operator_lift_algebra n V G Z K).2.2.2.2.2.2.2.2 c s hc y hy).1.symm
theorem rep_via_intertwining_operator {s s' : K.S} (a : Z.M → V →L[ℂ] V) (h : ∀ x, K.ι s' x = a x (K.ι s x)) :
    G.rep (K.ι s') c y = G.bundle_endomorphism_rep a c y (G.rep (K.ι s) c y) := by
  rw [show K.ι s' = fun x => a x (K.ι s x) from funext h]
  exact (((H.ring_hom_valuation_descend n V G Z).2.1 c ((H.D1 n Z).1 c hc).1 y hy).1 a).2.1 _
theorem nonvanishing_scalar_function {Ω : Z.M → ℂ} (h0 : ∀ x, Ω x ≠ 0) : pullback_scalar_scaled Ω c y ≠ 0 := by
  have d := ((H.D1 n Z).2.2.1 c ((H.D1 n Z).1 c hc).1 y hy).2.2
  rw [((H.germ_at_zero n).1 _ (((H.D1 n Z).1 c hc).2 y hy).1).1] at d
  exact mul_ne_zero (fun z => by simp [z] at d) (h0 _)
theorem rep_top_section_is_scalar_top {Ω : Z.M → ℂ} {t : K.S} (h_smoothness_4 : K.ι t = fun x => Ω x • G.top) : G.rep (K.ι t) c y = pullback_scalar_scaled Ω c y • G.top := by
  rw [h_smoothness_4]
  exact ((H.ring_hom_valuation_descend n V G Z).2.2.1 c hc y hy).2.2.2.2.2.2.2.2 Ω
theorem basis_enum {Ω : Z.M → ℂ} {t : K.S} (h_smoothness_4 : K.ι t = fun x => Ω x • G.top) (h0 : ∀ x, Ω x ≠ 0) (A : V →L[ℂ] V) (s : K.S)
    {u : E n → ℂ} (h : ∀ z ∈ c.target, A (G.rep (K.ι s) c z) = u z • G.rep (K.ι t) c z) : ContDiffAt ℝ ∞ u y := by
  have q : ∀ z ∈ c.target, G.q G.top (G.rep (K.ι t) c z) ≠ 0 := fun z hz => by
    rw [rep_top_section_is_scalar_top K H hc hz h_smoothness_4, map_smul, q_top_top_eq_one, smul_eq_mul, mul_one]
    exact nonvanishing_scalar_function H hc hz h0
  refine ((cont_diff_comp_complex_linear_to_complex (G.q G.top) (cont_diff_comp_complex_linear A (sum_is_type_fn K H hc hy s))).mul
    ((cont_diff_comp_complex_linear_to_complex (G.q G.top) (sum_is_type_fn K H hc hy t)).inv (q y hy))).congr_of_eventuallyEq ?_
  filter_upwards [c.open_target.mem_nhds hy] with z hz
  change u z = G.q G.top (A (G.rep (K.ι s) c z)) * (G.q G.top (G.rep (K.ι t) c z))⁻¹
  rw [h z hz, map_smul, smul_eq_mul, mul_inv_cancel_right₀ (q z hz)]
theorem finite_cover_structure {t : K.S} (monomial_eval_polynomial_representation_degree : K.P.d_minus t = 0) : G.b_evaluation (G.rep (K.ι t) c) y = 0 := by
  rw [eq_rep_composed K H hc hy, monomial_eval_polynomial_representation_degree, map_zero]
  exact map_zero (G.Γ _)
theorem of_composed_smooth_map {t : K.S} (monomial_eval_polynomial_representation_degree : K.P.d_minus t = 0) {W : E n → E n} (hW : ContDiffAt ℝ ∞ W y) :
    G.b_evaluation (fun z => G.term_inv (W z) (G.rep (K.ι t) c z)) y = G.a_component (fderiv ℝ W y) (G.rep (K.ι t) c y) := by
  have := ((H.weighted_finsupp_sum_def n V G _ y (sum_is_type_fn K H hc hy t)).2.2.2.2.2.2.2.2.2.2.2 W hW).1
  rwa [finite_cover_structure K H hc hy monomial_eval_polynomial_representation_degree, map_zero, add_zero] at this
theorem of_scalar_multiple {t : K.S} (monomial_eval_polynomial_representation_degree : K.P.d_minus t = 0) {φ : E n → ℂ} (hφ : ContDiffAt ℝ ∞ φ y) :
    G.b_evaluation (fun z => φ z • G.rep (K.ι t) c z) y = ∑ k, power_basis_from_adjoin k φ y • G.b k (G.rep (K.ι t) c y) := by
  have := (H.weighted_finsupp_sum_def n V G _ y (sum_is_type_fn K H hc hy t)).2.2.2.2.2.2.2.2.2.2.1 φ hφ
  rwa [finite_cover_structure K H hc hy monomial_eval_polynomial_representation_degree, smul_zero, zero_add] at this

end ideal_saturation_main_theorems.spectral_sl2_analytic.smooth_coefficients_and_intertwining
