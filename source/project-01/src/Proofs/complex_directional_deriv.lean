import Proofs.spectral_sl2_analytic_2
set_option autoImplicit false

noncomputable section
open Filter Topology Complex
open scoped ContDiff

namespace ideal_saturation_main_theorems.spectral_sl2_analytic
namespace weighted_finsupp_sum_def
variable {n : ℕ} {F F' : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedSpace ℂ F] [IsScalarTower ℝ ℂ F]
  [NormedAddCommGroup F'] [NormedSpace ℝ F'] [NormedSpace ℂ F'] [IsScalarTower ℝ ℂ F']

def chain_module_at_index (c : ℂ) (j : Fin n) : (E n →L[ℝ] F) →L[ℝ] F :=
  (1 / 2 : ℂ) • (ContinuousLinearMap.apply ℝ F (Pi.single j 1) + c • ContinuousLinearMap.apply ℝ F (Pi.single j I))
theorem complex_directional_eval_apply (c : ℂ) (j : Fin n) (L : E n →L[ℝ] F) : chain_module_at_index c j L = (1 / 2 : ℂ) • (L (Pi.single j 1) + c • L (Pi.single j I)) := rfl
def pderiv_lift_coeff (c : ℂ) (j : Fin n) (f : E n → F) (y : E n) : F := chain_module_at_index c j (fderiv ℝ f y)

variable {c c' : ℂ} {j k : Fin n} {f : E n → F} {y : E n}

theorem triple_span_set {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X] {f : E n → X} (h : ContDiffAt ℝ ∞ f y) : HasFDerivAt f (fderiv ℝ f y) y :=
  (h.differentiableAt (by simp)).hasFDerivAt
theorem fderiv_contDiffAt {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X] {f : E n → X} (h : ContDiffAt ℝ ∞ f y) : ContDiffAt ℝ ∞ (fderiv ℝ f) y :=
  h.fderiv_right (m := ∞) le_rfl
theorem cont_diff_comp_complex_linear (T : F →L[ℂ] F') (h : ContDiffAt ℝ ∞ f y) : ContDiffAt ℝ ∞ (fun z => T (f z)) y :=
  (T.restrictScalars ℝ).contDiff.contDiffAt.comp y h
theorem smul_contDiffAt {φ : E n → ℂ} (hφ : ContDiffAt ℝ ∞ φ y) (h : ContDiffAt ℝ ∞ f y) : ContDiffAt ℝ ∞ (fun z => φ z • f z) y := hφ.smul h
theorem complex_directional_deriv_contDiff (h : ContDiffAt ℝ ∞ f y) : ContDiffAt ℝ ∞ (pderiv_lift_coeff c j f) y :=
  (chain_module_at_index (F := F) c j).contDiff.contDiffAt.comp y (fderiv_contDiffAt h)

theorem complex_directional_deriv_commutes_linear (T : F →L[ℂ] F') (h : ContDiffAt ℝ ∞ f y) : pderiv_lift_coeff c j (fun z => T (f z)) y = T (pderiv_lift_coeff c j f y) := by
  have e : fderiv ℝ (fun z => T (f z)) y = (T.restrictScalars ℝ).comp (fderiv ℝ f y) :=
    ((T.restrictScalars ℝ).hasFDerivAt.comp y (triple_span_set h)).fderiv
  rw [pderiv_lift_coeff, e, pderiv_lift_coeff, complex_directional_eval_apply, complex_directional_eval_apply, map_smul, map_add, map_smul]
  rfl

theorem complex_directional_deriv_sum {J : Type} [Fintype J] {g : J → E n → F} (h : ∀ s, ContDiffAt ℝ ∞ (g s) y) :
    pderiv_lift_coeff c j (fun z => ∑ s, g s z) y = ∑ s, pderiv_lift_coeff c j (g s) y := by
  rw [pderiv_lift_coeff, (HasFDerivAt.fun_sum fun s _ => triple_span_set (h s)).fderiv, map_sum]
  rfl

theorem complex_directional_deriv_smul {φ : E n → ℂ} (hφ : ContDiffAt ℝ ∞ φ y) (h : ContDiffAt ℝ ∞ f y) :
    pderiv_lift_coeff c j (fun z => φ z • f z) y = φ y • pderiv_lift_coeff c j f y + pderiv_lift_coeff c j φ y • f y := by
  rw [pderiv_lift_coeff, ((triple_span_set hφ).fun_smul (triple_span_set h)).fderiv]
  simp only [pderiv_lift_coeff, complex_directional_eval_apply, add_apply, smul_apply, ContinuousLinearMap.smulRight_apply, smul_eq_mul]
  module

theorem complex_directional_deriv_commute [CompleteSpace F] (h : ContDiffAt ℝ ∞ f y) : pderiv_lift_coeff c j (pderiv_lift_coeff c' k f) y = pderiv_lift_coeff c' k (pderiv_lift_coeff c j f) y := by
  have e : ∀ c j, fderiv ℝ (pderiv_lift_coeff c j f) y = (chain_module_at_index c j).comp (fderiv ℝ (fderiv ℝ f) y) := fun c j =>
    ((chain_module_at_index (F := F) c j).hasFDerivAt.comp y (triple_span_set (fderiv_contDiffAt h))).fderiv
  have s := (h.isSymmSndFDerivAt (by simp)).eq
  rw [pderiv_lift_coeff, e, pderiv_lift_coeff, e]
  simp only [complex_directional_eval_apply, ContinuousLinearMap.comp_apply]
  rw [s (Pi.single k 1) (Pi.single j 1), s (Pi.single k 1) (Pi.single j I), s (Pi.single k I) (Pi.single j 1), s (Pi.single k I) (Pi.single j I)]
  module

theorem dehomogenization (L : E n →L[ℝ] F) (X : E n) : L X = ∑ j, X j • chain_module_at_index (-I) j L + ∑ j, starRingEnd ℂ (X j) • chain_module_at_index I j L := by
  have e : X = ∑ j, ((X j).re • (Pi.single j 1 : E n) + (X j).im • (Pi.single j I : E n)) := by
    funext i
    simp [Finset.sum_apply, Pi.single_apply, Finset.sum_add_distrib]
  conv_lhs => rw [e, map_sum]
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [map_add, map_smul, map_smul, complex_directional_eval_apply, complex_directional_eval_apply, ← algebraMap_smul ℂ (X j).re, ← algebraMap_smul ℂ (X j).im]
  match_scalars <;> apply Complex.ext <;> simp <;> ring

theorem subst_coeff_expansion (ξ : E n →L[ℝ] ℂ) : ξ = ∑ j, chain_module_at_index (-I) j ξ • eval_composed_with_w_is_zero j + ∑ j, chain_module_at_index I j ξ • conjugate_clm (eval_composed_with_w_is_zero j) := by
  refine ContinuousLinearMap.ext fun X => ?_
  rw [dehomogenization ξ X]
  simp [eval_composed_with_w_is_zero, conjugate_clm, mul_comm]

theorem basis_composition_expansion (X : E n →L[ℝ] E n) (j : Fin n) : eval_composed_with_w_is_zero j ∘L P_monotone_decreasing X = ∑ k, chain_module_at_index I k (eval_composed_with_w_is_zero j ∘L X) • conjugate_clm (eval_composed_with_w_is_zero k) := by
  have a1 : ∀ k : Fin n, I • (Pi.single k 1 : E n) = Pi.single k I := fun k => by rw [← Pi.single_smul', smul_eq_mul, mul_one]
  have a2 : ∀ k : Fin n, I • (Pi.single k I : E n) = -Pi.single k 1 := fun k => by rw [← Pi.single_smul', smul_eq_mul, I_mul_I, Pi.single_neg]
  have a3 : ∀ w, (eval_composed_with_w_is_zero j ∘L P_monotone_decreasing X) w = (1 / 2 : ℂ) * (X w j + I * X (I • w) j) := fun w => by simp [eval_composed_with_w_is_zero, P_monotone_decreasing, complex_structure_I]; ring
  have a_le_t_minus_invR_times_J_with_Q : ∀ w, (eval_composed_with_w_is_zero j ∘L X) w = X w j := fun _ => rfl
  have h1 : ∀ k, chain_module_at_index (-I) k (eval_composed_with_w_is_zero j ∘L P_monotone_decreasing X) = 0 := fun k => by
    rw [complex_directional_eval_apply, a3, a3, a1, a2, map_neg, Pi.neg_apply]
    simp only [smul_eq_mul]
    linear_combination (1 / 4 * X (Pi.single k 1) j) * I_mul_I
  have h2 : ∀ k, chain_module_at_index I k (eval_composed_with_w_is_zero j ∘L P_monotone_decreasing X) = chain_module_at_index I k (eval_composed_with_w_is_zero j ∘L X) := fun k => by
    rw [complex_directional_eval_apply, complex_directional_eval_apply, a3, a3, a_le_t_minus_invR_times_J_with_Q, a_le_t_minus_invR_times_J_with_Q, a1, a2, map_neg, Pi.neg_apply]
    simp only [smul_eq_mul]
    linear_combination (-1 / 4 * X (Pi.single k 1) j) * I_mul_I
  rw [subst_coeff_expansion (eval_composed_with_w_is_zero j ∘L P_monotone_decreasing X)]
  simp only [h1, h2, zero_smul, Finset.sum_const_zero, zero_add]

omit [NormedSpace ℝ F] [IsScalarTower ℝ ℂ F] in
theorem perm_congr_left_right {J : Type} [Fintype J] (u : J → J → F) (h : ∀ s t, u s t = -u t s) : ∑ s, ∑ t, u s t = 0 := by
  have e : ∑ s, ∑ t, u s t = -∑ s, ∑ t, u s t := by
    conv_lhs => rw [Finset.sum_comm]
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun s _ => ?_
    rw [← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl fun t _ => h t s
  have e2 : (2 : ℂ) • ∑ s, ∑ t, u s t = 0 := by rw [two_smul]; exact add_eq_zero_iff_eq_neg.2 e
  exact (smul_eq_zero.1 e2).resolve_left two_ne_zero

section gen
variable {J : Type} [Fintype J] (A : J → F →L[ℂ] F) (κ : J → ℂ) (ι : J → Fin n)
def matrix_entries_are_polynomials_of_bounded_degree (f : E n → F) (y : E n) : F := ∑ s, A s (pderiv_lift_coeff (κ s) (ι s) f y)

theorem cauchy_integral_operator_smooth (h : ContDiffAt ℝ ∞ f y) : ContDiffAt ℝ ∞ (matrix_entries_are_polynomials_of_bounded_degree A κ ι f) y := ContDiffAt.sum fun s _ => cont_diff_comp_complex_linear (A s) (complex_directional_deriv_contDiff h)
theorem cauchy_integral_operator_linear_map (T : F →L[ℂ] F) (h : ContDiffAt ℝ ∞ f y) : matrix_entries_are_polynomials_of_bounded_degree A κ ι (fun z => T (f z)) y = ∑ s, A s (T (pderiv_lift_coeff (κ s) (ι s) f y)) :=
  Finset.sum_congr rfl fun s _ => by rw [complex_directional_deriv_commutes_linear T h]
theorem cauchy_integral_operator_finite_sum {J' : Type} [Fintype J'] {g : J' → E n → F} (h : ∀ s, ContDiffAt ℝ ∞ (g s) y) :
    matrix_entries_are_polynomials_of_bounded_degree A κ ι (fun z => ∑ s, g s z) y = ∑ s, matrix_entries_are_polynomials_of_bounded_degree A κ ι (g s) y := by
  simp only [matrix_entries_are_polynomials_of_bounded_degree, complex_directional_deriv_sum h, map_sum]
  exact Finset.sum_comm
theorem cauchy_integral_operator_scalar_product_rule {φ : E n → ℂ} (hφ : ContDiffAt ℝ ∞ φ y) (h : ContDiffAt ℝ ∞ f y) :
    matrix_entries_are_polynomials_of_bounded_degree A κ ι (fun z => φ z • f z) y = φ y • matrix_entries_are_polynomials_of_bounded_degree A κ ι f y + ∑ s, pderiv_lift_coeff (κ s) (ι s) φ y • A s (f y) := by
  simp only [matrix_entries_are_polynomials_of_bounded_degree, complex_directional_deriv_smul hφ h, map_add, map_smul, Finset.sum_add_distrib, Finset.smul_sum]
theorem cauchy_integral_operator_local_agreement {g : E n → F} (h : f =ᶠ[𝓝 y] g) : matrix_entries_are_polynomials_of_bounded_degree A κ ι f y = matrix_entries_are_polynomials_of_bounded_degree A κ ι g y := by
  simp only [matrix_entries_are_polynomials_of_bounded_degree, pderiv_lift_coeff, h.fderiv_eq]
theorem cauchy_integral_operator_anticommutator_eigenvalue (T : F →L[ℂ] F) (w : ℂ) (hT : ∀ s, T * A s - A s * T = w • A s) (h : ContDiffAt ℝ ∞ f y) :
    T (matrix_entries_are_polynomials_of_bounded_degree A κ ι f y) - matrix_entries_are_polynomials_of_bounded_degree A κ ι (fun z => T (f z)) y = w • matrix_entries_are_polynomials_of_bounded_degree A κ ι f y := by
  rw [cauchy_integral_operator_linear_map A κ ι T h, matrix_entries_are_polynomials_of_bounded_degree, map_sum, ← Finset.sum_sub_distrib, Finset.smul_sum]
  exact Finset.sum_congr rfl fun s _ => congrArg (fun S : F →L[ℂ] F => S (pderiv_lift_coeff (κ s) (ι s) f y)) (hT s)
theorem cauchy_integral_operator_anticommutator_identity (T : F →L[ℂ] F) (w : J → ℂ) (hT : ∀ s, A s * T + T * A s = w s • 1) (h : ContDiffAt ℝ ∞ f y) :
    T (matrix_entries_are_polynomials_of_bounded_degree A κ ι f y) + matrix_entries_are_polynomials_of_bounded_degree A κ ι (fun z => T (f z)) y = ∑ s, w s • pderiv_lift_coeff (κ s) (ι s) f y := by
  rw [cauchy_integral_operator_linear_map A κ ι T h, matrix_entries_are_polynomials_of_bounded_degree, map_sum, add_comm, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun s _ => congrArg (fun S : F →L[ℂ] F => S (pderiv_lift_coeff (κ s) (ι s) f y)) (hT s)
theorem cauchy_integral_operator_anticommutation_zero (T : F →L[ℂ] F) (hT : ∀ s, A s * T + T * A s = 0) (h : ContDiffAt ℝ ∞ f y) :
    matrix_entries_are_polynomials_of_bounded_degree A κ ι (fun z => T (f z)) y = -T (matrix_entries_are_polynomials_of_bounded_degree A κ ι f y) := by
  have := cauchy_integral_operator_anticommutator_identity A κ ι T 0 (fun s => by rw [hT, Pi.zero_apply, zero_smul]) h
  simp only [Pi.zero_apply, zero_smul, Finset.sum_const_zero] at this
  exact eq_neg_of_add_eq_zero_right this
theorem cauchy_integral_operator_squared_zero [CompleteSpace F] (hA : ∀ s t, A s * A t + A t * A s = 0) (h : ContDiffAt ℝ ∞ f y) : matrix_entries_are_polynomials_of_bounded_degree A κ ι (matrix_entries_are_polynomials_of_bounded_degree A κ ι f) y = 0 := by
  have e := cauchy_integral_operator_finite_sum A κ ι (g := fun s z => A s (pderiv_lift_coeff (κ s) (ι s) f z)) fun s => cont_diff_comp_complex_linear (A s) (complex_directional_deriv_contDiff h)
  refine e.trans ?_
  simp only [fun s => cauchy_integral_operator_linear_map A κ ι (A s) (complex_directional_deriv_contDiff (c := κ s) (j := ι s) h)]
  refine perm_congr_left_right _ fun s t => ?_
  rw [complex_directional_deriv_commute h]
  exact eq_neg_of_add_eq_zero_left (congrArg (fun S : F →L[ℂ] F => S _) (hA t s))
theorem cauchy_integral_operator_squared_with_scalar (hA : ∀ s t, A s * A t + A t * A s = 0) {φ : E n → ℂ} (hφ : ContDiffAt ℝ ∞ φ y) (h : ContDiffAt ℝ ∞ f y) :
    matrix_entries_are_polynomials_of_bounded_degree A κ ι (fun z => ∑ t, pderiv_lift_coeff (κ t) (ι t) φ z • A t (f z)) y = -∑ t, pderiv_lift_coeff (κ t) (ι t) φ y • A t (matrix_entries_are_polynomials_of_bounded_degree A κ ι f y) := by
  rw [cauchy_integral_operator_finite_sum A κ ι fun t => smul_contDiffAt (complex_directional_deriv_contDiff hφ) (cont_diff_comp_complex_linear (A t) h)]
  have e : ∀ t, matrix_entries_are_polynomials_of_bounded_degree A κ ι (fun z => pderiv_lift_coeff (κ t) (ι t) φ z • A t (f z)) y =
      -(pderiv_lift_coeff (κ t) (ι t) φ y • A t (matrix_entries_are_polynomials_of_bounded_degree A κ ι f y)) + ∑ s, pderiv_lift_coeff (κ s) (ι s) (pderiv_lift_coeff (κ t) (ι t) φ) y • A s (A t (f y)) := fun t => by
    rw [cauchy_integral_operator_scalar_product_rule A κ ι (complex_directional_deriv_contDiff hφ) (cont_diff_comp_complex_linear (A t) h), cauchy_integral_operator_anticommutation_zero A κ ι (A t) (fun s => hA s t) h, smul_neg]
  refine (Finset.sum_congr rfl fun t _ => e t).trans ?_
  rw [Finset.sum_add_distrib, perm_congr_left_right, add_zero, Finset.sum_neg_distrib]
  intro s t
  rw [complex_directional_deriv_commute hφ, ← smul_neg]
  congr 1
  exact eq_neg_of_add_eq_zero_left (congrArg (fun S : F →L[ℂ] F => S _) (hA t s))
end gen

variable {V : Type} [NormedAddCommGroup V] [NormedSpace ℂ V] (G : clifford_module_structure n V)
def exists_measurable : Fin n ⊕ Fin n → E n →L[ℝ] ℂ := Sum.elim eval_composed_with_w_is_zero fun j => conjugate_clm (eval_composed_with_w_is_zero j)
def bounding_sequence : Fin n ⊕ Fin n → ℂ := Sum.elim (fun _ => -I) fun _ => I
theorem fderiv_real_part_of_cr_pair : G.a_evaluation = matrix_entries_are_polynomials_of_bounded_degree G.a (fun _ => -I) id := by
  funext f y
  exact Finset.sum_congr rfl fun j _ => by rw [pderiv_lift_coeff, complex_directional_eval_apply, primrec_list_int_get, neg_smul, sub_eq_add_neg]; rfl
theorem conjugate_tau_formula : G.b_evaluation = matrix_entries_are_polynomials_of_bounded_degree G.b (fun _ => I) id := rfl
theorem agree_up_to_depth_implies_d_equal : G.vec_val_eq_is_prop = matrix_entries_are_polynomials_of_bounded_degree (fun s => G.e (exists_measurable s)) bounding_sequence (Sum.elim id id) := by
  funext f y
  rw [clifford_module_structure.vec_val_eq_is_prop, fderiv_real_part_of_cr_pair, conjugate_tau_formula, matrix_entries_are_polynomials_of_bounded_degree, matrix_entries_are_polynomials_of_bounded_degree, matrix_entries_are_polynomials_of_bounded_degree, Fintype.sum_sum_type]
  rfl
theorem frechet_deriv_expansion (φ : E n → ℂ) (z : E n) (u : V) : G.e (fderiv ℝ φ z) u = ∑ t, pderiv_lift_coeff (bounding_sequence t) (Sum.elim id id t) φ z • G.e (exists_measurable t) u := by
  conv_lhs => rw [subst_coeff_expansion (fderiv ℝ φ z)]
  rw [Fintype.sum_sum_type]
  simp only [map_add, map_sum, map_smul, add_apply, sum_apply, smul_apply]
  rfl
theorem frechet_deriv_linear_map_expansion {W : E n → E n} {z : E n} (h : DifferentiableAt ℝ W z) (u : V) :
    G.a_component (fderiv ℝ W z) u = ∑ j, ∑ k, pderiv_lift_coeff I k (fun z => W z j) z • G.b k (G.a' j u) := by
  rw [clifford_module_structure.a_component, sum_apply]
  refine Finset.sum_congr rfl fun j _ => ?_
  have e : fderiv ℝ (fun z => W z j) z = eval_composed_with_w_is_zero j ∘L fderiv ℝ W z := ((eval_composed_with_w_is_zero j).hasFDerivAt.comp z h.hasFDerivAt).fderiv
  rw [basis_composition_expansion, ← e]
  simp only [map_sum, map_smul, mul_apply_eq_comp, sum_apply, smul_apply]
  rfl
end weighted_finsupp_sum_def
open weighted_finsupp_sum_def

theorem main_implication_chain_spectral_sl2_analytic_14 : complex_structure_axioms → clifford_module_axioms → derivative_identities_axioms := by
  intro _ shift_deriv n V _ _ _ G f y h
  have := FiniteDimensional.complete ℂ V
  obtain ⟨d1, -, -, -, -, -, wt, -⟩ := shift_deriv n V G
  have e_anticommutation : ∀ s t : Fin n ⊕ Fin n, G.e (exists_measurable s) * G.e (exists_measurable t) + G.e (exists_measurable t) * G.e (exists_measurable s) = 0 := fun s t => G.e_anticommutation _ _
  have local_pairing_log : ∀ s t, G.b s * G.b t + G.b t * G.b s = 0 := fun s t => G.e_anticommutation _ _
  have b_prime_anticommutes_with_a : ∀ j k, G.b k * G.a' j + G.a' j * G.b k = 0 := fun j k => by
    refine (d1 (conjugate_clm (eval_composed_with_w_is_zero k)) (Pi.single j 1)).1.trans ?_
    have : conjugate_clm (eval_composed_with_w_is_zero k) (Pi.single j 1) - I * conjugate_clm (eval_composed_with_w_is_zero k) (I • Pi.single j 1) = 0 := by
      simp [conjugate_clm, eval_composed_with_w_is_zero, ← mul_assoc]
    rw [this, mul_zero, zero_smul]
  have n1 : G.N (G.a_evaluation f y) - G.a_evaluation (fun z => G.N (f z)) y = G.a_evaluation f y := by
    rw [fderiv_real_part_of_cr_pair, cauchy_integral_operator_anticommutator_eigenvalue _ _ _ G.N 1 (fun j => (wt j).1) h, one_smul]
  have real_combined_power_bound : G.N (G.b_evaluation f y) - G.b_evaluation (fun z => G.N (f z)) y = -G.b_evaluation f y := by
    rw [conjugate_tau_formula, cauchy_integral_operator_anticommutator_eigenvalue _ _ _ G.N (-1) (fun j => (wt j).2.1) h, neg_one_smul]
  refine ⟨by rw [fderiv_real_part_of_cr_pair]; exact cauchy_integral_operator_smooth _ _ _ h, cauchy_integral_operator_smooth G.b (fun _ => I) id h, by rw [agree_up_to_depth_implies_d_equal]; exact cauchy_integral_operator_squared_zero _ _ _ e_anticommutation h, cauchy_integral_operator_squared_zero G.b (fun _ => I) id local_pairing_log h,
    ?_, n1, real_combined_power_bound, ?_, fun X => ?_, fun φ hφ => ⟨?_, ?_⟩, fun φ hφ => cauchy_integral_operator_scalar_product_rule G.b (fun _ => I) id hφ h, fun W hW => ?_⟩
  · rw [clifford_module_structure.vec_val_eq_is_prop, clifford_module_structure.vec_val_eq_is_prop, map_add, add_sub_add_comm, n1, real_combined_power_bound, sub_eq_add_neg]
  · rw [agree_up_to_depth_implies_d_equal, cauchy_integral_operator_anticommutator_eigenvalue _ _ _ G.h 1 (fun s => ?_) h, one_smul]
    rcases s with j | j
    · exact (wt j).2.2.2.2.1
    · exact (wt j).2.2.2.2.2.1
  · rw [agree_up_to_depth_implies_d_equal, cauchy_integral_operator_anticommutator_identity _ _ _ (G.i X) (fun s => exists_measurable s X) (fun s => G.block_index_injection _ _) h, dehomogenization (fderiv ℝ f y) X, Fintype.sum_sum_type]
    rfl
  · rw [agree_up_to_depth_implies_d_equal, cauchy_integral_operator_scalar_product_rule _ _ _ hφ h, frechet_deriv_expansion]
  · simp only [frechet_deriv_expansion G φ]
    rw [agree_up_to_depth_implies_d_equal]
    exact cauchy_integral_operator_squared_with_scalar _ _ _ e_anticommutation hφ h
  · have hj : ∀ j, ContDiffAt ℝ ∞ (fun z => W z j) y := fun j => (eval_composed_with_w_is_zero j).contDiff.contDiffAt.comp y hW
    have a0 : ∀ j, matrix_entries_are_polynomials_of_bounded_degree G.b (fun _ => I) id (fun z => G.a' j (f z)) y = -G.a' j (matrix_entries_are_polynomials_of_bounded_degree G.b (fun _ => I) id f y) := fun j =>
      cauchy_integral_operator_anticommutation_zero _ _ _ _ (b_prime_anticommutes_with_a j) h
    have term_inv : ∀ w u, G.term_inv w u = ∑ j, w j • G.a' j u := fun w u => by
      rw [(d1 0 w).2.2.2, sum_apply]; rfl
    rw [conjugate_tau_formula, frechet_deriv_linear_map_expansion G (triple_span_set hW).differentiableAt, frechet_deriv_linear_map_expansion G (triple_span_set hW).differentiableAt]
    constructor
    · simp only [term_inv]
      rw [cauchy_integral_operator_finite_sum _ _ _ fun j => smul_contDiffAt (hj j) (cont_diff_comp_complex_linear (G.a' j) h), ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun j _ => ?_
      have e := cauchy_integral_operator_scalar_product_rule G.b (fun _ => I) id (hj j) (cont_diff_comp_complex_linear (G.a' j) h)
      rw [a0, smul_neg] at e
      exact (congrArg (· + _) e).trans (neg_add_cancel_comm _ _)
    · have ev : ∀ᶠ z in 𝓝 y, DifferentiableAt ℝ W z :=
        ((hW.of_le (m := 1) (by exact_mod_cast le_top)).eventually (by simp)).mono fun z hz => hz.differentiableAt one_ne_zero
      rw [cauchy_integral_operator_local_agreement _ _ _ (ev.mono fun z hz => frechet_deriv_linear_map_expansion G hz (f z)),
        cauchy_integral_operator_finite_sum _ _ _ fun j => ContDiffAt.sum fun k _ => smul_contDiffAt (complex_directional_deriv_contDiff (hj j)) (cont_diff_comp_complex_linear (G.b k) (cont_diff_comp_complex_linear (G.a' j) h))]
      refine Finset.sum_congr rfl fun j _ => ?_
      refine (cauchy_integral_operator_squared_with_scalar G.b (fun _ => I) id local_pairing_log (hj j) (cont_diff_comp_complex_linear (G.a' j) h)).trans ?_
      simp only [a0, map_neg, smul_neg, Finset.sum_neg_distrib, neg_neg]
      rfl

end ideal_saturation_main_theorems.spectral_sl2_analytic
