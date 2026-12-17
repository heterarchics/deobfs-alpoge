import Proofs.smooth_chart_pullback

noncomputable section

open Filter Topology Complex
open scoped ContDiff

namespace ideal_saturation_main_theorems.spectral_sl2_analytic.no_good_approximation_exists
variable {n : ℕ}

section
variable {F : Type} [NormedAddCommGroup F] [NormedSpace ℂ F]
theorem decode_list_nat (L : E n →L[ℝ] F) (w : E n) : L w = ∑ k, (((w k).re : ℂ) • L (Pi.single k 1) + ((w k).im : ℂ) • L (Pi.single k I)) := by
  conv_lhs => rw [← Finset.univ_sum_single w, map_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [coe_smul, coe_smul, ← map_smul, ← map_smul, ← map_add, ← Pi.single_smul, ← Pi.single_smul, ← Pi.single_add]
  simp
theorem exp (L : E n →L[ℝ] F) (w : E n) :
    (1 / 2 : ℂ) • (L w + I • L (I • w)) = ∑ k, starRingEnd ℂ (w k) • (1 / 2 : ℂ) • (L (Pi.single k 1) + I • L (Pi.single k I)) := by
  rw [decode_list_nat L w, decode_list_nat L (I • w), Finset.smul_sum, ← Finset.sum_add_distrib, Finset.smul_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  have e : starRingEnd ℂ (w k) = (w k).re - (w k).im * I := Complex.ext (by simp) (by simp)
  rw [e, Pi.smul_apply, smul_eq_mul, I_mul_re, I_mul_im, ofReal_neg]
  match_scalars
  · ring
  · linear_combination ((w k).im / 2 : ℂ) * I_mul_I
theorem linear_map_preserves_reduction {f : E n → F} {y : E n} (h : DifferentiableAt ℝ f y) : DifferentiableAt ℂ f y ↔ ∀ w, fderiv ℝ f y (I • w) = I • fderiv ℝ f y w := by
  rw [differentiableAt_iff_restrictScalars ℝ h]
  generalize fderiv ℝ f y = L
  refine ⟨by rintro ⟨g, rfl⟩ w; exact g.map_smul I w, fun k => ⟨⟨⟨⟨L, L.map_add⟩, fun c w => ?_⟩, L.continuous⟩, rfl⟩⟩
  change L (c • w) = c • L w
  conv_lhs => rw [← re_add_im c, add_smul, mul_smul, coe_smul, coe_smul, map_add, map_smul, map_smul, k, ← coe_smul, ← coe_smul, ← mul_smul, ← add_smul, re_add_im]
theorem pair_of_fin2 (a b : F) : (1 / 2 : ℂ) • (a + I • b) = 0 ↔ b = I • a := by
  rw [smul_eq_zero_iff_right (by norm_num)]
  constructor
  · intro h
    rw [eq_neg_of_add_eq_zero_left h, smul_neg, smul_smul, I_mul_I, neg_smul, one_smul, neg_neg]
  · rintro rfl
    rw [smul_smul, I_mul_I, neg_smul, one_smul, add_neg_cancel]
theorem approximation_from_matrix_structure_homogeneous_approximation_4 {f : E n → F} {y : E n} (h : DifferentiableAt ℝ f y) : DifferentiableAt ℂ f y ↔ ∀ k, power_basis_from_adjoin k f y = 0 := by
  rw [linear_map_preserves_reduction h]
  refine ⟨fun a k => (pair_of_fin2 _ _).2 (by rw [← a, ← Pi.single_smul, smul_eq_mul, mul_one]), fun a w => (pair_of_fin2 _ _).1 ?_⟩
  rw [exp]
  exact Finset.sum_eq_zero fun k _ => (congrArg _ (a k)).trans (smul_zero _)
end
theorem anti_complex_linear (L : E n →L[ℝ] E n) (w : E n) : P_monotone_decreasing L w = (1 / 2 : ℂ) • (L w + I • L (I • w)) := by
  have : (1 / 2 : ℂ) = ((1 / 2 : ℝ) : ℂ) := by simp
  rw [this, coe_smul]
  rfl
theorem valuation_bound_polynomial_eval_matrix_transcendence {W : E n → E n} {y : E n} (h : DifferentiableAt ℝ W y) : (DifferentiableAt ℂ W y ↔ P_monotone_decreasing (fderiv ℝ W y) = 0) ∧
    (DifferentiableAt ℂ W y ↔ commutes_with_I (fderiv ℝ W y)) ∧ ∀ w, P_monotone_decreasing (fderiv ℝ W y) w = ∑ k, starRingEnd ℂ (w k) • power_basis_from_adjoin k W y :=
  ⟨(linear_map_preserves_reduction h).trans ⟨fun a => ContinuousLinearMap.ext fun w => (anti_complex_linear _ w).trans ((pair_of_fin2 _ _).2 (a w)), fun a w => (pair_of_fin2 _ _).1 ((anti_complex_linear _ w).symm.trans (by rw [a]; rfl))⟩,
    linear_map_preserves_reduction h, fun w => (anti_complex_linear _ w).trans (exp _ w)⟩
theorem main_result_6_2 (φ : E n → ℂ) (y : E n) : fderiv ℝ φ y = ∑ k, (primrec_list_int_get k φ y • eval_composed_with_w_is_zero k + power_basis_from_adjoin k φ y • conjugate_clm (eval_composed_with_w_is_zero k)) := by
  refine ContinuousLinearMap.ext fun w => ?_
  rw [decode_list_nat _ w, ContinuousLinearMap.sum_apply]
  refine Finset.sum_congr rfl fun k _ => ?_
  have e : starRingEnd ℂ (w k) = (w k).re - (w k).im * I := Complex.ext (by simp) (by simp)
  change _ = primrec_list_int_get k φ y * w k + power_basis_from_adjoin k φ y * starRingEnd ℂ (w k)
  rw [e]
  nth_rewrite 3 [← re_add_im (w k)]
  simp only [primrec_list_int_get, power_basis_from_adjoin, smul_eq_mul]
  linear_combination ((w k).im * fderiv ℝ φ y (Pi.single k I)) * I_mul_I

variable {V : Type} [NormedAddCommGroup V] [NormedSpace ℂ V] (G : clifford_module_structure n V)
def complexified_derivative_map : (E n →L[ℝ] V) →+ V := .mk' (fun T => ∑ j, G.a j ((1 / 2 : ℂ) • (T (Pi.single j 1) - I • T (Pi.single j I))) +
    ∑ j, G.b j ((1 / 2 : ℂ) • (T (Pi.single j 1) + I • T (Pi.single j I)))) fun T T' => by
  simp only [ContinuousLinearMap.add_apply, smul_add, smul_sub, map_add, map_sub, Finset.sum_add_distrib, Finset.sum_sub_distrib]
  abel
theorem polynomial_hom_add_variable (f : E n → V) (y : E n) : G.vec_val_eq_is_prop f y = complexified_derivative_map G (fderiv ℝ f y) := rfl
theorem singletons_iInf {ι : Type} [Fintype ι] {f : ι → E n → V} {y : E n} (h : ∀ i, ContDiffAt ℝ ∞ (f i) y) : G.vec_val_eq_is_prop (fun z => ∑ i, f i z) y = ∑ i, G.vec_val_eq_is_prop (f i) y := by
  rw [polynomial_hom_add_variable, fderiv_fun_sum fun i _ => (h i).differentiableAt (by simp), map_sum]
  rfl
theorem epsilon_closure (A : V →L[ℂ] V) {f : E n → V} {y : E n} (h : ContDiffAt ℝ ∞ f y) : ContDiffAt ℝ ∞ (fun z => A (f z)) y :=
  (A.restrictScalars ℝ).contDiff.contDiffAt.comp y h
theorem torus_section (g : sq_matrix n) (u : V) : G.L g u = ∑ p : Fin n × Fin n, (I * g p.1 p.2) • G.a p.1 (G.b p.2 u) := by
  simp [clifford_module_structure.L, Fintype.sum_prod_type, Finset.smul_sum, smul_smul]
theorem ac (ξ ζ : E n →L[ℝ] ℂ) (u : V) : G.e ξ (G.e ζ u) = -G.e ζ (G.e ξ u) := eq_neg_of_add_eq_zero_left (congrArg (· u) (G.e_anticommutation ξ ζ))
theorem e_operator_linear_combination (c : Fin n → ℂ) (u : V) : G.e (∑ j, c j • eval_composed_with_w_is_zero j) u = ∑ j, c j • G.a j u := by simp [clifford_module_structure.a]

variable [FiniteDimensional ℂ V] (dl : derivative_identities_axioms)
include dl
theorem eq_measurable (ξ : E n →L[ℝ] ℂ) {f : E n → V} {y : E n} (h : ContDiffAt ℝ ∞ f y) : G.vec_val_eq_is_prop (fun z => G.e ξ (f z)) y = -G.e ξ (G.vec_val_eq_is_prop f y) := by
  simpa only [ξ.fderiv] using ((dl n V G f y h).2.2.2.2.2.2.2.2.2.1 ξ ξ.contDiff.contDiffAt).2
theorem slice_u {φ : E n → ℂ} {f : E n → V} {y : E n} (a : ContDiffAt ℝ ∞ φ y) (h : ContDiffAt ℝ ∞ f y) :
    G.vec_val_eq_is_prop (fun z => φ z • f z) y = φ y • G.vec_val_eq_is_prop f y + G.e (fderiv ℝ φ y) (f y) := ((dl n V G f y h).2.2.2.2.2.2.2.2.2.1 φ a).1
theorem one_2 {g : sq_matrix n} {θ : E n → Fin n → ℂ} {y : E n} (a : ContDiffAt ℝ ∞ θ y)
    (b : ∀ j k, power_basis_from_adjoin k (fun z => θ z j) y = g j k ∧ primrec_list_int_get k (fun z => θ z j) y = primrec_list_int_get j (fun z => θ z k) y) {f : E n → V} (h : ContDiffAt ℝ ∞ f y) :
    G.vec_val_eq_is_prop (fun z => G.e (∑ j, θ z j • eval_composed_with_w_is_zero j) (f z)) y + G.e (∑ j, θ y j • eval_composed_with_w_is_zero j) (G.vec_val_eq_is_prop f y) = I • G.L g (f y) := by
  have a' := contDiffAt_pi.1 a
  simp only [e_operator_linear_combination]
  rw [singletons_iInf G (f := fun j z => θ z j • G.a j (f z)) fun j => (a' j).smul (epsilon_closure _ h), ← Finset.sum_add_distrib, torus_section, Finset.smul_sum, Fintype.sum_prod_type]
  have z : ∑ j, ∑ k, primrec_list_int_get k (fun z => θ z j) y • G.a k (G.a j (f y)) = 0 := by
    refine (smul_eq_zero_iff_right (two_ne_zero' ℂ)).1 ?_
    rw [two_smul]
    nth_rewrite 1 [Finset.sum_comm]
    simp only [← Finset.sum_add_distrib]
    exact Finset.sum_eq_zero fun j _ => Finset.sum_eq_zero fun k _ => by rw [(b j k).2, clifford_module_structure.a, clifford_module_structure.a, ac G (eval_composed_with_w_is_zero j), smul_neg, neg_add_cancel]
  rw [← zero_add (∑ j, ∑ k, _), ← z, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [slice_u G dl (a' j) (epsilon_closure _ h), clifford_module_structure.a, eq_measurable G dl _ h, main_result_6_2, smul_neg, neg_add_cancel_comm, map_sum, ContinuousLinearMap.sum_apply, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [map_add, map_smul, map_smul, ContinuousLinearMap.add_apply, ContinuousLinearMap.smul_apply, ContinuousLinearMap.smul_apply, (b j k).1, ac G (conjugate_clm _), smul_smul,
    ← mul_assoc, I_mul_I, neg_one_mul, neg_smul, smul_neg]
  rfl
theorem computable_binary_composition_computable_function_closure_5 {g : E n → sq_matrix n} {y : E n} (a : ∀ j k, ContDiffAt ℝ ∞ (fun z => g z j k) y) {f : E n → V} (h : ContDiffAt ℝ ∞ f y) : G.vec_val_eq_is_prop (fun z => G.L (g z) (f z)) y =
    G.L (g y) (G.vec_val_eq_is_prop f y) + ∑ p : Fin n × Fin n, G.e (fderiv ℝ (fun z => I * g z p.1 p.2) y) (G.a p.1 (G.b p.2 (f y))) := by
  simp only [torus_section]
  rw [singletons_iInf G (f := fun (p : Fin n × Fin n) z => (I * g z p.1 p.2) • G.a p.1 (G.b p.2 (f z))) fun p => (contDiffAt_const.mul (a p.1 p.2)).smul (epsilon_closure _ (epsilon_closure _ h)), ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun p _ => ?_
  rw [slice_u G dl (contDiffAt_const.mul (a p.1 p.2)) (epsilon_closure _ (epsilon_closure _ h)), clifford_module_structure.a, eq_measurable G dl _ (epsilon_closure _ h), clifford_module_structure.b, eq_measurable G dl _ h, map_neg, neg_neg]
theorem energy_functional (g : E n → sq_matrix n) (θ : E n → Fin n → ℂ) (y₀ : E n) (p : local_smooth_frame_condition g θ y₀) : ∀ᶠ y in 𝓝 y₀,
    (∀ j k, ContDiffAt ℝ ∞ (fun z => g z j k) y) ∧ ∀ f : E n → V, ContDiffAt ℝ ∞ f y →
      G.vec_val_eq_is_prop (fun z => G.e (∑ j, θ z j • eval_composed_with_w_is_zero j) (f z)) y + G.e (∑ j, θ y j • eval_composed_with_w_is_zero j) (G.vec_val_eq_is_prop f y) = I • G.L (g y) (f y) ∧
      G.vec_val_eq_is_prop (fun z => G.L (g z) (f z)) y = G.L (g y) (G.vec_val_eq_is_prop f y) := by
  filter_upwards [Eventually.eventually_nhds p] with y q
  obtain ⟨a, b⟩ := q.self_of_nhds
  have s : ∀ j k, ContDiffAt ℝ ∞ (fun z => g z j k) y := fun j k => by
    have d : ContDiffAt ℝ ∞ (fderiv ℝ fun z => θ z j) y := (contDiffAt_pi.1 a j).fderiv_right (by simp)
    exact (((d.clm_apply contDiffAt_const).add ((d.clm_apply contDiffAt_const).const_smul I)).const_smul (1 / 2 : ℂ)).congr_of_eventuallyEq
      (q.mono fun z h => (h.2 j k).1.symm)
  refine ⟨s, fun f h => ⟨one_2 G dl a b h, ?_⟩⟩
  have c0 : ∀ z, G.vec_val_eq_is_prop (fun _ => f y) z = 0 := fun z => by rw [polynomial_hom_add_variable, fderiv_fun_const, Pi.zero_apply, map_zero]
  have t := computable_binary_composition_computable_function_closure_5 G dl s (f := fun _ => f y) contDiffAt_const
  have sum_is_type_fn : ContDiffAt ℝ ∞ (fun z => G.e (∑ j, θ z j • eval_composed_with_w_is_zero j) (f y)) y := by
    simp only [e_operator_linear_combination]
    exact ContDiffAt.sum fun j _ => (contDiffAt_pi.1 a j).smul contDiffAt_const
  obtain ⟨d1, d2, d3, -⟩ := dl n V G _ y sum_is_type_fn
  have e : (fun z => G.L (g z) (f y)) =ᶠ[𝓝 y] fun z => -I • G.vec_val_eq_is_prop (fun z => G.e (∑ j, θ z j • eval_composed_with_w_is_zero j) (f y)) z := q.mono fun z u => by
    have := one_2 G dl u.1 u.2 (f := fun _ => f y) contDiffAt_const
    rw [c0, map_zero, add_zero] at this
    simp only [this, smul_smul, neg_mul, I_mul_I, neg_neg, one_smul]
  rw [polynomial_hom_add_variable, e.fderiv_eq, ← polynomial_hom_add_variable, slice_u G dl (φ := fun _ => -I) (f := G.vec_val_eq_is_prop _) contDiffAt_const (d1.add d2), d3, c0, fderiv_fun_const] at t
  simp only [smul_zero, Pi.zero_apply, map_zero, ContinuousLinearMap.zero_apply, zero_add] at t
  rw [computable_binary_composition_computable_function_closure_5 G dl s h, ← t, add_zero]

end ideal_saturation_main_theorems.spectral_sl2_analytic.no_good_approximation_exists
