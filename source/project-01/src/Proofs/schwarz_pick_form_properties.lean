import Proofs.fisher_metric_correction

set_option autoImplicit false
noncomputable section
open Filter Topology Complex
open Matrix hiding vec
open scoped ContDiff ComplexOrder

namespace ideal_saturation_main_theorems.spectral_sl2_analytic.zero_not_in_domain_I
variable {n N : ℕ}
theorem zeta_inner_product_additive (x u v : E N) : inner_product_def x (u + v) = inner_product_def x u + inner_product_def x v := dotProduct_add _ _ _
theorem smul_distance_invariant (x : E N) (a : ℂ) (u : E N) : inner_product_def x (a • u) = a * inner_product_def x u := dotProduct_smul _ _ _
theorem inner_conj_symm_2 (x y : E N) : star (inner_product_def x y) = inner_product_def y x := by simp [inner_product_def, dotProduct, mul_comm]
theorem inner_add_left_2 (x u v : E N) : inner_product_def (u + v) x = inner_product_def u x + inner_product_def v x := by rw [← inner_conj_symm_2, zeta_inner_product_additive, star_add, inner_conj_symm_2, inner_conj_symm_2]
theorem inner_smul_left_schwarz_form_and_metric_smoothness (x : E N) (a : ℂ) (u : E N) : inner_product_def (a • u) x = star a * inner_product_def u x := by rw [← inner_conj_symm_2, smul_distance_invariant, star_mul', inner_conj_symm_2]
theorem inner_self_pos {x : E N} (h : x ≠ 0) : 0 < inner_product_def x x := dotProduct_star_self_pos_iff.2 h
def tangent_space_structure (x₀ x u' : E N) : E N →ₗ[ℂ] ℂ where
  toFun u := inner_product_def u' u / inner_product_def x₀ x - inner_product_def x₀ u * inner_product_def u' x / inner_product_def x₀ x ^ 2
  map_add' u v := by rw [zeta_inner_product_additive, zeta_inner_product_additive]; ring
  map_smul' a u := by rw [smul_distance_invariant, smul_distance_invariant, RingHom.id_apply, smul_eq_mul]; ring
theorem schwarz_form_vanishes_at_x {x₀ x : E N} (h : inner_product_def x₀ x ≠ 0) (u' : E N) : tangent_space_structure x₀ x u' x = 0 := by
  show inner_product_def u' x / inner_product_def x₀ x - inner_product_def x₀ x * inner_product_def u' x / inner_product_def x₀ x ^ 2 = 0
  field_simp
  ring
theorem schwarz_form_linear_expand (x₀ x u' : E N) (D : E n →L[ℂ] E N) (w : E n) : tangent_space_structure x₀ x u' (D w) = ∑ j, w j * tangent_space_structure x₀ x u' (D (Pi.single j 1)) := by
  conv_lhs => rw [pi_eq_sum_univ' w]
  simp only [map_sum, map_smul, smul_eq_mul]
theorem schwarz_form_affine_shift {x₀ x : E N} (h : inner_product_def x₀ x ≠ 0) (u' : E N) (D : E n →L[ℂ] E N) (a : ℂ) (w : E n) :
    tangent_space_structure x₀ x u' (a • x + D w) = ∑ j, w j * tangent_space_structure x₀ x u' (D (Pi.single j 1)) := by
  rw [map_add, map_smul, schwarz_form_vanishes_at_x h, smul_zero, zero_add, schwarz_form_linear_expand]
theorem hermitian_symmetry_schwarz_form_and_metric_smoothness (x u u' : E N) : star (fisher_metric_coefficient x u u') = fisher_metric_coefficient x u' u := by
  simp only [fisher_metric_coefficient, star_sub, star_div₀, star_mul', star_pow, inner_conj_symm_2]
  ring
theorem hermitian_linear_expand (x v : E N) (D : E n →L[ℂ] E N) (u : E n) : fisher_metric_coefficient x v (D u) = ∑ l, fisher_metric_coefficient x v (D (Pi.single l 1)) * star (u l) := by
  rw [← hermitian_symmetry_schwarz_form_and_metric_smoothness, show fisher_metric_coefficient x (D u) v = _ from schwarz_form_linear_expand x x v D u, star_sum]
  exact Finset.sum_congr rfl fun l _ => (star_mul _ _).trans (congrArg (· * star (u l)) (hermitian_symmetry_schwarz_form_and_metric_smoothness x _ v))
theorem F_b_relation (p : E n → E N) (y w u : E n) : fisher_metric_coefficient (p y) (fderiv ℂ p y w) (fderiv ℂ p y u) = w ⬝ᵥ to_finsupp_monomial_lemmas p y *ᵥ star u :=
  (schwarz_form_linear_expand _ _ _ _ w).trans (Finset.sum_congr rfl fun j _ => congrArg (w j * ·) (hermitian_linear_expand (p y) _ _ u))
theorem inv_2 {s : ℂ} (s0 : s ≠ 0) {x : E N} (x0 : x ≠ 0) (u u' : E N) (a b : ℂ) : fisher_metric_coefficient (s • x) (s • u + a • x) (s • u' + b • x) = fisher_metric_coefficient x u u' := by
  have r := (inner_self_pos x0).ne'
  have t : star s ≠ 0 := star_ne_zero.2 s0
  simp only [fisher_metric_coefficient, zeta_inner_product_additive, inner_add_left_2, smul_distance_invariant, inner_smul_left_schwarz_form_and_metric_smoothness]
  generalize star s = s' at t
  field_simp
  ring
theorem to_nat_primrec {x u : E N} (x0 : x ≠ 0) (h : ∀ a : ℂ, a • x + u ≠ 0) : 0 < fisher_metric_coefficient x u u := by
  have r := inner_self_pos x0
  obtain ⟨a, z⟩ : ∃ a : ℂ, inner_product_def x (u + a • x) = 0 := ⟨-(inner_product_def x u / inner_product_def x x), by rw [zeta_inner_product_additive, smul_distance_invariant, neg_mul, div_mul_cancel₀ _ r.ne', add_neg_cancel]⟩
  have e := inv_2 one_ne_zero x0 u u a a
  rw [one_smul, one_smul] at e
  rw [← e, fisher_metric_coefficient, z, zero_mul, zero_div, sub_zero, div_eq_mul_inv]
  exact mul_pos (inner_self_pos ((add_comm _ _).trans_ne (h a))) (RCLike.inv_pos_of_pos r)
theorem value_group_invariant_under_reindexing {M : sq_matrix n} (h : M.det ≠ 0) (b w : E n) : b ᵥ* M⁻¹ = w ↔ b = w ᵥ* M :=
  ⟨fun e => by rw [← e, vecMul_vecMul, nonsing_inv_mul _ h.isUnit, vecMul_one], fun e => by rw [e, vecMul_vecMul, mul_nonsing_inv _ h.isUnit, vecMul_one]⟩

section
variable {𝕜 X : Type} [NontriviallyNormedField 𝕜] [NormedAlgebra 𝕜 ℂ] [NormedAddCommGroup X] [NormedSpace 𝕜 X] {k : WithTop ℕ∞} {y : X} {M : X → sq_matrix n}
theorem det_contdiff (h : ∀ i j, ContDiffAt 𝕜 k (M · i j) y) : ContDiffAt 𝕜 k (fun z => (M z).det) y := by
  simp only [det_apply']
  exact ContDiffAt.sum fun σ _ => contDiffAt_const.mul (contDiffAt_prod fun i _ => h _ _)
theorem inverse_matrix_contdiff (h : ∀ i j, ContDiffAt 𝕜 k (M · i j) y) (d : (M y).det ≠ 0) {b : X → E n} (hb : ∀ i, ContDiffAt 𝕜 k (b · i) y) (j : Fin n) :
    ContDiffAt 𝕜 k (fun z => (b z ᵥ* (M z)⁻¹) j) y := by
  show ContDiffAt 𝕜 k (fun z => ∑ i, b z i * (M z)⁻¹ i j) y
  refine ContDiffAt.sum fun i _ => (hb i).mul ?_
  simp only [Matrix.inv_def, Ring.inverse_eq_inv', Matrix.smul_apply, smul_eq_mul, adjugate_apply]
  refine ((det_contdiff h).inv d).mul (det_contdiff fun i' j' => ?_)
  simp only [updateRow_apply]
  split_ifs
  · exact contDiffAt_const
  · exact h _ _
theorem schwarz_form_contdiff {x₀ x u u' : X → E N} (h : ∀ a ∈ [x₀, u'], ∀ b ∈ [x, u], ContDiffAt 𝕜 k (fun z => inner_product_def (a z) (b z)) y) (r : inner_product_def (x₀ y) (x y) ≠ 0) :
    ContDiffAt 𝕜 k (fun z => tangent_space_structure (x₀ z) (x z) (u' z) (u z)) y := by
  have a := (h x₀ (by simp) x (by simp)).inv r
  have e : (fun z => tangent_space_structure (x₀ z) (x z) (u' z) (u z)) = fun z => inner_product_def (u' z) (u z) * (inner_product_def (x₀ z) (x z))⁻¹ - inner_product_def (x₀ z) (u z) * inner_product_def (u' z) (x z) * (inner_product_def (x₀ z) (x z))⁻¹ ^ 2 :=
    funext fun z => by rw [inv_pow, ← div_eq_mul_inv, ← div_eq_mul_inv]; rfl
  rw [e]
  exact ((h u' (by simp) u (by simp)).mul a).sub (((h x₀ (by simp) u (by simp)).mul (h u' (by simp) x (by simp))).mul (a.pow 2))
end

variable {p Y f g : E n → E N} {y : E n}
theorem inner_composition_contdiff (hf : ContDiffAt ℝ ∞ f y) (hg : ContDiffAt ℝ ∞ g y) : ContDiffAt ℝ ∞ (fun z => inner_product_def (f z) (g z)) y :=
  ContDiffAt.sum (s := Finset.univ) (f := fun i z => conjCLE (f z i) * g z i) fun i _ =>
    (conjCLE.contDiff.contDiffAt.comp y (contDiffAt_pi.1 hf i)).mul (contDiffAt_pi.1 hg i)
theorem inner_analytic_contdiff (x : E N) (hg : AnalyticAt ℂ g y) : ContDiffAt ℂ ω (fun z => inner_product_def x (g z)) y :=
  ContDiffAt.sum (s := Finset.univ) (f := fun i z => star (x i) * g z i) fun i _ => contDiffAt_const.mul (contDiffAt_pi.1 hg.contDiffAt i)
theorem analytic_at_implies_smooth (h : AnalyticAt ℂ f y) : ContDiffAt ℝ ∞ f y := h.contDiffAt.restrict_scalars ℝ
theorem analytic_at_component (h : AnalyticAt ℂ p y) (j : Fin n) : AnalyticAt ℂ (primrec_encode_pair_iff p · j) y :=
  ((ContinuousLinearMap.apply ℂ (E N) (Pi.single j 1 : E n)).analyticAt _).comp h.fderiv
theorem smooth_division_product (hp : AnalyticAt ℂ p y) (p0 : p y ≠ 0) (hf : ContDiffAt ℝ ∞ f y) (l : Fin n) : ContDiffAt ℝ ∞ (fun z => fisher_metric_coefficient (p z) (f z) (primrec_encode_pair_iff p z l)) y := by
  have a := analytic_at_implies_smooth hp
  have b := analytic_at_implies_smooth (analytic_at_component hp l)
  refine schwarz_form_contdiff (x₀ := p) (x := p) (u := f) (u' := (primrec_encode_pair_iff p · l)) ?_ (inner_self_pos p0).ne'
  simp only [List.forall_mem_cons, List.not_mem_nil, false_imp_iff, implies_true, and_true]
  exact ⟨⟨inner_composition_contdiff a a, inner_composition_contdiff a hf⟩, inner_composition_contdiff b a, inner_composition_contdiff b hf⟩
theorem analytic_division_smooth (hp : AnalyticAt ℂ p y) (p0 : p y ≠ 0) (hf : AnalyticAt ℂ f y) (u' : E N) : ContDiffAt ℂ ω (fun z => tangent_space_structure (p y) (p z) u' (f z)) y := by
  refine schwarz_form_contdiff (x₀ := fun _ => p y) (x := p) (u := f) (u' := fun _ => u') ?_ (inner_self_pos p0).ne'
  simp only [List.forall_mem_cons, List.not_mem_nil, false_imp_iff, implies_true, and_true]
  exact ⟨⟨inner_analytic_contdiff _ hp, inner_analytic_contdiff _ hf⟩, inner_analytic_contdiff _ hp, inner_analytic_contdiff _ hf⟩
theorem product_rule_fderiv (hf : AnalyticAt ℂ f y) (hg : AnalyticAt ℂ g y) : ∃ L : E n →L[ℝ] ℂ, HasFDerivAt (fun z => inner_product_def (f z) (g z)) L y ∧
    ∀ v, L v = inner_product_def (fderiv ℂ f y v) (g y) + inner_product_def (f y) (fderiv ℂ g y v) := by
  have a := hasFDerivAt_pi'.1 (hf.differentiableAt.hasFDerivAt.restrictScalars ℝ)
  have b := hasFDerivAt_pi'.1 (hg.differentiableAt.hasFDerivAt.restrictScalars ℝ)
  refine ⟨_, HasFDerivAt.fun_sum (u := Finset.univ) fun i _ => (conjCLE.hasFDerivAt.comp y (a i)).fun_mul (b i), fun v => ?_⟩
  rw [_root_.sum_apply, inner_product_def, inner_product_def, dotProduct, dotProduct, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  show star (f y i) * fderiv ℂ g y v i + g y i * star (fderiv ℂ f y v i) = star (fderiv ℂ f y v i) * g y i + star (f y i) * fderiv ℂ g y v i
  ring
theorem quotient_rule_components (hp : AnalyticAt ℂ p y) (p0 : p y ≠ 0) (hg : AnalyticAt ℂ g y) (l : Fin n) :
    power_basis_from_adjoin l (fun z => inner_product_def (p z) (g z) / inner_product_def (p z) (p z)) y = fisher_metric_coefficient (p y) (g y) (primrec_encode_pair_iff p y l) ∧
    primrec_list_int_get l (fun z => inner_product_def (p z) (g z) / inner_product_def (p z) (p z)) y = inner_product_def (p y) (primrec_encode_pair_iff g y l) / inner_product_def (p y) (p y) - inner_product_def (p y) (g y) * inner_product_def (p y) (primrec_encode_pair_iff p y l) / inner_product_def (p y) (p y) ^ 2 := by
  have r := (inner_self_pos p0).ne'
  obtain ⟨A, hA, eA⟩ := product_rule_fderiv hp hg
  obtain ⟨R, hR, modular_e6⟩ := product_rule_fderiv hp hp
  have h := (hA.fun_mul ((hasDerivAt_inv r).comp_hasFDerivAt y hR)).fderiv
  have e : ∀ v, fderiv ℝ (fun z => inner_product_def (p z) (g z) / inner_product_def (p z) (p z)) y v = inner_product_def (p y) (g y) * (-(inner_product_def (p y) (p y) ^ 2)⁻¹ * R v) + (inner_product_def (p y) (p y))⁻¹ * A v := fun v => by
    simp only [div_eq_mul_inv]
    exact congrArg (· v) h
  have s : (Pi.single l I : E n) = I • (Pi.single l 1 : E n) := funext fun i => by simp [Pi.single_apply]
  have e1 := e (Pi.single l 1)
  have e2 := e (Pi.single l I)
  rw [eA, modular_e6] at e1 e2
  conv_rhs at e2 => rw [s, map_smul, map_smul, inner_smul_left_schwarz_form_and_metric_smoothness, inner_smul_left_schwarz_form_and_metric_smoothness, smul_distance_invariant, smul_distance_invariant, show star I = -I from conj_I]
  constructor
  · refine (congrArg₂ (fun a b : ℂ => 1 / 2 * (a + I * b)) e1 e2).trans ?_
    simp only [fisher_metric_coefficient, primrec_encode_pair_iff]
    linear_combination (inner_product_def (p y) (g y) * (inner_product_def (p y) (p y) ^ 2)⁻¹ * (inner_product_def (fderiv ℂ p y (Pi.single l 1)) (p y) - inner_product_def (p y) (fderiv ℂ p y (Pi.single l 1))) +
      (inner_product_def (p y) (p y))⁻¹ * (inner_product_def (p y) (fderiv ℂ g y (Pi.single l 1)) - inner_product_def (fderiv ℂ p y (Pi.single l 1)) (g y))) / 2 * I_mul_I
  · refine (congrArg₂ (fun a b : ℂ => 1 / 2 * (a - I * b)) e1 e2).trans ?_
    simp only [primrec_encode_pair_iff]
    linear_combination -(inner_product_def (p y) (g y) * (inner_product_def (p y) (p y) ^ 2)⁻¹ * (inner_product_def (fderiv ℂ p y (Pi.single l 1)) (p y) - inner_product_def (p y) (fderiv ℂ p y (Pi.single l 1))) +
      (inner_product_def (p y) (p y))⁻¹ * (inner_product_def (p y) (fderiv ℂ g y (Pi.single l 1)) - inner_product_def (fderiv ℂ p y (Pi.single l 1)) (g y))) / 2 * I_mul_I
theorem exponent_phase (hp : AnalyticAt ℂ p y) (j k : Fin n) : primrec_encode_pair_iff (primrec_encode_pair_iff p · j) y k = primrec_encode_pair_iff (primrec_encode_pair_iff p · k) y j := by
  have e : ∀ j k : Fin n, primrec_encode_pair_iff (primrec_encode_pair_iff p · j) y k = fderiv ℂ (fderiv ℂ p) y (Pi.single k 1) (Pi.single j 1) := fun j k =>
    congrArg (· (Pi.single k 1)) ((ContinuousLinearMap.apply ℂ (E N) (Pi.single j 1 : E n)).hasFDerivAt.comp y hp.fderiv.differentiableAt.hasFDerivAt).fderiv
  rw [e, e]
  exact hp.contDiffAt.isSymmSndFDerivAt_of_omega _ _

variable (h : nondegenerate_analytic_point p y)
include h
theorem nz : p y ≠ 0 := fun z => one_ne_zero (h.2 1 0 (by rw [z, smul_zero, map_zero, add_zero])).1
theorem pderiv_lift_coeff : (to_finsupp_monomial_lemmas p y).PosDef := by
  refine posDef_iff_dotProduct_mulVec.2 ⟨Matrix.ext fun i j => hermitian_symmetry_schwarz_form_and_metric_smoothness _ _ _, fun w kronecker_delta_index => ?_⟩
  have := to_nat_primrec (nz h) (u := fderiv ℂ p y (star w)) fun a z => kronecker_delta_index (star_eq_zero.1 (h.2 a _ z).2)
  rwa [F_b_relation, star_star] at this
theorem pullback_section : (to_finsupp_monomial_lemmas p y).det ≠ 0 := ((isUnit_iff_isUnit_det _).1 (pderiv_lift_coeff h).isUnit).ne_zero
theorem metric_entries_smooth (i j : Fin n) : ContDiffAt ℝ ∞ (to_finsupp_monomial_lemmas p · i j) y := smooth_division_product h.1 (nz h) (analytic_at_implies_smooth (analytic_at_component h.1 i)) j
theorem ev : ∀ᶠ z in 𝓝 y, nondegenerate_analytic_point p z := by
  filter_upwards [h.1.eventually_analyticAt, h.1.continuousAt.eventually_ne (nz h), (det_contdiff (metric_entries_smooth h)).continuousAt.eventually_ne (pullback_section h)] with z a b c
  refine ⟨a, fun t w e => ?_⟩
  have : (0 : E n) = w ᵥ* to_finsupp_monomial_lemmas p z := funext fun l => (map_zero _).symm.trans ((congrArg (tangent_space_structure (p z) (p z) (primrec_encode_pair_iff p z l)) e).symm.trans (schwarz_form_affine_shift (inner_self_pos b).ne' _ _ t w))
  have kronecker_delta_index : w = 0 := ((value_group_invariant_under_reindexing c 0 w).2 this).symm.trans (zero_vecMul _)
  rw [kronecker_delta_index, map_zero, add_zero] at e
  exact ⟨(smul_eq_zero.1 e).resolve_right b, kronecker_delta_index⟩
theorem perm_from_sum_elim (Y : E n → E N) (w : E n) : correction_direction p Y y = w ↔ ∀ u, fisher_metric_coefficient (p y) (Y y - fderiv ℂ p y w) (fderiv ℂ p y u) = 0 := by
  have e : ∀ l, fisher_metric_coefficient (p y) (Y y - fderiv ℂ p y w) (primrec_encode_pair_iff p y l) = fisher_metric_coefficient (p y) (Y y) (primrec_encode_pair_iff p y l) - (w ᵥ* to_finsupp_monomial_lemmas p y) l := fun l =>
    (map_sub (tangent_space_structure (p y) (p y) (primrec_encode_pair_iff p y l)) _ _).trans (congrArg (fisher_metric_coefficient (p y) (Y y) (primrec_encode_pair_iff p y l) - ·) (schwarz_form_linear_expand _ _ _ _ w))
  refine (value_group_invariant_under_reindexing (pullback_section h) _ w).trans ⟨fun a u => ?_, fun a => funext fun l => sub_eq_zero.1 ((e l).symm.trans (a _))⟩
  rw [hermitian_linear_expand]
  exact Finset.sum_eq_zero fun l _ => mul_eq_zero_of_left ((e l).trans (sub_eq_zero.2 (congrFun a l))) _
theorem analytic_orthogonal_complement (hY : AnalyticAt ℂ Y y) (t : ∀ᶠ z in 𝓝 y, ∃ (a : ℂ) (u : E n), Y z = a • p z + fderiv ℂ p z u) : AnalyticAt ℂ (correction_direction p Y) y := by
  let M : E n → sq_matrix n := fun z => Matrix.of fun j l => tangent_space_structure (p y) (p z) (primrec_encode_pair_iff p y l) (primrec_encode_pair_iff p z j)
  have hM : ∀ i j, ContDiffAt ℂ ω (M · i j) y := fun i j => analytic_division_smooth h.1 (nz h) (analytic_at_component h.1 i) _
  have d : (M y).det ≠ 0 := pullback_section h
  have a : ContDiffAt ℂ ω (fun z => (fun l => tangent_space_structure (p y) (p z) (primrec_encode_pair_iff p y l) (Y z)) ᵥ* (M z)⁻¹) y :=
    contDiffAt_pi.2 (inverse_matrix_contdiff hM d (b := fun z l => tangent_space_structure (p y) (p z) (primrec_encode_pair_iff p y l) (Y z)) fun l => analytic_division_smooth h.1 (nz h) hY _)
  refine a.analyticAt.congr ?_
  filter_upwards [t, ev h, (det_contdiff hM).continuousAt.eventually_ne d, (inner_analytic_contdiff (p y) h.1).continuousAt.eventually_ne (inner_self_pos (nz h)).ne'] with z ⟨c, u, e⟩ i d r
  refine ((value_group_invariant_under_reindexing d _ u).2 (funext fun l => ?_)).trans ((value_group_invariant_under_reindexing (pullback_section i) _ u).2 (funext fun l => ?_)).symm
  · rw [e]
    exact schwarz_form_affine_shift r _ _ c u
  · rw [e]
    exact schwarz_form_affine_shift (inner_self_pos (nz i)).ne' _ _ c u
theorem sqrt_eight_lambda_eta (p' Y' : E n → E N) (τ : E n → E n) (s : E n → ℂ) (a : ℂ) (h' : nondegenerate_analytic_point p' (τ y)) (hτ : AnalyticAt ℂ τ y) (hs : AnalyticAt ℂ s y)
    (e : ∀ᶠ z in 𝓝 y, p' (τ z) = s z • p z) : to_finsupp_monomial_lemmas p y = pull (fderiv ℝ τ y) (to_finsupp_monomial_lemmas p' (τ y)) ∧
      (Y' (τ y) = s y • Y y + a • p y → correction_direction p' Y' (τ y) = fderiv ℝ τ y (correction_direction p Y y)) := by
  have e0 := e.self_of_nhds
  have s0 : s y ≠ 0 := fun z => nz h' (by rw [e0, z, zero_smul])
  have d1 := h'.1.differentiableAt.hasFDerivAt.comp y hτ.differentiableAt.hasFDerivAt
  have d2 := hs.differentiableAt.hasFDerivAt.fun_smul h.1.differentiableAt.hasFDerivAt
  have d : ∀ w, fderiv ℂ p' (τ y) (fderiv ℂ τ y w) = s y • fderiv ℂ p y w + fderiv ℂ s y w • p y := fun w =>
    congrArg (· w) (d1.unique (d2.congr_of_eventuallyEq e))
  rw [(hτ.differentiableAt.hasFDerivAt.restrictScalars ℝ).fderiv]
  refine ⟨Matrix.ext fun j l => ?_, fun mv_polynomial_split_var_equiv => (perm_from_sum_elim h' Y' (fderiv ℂ τ y (correction_direction p Y y))).2 fun u => ?_⟩
  · have := F_b_relation p' (τ y) (fderiv ℂ τ y (Pi.single j 1)) (fderiv ℂ τ y (Pi.single l 1))
    rw [d, d, e0, inv_2 s0 (nz h)] at this
    rw [pull, Matrix.mul_assoc]
    exact this
  · have i : Function.Injective (fderiv ℂ τ y : E n →ₗ[ℂ] E n) := (injective_iff_map_eq_zero _).2 fun w z => by
      have := d w
      rw [show fderiv ℂ τ y w = 0 from z, map_zero, ← map_smul, add_comm] at this
      exact (smul_eq_zero.1 (h.2 _ _ this.symm).2).resolve_left s0
    obtain ⟨u, rfl⟩ : ∃ v, fderiv ℂ τ y v = u := LinearMap.surjective_of_injective i u
    rw [d, d, e0, mv_polynomial_split_var_equiv, add_sub_add_comm, ← smul_sub, ← sub_smul, inv_2 s0 (nz h)]
    exact (perm_from_sum_elim h Y _).1 rfl u
end ideal_saturation_main_theorems.spectral_sl2_analytic.zero_not_in_domain_I

namespace ideal_saturation_main_theorems.spectral_sl2_analytic
open zero_not_in_domain_I
theorem main_result_spectral_sl2_analytic : local_frame_properties := by
  intro n N p Y y h
  refine ⟨zero_not_in_domain_I.ev h, pderiv_lift_coeff h, (zero_not_in_domain_I.ev h).mono fun z i => ⟨contDiffAt_pi.2 fun j => ?_, fun j k => ⟨(quotient_rule_components i.1 (nz i) (analytic_at_component i.1 j) k).1, ?_⟩⟩, fun w => congrArg re (F_b_relation p y w w).symm, perm_from_sum_elim h Y,
    fun hY => contDiffAt_pi.2 (inverse_matrix_contdiff (metric_entries_smooth h) (pullback_section h) (b := fun z l => fisher_metric_coefficient (p z) (Y z) (primrec_encode_pair_iff p z l)) (smooth_division_product h.1 (nz h) hY)),
    fun hY => ⟨fun l => (quotient_rule_components h.1 (nz h) hY l).1.trans (congrFun ((value_group_invariant_under_reindexing (pullback_section h) _ _).1 (rfl : correction_direction p Y y = _)) l), analytic_orthogonal_complement h hY⟩, zero_not_in_domain_I.sqrt_eight_lambda_eta h⟩
  · simp only [energy_functional, div_eq_mul_inv]
    exact (inner_composition_contdiff (analytic_at_implies_smooth i.1) (analytic_at_implies_smooth (analytic_at_component i.1 j))).mul ((inner_composition_contdiff (analytic_at_implies_smooth i.1) (analytic_at_implies_smooth i.1)).inv (inner_self_pos (nz i)).ne')
  · refine (quotient_rule_components i.1 (nz i) (analytic_at_component i.1 j) k).2.trans (Eq.trans ?_ (quotient_rule_components i.1 (nz i) (analytic_at_component i.1 k) j).2.symm)
    rw [exponent_phase i.1 j k, mul_comm]
end ideal_saturation_main_theorems.spectral_sl2_analytic
