import Proofs.fisher_metric_correction
import Proofs.complex_differentiability_chart
set_option autoImplicit false

noncomputable section
open MvPolynomial Filter Topology
open scoped ContDiff
open derivation_frame_existence derivation_frame_existence.spectral_sl2_analytic
namespace ideal_saturation_main_theorems.spectral_sl2_analytic
namespace valuation_integrality_bounds
variable {n N d : ℕ} {J : Type} {G ξ : J → hermitian_complex_structure N}
theorem map_ne_zero_2 {p : E n → E N} {y : E n} (h : nondegenerate_analytic_point p y) : p y ≠ 0 := fun z => one_ne_zero (h.2 1 0 (by rw [z, smul_zero, map_zero, add_zero])).1
theorem perm_from_sum_elim (fl : local_frame_properties) {p : E n → E N} {y : E n} (h : nondegenerate_analytic_point p y) (Y Y' : E n → E N) (a b : ℂ) (u : E n) (e : Y' y = b • Y y + a • p y + fderiv ℂ p y u) :
    correction_direction p Y' y = b • correction_direction p Y y + u := by
  refine ((fl n N p Y' y h).2.2.2.2.1 _).2 fun v => ?_
  have k : Y' y - fderiv ℂ p y (b • correction_direction p Y y + u) = b • (Y y - fderiv ℂ p y (correction_direction p Y y)) + a • p y := by
    rw [e, map_add, map_smul, smul_sub]
    abel
  rw [k]
  exact (computable_binary_composition_computable_function_closure_5 (map_ne_zero_2 h) _ _ a b).trans (mul_eq_zero_of_right _ (((fl n N p Y y h).2.2.2.2.1 _).1 rfl v))
theorem homogeneous_bilinear_scalar_pullout (x u v : E N) (j : J) : polynomial_evaluation_pairing G x (u - v) j = polynomial_evaluation_pairing G x u j - polynomial_evaluation_pairing G x v j := by
  simp only [polynomial_evaluation_pairing, Pi.sub_apply, mul_sub, Finset.sum_sub_distrib]
variable {Z : compact_riemannian_manifold_data n} {ε : Z.M → sq_matrix N} {w : Z.M → E n} {f : Z.M → ℂ} {c c' : refined_local_solution_data n Z.M} {p p' : E n → E N} {m : Z.M} {v v' : E N}
variable (G ξ w f c p) in
def T (y : E n) (v : E N) : Prop := (∀ j, polynomial_evaluation_pairing G (p y) v j = eval (p y) (ξ j)) ∧ inner_product_def (p y) v = f (c.symm y) * inner_product_def (p y) (p y) ∧ correction_direction p (fun _ => v) y = pullback_vector_field w c y
theorem T_uniqueness (fl : local_frame_properties) (h : sieve_parameter_conditions G ε c p m) (t : T G ξ w f c p (c m) v) (t' : T G ξ w f c p (c m) v') : v = v' := by
  obtain ⟨i, -, -, k⟩ := h.2.self_of_nhds
  obtain ⟨a, u, e⟩ := (k (v - v')).1 (_root_.funext fun j => (homogeneous_bilinear_scalar_pullout _ _ _ j).trans (sub_eq_zero.2 ((t.1 j).trans (t'.1 j).symm)))
  have s := perm_from_sum_elim fl i (fun _ => v') (fun _ => v) a 1 u (by rw [one_smul, add_assoc, ← e, add_sub_cancel])
  rw [t.2.2, t'.2.2, one_smul, left_eq_add] at s
  rw [s, map_zero, add_zero] at e
  have q : a * inner_product_def (p (c m)) (p (c m)) = 0 := (dotProduct_smul a _ _).symm.trans ((congrArg (inner_product_def (p (c m))) e.symm).trans
    ((dotProduct_sub _ _ _).trans (sub_eq_zero.2 (t.2.1.trans t'.2.1.symm))))
  rwa [(mul_eq_zero.1 q).resolve_right (nz (map_ne_zero_2 i)), zero_smul, sub_eq_zero] at e
theorem loc_scale (hG : ∀ j, (G j).IsHomogeneous d) (hξ : ∀ j, (ξ j).IsHomogeneous d) {x : E N} (a : ℂ) (h : ∀ j, polynomial_evaluation_pairing G x v j = eval x (ξ j)) (j : J) :
    polynomial_evaluation_pairing G (a • x) (a • v) j = eval (a • x) (ξ j) := (euler_formula_homogeneous (hG j) a x v).trans ((congrArg _ (h j)).trans (hom (hξ j) a x).symm)
theorem ultrafilter_limit_property_via_transfer (fl : local_frame_properties) (pt : chart_transition_homogeneous) (hG : ∀ j, (G j).IsHomogeneous d) (hξ : ∀ j, (ξ j).IsHomogeneous d) (hc : complex_differentiable_chart c) (h : sieve_parameter_conditions G ε c p m) (h' : sieve_parameter_conditions G ε c' p' m)
    (t : T G ξ w f c p (c m) v) : ∃ s : ℂ, p' (c' m) = s • p (c m) ∧ T G ξ w f c' p' (c' m) (s • v) := by
  obtain ⟨-, pt_second_component, s, as, hs⟩ := (pt n N d J Z.M G ε c c' p p' m).2 ((pt n N d J Z.M G ε c c' p p' m).1 h).1 ((pt n N d J Z.M G ε c' c p' p m).1 h').1
  have e : (c' ∘ c.symm) (c m) = c' m := congrArg c' (c.left_inv h.1)
  have q : p' (c' m) = s (c m) • p (c m) := (congrArg p' e).symm.trans hs.self_of_nhds.2
  have k := ((fl n N p (fun _ => v) (c m) h.2.self_of_nhds.1).2.2.2.2.2.2.2 p' (fun _ => s (c m) • v) (c' ∘ c.symm) s 0
    ((congrArg (nondegenerate_analytic_point p') e).mpr h'.2.self_of_nhds.1) pt_second_component as (hs.mono fun _ k => k.2)).2 (by rw [zero_smul, add_zero])
  refine ⟨s (c m), q, ?_, ?_, ?_⟩
  · rw [q]
    exact loc_scale hG hξ _ t.1
  · have := t.2.1
    rw [c.left_inv h.1] at this
    rw [q, c'.left_inv h'.1]
    exact (scale_gl_by_unit _ _ _).trans ((congrArg _ this).trans ((mul_left_comm _ _ _).trans (congrArg _ (scale_gl_by_unit _ _ _).symm)))
  · rw [e, t.2.2] at k
    rw [k]
    simp only [pullback_vector_field, continuous_linear_map, sqrt_eight_lambda_eta, c.left_inv h.1, c'.left_inv h'.1]
    exact parametrized_family_existence _ c c' (mem_chart_source _ m) h.1 (hc m m ⟨h.1, mem_chart_source _ m⟩).2 pt_second_component.differentiableAt _
theorem implies_loc (and_of_pred : meromorphic_implies_analytic_spectral_sl2_analytic_2) (fl : local_frame_properties) {μ : Z.M → E n →L[ℝ] E n} (pr : projection_structure_step_filtration_projection d G Z ε) (term_inv : homogeneous_ideal_vanishing_condition d G ξ ε μ) (hc : complex_differentiable_chart c) (h : sieve_parameter_conditions G ε c p m)
    (hw : ∀ x ∈ c.source, schanuel_constants μ c (pullback_vector_field w c) x ∧ ContDiffAt ℝ ∞ (f ∘ c.symm) (c x) ∧ ∀ l, power_basis_from_adjoin l (f ∘ c.symm) (c x) = ∑ j, pullback_vector_field w c (c x) j * pull_map Z.g c (c x) j l) :
    ∃ V, AnalyticAt ℂ V (c m) ∧ ∀ᶠ y in 𝓝 (c m), T G ξ w f c p y (V y) := by
  obtain ⟨Y, L⟩ := term_inv.2.1 c p m hc h
  obtain ⟨H, hH⟩ : ∃ H, H = -correction_direction p Y - pullback_vector_field w c := ⟨_, rfl⟩
  have aH : AnalyticAt ℂ H (c m) := and_of_pred n _ H _ (((term_inv.2.2 c p Y m L).2.2.and (hw m h.1).1.2.2).mono fun y k => hH ▸
    complex_diff_of_difference (k.1.1.differentiableAt (by simp)) (k.2.1.differentiableAt (by simp)) fun u =>
      smul_right_injective (E n) (by norm_num : (1 / 2 : ℝ) ≠ 0) (DFunLike.congr_fun (k.1.2.symm.trans k.2.2) u))
  have ap := h.2.self_of_nhds.1.1
  obtain ⟨W, hW⟩ : ∃ W : E n → E N, W = Y + fun z => fderiv ℂ p z (H z) := ⟨_, rfl⟩
  have scaled_height : AnalyticAt ℂ W (c m) := hW ▸ L.2.2.1.add (primrec_fst_of_tuple ap aH)
  have h_finset_exists : ∀ y, W y = Y y + fderiv ℂ p y (H y) := congrFun hW
  have d_n_times_sum_squared_plus_one : ∀ y, H y = -correction_direction p Y y - pullback_vector_field w c y := congrFun hH
  have analytic_at_cm : AnalyticAt ℂ ((fun z => inner_product_def (p z) (W z) / inner_product_def (p z) (p z)) + f ∘ c.symm) (c m) := and_of_pred n _ _ _ (by
    filter_upwards [h.2, scaled_height.eventually_analyticAt, c.open_target.mem_nhds (c.map_source h.1), pr.metric c p m hc h] with y i a o g
    obtain ⟨-, s, q⟩ := hw _ (c.map_target o)
    rw [c.right_inv o] at s q
    refine complex_diff_of_sum (isomorphic_extension_criterion i.1.1 a (map_ne_zero_2 i.1)) (s.differentiableAt (by simp)) fun l => (smul_eq_zero_iff_right (by norm_num : (1 / 2 : ℂ) ≠ 0)).1 ((smul_add _ _ _).trans ?_)
    refine (congrArg₂ (· + ·) (((fl n N p W y i.1).2.2.2.2.2.2.1 a).1 l) (q l)).trans ?_
    rw [perm_from_sum_elim fl i.1 Y W 0 1 (H y) (by rw [h_finset_exists, one_smul, zero_smul, add_zero]), g, d_n_times_sum_squared_plus_one, ← Finset.sum_add_distrib]
    refine Finset.sum_eq_zero fun j _ => ?_
    simp only [one_smul, Pi.add_apply, Pi.sub_apply, Pi.neg_apply]
    ring)
  refine ⟨_, (analytic_at_cm.smul ap).sub scaled_height, ?_⟩
  filter_upwards [h.2, L.2.2.2] with y i k
  obtain ⟨a, ha⟩ : ∃ a, a = inner_product_def (p y) (W y) / inner_product_def (p y) (p y) + f (c.symm y) := ⟨_, rfl⟩
  refine (congrArg (fun a : ℂ => T G ξ w f c p y (a • p y - W y)) ha).mp ⟨fun j => ?_, ?_, ?_⟩
  · rw [show a • p y - W y = a • p y + fderiv ℂ p y (-H y) - Y y by rw [h_finset_exists, map_neg]; abel, homogeneous_bilinear_scalar_pullout, (i.2.2.2 _).2 ⟨_, _, rfl⟩, Pi.zero_apply]
    linear_combination -k j
  · have z : inner_product_def (p y) (p y) ≠ 0 := nz (map_ne_zero_2 i.1)
    have : inner_product_def (p y) (a • p y - W y) = a * inner_product_def (p y) (p y) - inner_product_def (p y) (W y) := (dotProduct_sub _ _ _).trans (congrArg (· - _) (dotProduct_smul a _ _))
    rw [this, ha, add_mul, div_mul_cancel₀ _ z, add_sub_cancel_left]
  · rw [perm_from_sum_elim fl i.1 Y _ a (-1) (-H y) (show a • p y - W y = _ by rw [h_finset_exists, map_neg, neg_one_smul]; abel), d_n_times_sum_squared_plus_one, neg_one_smul]
    abel
variable (G ξ ε w f) in
def S (x v : E N) : Prop := ∃ (c : refined_local_solution_data n Z.M) (p : E n → E N) (m : Z.M) (a : ℂ) (u : E N), a ≠ 0 ∧ complex_differentiable_chart c ∧ sieve_parameter_conditions G ε c p m ∧ x = a • p (c m) ∧ v = a • u ∧ T G ξ w f c p (c m) u
theorem S.T_uniqueness (fl : local_frame_properties) (pt : chart_transition_homogeneous) (pr : projection_structure_step_filtration_projection d G Z ε) (hξ : ∀ j, (ξ j).IsHomogeneous d) {x : E N} (s : S G ξ ε w f x v) (s' : S G ξ ε w f x v') : v = v' := by
  obtain ⟨c, p, m, a, u, a0, hc, h, e, rfl, t⟩ := s
  obtain ⟨c', p', m', a', u', h_gamma_weighted, -, h', e', rfl, t'⟩ := s'
  have k : ∀ {c : refined_local_solution_data n Z.M} {p m} {a : ℂ}, a ≠ 0 → sieve_parameter_conditions G ε c p m → proj_comp_distrib (a • p (c m)) = ε m := fun {c p m a} a0 h =>
    (Matrix.ext fun i j => projected_sym_set _ a0 i j).trans (h.2.self_of_nhds.2.2.1.trans (congrArg ε (c.left_inv h.1)))
  obtain rfl : m = m' := pr.lines.1.injective ((k a0 h).symm.trans ((congrArg proj_comp_distrib (e.symm.trans e')).trans (k h_gamma_weighted h')))
  obtain ⟨s, q, r⟩ := ultrafilter_limit_property_via_transfer fl pt pr.form hξ hc h h' t
  rw [q, smul_smul, e] at e'
  rw [← valuation_integrality_bounds.T_uniqueness fl h' r t', smul_smul, smul_left_injective ℂ (map_ne_zero_2 h.2.self_of_nhds.1) e']
end valuation_integrality_bounds
open valuation_integrality_bounds in
theorem main_implication_chain_spectral_sl2_analytic_17 : meromorphic_implies_analytic_spectral_sl2_analytic_2 → local_frame_properties → chart_transition_homogeneous → local_trivialization_existence_spectral_sl2_analytic_3 → chart_construction_from_trivialization_spectral_sl2_analytic_3 → fraction_ring_of_integral := by
  intro and_of_pred fl pt ge gc n N k d a b J _ U G Z ε fg_implies_finite_span proj_comp_distrib t ht ξ μ w f term_inv hw
  have pr := proj_comp_distrib t ht
  have cs : ∀ x ∈ span_set (G t), ∀ a : ℂ, a ≠ 0 → a • x ∈ span_set (G t) := fun x h a n => ⟨smul_ne_zero n h.1, fun j => (hom (pr.form j) a x).trans (mul_eq_zero_of_right _ (h.2 j))⟩
  have key : ∀ x ∈ span_set (G t), ∃ F : E N → E N, (∀ i, AnalyticAt ℂ (F · i) x) ∧ ∀ᶠ z in 𝓝 x, z ∈ span_set (G t) → S (G t) ξ (ε t) w f z (F z) := fun x hx => by
    obtain ⟨Ω, D, O, l, L, P, g, set_elem, h_flat_case_cond, -, lx⟩ := ge n N k d a b J U G fg_implies_finite_span t ht x hx
    have scaled_witt_vector_evaluation := (g.mvpoly_eq_sum_monomials_from_support t h_flat_case_cond x ⟨hx, set_elem⟩ lx).1
    obtain ⟨A, -, φ, -, q⟩ := gc n N k d J G Ω D O l L P g ⟨_, scaled_witt_vector_evaluation⟩
    obtain ⟨c, rfl, -, r⟩ := q t h_flat_case_cond pr.form _ _ pr.lines
    have hc : complex_differentiable_chart c := (pr.c_prime_is_valid c).2 fun m o => ⟨_, (r m o).2.2⟩
    obtain ⟨V, binomial_transform_element, hV⟩ := implies_loc and_of_pred fl pr term_inv hc (r _ (c.map_target scaled_witt_vector_evaluation)).2.2 fun m o => hw c m hc o
    rw [c.right_inv scaled_witt_vector_evaluation] at binomial_transform_element hV
    obtain ⟨e1, e2, phi_preserves_sum_condition⟩ := valuation_integrality_bounds.ext l x L lx binomial_transform_element
    refine ⟨_, e1, ?_⟩
    filter_upwards [phi_preserves_sum_condition, e2.eventually (g.open_cover_sets.1.mem_nhds set_elem), ((L.continuous.tendsto x).comp e2).eventually hV] with z z0 h_cover_eq s hz
    obtain ⟨o, e⟩ := g.mvpoly_eq_sum_monomials_from_support t h_flat_case_cond _ ⟨cs z hz _ (inv_ne_zero z0), h_cover_eq⟩ ((dotProduct_smul _ _ _).trans (inv_mul_cancel₀ z0))
    refine ⟨c, _, _, _, _, z0, hc, (r _ (c.map_target o)).2.2, ?_, rfl, ?_⟩
    · rw [c.right_inv o, e, smul_inv_smul₀ z0]
    · rw [c.right_inv o]
      exact s
  choose! F bound_A_by_F hF using key
  have sF := fun x hx => (hF x hx).self_of_nhds hx
  refine ⟨fun i x => F x x i, fun i x hx => ⟨_, bound_A_by_F x hx i, ?_⟩, fun x hx => ⟨fun i s s0 => ?_, fun j => ?_⟩⟩
  · filter_upwards [self_mem_nhdsWithin, (hF x hx).filter_mono nhdsWithin_le_nhds] with z hz s
    exact congrFun ((sF z hz).T_uniqueness fl pt pr term_inv.1 (s hz)) i
  · obtain ⟨c, p, m, a, u, a0, hc, h, e, e', r⟩ := sF x hx
    exact congrFun ((sF _ (cs x hx s s0)).T_uniqueness fl pt pr term_inv.1 (v' := s • F x x)
      ⟨c, p, m, s * a, u, mul_ne_zero s0 a0, hc, h, (congrArg _ e).trans (smul_smul _ _ _), (congrArg _ e').trans (smul_smul _ _ _), r⟩) i
  · obtain ⟨c, p, m, a, u, -, -, -, e, e', r⟩ := sF x hx
    have := loc_scale pr.form term_inv.1 a r.1 j
    rwa [← e, ← e'] at this
end ideal_saturation_main_theorems.spectral_sl2_analytic
