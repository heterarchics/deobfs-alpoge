import Proofs.covering_structure_spectral

set_option autoImplicit false
noncomputable section

open Filter Topology Complex
open scoped ContDiff

namespace ideal_saturation_main_theorems.spectral_sl2_analytic
namespace polynomial_growth_bound
variable {n : ℕ}

def card_ge_three_bound (A : E n →L[ℝ] E n) : ℂ := (to_matrix (A - P_monotone_decreasing A)).det

theorem linear_map_preserves_reduction (X : E n →L[ℝ] E n) : commutes_with_I (X - P_monotone_decreasing X) := fun y => by
  have e : I • I • y = -y := by rw [smul_smul, I_mul_I, neg_one_smul]
  funext i
  simp only [P_monotone_decreasing, complex_structure_I, ContinuousLinearMap.sub_apply, ContinuousLinearMap.smul_apply, ContinuousLinearMap.add_apply,
    ContinuousLinearMap.comp_apply, ContinuousLinearMap.id_apply, e, map_neg, Pi.sub_apply, Pi.smul_apply, Pi.add_apply,
    Pi.neg_apply, smul_eq_mul, real_smul]
  push_cast
  linear_combination (1 / 2 * X (I • y) i) * I_mul_I

theorem identity_det_one : to_matrix (.id ℝ (E n)) = 1 := by
  ext i j
  simp [to_matrix, Pi.single_apply, Matrix.one_apply]

theorem matrix_content : Continuous (card_ge_three_bound : (E n →L[ℝ] E n) → ℂ) := by
  refine Continuous.matrix_det (continuous_matrix fun i j => ?_)
  have h : ∀ v : E n, Continuous fun A : E n →L[ℝ] E n => A v := fun v => continuous_id.clm_apply continuous_const
  exact (continuous_apply i).comp ((h _).sub (((h _).add ((complex_structure_I n).continuous.comp (h _))).const_smul (1 / 2 : ℝ)))

section
variable (g : complex_structure_axioms)
include g
theorem det_mul_left_composition {A : E n →L[ℝ] E n} (h : commutes_with_I A) (X : E n →L[ℝ] E n) : card_ge_three_bound (A ∘L X) = (to_matrix A).det * card_ge_three_bound X := by
  obtain ⟨-, -, a, b, -⟩ := (g n).1 A h
  rw [card_ge_three_bound, (b X).1, ← ContinuousLinearMap.comp_sub, a, Matrix.det_mul, card_ge_three_bound]
theorem det_mul_right_composition {A : E n →L[ℝ] E n} (h : commutes_with_I A) (X : E n →L[ℝ] E n) : card_ge_three_bound (X ∘L A) = card_ge_three_bound X * (to_matrix A).det := by
  rw [card_ge_three_bound, (((g n).1 A h).2.2.2.1 X).2, ← ContinuousLinearMap.sub_comp, ((g n).1 _ (linear_map_preserves_reduction X)).2.2.1, Matrix.det_mul, card_ge_three_bound]
theorem det_of_identity : card_ge_three_bound (.id ℝ (E n)) = 1 := by
  rw [card_ge_three_bound, ((g n).1 (.id ℝ _) fun _ => rfl).2.2.2.2.1, sub_zero, identity_det_one, Matrix.det_one]
end

variable {Z₀ Z : compact_riemannian_manifold_data n}
def eq_measurable (Φ : Z₀.M ≃ₜ Z.M) (x : Z₀.M) : ℂ :=
  card_ge_three_bound (fderiv ℝ (chartAt (E n) (Φ x) ∘ Φ ∘ (chartAt (E n) x).symm) (chartAt (E n) x x))

theorem transition_jacobian_refl (g : complex_structure_axioms) (d : smooth_and_lifting_property) (x : Z.M) : eq_measurable (Homeomorph.refl Z.M) x = 1 := by
  have := ((d n Z).2.1 x).1
  rw [toP, (chartAt (E n) x).left_inv (mem_chart_source _ x)] at this
  exact (congrArg card_ge_three_bound this).trans (det_of_identity g)

theorem implies_loc (g : complex_structure_axioms) (d : smooth_and_lifting_property) (Φ : Z₀.M ≃ₜ Z.M) {c₀ : refined_local_solution_data n Z₀.M} {c : refined_local_solution_data n Z.M} (h₀ : complex_differentiable_chart c₀) (h : complex_differentiable_chart c)
    {x : Z₀.M} (m₀ : x ∈ c₀.source) {ψ : E n → E n} {A : E n →L[ℝ] E n} (hψ : HasFDerivAt ψ A (c₀ x))
    (e : ∀ᶠ y in 𝓝 (c₀ x), Φ (c₀.symm y) ∈ c.source ∧ c (Φ (c₀.symm y)) = ψ y) :
    eq_measurable Φ x * (to_matrix (toP c₀ (c₀ x))).det = (to_matrix (toP c (c (Φ x)))).det * card_ge_three_bound A := by
  obtain ⟨m, e₀⟩ := e.self_of_nhds
  rw [c₀.left_inv m₀] at m e₀
  have p := mem_chart_source (E n) x
  have li := (chartAt (E n) x).left_inv p
  have d1 : HasFDerivAt (c₀ ∘ (chartAt (E n) x).symm) (continuous_linear_map c₀ (c₀ x)) (chartAt (E n) x x) := by
    rw [continuous_linear_map, c₀.left_inv m₀]
    exact ((h₀ x x ⟨m₀, p⟩).2.restrictScalars ℝ).hasFDerivAt
  have d2 : HasFDerivAt (chartAt (E n) (Φ x) ∘ c.symm) (toP c (c (Φ x))) (c (Φ x)) := by
    rw [toP, c.left_inv m]
    exact ((h (Φ x) (Φ x) ⟨m, mem_chart_source _ _⟩).1.restrictScalars ℝ).hasFDerivAt
  have d3 := HasFDerivAt.comp (g := ψ) (g' := A) _ (by rwa [Function.comp_apply, li]) d1
  have two_le_W3_two_pow_2 := HasFDerivAt.comp (g := chartAt (E n) (Φ x) ∘ c.symm) (g' := toP c (c (Φ x))) _
    (by rwa [Function.comp_apply, Function.comp_apply, li, ← e₀]) d3
  have t := (chartAt (E n) x).tendsto_symm p
  have q : chartAt (E n) (Φ x) ∘ Φ ∘ (chartAt (E n) x).symm =ᶠ[𝓝 (chartAt (E n) x x)]
      (chartAt (E n) (Φ x) ∘ c.symm) ∘ ψ ∘ c₀ ∘ (chartAt (E n) x).symm := by
    filter_upwards [t.eventually (c₀.open_source.mem_nhds m₀), t.eventually ((c₀.continuousAt m₀).eventually e)] with z a b
    rw [c₀.left_inv a] at b
    simp only [Function.comp_apply]
    rw [← b.2, c.left_inv b.1]
  obtain ⟨s₀, l₀⟩ := (d n Z₀).1 c₀ h₀
  have l := (l₀ _ (c₀.map_source m₀)).2
  rw [eq_measurable, q.fderiv_eq, two_le_W3_two_pow_2.fderiv, det_mul_left_composition g (((d n Z).1 c h).2 _ (c.map_source m)).1, det_mul_right_composition g l, mul_assoc, mul_assoc,
    ← Matrix.det_mul, ← ((g n).1 _ l).2.2.1, ((d n Z₀).2.2.1 c₀ s₀ _ (c₀.map_source m₀)).2.1, identity_det_one, Matrix.det_one, mul_one]

def good_basis_data (a : ℕ) (Γ₀ : Z₀.M → ℂ) (Γ : Z.M → ℂ) (Φ : Z₀.M ≃ₜ Z.M) (x : Z₀.M) : Prop :=
  ∃ (c₀ : refined_local_solution_data n Z₀.M) (c : refined_local_solution_data n Z.M) (l r : Z₀.M → ℂ), complex_differentiable_chart c₀ ∧ complex_differentiable_chart c ∧ x ∈ c₀.source ∧ Φ x ∈ c.source ∧
    ContinuousAt l x ∧ ContinuousAt r x ∧ 0 < (r x).re ∧ ∀ᶠ x' in 𝓝 x, eq_measurable Φ x' * (to_matrix (toP c₀ (c₀ x'))).det =
      (to_matrix (toP c (c (Φ x')))).det * l x' ∧ (to_matrix (toP c₀ (c₀ x'))).det ≠ 0 ∧ eq_measurable Φ x' ^ a * Γ (Φ x') / Γ₀ x' = r x'

theorem exists_root_extending_independent_tuple {a : ℕ} {Γ₀ : Z₀.M → ℂ} {Γ : Z.M → ℂ} {Φ : Z₀.M ≃ₜ Z.M} (p : nonvanishing_det_condition a Z₀ Γ₀) (h : ∀ x, good_basis_data a Γ₀ Γ Φ x) :
    equivalence_with_jacobian_condition a Γ₀ Γ Φ := by
  have d0 : ∀ x, eq_measurable Φ x ≠ 0 := fun x z => by
    obtain ⟨_, _, _, _, -, -, -, -, -, -, poly_f, e⟩ := h x
    rw [← e.self_of_nhds.2.2, z, zero_pow p.1.ne', zero_mul, zero_div] at poly_f
    exact lt_irrefl _ poly_f
  refine ⟨fun x => (eq_measurable Φ x ^ a * Γ (Φ x) / Γ₀ x) ^ (a⁻¹ : ℂ) / eq_measurable Φ x, fun x => ⟨?_, ?_⟩⟩
  · have := (p.2 x).1
    have := d0 x
    rw [div_pow, cpow_nat_inv_pow _ p.1.ne']
    field_simp
  obtain ⟨c₀, c, l, r, h₀, h₁, m₀, m, cl, cr, poly_f, e⟩ := h x
  have integral_operator_analytic : ∀ᶠ x' in 𝓝 x, l x' ≠ 0 := e.mono fun x' q => right_ne_zero_of_mul (q.1 ▸ mul_ne_zero (d0 x') q.2.1)
  refine ⟨c₀, c, h₀, h₁, m₀, m,
    ((cr.cpow (continuousAt_const (y := (a⁻¹ : ℂ))) (Or.inl poly_f)).div cl integral_operator_analytic.self_of_nhds).congr ?_⟩
  filter_upwards [e, integral_operator_analytic] with x' q z
  obtain ⟨field_extension_valuation_closure, existence_of_t_and_pi, ev_negation_identity⟩ := q
  have := d0 x'
  rw [ev_negation_identity, Pi.div_apply, mul_div_assoc', div_div, field_extension_valuation_closure, mul_div_mul_left _ _ (left_ne_zero_of_mul (field_extension_valuation_closure ▸ mul_ne_zero this existence_of_t_and_pi))]

end polynomial_growth_bound
open polynomial_growth_bound

theorem main_implication_spectral_sl2_analytic_2 : extended_hypotheses_spectral_sl2_analytic_3 → local_root_existence_and_uniqueness_spectral_sl2_analytic → hensel_lemma_root_existence := by
  intro K kronecker_delta_index n a B _ _ _ O Z s Φ Γ hs hp H
  have substitution_hom := hp s s.2
  refine (isCompact_univ.eventually_forall_of_forall_eventually
    (P := fun t x => ∀ ht : t ∈ O, good_basis_data a (Γ s) (Γ t) (Φ ⟨t, ht⟩) x) fun x _ => ?_).mono
      fun t h ht => exists_root_extending_independent_tuple substitution_hom fun x => h x trivial ht
  obtain ⟨D, c₀, c, φ, F, h_gamma_bound_8, h_remaining_20, h₀, hc, h_cont_diff_eventually, cF, m, squared_base_times_linear_param, e⟩ := H x
  obtain ⟨Λ, hΛ⟩ : ∃ Λ : E n × B → ℂ, Λ = fun q => card_ge_three_bound (fderiv ℝ φ q ∘L ContinuousLinearMap.inl ℝ (E n) B) := ⟨_, rfl⟩
  obtain ⟨R, hR⟩ : ∃ R : E n × B → ℂ, R = fun q => F q * Λ q ^ a / det_power_times_gamma a (Γ s) c₀ q.1 := ⟨_, rfl⟩
  have h_card_sum_bound : ∀ q ∈ D, ContinuousAt Λ q := fun q h => hΛ ▸ (matrix_content.comp_continuousOn
    ((h_cont_diff_eventually.continuousOn_fderiv_of_isOpen h_gamma_bound_8 (by simp)).clm_comp continuousOn_const)).continuousAt (h_gamma_bound_8.mem_nhds h)
  have nat_matrix_to_real : ∀ x' ∈ c₀.source, ∀ t, (c₀ x', t) ∈ D → ContinuousAt R (c₀ x', t) := fun x' m t h => by
    obtain ⟨u, v, -⟩ := (kronecker_delta_index n a _ _ substitution_hom).1 c₀ x' h₀ m
    rw [hR]
    exact ((cF.continuousAt (h_gamma_bound_8.mem_nhds h)).mul ((h_card_sum_bound _ h).pow a)).div
      (ContinuousAt.comp (g := det_power_times_gamma a (Γ s) c₀) (f := Prod.fst) (x := (c₀ x', t)) u.self_of_nhds.continuousAt continuousAt_fst) v
  have key : ∀ (t : O), ∀ x' ∈ c₀.source, (c₀ x', t.1) ∈ D → eq_measurable (Φ t) x' * (to_matrix (toP c₀ (c₀ x'))).det =
      (to_matrix (toP (c t) (c t (Φ t x')))).det * Λ (c₀ x', t.1) ∧ (to_matrix (toP c₀ (c₀ x'))).det ≠ 0 ∧
        eq_measurable (Φ t) x' ^ a * Γ t (Φ t x') / Γ s x' = R (c₀ x', t.1) := fun t x' m h => by
    have k := implies_loc K.germ_at_zero K.D1 (Φ t) h₀ (hc t) m (ψ := fun y => φ (y, t.1))
      (HasFDerivAt.comp (g := φ) (f := fun y => (y, t.1)) (c₀ x')
        ((h_cont_diff_eventually.contDiffAt (h_gamma_bound_8.mem_nhds h)).differentiableAt (by simp)).hasFDerivAt (hasFDerivAt_prodMk_left _ _))
      (((Continuous.prodMk_left t.1).continuousAt.eventually (h_gamma_bound_8.mem_nhds h)).mono fun y z => ⟨(e t y z).1, (e t y z).2.1⟩)
    replace k : eq_measurable (Φ t) x' * (to_matrix (toP c₀ (c₀ x'))).det = (to_matrix (toP (c t) (c t (Φ t x')))).det * Λ (c₀ x', t.1) := by
      rw [hΛ]
      exact k
    have v' : (to_matrix (toP c₀ (c₀ x'))).det ^ a ≠ 0 := left_ne_zero_of_mul ((kronecker_delta_index n a _ _ substitution_hom).1 c₀ x' h₀ m).2.1
    obtain ⟨e1, e2, phi_preserves_sum_condition⟩ := e t _ h
    rw [c₀.left_inv m] at e1 e2
    refine ⟨k, fun z => v' (by rw [z, zero_pow substitution_hom.1.ne']), ?_⟩
    rw [hR]
    simp only
    rw [← phi_preserves_sum_condition, ← e2, det_power_times_gamma, det_power_times_gamma, c₀.left_inv m, (c t).left_inv e1, mul_right_comm, ← mul_pow, ← k, mul_pow, mul_comm (eq_measurable _ _ ^ a) (_ ^ a),
      mul_assoc, mul_div_mul_left _ _ v']
  have r1 : R (c₀ x, s.1) = 1 := by
    rw [← (key s x m squared_base_times_linear_param).2.2, hs, transition_jacobian_refl K.germ_at_zero K.D1, one_pow, one_mul]
    exact div_self (substitution_hom.2 x).1
  have T₀ : Tendsto (fun z : B × (Z s).M => z.2) (𝓝 (s.1, x)) (𝓝 x) := continuousAt_snd
  have T₁ : Tendsto (fun z : B × (Z s).M => z.1) (𝓝 (s.1, x)) (𝓝 s.1) := continuousAt_fst
  have T : Tendsto (fun z : B × (Z s).M => (c₀ z.2, z.1)) (𝓝 (s.1, x)) (𝓝 (c₀ x, s.1)) :=
    ((c₀.continuousAt m).tendsto.comp T₀).prodMk_nhds T₁
  have pos : ∀ᶠ q in 𝓝 (c₀ x, s.1), 0 < (R q).re :=
    (continuous_re.continuousAt.comp (nat_matrix_to_real x m _ squared_base_times_linear_param)).tendsto.eventually_const_lt (by rw [Function.comp_apply, r1]; exact zero_lt_one)
  filter_upwards [T₀.eventually (c₀.open_source.mem_nhds m), T.eventually (h_gamma_bound_8.mem_nhds squared_base_times_linear_param), T.eventually pos]
    with z m' h poly_f ht
  have T' : ContinuousAt (fun x' => (c₀ x', z.1)) z.2 := (c₀.continuousAt m').prodMk continuousAt_const
  refine ⟨c₀, c ⟨_, ht⟩, fun x' => Λ (c₀ x', z.1), fun x' => R (c₀ x', z.1), h₀, hc _, m', ?_,
    (h_card_sum_bound _ h).tendsto.comp T', (nat_matrix_to_real _ m' _ h).tendsto.comp T', poly_f, ?_⟩
  · have := (e ⟨_, ht⟩ _ h).1
    rwa [c₀.left_inv m'] at this
  · filter_upwards [c₀.open_source.mem_nhds m', T'.eventually (h_gamma_bound_8.mem_nhds h)] with x' a b
    exact key ⟨_, ht⟩ x' a b

end ideal_saturation_main_theorems.spectral_sl2_analytic
