import Proofs.automorphic_transfer_hypotheses_3
import Proofs.ultrafilter_limit_nonvanishing

set_option autoImplicit false
noncomputable section
namespace automorphic_transfer_framework.function_class_existence
open almost_complex_lattice_automorphic augmented_filter_structure Matrix MvPolynomial
open matrix_quadratic_form_bounds (valid_params_probabilistic_independence_bounds triplet_structure)
open matrix_quadratic_form_bounds.F (algebraic_closure_Q_in_C filtered_module_data homogeneous_span_condition)

section
variable {κ κ' ι : Type} {x y z : κ → ℂ} {x' y' : κ' → ℂ} {α : ι → κ →₀ ℕ} {N : ℕ}
theorem proportional_ratios (h : valid_params_probabilistic_independence_bounds x y) (c₀ c : κ) : y c / y c₀ = x c / x c₀ := by
  obtain ⟨s, s0, rfl⟩ := h
  exact mul_div_mul_left _ _ s0
theorem frac_ring_poly_relation_is_symmetric (h : valid_params_probabilistic_independence_bounds x y) : valid_params_probabilistic_independence_bounds y x :=
  let ⟨s, s0, e⟩ := h
  ⟨s⁻¹, inv_ne_zero s0, by rw [e, inv_smul_smul₀ s0]⟩
theorem relation_trans_bounded_dependence_structure (h : valid_params_probabilistic_independence_bounds x y) (h' : valid_params_probabilistic_independence_bounds y z) : valid_params_probabilistic_independence_bounds x z :=
  let ⟨s, s0, e⟩ := h
  let ⟨t, t0, e'⟩ := h'
  ⟨t * s, mul_ne_zero t0 s0, by rw [e', e, smul_smul]⟩
theorem proportional_map (f : κ' → κ) (h : valid_params_probabilistic_independence_bounds x y) : valid_params_probabilistic_independence_bounds (fun i => x (f i)) fun i => y (f i) := by
  obtain ⟨s, s0, rfl⟩ := h
  exact ⟨s, s0, rfl⟩
theorem normalize_proportional {c : κ} (h : x c ≠ 0) : valid_params_probabilistic_independence_bounds (fun k => x k / x c) x := ⟨x c, h, funext fun _ => (mul_div_cancel₀ _ h).symm⟩
def mk_indexed_function (x : κ → ℂ) (x' : κ' → ℂ) (i : κ × κ') : ℂ := x i.1 * x' i.2
theorem product_nonzero_if_factors_nonzero (n : x ≠ 0) (n' : x' ≠ 0) : mk_indexed_function x x' ≠ 0 :=
  let ⟨c, h⟩ := Function.ne_iff.1 n
  let ⟨c', h'⟩ := Function.ne_iff.1 n'
  Function.ne_iff.2 ⟨(c, c'), mul_ne_zero h h'⟩
theorem pairwise_product_ratio_factors (i j : κ × κ') : mk_indexed_function x x' i / mk_indexed_function x x' j = x i.1 / x j.1 * (x' i.2 / x' j.2) := mul_div_mul_comm _ _ _ _
theorem pairwise_product_proportional_proportionality_valuation_and_cocycle_theory (h : valid_params_probabilistic_independence_bounds x y) (h' : valid_params_probabilistic_independence_bounds x' y') : valid_params_probabilistic_independence_bounds (mk_indexed_function x x') (mk_indexed_function y y') := by
  obtain ⟨s, s0, rfl⟩ := h
  obtain ⟨t, t0, rfl⟩ := h'
  exact ⟨s * t, mul_ne_zero s0 t0, funext fun i => mul_mul_mul_comm _ _ _ _⟩
theorem pairwise_product_proportional_iff (n : y ≠ 0) (n' : y' ≠ 0) (h : valid_params_probabilistic_independence_bounds (mk_indexed_function x x') (mk_indexed_function y y')) : valid_params_probabilistic_independence_bounds x y ∧ valid_params_probabilistic_independence_bounds x' y' := by
  obtain ⟨s, s0, e⟩ := h
  obtain ⟨c, hc⟩ := Function.ne_iff.1 n
  obtain ⟨c', hc'⟩ := Function.ne_iff.1 n'
  replace hc : y c ≠ 0 := hc
  replace hc' : y' c' ≠ 0 := hc'
  replace e : ∀ i j, y i * y' j = s * (x i * x' j) := fun i j => congrFun e (i, j)
  have n0 := right_ne_zero_of_mul ((e c c').symm.trans_ne (mul_ne_zero hc hc'))
  refine ⟨⟨s * x' c' / y' c', div_ne_zero (mul_ne_zero s0 (right_ne_zero_of_mul n0)) hc', funext fun i => ?_⟩,
    s * x c / y c, div_ne_zero (mul_ne_zero s0 (left_ne_zero_of_mul n0)) hc, funext fun j => ?_⟩
  · rw [Pi.smul_apply, smul_eq_mul, div_mul_eq_mul_div, eq_div_iff hc', e]; ring
  · rw [Pi.smul_apply, smul_eq_mul, div_mul_eq_mul_div, eq_div_iff hc, mul_comm, e]; ring
theorem eval_monomial_component (α : ι → κ →₀ ℕ) (x : κ → ℂ) (i : ι) : theta_series_lie_algebra.monomial_two_var α x i = eval x (monomial (α i) 1) := by
  rw [eval_monomial, one_mul]; rfl
theorem weighted_degree_preservation (h : ∀ i, (α i).degree = N) (p : valid_params_probabilistic_independence_bounds x y) : valid_params_probabilistic_independence_bounds (theta_series_lie_algebra.monomial_two_var α x) (theta_series_lie_algebra.monomial_two_var α y) := by
  obtain ⟨s, s0, rfl⟩ := p
  exact ⟨s ^ N, pow_ne_zero _ s0, funext fun i => by
    rw [Pi.smul_apply, eval_monomial_component, eval_monomial_component, theta_series_lie_algebra.hom_preserves_smul (isHomogeneous_monomial _ (h i))]; rfl⟩
theorem ratio_of_monomial_evals_in_subfield (h : ∀ i, (α i).degree = N) {K : Subfield ℂ} (x0 : x ≠ 0) (m : ∀ c₀ c, x c / x c₀ ∈ K) (i₀ i : ι) :
    theta_series_lie_algebra.monomial_two_var α x i / theta_series_lie_algebra.monomial_two_var α x i₀ ∈ K := by
  obtain ⟨c, hc⟩ := Function.ne_iff.1 x0
  rw [proportional_ratios (weighted_degree_preservation h (normalize_proportional hc))]
  exact div_mem (prod_mem fun k _ => pow_mem (m c k) _) (prod_mem fun k _ => pow_mem (m c k) _)
end

theorem ratio_field_extension (unit_shift_lemma : matrix_quadratic_form_bounds.F.base_case_prop) {A κ : Type} [Fintype κ] [TopologicalSpace A] {θ : A → κ → ℂ} {W : Set A}
    (hc : ∀ i, ContinuousOn (fun T => θ T i) W) (ne : ∀ T ∈ W, θ T ≠ 0)
    (d : ∀ T ∈ W, T ∈ closure {x ∈ W | ∀ c₀ c, θ x c / θ x c₀ ∈ algebraic_closure_Q_in_C}) : homogeneous_span_condition θ algebraic_closure_Q_in_C W :=
  (unit_shift_lemma _ _ W θ).2 algebraic_closure_Q_in_C W {x ∈ W | ∀ c₀ c, θ x c / θ x c₀ ∈ algebraic_closure_Q_in_C} (fun _ h => h.1) (fun x h => ⟨ne x h.1, h.2⟩) (by
    rintro _ ⟨k, P, -, -, rfl⟩ h T hT
    exact closure_minimal (t := {0}) (by rintro _ ⟨x, hx, rfl⟩; exact h x hx) isClosed_singleton
      ((((MvPolynomial.continuous_eval P).comp_continuousOn (continuousOn_pi.2 hc) T hT).mono
        fun _ h => h.1).mem_closure_image (d T hT)))

theorem algebraic_fixed_point {a b : ℂ} (ha : IsAlgebraic ℚ a) (hb : IsAlgebraic ℚ b) :
    ∃ c, IsAlgebraic ℚ c ∧ ∀ σ : ℂ ≃+* ℂ, σ c = c → σ a = a ∧ σ b = b := by
  have := IntermediateField.finiteDimensional_adjoin_pair ha.isIntegral hb.isIntegral
  obtain ⟨c, hc⟩ := Field.exists_primitive_element ℚ (IntermediateField.adjoin ℚ {a, b})
  refine ⟨c, (IsAlgebraic.of_finite ℚ c).algebraMap, fun σ s => ?_⟩
  have f : ∀ t ∈ IntermediateField.adjoin ℚ {c}, σ t = t := fun t h => by
    induction h using IntermediateField.adjoin_induction with
    | mem t h => exact h ▸ s
    | algebraMap q => simp
    | add _ _ _ _ u v => simp [u, v]
    | inv _ _ u => simp [u]
    | mul _ _ _ _ u v => simp [u, v]
  exact ⟨f ⟨a, IntermediateField.subset_adjoin _ _ (by simp)⟩ (hc.ge trivial),
    f ⟨b, IntermediateField.subset_adjoin _ _ (by simp)⟩ (hc.ge trivial)⟩

variable {g r M : ℕ} {𝔲 : theta_series_lie_algebra.Sub r} {B : augmented_filter_structure g} {σ : ℂ ≃+* ℂ}
theorem exists_uniform_degree (D : theta_series_lie_algebra.cell_lifting_data g r M 𝔲) : ∃ N, ∀ i, (D.α i).degree = N := by
  rcases isEmpty_or_nonempty (Fin D.n) with _ | ⟨⟨i⟩⟩
  exacts [⟨0, isEmptyElim⟩, ⟨_, fun j => (D.hom j i).1⟩]
theorem relation_composition_proportionality_valuation_and_cocycle_theory (D : theta_series_lie_algebra.cell_lifting_data g r M 𝔲) {κ : Type} {θ : vec_2 B.D.n ℝ → κ → ℂ} {p p' : B.P r}
    (h : filtered_module_data (theta_series_lie_algebra.extended_siegel_domain g r) (theta_series_lie_algebra.co M) σ p.1 p'.1) (h' : filtered_module_data B.D.X θ σ p.2 p'.2) : filtered_module_data (B.X r) (slice_by_index D.θ θ) σ p p' := by
  obtain ⟨N, hN⟩ := exists_uniform_degree D
  refine ⟨⟨h.1, h'.1⟩, ⟨h.2.1, h'.2.1⟩, ?_⟩
  rw [show (fun i => σ (slice_by_index D.θ θ p i)) = mk_indexed_function (theta_series_lie_algebra.monomial_two_var D.α fun i => σ (theta_series_lie_algebra.co M p.1 i)) fun i => σ (θ p.2 i) from
    funext fun i => by simp only [slice_by_index, mk_indexed_function, theta_series_lie_algebra.cell_lifting_data.θ, theta_series_lie_algebra.monomial_two_var, map_mul, map_finsuppProd, map_pow]]
  exact pairwise_product_proportional_proportionality_valuation_and_cocycle_theory (weighted_degree_preservation hN h.2.2) h'.2.2
theorem maps_into_E_X {p : B.P r} (h : p ∈ B.X r) : B.shifted_value p ∈ B.E.X := (B.prod_card_bound.2.1 _ _).2 ⟨B.pi_single_one_degree_bound.2.2.2.2.1.1 h.1.2, h.2⟩

theorem algebraicity_transfer (a : main_hypotheses_bundle_automorphic_transfer_framework_3) (x : full_theorem_hypotheses) (y : auxiliary_hypotheses_bundle_automorphic_transfer_framework) : bounded_entry_prop := fun D C M p m0 ad_J_is_idempotent_cubed h i j => by
  refine theta_series_lie_algebra.alg_elem_in_alg_closed_subfield ((a.G.f.galois_irred_dim algebraic_closure_Q_in_C inferInstance).2.1 _ (((x.field_special_element_in_closure D).1.image fun z => C.θ M z i / C.θ M z j).mono ?_))
  rintro _ ⟨σ, s, rfl⟩
  have e := C.ex M σ m0 ad_J_is_idempotent_cubed (s _ (theta_series_lie_algebra.iff_is_algebraic.2 (C.base M m0 ad_J_is_idempotent_cubed).2))
  obtain ⟨p', u, m, c⟩ := e.1 p h.1
  exact ⟨p', (y.combined_symplectic_specialization_result D C σ p p' u m h).1, (proportional_ratios (e.2 p p' u m c).2.2 j i).trans (map_div₀ σ _ _).symm⟩
end automorphic_transfer_framework.function_class_existence
