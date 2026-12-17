import Proofs.projector_transform_id
import Proofs.analytic_chart_polynomial_data
import Proofs.analytic_separate_diff

set_option autoImplicit false
noncomputable section
namespace almost_complex_lattice_automorphic.matrix_entrywise_analytic_complex_structure_analytic_matrices.P
open Matrix Complex Filter Topology Metric automorphic_forms_lie_algebra.B
open almost_complex_lattice_automorphic.group_action_analytic_solution (chart_data_structure domain_topology_conditions)
variable {D : data_bundle_almost_complex_lattice_automorphic} {f f' : vec_2 D.n ℝ → ℂ} {y : vec_2 D.n ℝ} {γ δ : gl_int D.n}

theorem lam_ge_1 (y : vec_2 D.n ℝ) : 1 ≤ 1 + ‖y‖ := le_add_of_nonneg_right (norm_nonneg y)
theorem membership_preserved_on_X (h : f ∈ D.tempered_analytic_functions) (e : ∀ y ∈ D.X, f' y = f y) : f' ∈ D.tempered_analytic_functions :=
  let ⟨⟨φ, a, b⟩, C, k, c⟩ := h
  ⟨⟨φ, a, fun y hy => (e y hy).trans (b y hy)⟩, C, k, fun y hy => e y hy ▸ c y hy⟩
theorem division_preserves_membership (h : D.smooth_decay_condition f) (h' : D.smooth_decay_condition f') (z : ∀ y ∈ D.X, f' y ≠ 0) (k : ℕ) : D.smooth_decay_condition fun y => f y / f' y ^ k :=
  let ⟨φ, a, b⟩ := h; let ⟨ψ, a', b'⟩ := h'
  ⟨fun ξ => φ ξ * (ψ ξ ^ k)⁻¹, a.mul ((a'.pow k).inv (by rintro _ ⟨y, hy, rfl⟩; exact pow_ne_zero k (b' y hy ▸ z y hy))),
    fun y hy => by simp only [b y hy, b' y hy, div_eq_mul_inv]⟩
theorem sum_elim_preserves_property {ι : Type} {F : ι → vec_2 D.n ℝ → ℂ} (h : ∀ i, D.smooth_decay_condition (F i)) (s : Finset ι) : D.smooth_decay_condition fun y => ∑ i ∈ s, F i y := by
  choose φ a b using h
  exact ⟨fun ξ => ∑ i ∈ s, φ i ξ, DifferentiableOn.fun_sum fun i _ => a i,
    fun y hy => Finset.sum_congr rfl fun i _ => b i y hy⟩

variable (D) in
def symplectic_family_condition : Subalgebra ℂ (vec_2 D.n ℝ → ℂ) where
  carrier := D.tempered_analytic_functions
  mul_mem' := fun {f f'} ⟨⟨φ, a, b⟩, C, k, c⟩ ⟨⟨φ', a', b'⟩, C', k', c'⟩ =>
    ⟨⟨φ * φ', a.mul a', fun y hy => congrArg₂ (· * ·) (b y hy) (b' y hy)⟩, C * C', k + k', fun y hy => by
      rw [Pi.mul_apply, norm_mul, pow_add, mul_mul_mul_comm]
      exact mul_le_mul (c y hy) (c' y hy) (norm_nonneg _) ((norm_nonneg _).trans (c y hy))⟩
  add_mem' := fun {f f'} ⟨⟨φ, a, b⟩, C, k, c⟩ ⟨⟨φ', a', b'⟩, C', k', c'⟩ =>
    ⟨⟨φ + φ', a.add a', fun y hy => congrArg₂ (· + ·) (b y hy) (b' y hy)⟩, |C| + |C'|, k + k', fun y hy => by
      rw [add_mul]
      exact norm_add_le_of_le ((c y hy).trans (mul_le_mul (le_abs_self C) (pow_le_pow_right₀ (lam_ge_1 y) le_self_add)
        (by positivity) (abs_nonneg _))) ((c' y hy).trans (mul_le_mul (le_abs_self C')
          (pow_le_pow_right₀ (lam_ge_1 y) le_add_self) (by positivity) (abs_nonneg _)))⟩
  algebraMap_mem' := fun r => ⟨⟨fun _ => r, differentiableOn_const r, fun _ _ => rfl⟩, ‖r‖, 0, fun _ _ => by simp⟩

def matrix_entries_in_subalgebra_galois_analytic_approximation (F : vec_2 D.n ℝ → sq_matrix D.n ℂ) : Prop := ∀ i j, (fun y => F y i j) ∈ symplectic_family_condition D
section
variable {F F' : vec_2 D.n ℝ → sq_matrix D.n ℂ}
theorem sum_preserves_S {ι : Type} (s : Finset ι) {u : ι → vec_2 D.n ℝ → ℂ} (h : ∀ i, u i ∈ symplectic_family_condition D) : (fun y => ∑ i ∈ s, u i y) ∈ symplectic_family_condition D :=
  Finset.sum_fn s u ▸ sum_mem fun i _ => h i
theorem matrix_entries_in_subalgebra_galois_analytic_approximation.const (A : sq_matrix D.n ℂ) : matrix_entries_in_subalgebra_galois_analytic_approximation fun _ => A := fun i j => (symplectic_family_condition D).algebraMap_mem (A i j)
theorem matrix_entries_in_subalgebra_galois_analytic_approximation.add (h : matrix_entries_in_subalgebra_galois_analytic_approximation F) (h' : matrix_entries_in_subalgebra_galois_analytic_approximation F') : matrix_entries_in_subalgebra_galois_analytic_approximation fun y => F y + F' y := fun i j => add_mem (h i j) (h' i j)
theorem matrix_entries_in_subalgebra_galois_analytic_approximation.smul (h : matrix_entries_in_subalgebra_galois_analytic_approximation F) (c : ℂ) : matrix_entries_in_subalgebra_galois_analytic_approximation fun y => c • F y := fun i j => (symplectic_family_condition D).smul_mem (h i j) c
theorem matrix_entries_in_subalgebra_galois_analytic_approximation.mul (h : matrix_entries_in_subalgebra_galois_analytic_approximation F) (h' : matrix_entries_in_subalgebra_galois_analytic_approximation F') : matrix_entries_in_subalgebra_galois_analytic_approximation fun y => F y * F' y := fun i j =>
  sum_preserves_S Finset.univ fun k => mul_mem (h i k) (h' k j)
theorem matrix_entries_in_subalgebra_galois_analytic_approximation.det (h : matrix_entries_in_subalgebra_galois_analytic_approximation F) : (fun y => (F y).det) ∈ symplectic_family_condition D := by
  simp only [det_apply']
  exact sum_preserves_S _ fun σ => mul_mem ((symplectic_family_condition D).algebraMap_mem _)
    (Finset.prod_fn Finset.univ (fun i y => F y (σ i) i) ▸ prod_mem fun i _ => h _ _)
end

theorem analytic_on_chart_iff (c : chart_data_structure D) : D.smooth_decay_condition f ↔ DifferentiableOn ℂ (fun v => f (c.pt v)) c.Ω := by
  refine ⟨fun ⟨φ, a, b⟩ => ?_, fun h => ?_⟩
  · have e : ∀ v ∈ c.Ω, D.co D.y₀ (c.pt v) = c.B *ᵥ v := fun v boolean_component_weight => by
      rw [← (c.bij.2 _ (c.bij.1 v boolean_component_weight).1).2.2, (c.bij.1 v boolean_component_weight).2]
    exact (a.comp c.B.mulVecLin.toContinuousLinearMap.differentiableOn fun v boolean_component_weight => ⟨_, (c.bij.1 v boolean_component_weight).1, e v boolean_component_weight⟩).congr
      fun v boolean_component_weight => (b _ (c.bij.1 v boolean_component_weight).1).trans (congrArg φ (e v boolean_component_weight))
  · obtain ⟨l, e⟩ := c.B.mulVecLin.exists_leftInverse_of_injective (LinearMap.ker_eq_bot.2 c.op.2.2.2.1)
    have e' : ∀ y ∈ D.X, l (D.co D.y₀ y) = c.cd y := fun y hy => by
      rw [← (c.bij.2 y hy).2.2]; exact LinearMap.congr_fun e _
    exact ⟨fun ξ => f (c.pt (l ξ)), h.comp l.toContinuousLinearMap.differentiableOn (by
      rintro _ ⟨y, hy, rfl⟩; exact (e' y hy).symm ▸ (c.bij.2 y hy).1), fun y hy => by simp only [e' y hy, (c.bij.2 y hy).2.1]⟩
theorem analytic_implies_continuous_galois_analytic_approximation (c : chart_data_structure D) (h : D.smooth_decay_condition f) : ContinuousOn f D.X :=
  ((((analytic_on_chart_iff c).1 h).continuousOn.comp c.analytic.2 fun y hy => (c.bij.2 y hy).1)).congr
    fun y hy => congrArg f (c.bij.2 y hy).2.1.symm
theorem Z_satisfies_relation (c : chart_data_structure D) {v : Fin c.N → ℂ} (boolean_component_weight : v ∈ c.Ω) : ∃ r > 0, ball v r ⊆ c.Ω ∧ ∃ K ⊆ D.X, IsCompact K ∧
    ball v r ⊆ c.pt ⁻¹' K := by
  obtain ⟨r, p, s⟩ := nhds_basis_closedBall.mem_iff.1 (c.op.1.mem_nhds boolean_component_weight)
  exact ⟨r, p, ball_subset_closedBall.trans s, _, by rintro _ ⟨w, h, rfl⟩; exact (c.bij.1 w (s h)).1,
    (isCompact_closedBall v r).image_of_continuousOn (c.analytic.1.continuousOn.mono s),
    fun w h => ⟨w, ball_subset_closedBall h, rfl⟩⟩
theorem uniform_limit_analytic (c : chart_data_structure D) {ι : Type} {l : Filter ι} [l.NeBot] {F : ι → vec_2 D.n ℝ → ℂ} (h : ∀ i, D.smooth_decay_condition (F i))
    (u : ∀ K ⊆ D.X, IsCompact K → TendstoUniformlyOn F f l K) : D.smooth_decay_condition f := (analytic_on_chart_iff c).2 fun v boolean_component_weight => by
  obtain ⟨r, p, s, K, matrix_right_inverse, matrix_left_inverse, unit_shift_lemma⟩ := Z_satisfies_relation c boolean_component_weight
  have t := ((u K matrix_right_inverse matrix_left_inverse).comp c.pt).mono unit_shift_lemma
  have d := fun i => ((analytic_on_chart_iff c).1 (h i)).mono s
  exact (automorphic_forms_lie_algebra.analyticity_from_differentiability.analytic_at_from_scalar_separate_diff p (t.continuousOn (Frequently.of_forall fun i => (d i).continuousOn)) fun x hx j =>
    ((t.comp (Function.update x j)).mono fun w hw => automorphic_forms_lie_algebra.analyticity_from_differentiability.product_update_split hx hw).tendstoLocallyUniformlyOn.differentiableOn
      (Eventually.of_forall fun i => automorphic_forms_lie_algebra.analyticity_from_differentiability.row_update_single (d i) hx j) isOpen_ball).differentiableAt.differentiableWithinAt

theorem group_action_preserves_subset (h : preserves_structure D.L D.y₀ γ) (hy : y ∈ D.X) : multiplicative_action_instance γ y ∈ D.X := h.2.subset ⟨y, hy, rfl⟩
theorem action_composition_group_action_height_bounds_2 (γ δ : gl_int D.n) (y : vec_2 D.n ℝ) : multiplicative_action_instance (γ * δ) y = multiplicative_action_instance γ (multiplicative_action_instance δ y) :=
  (congrArg (· *ᵥ y) (gl_int_to_matrix_R_mul γ δ)).trans (mulVec_mulVec _ _ _).symm
theorem gl_rep_one (y : vec_2 D.n ℝ) : multiplicative_action_instance (1 : gl_int D.n) y = y := (congrArg (· *ᵥ y) gl_int_to_matrix_R_one).trans (one_mulVec y)
theorem int_matrix_mul_compat_complex (γ δ : gl_int D.n) : integer_cast_bound_at_level D (γ * δ) = integer_cast_bound_at_level D γ * integer_cast_bound_at_level D δ := gl_int_to_matrix_R_mul γ δ
theorem analytic_invariant_under_group (c : chart_data_structure D) (h : preserves_structure D.L D.y₀ γ) (m : f ∈ D.tempered_analytic_functions) : (fun y => f (multiplicative_action_instance γ y)) ∈ D.tempered_analytic_functions := by
  obtain ⟨a, C, k, b⟩ := m
  have mm := fun v (boolean_component_weight : v ∈ c.Ω) => c.bij.2 _ (group_action_preserves_subset h (c.bij.1 v boolean_component_weight).1)
  obtain ⟨A, p, e⟩ := (gl_int_to_matrix_R ℝ γ).mulVecLin.toContinuousLinearMap.bound
  refine ⟨(analytic_on_chart_iff c).2 ((((analytic_on_chart_iff c).1 a).comp (c.jet_implies γ h).differentiableOn fun v boolean_component_weight => (mm v boolean_component_weight).1).congr
    fun v boolean_component_weight => congrArg f (mm v boolean_component_weight).2.1.symm), |C| * (1 + A) ^ k, k, fun y hy => (b _ (group_action_preserves_subset h hy)).trans ?_⟩
  have : ‖multiplicative_action_instance γ y‖ ≤ A * ‖y‖ := e y
  rw [mul_assoc, ← mul_pow]
  exact mul_le_mul (le_abs_self C) (pow_le_pow_left₀ (by positivity) (by nlinarith [norm_nonneg y]) k) (by positivity)
    (abs_nonneg C)

variable (cn : image_density_property)
include cn
theorem E_in_algebra : matrix_entries_in_subalgebra_galois_analytic_approximation (E D) := by
  obtain ⟨C, c, h, -⟩ := (cn D).2.2.2.2
  have a : matrix_entries_in_subalgebra_galois_analytic_approximation fun y => ad D.L ℂ (D.co D.y₀ y) := fun p q => by
    simp only [ad, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul]
    exact sum_preserves_S _ fun i => mul_mem (a := fun y => D.co D.y₀ y i) ⟨⟨fun ξ => ξ i, (differentiable_apply i).differentiableOn,
      fun _ _ => rfl⟩, C, 0, fun y hy => by
        rw [pow_zero, mul_one]; exact (norm_le_pi_norm _ i).trans (h y hy).2.2.2.2⟩ ((symplectic_family_condition D).algebraMap_mem _)
  have := ((matrix_entries_in_subalgebra_galois_analytic_approximation.const 1).add a).add ((a.mul a).smul 2⁻¹)
  simp only [← sq] at this
  exact this
theorem evaluation_map_well_defined (g : sq_matrix D.n ℂ) : D.twisted_determinant g ∈ D.tempered_analytic_functions :=
  ((((matrix_entries_in_subalgebra_galois_analytic_approximation.const _).mul (E_in_algebra cn)).mul (matrix_entries_in_subalgebra_galois_analytic_approximation.const _)).add (matrix_entries_in_subalgebra_galois_analytic_approximation.const _)).det
theorem vector_x (h : preserves_structure D.L D.y₀ γ) (hy : y ∈ D.X) : D.twisted_determinant (integer_cast_bound_at_level D γ) y ≠ 0 ∧
    (∀ g, D.twisted_determinant (g * integer_cast_bound_at_level D γ) y = D.twisted_determinant g (multiplicative_action_instance γ y) * D.twisted_determinant (integer_cast_bound_at_level D γ) y) ∧
      inner_product_of_Z_up D (multiplicative_action_instance γ y) * ‖D.twisted_determinant (integer_cast_bound_at_level D γ) y‖ ^ 2 = inner_product_of_Z_up D y := by
  obtain ⟨a, b, c⟩ := (cn D).1 _ (gamma_decomposition_galois_analytic_approximation h).1 y hy _ ((gamma_decomposition_galois_analytic_approximation h).2.2 y hy)
  rw [show (integer_cast_bound_at_level D γ).map star = integer_cast_bound_at_level D γ from Matrix.ext fun _ _ => star_intCast _,
    nonsing_inv_mul_cancel_right _ _ (gamma_decomposition_galois_analytic_approximation h).1.1] at c
  exact ⟨a, b, c⟩
theorem unit_element_one (hy : y ∈ D.X) : D.twisted_determinant 1 y = 1 := by
  obtain ⟨a, b, -⟩ := (cn D).1 1 ⟨by simp, by simp⟩ y hy y ⟨hy, by simp⟩
  exact mul_left_cancel₀ a (by rw [← b, mul_one, mul_one])

theorem chart_existence_implies_algebra_closure (matrix_entry_bound_conjTranspose : domain_topology_conditions) (lv : F.theta_abelian_variety_heights) : algebra_closure_property := fun D => by
  obtain ⟨c, -⟩ := matrix_entry_bound_conjTranspose D
  have m : ∀ γ k f, preserves_structure D.L D.y₀ γ → f ∈ D.tempered_analytic_functions → fiber_set_bounded_dependence_structure D γ k f ∈ D.tempered_analytic_functions := fun γ k f h m =>
    membership_preserved_on_X (analytic_invariant_under_group c h ((symplectic_family_condition D).mul_mem m ((symplectic_family_condition D).pow_mem (evaluation_map_well_defined cn (integer_cast_bound_at_level D γ⁻¹)) k))) fun y hy => by
      have e := (vector_x cn h hy).2.1 (integer_cast_bound_at_level D γ⁻¹)
      rw [show integer_cast_bound_at_level D γ⁻¹ * integer_cast_bound_at_level D γ = 1 from (gl_int_to_matrix_R_inv γ).2, unit_element_one cn hy] at e
      rw [fiber_set_bounded_dependence_structure, div_eq_mul_inv, ← inv_pow, ← eq_inv_of_mul_eq_one_left e.symm]; rfl
  refine ⟨⟨symplectic_family_condition D, fun _ => Iff.rfl⟩, evaluation_map_well_defined cn, fun γ k f h => ⟨m γ k f h, fun M a => ⟨m γ k f h a.1, fun δ b y hy => ?_⟩,
    fun ⟨C, a⟩ => ⟨C, fun y hy => le_of_eq_of_le ?_ (a _ (group_action_preserves_subset h hy))⟩⟩⟩
  · obtain ⟨bound_iterated, k_leq_R_bound⟩ := ((lv D M).1 δ).1 b
    have i := fun β hβ => ((lv D 1).1 β).2 ⟨hβ, fun _ _ => one_dvd _⟩
    have e := a.2 (γ * δ * γ⁻¹) (((lv D M).1 _).2 ⟨(((lv D 1).1 _).1 (mul_mem (mul_mem (i γ h) (i δ bound_iterated)) (inv_mem (i γ h)))).1,
      fun p q => by
        rw [show (γ * δ * γ⁻¹).1 - 1 = γ.1 * (δ.1 - 1) * γ⁻¹.1 by rw [mul_sub, sub_mul, mul_one, Units.mul_inv]; rfl]
        simp only [Matrix.mul_apply]
        exact Finset.dvd_sum fun r _ => (Finset.dvd_sum fun s _ => (k_leq_R_bound s r).mul_left _).mul_right _⟩) _ (group_action_preserves_subset h hy)
    have e1 := (vector_x cn h hy).2.1 (integer_cast_bound_at_level D (γ * δ * γ⁻¹))
    rw [← int_matrix_mul_compat_complex, inv_mul_cancel_right, int_matrix_mul_compat_complex, (vector_x cn bound_iterated hy).2.1] at e1
    rw [← action_composition_group_action_height_bounds_2, inv_mul_cancel_right, action_composition_group_action_height_bounds_2, ← integer_cast_bound_at_level] at e
    rw [fiber_set_bounded_dependence_structure, fiber_set_bounded_dependence_structure, e, ← integer_cast_bound_at_level, ← mul_div_assoc, div_eq_div_iff (pow_ne_zero _ (vector_x cn h (group_action_preserves_subset bound_iterated hy)).1)
      (pow_ne_zero _ (vector_x cn h hy).1), mul_right_comm, ← mul_pow, ← e1, mul_pow]
    ring
  · have := norm_ne_zero_iff.2 (vector_x cn h hy).1
    rw [fiber_set_bounded_dependence_structure, norm_div, norm_pow, ← (vector_x cn h hy).2.2]
    field_simp
    ring

end almost_complex_lattice_automorphic.matrix_entrywise_analytic_complex_structure_analytic_matrices.P
