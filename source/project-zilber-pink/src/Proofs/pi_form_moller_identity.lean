import Proofs.symmetric_analytic_derivatives

set_option autoImplicit false
noncomputable section
namespace approximation_growth_bounds.P
open matrix_quadratic_form_bounds Matrix Complex Filter Topology
open matrix_quadratic_form_bounds.good_uniformization_hypotheses (upper_triangle_function finset_inr_univ sym restrict_upper transcendence_flatness_framework)
variable {g M : ℕ}

abbrev unitary_embedding (p : finset_inr_univ g) : triplet_structure g := sym (Pi.single p 1)
def c_i_in_E (p : finset_inr_univ g) (f : Fin g → Fin g → ℂ) : ℂ := ∑ q : Fin g × Fin g, Real.pi * I * unitary_embedding p q.1 q.2 * f q.1 q.2
theorem pi_form_preserves_property {ν : Type} {φ : ν → upper_triangle_function g → ℂ} {b : ℕ} (p : finset_inr_univ g) {f : Fin g → Fin g → upper_triangle_function g → ℂ} (h : ∀ i j, transcendental_witness φ b (f i j)) :
    transcendental_witness φ b fun v => c_i_in_E p fun i j => f i j v := transcendental_witness.height_sum_le_bounded_arithmetic_instances_3 _ fun q => (h q.1 q.2).sandwich_mul_distrib _
theorem pi_form_additive (p : finset_inr_univ g) (f f' : Fin g → Fin g → ℂ) : c_i_in_E p (fun i j => f i j + f' i j) = c_i_in_E p f + c_i_in_E p f' := by
  simp only [c_i_in_E, mul_add, Finset.sum_add_distrib]
theorem pi_form_scalar_sum_exchange (p : finset_inr_univ g) (f : Fin g → Fin g → Fin g → ℂ) (a : Fin g → ℂ) :
    ∑ k, c_i_in_E p (f k) * a k = c_i_in_E p fun i j => ∑ k, f k i j * a k := by
  simp only [c_i_in_E, Finset.sum_mul, Finset.mul_sum, mul_assoc]; exact Finset.sum_comm
theorem pi_form_symmetrized_bilinear (p : finset_inr_univ g) (x y : Fin g → ℂ) :
    c_i_in_E p (fun i j => y i * x j + y j * x i) = 2 * Real.pi * I * (x ⬝ᵥ unitary_embedding p *ᵥ y) := by
  have h : ∀ x y : Fin g → ℂ, c_i_in_E p (fun i j => y j * x i) = Real.pi * I * (x ⬝ᵥ unitary_embedding p *ᵥ y) := fun x y => by
    simp only [c_i_in_E, Fintype.sum_prod_type, dotProduct, mulVec, Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
  rw [pi_form_additive, h]
  simp only [mul_comm (y _)]
  rw [h, dotProduct_mulVec y, ← mulVec_transpose, sym_transpose_eq_self, dotProduct_comm]; ring

section
variable (weighted_step_sum : analytic_framework_hypotheses) (twisted_eval_hom : p_henselian_separation_property) (hM : auxiliary_structure_hypotheses_transcendence_flatness_framework g M) (p : finset_inr_univ g) {μ : (congruent_mod_n g → ℂ) → upper_triangle_function g → ℂ} (f : mu_axioms μ) {v : upper_triangle_function g} (boolean_component_weight : v ∈ divisibility_structure g)
include weighted_step_sum twisted_eval_hom hM f boolean_component_weight
theorem moller_character_formula : matrix_analytic_at v (shifted_basis_vector M p v) (fun u => μ 1 u / spec_condition_a M u) (c_i_in_E p fun i j => μ (w_of_WEx_identity M v i j) v / spec_condition_a M v) := by
  simpa only [Pi.one_apply, mul_one, c_i_in_E] using theta_function_sum_identity weighted_step_sum f boolean_component_weight twisted_eval_hom hM p (const_one_is_polynomial weighted_step_sum)
theorem moller_column_decomposition : ∃ d : Fin g → ℂ, (∀ j, matrix_analytic_at v (shifted_basis_vector M p v) (fun u => μ (fun x => x j) u / spec_condition_a M u) (d j)) ∧
    ∀ k, (d ᵥ* (shifted_basis_orthogonal M v)⁻¹) k = c_i_in_E p (fun i j => μ (W_cubed_zero M v i j k) v / spec_condition_a M v) +
      ((fun l => μ (tau_scales_unit_v M v l) v / spec_condition_a M v) ᵥ* (unitary_embedding p * (2 * Real.pi * I : ℂ) • h_lift_zmod M v)) k := by
  refine ⟨fun l => c_i_in_E p fun i j => μ (fun u => w_of_WEx_identity M v i j u * u l) v / spec_condition_a M v,
    fun j => theta_function_sum_identity weighted_step_sum f boolean_component_weight twisted_eval_hom hM p (coordinate_projection_is_polynomial_theta_series_analytic_framework weighted_step_sum j), fun k => ?_⟩
  have c := fun z i => moderate_growth_mul weighted_step_sum (const_satisfies_growth weighted_step_sum z) (matrix_coefficient_is_polynomial weighted_step_sum M v i)
  have e : ∀ i j, ∑ l, μ (fun u => w_of_WEx_identity M v i j u * u l) v / spec_condition_a M v * (shifted_basis_orthogonal M v)⁻¹ l k = μ (W_cubed_zero M v i j k) v / spec_condition_a M v +
      (h_lift_zmod M v i k * (μ (tau_scales_unit_v M v j) v / spec_condition_a M v) + h_lift_zmod M v j k * (μ (tau_scales_unit_v M v i) v / spec_condition_a M v)) := fun i j => by
    simp only [div_mul_eq_mul_div, ← Finset.sum_div, ← mul_div_assoc, ← add_div]
    rw [← measure_polynomial_expansion weighted_step_sum f boolean_component_weight (pair_function_is_polynomial weighted_step_sum v i j), ← f.sandwich_mul_distrib, ← f.sandwich_mul_distrib, ← f.add' (member_implies_in_span weighted_step_sum boolean_component_weight) (c _ _) (c _ _),
      ← f.add' (member_implies_in_span weighted_step_sum boolean_component_weight) (triple_function_is_polynomial weighted_step_sum v i j k) (moderate_growth_add weighted_step_sum (c _ _) (c _ _))]
    congr 2; funext u; simp only [w_of_WEx_identity, W_cubed_zero]; ring
  refine (pi_form_scalar_sum_exchange p (fun l i j => μ (fun u => w_of_WEx_identity M v i j u * u l) v / spec_condition_a M v) _).trans ?_
  simp only [e]
  rw [pi_form_additive, pi_form_symmetrized_bilinear p _ fun i => h_lift_zmod M v i k, Matrix.mul_smul, vecMul_smul]
  rfl
end

theorem derivation_is_inner_adjoint : implies_analyticity_conditions := by
  intro weighted_step_sum analytic_framework_implies_fourier_decomposition twisted_eval_hom cons_vector_def g M hM
  have equivalence_invariance_statement := moment_conditions_from_parameters weighted_step_sum analytic_framework_implies_fourier_decomposition cons_vector_def hM
  have galois_invariance_of_dense_set := moment_conditions_construction weighted_step_sum cons_vector_def hM
  have nb : ∀ v ∈ divisibility_structure g, ∀ᶠ u in 𝓝 v, u ∈ divisibility_structure g := fun v boolean_component_weight => (weighted_step_sum g).2.2.2.2.1.mem_nhds boolean_component_weight
  have ne : ∀ v ∈ divisibility_structure g, ∀ i j c, section_retraction_structure M (exp_decay_factor i + exp_decay_factor j) c 1 v ≠ 0 := fun v boolean_component_weight => ((twisted_eval_hom g M hM).2.2 v boolean_component_weight).1
  have n1 : ∀ v ∈ divisibility_structure g, ∀ i, section_retraction_structure M (exp_decay_factor (some i)) 0 1 v ≠ 0 := fun v boolean_component_weight i => by simpa [exp_decay_factor] using ne v boolean_component_weight (some i) none 0
  have n0 : ∀ v ∈ divisibility_structure g, spec_condition_a M v ≠ 0 := fun v boolean_component_weight => nonvanishing_of_opaque_evaluation twisted_eval_hom hM boolean_component_weight 0
  have exponential_growth_bounds_4 : ∀ v ∈ divisibility_structure g, (shifted_basis_orthogonal M v).det ≠ 0 := fun v boolean_component_weight => ((twisted_eval_hom g M hM).2.2 v boolean_component_weight).2.1
  let o : separating_model_data g M := fun _ => ⟨0, hM.to_nat_primrec⟩
  have inv_apply_2 : ∀ i j, transcendental_witness (real_to_complex M) 1 fun v => spec_condition_a M v / section_retraction_structure M (exp_decay_factor i + exp_decay_factor j) 0 1 v := fun i j =>
    transcendental_witness.projection_2 (φ := real_to_complex M) (.inr (.inr ((i, j), o)))
  have i_two_ge_one : ∀ i, transcendental_witness (real_to_complex M) 1 fun v => spec_condition_a M v / section_retraction_structure M (exp_decay_factor (some i)) 0 1 v := fun i => by simpa [exp_decay_factor] using inv_apply_2 (some i) none
  have h_proj_coord_ratio : ∀ {μ}, mu_axioms μ → ∀ v ∈ divisibility_structure g, ∀ k, μ (tau_scales_unit_v M v k) v / spec_condition_a M v =
      ∑ j, μ (fun x => x j) v / spec_condition_a M v * (shifted_basis_orthogonal M v)⁻¹ j k := fun f v boolean_component_weight k => by
    have := measure_polynomial_expansion (M := M) weighted_step_sum f boolean_component_weight (const_one_is_polynomial weighted_step_sum) k
    simp only [Pi.one_apply, one_mul] at this
    simp only [div_mul_eq_mul_div, ← Finset.sum_div, ← this]
  let d2 := fun (p : finset_inr_univ g) (μ : (congruent_mod_n g → ℂ) → upper_triangle_function g → ℂ) v => c_i_in_E p fun i j => μ (w_of_WEx_identity M v i j) v / spec_condition_a M v
  let d3 := fun (p : finset_inr_univ g) (μ : (congruent_mod_n g → ℂ) → upper_triangle_function g → ℂ) k v => c_i_in_E p fun i j => μ (W_cubed_zero M v i j k) v / spec_condition_a M v
  let ρ : finset_inr_univ g → upper_triangle_function g → triplet_structure g := fun p v => of fun l k => (d3 p (section_retraction_structure M (exp_decay_factor (some l)) 0) k v -
    (1 : triplet_structure g) l k * d2 p (section_retraction_structure M (exp_decay_factor (some l)) 0) v) * (spec_condition_a M v / section_retraction_structure M (exp_decay_factor (some l)) 0 1 v)
  have h_minkowski_constructions : ∀ p l k, transcendental_witness (real_to_complex M) 91 fun v => ρ p v l k := fun p l k =>
    ((pi_form_preserves_property p fun i j => (equivalence_invariance_statement _ _).h_main_implication i j k).sub_2 ((pi_form_preserves_property p (equivalence_invariance_statement _ _).delta_eq_difference).sandwich_mul_distrib _)).mul (i_two_ge_one l)
  let h : upper_triangle_function g → triplet_structure g := fun v => (2 * Real.pi * I : ℂ) • h_lift_zmod M v
  have d_a_param : ∀ p, ∀ v ∈ divisibility_structure g, matrix_degree_bounded v (shifted_basis_vector M p v) (shifted_basis_orthogonal M) ((ρ p v + unitary_embedding p * h v) * shifted_basis_orthogonal M v) := fun p v boolean_component_weight => by
    have hB := mul_nonsing_inv _ (exponential_growth_bounds_4 v boolean_component_weight).isUnit
    choose d hd e using fun l => moller_column_decomposition weighted_step_sum twisted_eval_hom hM p (equivalence_invariance_statement (exp_decay_factor (some l)) 0).f boolean_component_weight
    have k : matrix_degree_bounded v (shifted_basis_vector M p v) (shifted_basis_orthogonal M) (of fun l j => (d l j - shifted_basis_orthogonal M v l j * d2 p (section_retraction_structure M (exp_decay_factor (some l)) 0) v) *
        (spec_condition_a M v / section_retraction_structure M (exp_decay_factor (some l)) 0 1 v)) := fun l j => by
      have a := n1 v boolean_component_weight l
      have b := n0 v boolean_component_weight
      refine (((hd l j).bounded_div_instance (moller_character_formula weighted_step_sum twisted_eval_hom hM p (equivalence_invariance_statement _ _).f boolean_component_weight) (div_ne_zero a b)).congr
        ((nb v boolean_component_weight).mono fun u hu => div_div_div_cancel_right₀ (n0 u hu) _ _)).eq ?_
      simp only [shifted_basis_orthogonal, of_apply, d2]; field_simp
    convert k using 1
    refine Eq.trans (congrArg (· * shifted_basis_orthogonal M v) (Eq.symm ?_)) (nonsing_inv_mul_cancel_right _ _ (exponential_growth_bounds_4 v boolean_component_weight).isUnit)
    ext l k
    have a := n1 v boolean_component_weight l
    have b := n0 v boolean_component_weight
    have q : (fun i => section_retraction_structure M (exp_decay_factor (some l)) 0 (tau_scales_unit_v M v i) v / spec_condition_a M v) =
        (section_retraction_structure M (exp_decay_factor (some l)) 0 1 v / spec_condition_a M v) • Pi.single l 1 := by
      funext i
      rw [h_proj_coord_ratio (equivalence_invariance_statement _ _).f v boolean_component_weight, Pi.smul_apply, Pi.single_apply, smul_eq_mul, if_congr eq_comm rfl rfl, ← Matrix.one_apply,
        ← hB, Matrix.mul_apply, Finset.mul_sum]
      exact Finset.sum_congr rfl fun j _ => by simp only [shifted_basis_orthogonal, of_apply]; field_simp
    have e' := e l k
    rw [q, smul_vecMul, single_one_vecMul, Pi.smul_apply, smul_eq_mul] at e'
    have : (of (fun l j => (d l j - shifted_basis_orthogonal M v l j * d2 p (section_retraction_structure M (exp_decay_factor (some l)) 0) v) * (spec_condition_a M v / section_retraction_structure M (exp_decay_factor (some l)) 0 1 v)) *
        (shifted_basis_orthogonal M v)⁻¹) l k = ((d l ᵥ* (shifted_basis_orthogonal M v)⁻¹) k - (shifted_basis_orthogonal M v * (shifted_basis_orthogonal M v)⁻¹) l k * d2 p (section_retraction_structure M (exp_decay_factor (some l)) 0) v) *
          (spec_condition_a M v / section_retraction_structure M (exp_decay_factor (some l)) 0 1 v) := by
      simp only [Matrix.mul_apply, of_apply, vecMul, dotProduct, Finset.sum_mul, ← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun j _ => by ring
    rw [this, hB, e']
    simp only [Matrix.add_apply, ρ, of_apply, d3, h, Matrix.row]; field_simp; ring
  have dA : ∀ p, ∀ v ∈ divisibility_structure g, matrix_degree_bounded v (shifted_basis_vector M p v) (fun u => (shifted_basis_orthogonal M u)⁻¹) (-((shifted_basis_orthogonal M v)⁻¹ * (ρ p v + unitary_embedding p * h v))) := fun p v boolean_component_weight => by
    simpa only [Matrix.mul_assoc, mul_nonsing_inv _ (exponential_growth_bounds_4 v boolean_component_weight).isUnit, Matrix.mul_one] using (d_a_param p v boolean_component_weight).action_preserves_membership (exponential_growth_bounds_4 v boolean_component_weight)
  have h_diff_2 : ∀ p a, ∃ D, transcendental_witness (real_to_complex M) 200 D ∧ ∀ v ∈ divisibility_structure g, matrix_analytic_at v (shifted_basis_vector M p v) (real_to_complex M a) (D v) := by
    rintro p (c | ⟨c, k⟩ | ⟨⟨i, j⟩, c⟩)
    · exact ⟨_, (pi_form_preserves_property p (galois_invariance_of_dense_set c).delta_eq_difference).mono, fun v boolean_component_weight => moller_character_formula weighted_step_sum twisted_eval_hom hM p (galois_invariance_of_dense_set c).f boolean_component_weight⟩
    · refine ⟨_, ((pi_form_preserves_property p fun i j => (galois_invariance_of_dense_set c).h_main_implication i j k).mono.sub_2 (transcendental_witness.height_sum_le_bounded_arithmetic_instances_3 Finset.univ fun l => ((galois_invariance_of_dense_set c).delta_x_expansion_sum l).mul (h_minkowski_constructions p l k))).mono,
        fun v boolean_component_weight => ?_⟩
      obtain ⟨d, hd, e⟩ := moller_column_decomposition weighted_step_sum twisted_eval_hom hM p (galois_invariance_of_dense_set c).f boolean_component_weight
      refine ((matrix_analytic_at.height_sum_le_bounded_arithmetic_instances_3 Finset.univ fun j => (hd j).mul (dA p v boolean_component_weight j k)).congr
        ((nb v boolean_component_weight).mono fun u hu => (h_proj_coord_ratio (galois_invariance_of_dense_set c).f u hu k).symm)).eq ?_
      have q : (fun l => tau_condition M c (tau_scales_unit_v M v l) v / spec_condition_a M v) = (fun j => tau_condition M c (fun x => x j) v / spec_condition_a M v) ᵥ* (shifted_basis_orthogonal M v)⁻¹ :=
        funext (h_proj_coord_ratio (galois_invariance_of_dense_set c).f v boolean_component_weight)
      rw [Finset.sum_add_distrib]
      change (d ᵥ* _) k + ((fun j => tau_condition M c (fun x => x j) v / spec_condition_a M v) ᵥ* _) k =
        _ - ((fun l => tau_condition M c (tau_scales_unit_v M v l) v / spec_condition_a M v) ᵥ* ρ p v) k
      rw [vecMul_neg, ← vecMul_vecMul, ← q, vecMul_add, e]
      simp only [Pi.neg_apply, Pi.add_apply, h]; ring
    · let a : triangular_action_conditions g M := .inr (.inr ((i, j), c))
      refine ⟨_, (((pi_form_preserves_property p (equivalence_invariance_statement (exp_decay_factor i + exp_decay_factor j) fun i => c i).delta_eq_difference).mul ((transcendental_witness.projection_2 a).mul (transcendental_witness.projection_2 a))).neg_2).mono, fun v boolean_component_weight => ?_⟩
      have a1 := ne v boolean_component_weight i j fun i => c i
      have b := n0 v boolean_component_weight
      refine (((matrix_analytic_at.const 1).bounded_div_instance (moller_character_formula weighted_step_sum twisted_eval_hom hM p (equivalence_invariance_statement _ _).f boolean_component_weight) (div_ne_zero a1 b)).congr
        (Eventually.of_forall fun u => one_div_div _ _)).eq ?_
      simp only [a, real_to_complex]; field_simp; ring
  refine ⟨fun a v boolean_component_weight => ?_, fun p => ⟨fun a => ?_, fun k => ?_, ?_⟩⟩
  · rcases a with c | ⟨c, k⟩ | ⟨⟨i, j⟩, c⟩
    · exact ((galois_invariance_of_dense_set c).f.analytic _ (const_one_is_polynomial weighted_step_sum) v (member_implies_in_span weighted_step_sum boolean_component_weight)).fun_div ((equivalence_invariance_statement 0 0).f.analytic _ (const_one_is_polynomial weighted_step_sum) v (member_implies_in_span weighted_step_sum boolean_component_weight)) (n0 v boolean_component_weight)
    · obtain ⟨D, -, hD⟩ := h_diff_2 ⟨(k, k), le_rfl⟩ (.inr (.inl (c, k)))
      exact (hD v boolean_component_weight).1
    · exact ((equivalence_invariance_statement 0 0).f.analytic _ (const_one_is_polynomial weighted_step_sum) v (member_implies_in_span weighted_step_sum boolean_component_weight)).fun_div ((equivalence_invariance_statement _ _).f.analytic _ (const_one_is_polynomial weighted_step_sum) v (member_implies_in_span weighted_step_sum boolean_component_weight))
        (ne v boolean_component_weight i j _)
  · obtain ⟨D, h1, h2⟩ := h_diff_2 p a
    exact h1.congr fun v boolean_component_weight => (h2 v boolean_component_weight).2
  · refine (((((pi_form_preserves_property p (equivalence_invariance_statement (exp_decay_factor (some k.1.1) + exp_decay_factor (some k.1.2)) 0).delta_eq_difference).mul (inv_apply_2 (some k.1.1) (some k.1.2))).sub_2
      ((pi_form_preserves_property p (equivalence_invariance_statement (exp_decay_factor (some k.1.1)) 0).delta_eq_difference).mul (i_two_ge_one k.1.1))).sub_2
      ((pi_form_preserves_property p (equivalence_invariance_statement (exp_decay_factor (some k.1.2)) 0).delta_eq_difference).mul (i_two_ge_one k.1.2))).sandwich_mul_distrib (2 * Real.pi * I)⁻¹).mono.congr fun v boolean_component_weight => ?_
    have analytic := fun q => ((twisted_eval_hom g M hM).1 q v boolean_component_weight).1
    have s : matrix_analytic_at v (shifted_basis_vector M p v) (fun u => u k + min_gap_nnreal M u k) (weighted_sum_construction_probabilistic_independence_bounds M v p k) := (matrix_analytic_at.add
      ⟨(ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : finset_inr_univ g => ℂ) k).analyticAt v, rfl⟩ ⟨analytic k, rfl⟩).eq (by
        rw [ContinuousLinearMap.fderiv, weighted_sum_construction_probabilistic_independence_bounds, of_apply, Pi.add_apply,
          fderiv_pi (φ := fun q u => min_gap_nnreal M u q) fun q => (analytic q).differentiableAt]
        rfl)
    have x := ((matrix_analytic_at.const (2 * Real.pi * I)).mul s).comp analyticAt_cexp (hasDerivAt_exp _)
    have H := fun k => moller_character_formula weighted_step_sum twisted_eval_hom hM p (equivalence_invariance_statement k 0).f boolean_component_weight
    have a1 := n1 v boolean_component_weight k.1.1
    have a2 := n1 v boolean_component_weight k.1.2
    have a3 := ne v boolean_component_weight (some k.1.1) (some k.1.2) 0
    have b := n0 v boolean_component_weight
    have y := ((H (exp_decay_factor (some k.1.1) + exp_decay_factor (some k.1.2))).bounded_div_instance ((H _).mul (H _))
      (mul_ne_zero (div_ne_zero a1 b) (div_ne_zero a2 b))).congr (h := fun u => ex (u k + min_gap_nnreal M u k))
      ((nb v boolean_component_weight).mono fun u hu => by
        have := n0 u hu; have := n1 u hu k.1.1; have := n1 u hu k.1.2
        simp only [((twisted_eval_hom g M hM).2.2 u hu).2.2.2 k]; field_simp)
    have z := x.2.symm.trans y.2
    have w : exp (2 * Real.pi * I * (v k + min_gap_nnreal M v k)) = _ := ((twisted_eval_hom g M hM).2.2 v boolean_component_weight).2.2.2 k
    rw [w, zero_mul, zero_add] at z
    have t := two_pi_I_ne_zero
    generalize 2 * (Real.pi : ℂ) * I = κ at t z ⊢
    field_simp at z ⊢
    linear_combination z
  · let β : upper_triangle_function g → triplet_structure g := fun v => of fun k l => 2 * Real.pi * I * c_i_in_E p fun i j => section_retraction_structure M 0 0 (W_Ex_zero_if_EE_eigen M v i j k l) v / spec_condition_a M v
    refine ⟨fun v => fromBlocks (-ρ p v) (unitary_embedding p) (β v) (ρ p v)ᵀ, ?_, fun v boolean_component_weight i j => ?_⟩
    · rintro (i | i) (j | j)
      exacts [(h_minkowski_constructions p i j).neg_2.mono, transcendental_witness.const _, ((pi_form_preserves_property p fun a b => (equivalence_invariance_statement 0 0).commutator_prop_imp a b i j).sandwich_mul_distrib _).mono, (h_minkowski_constructions p j i).mono]
    have h1 := nonsing_inv_mul _ (exponential_growth_bounds_4 v boolean_component_weight).isUnit
    have h2 := mul_nonsing_inv _ (exponential_growth_bounds_4 v boolean_component_weight).isUnit
    have h3 : (shifted_basis_orthogonal M v)⁻¹ᵀ * (shifted_basis_orthogonal M v)ᵀ = 1 := by rw [← transpose_mul, h2, transpose_one]
    have h4 : (shifted_basis_orthogonal M v)ᵀ * (shifted_basis_orthogonal M v)⁻¹ᵀ = 1 := by rw [← transpose_mul, h1, transpose_one]
    have un : ∀ X : triplet_structure g, (shifted_basis_orthogonal M v)ᵀ * ((shifted_basis_orthogonal M v)⁻¹ᵀ * X * (shifted_basis_orthogonal M v)⁻¹) * shifted_basis_orthogonal M v = X := fun X => by
      rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, h4, Matrix.one_mul, Matrix.mul_assoc, h1, Matrix.mul_one]
    have d_n_times_sum_squared_plus_one : (2 * Real.pi * I : ℂ) • factorial_power_bound_inductive_growth_and_conjugacy_bounds M v = (shifted_basis_orthogonal M v)ᵀ * h v * shifted_basis_orthogonal M v := by
      simp only [h, h_lift_zmod, Matrix.mul_smul, Matrix.smul_mul, un]
    have hT : (h v)ᵀ = h v := by ext i j; simp only [h, transpose_apply, Matrix.smul_apply, matrix_entry_symmetry M v i j]
    have diff_on : matrix_degree_bounded v (shifted_basis_vector M p v) sym ((shifted_basis_orthogonal M v)⁻¹ * unitary_embedding p * (shifted_basis_orthogonal M v)⁻¹ᵀ) := fun i j => ⟨sym_entry_analytic i j v, by
      rw [← sym_is_symm_inv (X := _ * _ * _) (by simp [transpose_mul, sym_transpose_eq_self, Matrix.mul_assoc])]
      change _ = sym (shifted_basis_vector M p v) i j
      generalize shifted_basis_vector M p v = Δ
      simp only [sym, of_apply]
      split_ifs <;> exact DFunLike.congr_fun (ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : finset_inr_univ g => ℂ) _).fderiv Δ⟩
    have hom_exists : matrix_degree_bounded v (shifted_basis_vector M p v) (fun u => (2 * Real.pi * I : ℂ) • factorial_power_bound_inductive_growth_and_conjugacy_bounds M u) ((shifted_basis_orthogonal M v)ᵀ * (β v + h v * unitary_embedding p * h v) * shifted_basis_orthogonal M v) := by
      have f := (equivalence_invariance_statement 0 0).f
      have hH := member_implies_in_span weighted_step_sum boolean_component_weight
      let D : triplet_structure g := of fun k l => c_i_in_E p fun i j => section_retraction_structure M 0 0 (fun u => w_of_WEx_identity M v i j u * (u k * u l)) v / spec_condition_a M v
      have e : (2 * Real.pi * I : ℂ) • ((shifted_basis_orthogonal M v)⁻¹ᵀ * D * (shifted_basis_orthogonal M v)⁻¹) = β v + h v * unitary_embedding p * h v := by
        ext k l
        have c := fun z i j => moderate_growth_mul weighted_step_sum (const_satisfies_growth weighted_step_sum z) (pair_function_is_polynomial (M := M) weighted_step_sum v i j)
        have e1 : ∀ i j, ∑ b, (∑ a, section_retraction_structure M 0 0 (fun u => w_of_WEx_identity M v i j u * (u a * u b)) v / spec_condition_a M v * (shifted_basis_orthogonal M v)⁻¹ a k) *
            (shifted_basis_orthogonal M v)⁻¹ b l = section_retraction_structure M 0 0 (W_Ex_zero_if_EE_eigen M v i j k l) v / spec_condition_a M v + (h_lift_zmod M v i l * h_lift_zmod M v k j + h_lift_zmod M v j l * h_lift_zmod M v k i) := by
          intro i j
          have b := n0 v boolean_component_weight
          have r : ∀ b, ∑ a, section_retraction_structure M 0 0 (fun u => w_of_WEx_identity M v i j u * (u a * u b)) v * (shifted_basis_orthogonal M v)⁻¹ a k =
              section_retraction_structure M 0 0 (fun u => w_of_WEx_identity M v i j u * tau_scales_unit_v M v k u * u b) v := fun b => by
            have := measure_polynomial_expansion (M := M) weighted_step_sum f boolean_component_weight (moderate_growth_mul weighted_step_sum (pair_function_is_polynomial (M := M) weighted_step_sum v i j) (coordinate_projection_is_polynomial_theta_series_analytic_framework weighted_step_sum b)) k
            refine (Finset.sum_congr rfl fun a _ => ?_).trans (this.symm.trans ?_)
            · congr 2; funext u; ring
            · congr 1; funext u; ring
          simp only [div_mul_eq_mul_div, ← Finset.sum_div, r]
          rw [← measure_polynomial_expansion weighted_step_sum f boolean_component_weight (moderate_growth_mul weighted_step_sum (pair_function_is_polynomial weighted_step_sum v i j) (matrix_coefficient_is_polynomial weighted_step_sum M v k)), div_add' _ _ _ b]
          have s := f.height_sum_le_bounded_arithmetic_instances_3 weighted_step_sum hH Finset.univ ![1, h_lift_zmod M v i k, h_lift_zmod M v i l, h_lift_zmod M v j k, h_lift_zmod M v j l, h_lift_zmod M v k l,
            h_lift_zmod M v i l * h_lift_zmod M v k j + h_lift_zmod M v j l * h_lift_zmod M v k i]
            (F := ![W_Ex_zero_if_EE_eigen M v i j k l, w_of_WEx_identity M v j l, w_of_WEx_identity M v j k, w_of_WEx_identity M v i l, w_of_WEx_identity M v i k, w_of_WEx_identity M v i j, 1]) fun r => by
              fin_cases r
              exacts [quadruple_function_is_polynomial weighted_step_sum v _ _ _ _, pair_function_is_polynomial weighted_step_sum v _ _, pair_function_is_polynomial weighted_step_sum v _ _, pair_function_is_polynomial weighted_step_sum v _ _, pair_function_is_polynomial weighted_step_sum v _ _, pair_function_is_polynomial weighted_step_sum v _ _,
                const_one_is_polynomial weighted_step_sum]
          simp only [Fin.sum_univ_succ, Fin.sum_univ_zero, cons_val_zero, cons_val_succ, theta_function_vanishing_at_zero weighted_step_sum boolean_component_weight twisted_eval_hom hM, mul_zero,
            zero_add, add_zero, one_mul] at s
          rw [spec_condition_a, ← s]; congr 2; funext u
          simp only [W_Ex_zero_if_EE_eigen, w_of_WEx_identity, Pi.one_apply, matrix_entry_symmetry M v j k, matrix_entry_symmetry M v i k]; ring
        simp only [Matrix.smul_apply, smul_eq_mul, Matrix.mul_apply (M := _ * D), Matrix.mul_apply (N := D), transpose_apply, D,
          of_apply, mul_comm ((shifted_basis_orthogonal M v)⁻¹ _ k), pi_form_scalar_sum_exchange, e1]
        rw [pi_form_additive, pi_form_symmetrized_bilinear p (fun j => h_lift_zmod M v k j) fun i => h_lift_zmod M v i l, mul_add, Matrix.mul_assoc]
        simp only [h, Matrix.mul_smul, Matrix.smul_mul, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
        rfl
      rw [← e, Matrix.mul_smul, Matrix.smul_mul, un]
      exact fun k l => ((matrix_analytic_at.const _).mul (theta_function_sum_identity weighted_step_sum f boolean_component_weight twisted_eval_hom hM p (moderate_growth_mul weighted_step_sum (coordinate_projection_is_polynomial_theta_series_analytic_framework weighted_step_sum k) (coordinate_projection_is_polynomial_theta_series_analytic_framework weighted_step_sum l)))).eq (by
        rw [zero_mul, zero_add]; rfl)
    have formal_derivative_coeffwise : matrix_degree_bounded v (shifted_basis_vector M p v) (fun u => (shifted_basis_orthogonal M u)ᵀ) ((shifted_basis_orthogonal M v)ᵀ * ((ρ p v)ᵀ + h v * unitary_embedding p)) := fun i j =>
      (d_a_param p v boolean_component_weight j i).eq (by
        rw [← transpose_apply (_ * _), transpose_mul, transpose_add, transpose_mul, hT, sym_transpose_eq_self])
    have := ((((matrix_degree_bounded.const 1).fin_curry_equiv diff_on (matrix_degree_bounded.const 0) (matrix_degree_bounded.const 1)).mul ((matrix_degree_bounded.const 1).fin_curry_equiv (matrix_degree_bounded.const 0) hom_exists (matrix_degree_bounded.const 1))).mul
      ((dA p v boolean_component_weight).fin_curry_equiv (matrix_degree_bounded.const 0) (matrix_degree_bounded.const 0) formal_derivative_coeffwise) i j).2
    rw [d_n_times_sum_squared_plus_one, block_matrix_identity h1 h2 h3, ← d_n_times_sum_squared_plus_one] at this
    exact this

end approximation_growth_bounds.P
