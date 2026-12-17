import Proofs.analytic_jacobian_determinant

set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
namespace almost_complex_lattice_automorphic.matrix_determinant_diophantine_approximation.modular_forms_units_bounds
open Matrix Complex Filter Topology Metric almost_complex_lattice_automorphic.L almost_complex_lattice_automorphic.matrix_entrywise_analytic_complex_structure_analytic_matrices.Y almost_complex_lattice_automorphic.Z.ultraproduct_germs_and_hyperfilter
open almost_complex_lattice_automorphic.N (is_good_transform is_fixed_point_condition)
open almost_complex_lattice_automorphic.N.matrix_regularity_and_sqrt (matrix_entrywise_polynomial_growth_bound is_polynomial_function_analytic_geometry_and_lie_algebra analytic_at_subalgebra_matrix_regularity_and_sqrt unit_product stability_inverse analytic_at_iff_subalgebra_membership)
open almost_complex_lattice_automorphic.matrix_entrywise_analytic_complex_structure_analytic_matrices (integer_cast_bound_at_level image_density_property fiber_set_bounded_dependence_structure inner_product_of_Z_up)
open almost_complex_lattice_automorphic.matrix_entrywise_analytic_complex_structure_analytic_matrices.P (zero_mem_V gamma_decomposition_galois_analytic_approximation)
open almost_complex_lattice_automorphic.group_action_analytic_solution (chart_data_structure)
variable {D : data_bundle_almost_complex_lattice_automorphic} {ψ : vec_2 D.n ℝ → ℂ} {k : ℕ} {x : vec_2 D.n ℝ} {Z Z' n : vec_2 D.n ℂ} {P c S : ℝ} {𝒲 : Submodule ℂ (vec_2 D.n ℂ)}

variable (ψ k x Z) in
def val : ℂ := ψ (inverse_branch_def x (D.e2 Z)) / D.twisted_determinant (D.e2 Z) x ^ k
variable (x Z) in
def base_change_data : Prop := ∃ y, is_fixed_point_condition D (D.e2 Z) x y
variable (𝒲) in
def Ab : Prop := ∀ Z ∈ 𝒲, ∀ Z' ∈ 𝒲, ad D.L ℂ Z * ad D.L ℂ Z' = ad D.L ℂ Z' * ad D.L ℂ Z ∧
  ∀ Z'' ∈ 𝒲, ad D.L ℂ Z * ad D.L ℂ Z' * ad D.L ℂ Z'' = 0
theorem Ab.gamma_in_level3_implies_L_property (h : Ab 𝒲) (m : Z ∈ 𝒲) : is_good_transform D (D.e2 Z) := (eventual_algebraicity_holds D).1 _ ((pow_three' _).trans ((h Z m Z m).2 Z m))
theorem Ab.add (h : Ab 𝒲) (m : Z ∈ 𝒲) (m' : Z' ∈ 𝒲) : D.e2 (Z + Z') = D.e2 Z * D.e2 Z' := by
  have h1 := (h Z m Z m).2 Z' m'
  have h2 := (h Z m Z' m').2 Z' m'
  have h3 := (h Z' m' Z m).1
  rw [data_bundle_almost_complex_lattice_automorphic.e2, data_bundle_almost_complex_lattice_automorphic.e2, data_bundle_almost_complex_lattice_automorphic.e2, ad_additive_adjoint_structure_constants]
  generalize ad D.L ℂ Z = A at h1 h2 h3 ⊢
  generalize ad D.L ℂ Z' = B at h1 h2 h3 ⊢
  simp only [sq, mul_add, add_mul, one_mul, mul_one, smul_mul_assoc, mul_smul_comm, ← mul_assoc, h1, h2, h3, zero_mul, smul_zero]
  module
theorem lift_condition_for_members (hx : x ∈ D.X) : base_change_data x 0 := ⟨x, by rw [e2_at_zero_is_one]; exact N.matrix_regularity_and_sqrt.unit_one_diagonal hx⟩
variable (ψ k P c n) in
structure equal_distance_configuration : Prop where
  ok : ∀ x ∈ D.X, ∀ ζ : ℂ, 0 ≤ ζ.im → base_change_data x (ζ • n)
  affine_transform : ∀ x ∈ D.X, ∀ m : ℤ, val ψ k x (((P * m : ℝ) : ℂ) • n) = ψ x
  max_bound_bounded_arithmetic_instances_3_2 : ∀ x ∈ D.X, ∀ S, (∀ s : ℝ, ‖val ψ k x ((s : ℂ) • n)‖ ≤ S) → ∀ t : ℝ, 0 ≤ t → ‖val ψ k x ((I * t) • n)‖ ≤ Real.exp (c * t) * S
theorem equal_distance_configuration.mono (d : equal_distance_configuration ψ k n P c) {c' : ℝ} (l : c ≤ c') : equal_distance_configuration ψ k n P c' := ⟨d.ok, d.affine_transform, fun x hx S h t t0 =>
  (d.max_bound_bounded_arithmetic_instances_3_2 x hx S h t t0).trans (mul_le_mul_of_nonneg_right (Real.exp_le_exp.2 (mul_le_mul_of_nonneg_right l t0))
    ((norm_nonneg _).trans (h 0)))⟩
theorem iterate_le_g_r (t : ℝ) : (I * t).im = t := by rw [I_mul_im, ofReal_re]
variable (cn : image_density_property)
include cn
theorem cocycle_property (h : Ab 𝒲) (hx : x ∈ D.X) (m : Z ∈ 𝒲) (m' : Z' ∈ 𝒲) (o : base_change_data x Z) (o' : base_change_data (inverse_branch_def x (D.e2 Z)) Z') :
    base_change_data x (Z' + Z) ∧ val ψ k x (Z' + Z) = val ψ k (inverse_branch_def x (D.e2 Z)) Z' / D.twisted_determinant (D.e2 Z) x ^ k := by
  have t := (hom_composition_action eventual_algebraicity_holds hx (h.gamma_in_level3_implies_L_property m) (inverse_branch_satisfies_equation o) (h.gamma_in_level3_implies_L_property m')).1 (inverse_branch_satisfies_equation o')
  exact ⟨⟨_, by rw [h.add m' m]; exact t⟩, by rw [val, val, h.add m' m, trace_via_single_entries eventual_algebraicity_holds hx (unit_product (h.gamma_in_level3_implies_L_property m') (h.gamma_in_level3_implies_L_property m)) t,
    ((cn D).1 _ (h.gamma_in_level3_implies_L_property m) x hx _ (inverse_branch_satisfies_equation o)).2.1, mul_pow, div_div]⟩
theorem galois_image_membership {γ : gl_int D.n} (g : preserves_structure D.L D.y₀ γ) (l : ∀ y ∈ D.X, ψ (multiplicative_action_instance γ y) = D.twisted_determinant (integer_cast_bound_at_level D γ) y ^ k * ψ y) (hx : x ∈ D.X)
    (local_coefficient : is_good_transform D (D.e2 Z)) (o : base_change_data x Z) : base_change_data (multiplicative_action_instance γ x) (integer_cast_bound_at_level D γ *ᵥ Z) ∧
      val ψ k (multiplicative_action_instance γ x) (integer_cast_bound_at_level D γ *ᵥ Z) = val ψ k x Z * D.twisted_determinant (integer_cast_bound_at_level D γ) x ^ k := by
  have property_N := eventual_algebraicity_holds
  have a := gamma_decomposition_galois_analytic_approximation g
  have e0 := e2_conjugation_identity a.1 (mul_nonsing_inv _ a.1.1) Z
  have aG : is_good_transform D (D.e2 (integer_cast_bound_at_level D γ *ᵥ Z)) := by rw [e0]; exact unit_product a.1 (unit_product local_coefficient (stability_inverse a.1 (mul_nonsing_inv _ a.1.1)))
  have e1 : D.e2 (integer_cast_bound_at_level D γ *ᵥ Z) * integer_cast_bound_at_level D γ = integer_cast_bound_at_level D γ * D.e2 Z := by rw [e0, mul_assoc, mul_assoc, nonsing_inv_mul _ a.1.1, mul_one]
  have t := inverse_branch_satisfies_equation o
  have s := a.2.2 x hx
  have t2 := (hom_composition_action property_N hx a.1 s aG).2 (by rw [e1]; exact (hom_composition_action property_N hx local_coefficient t a.1).1 (a.2.2 _ t.1) :
    is_fixed_point_condition D _ x (multiplicative_action_instance γ (inverse_branch_def x (D.e2 Z))))
  have delta_eq_difference := (cn D).1 _ local_coefficient x hx _ t
  have e := congrArg (· ^ k) ((((cn D).1 _ a.1 x hx _ s).2.1 _).symm.trans ((congrArg (D.twisted_determinant · x) e1).trans (delta_eq_difference.2.1 _)))
  simp only [mul_pow] at e
  refine ⟨⟨_, t2⟩, ?_⟩
  rw [val, val, trace_via_single_entries property_N s.1 aG t2, l _ t.1, div_mul_eq_mul_div, div_eq_div_iff (pow_ne_zero _ ((cn D).1 _ aG _ s.1 _ t2).1)
    (pow_ne_zero _ delta_eq_difference.1)]
  linear_combination (-ψ (inverse_branch_def x (D.e2 Z))) * e
theorem equal_distance_configuration.conj (d : equal_distance_configuration ψ k n P c) (h : Ab 𝒲) (m : n ∈ 𝒲) {γ : gl_int D.n} (g : preserves_structure D.L D.y₀ γ)
    (l : ∀ y ∈ D.X, ψ (multiplicative_action_instance γ y) = D.twisted_determinant (integer_cast_bound_at_level D γ) y ^ k * ψ y) : equal_distance_configuration ψ k (integer_cast_bound_at_level D γ *ᵥ n) P c := by
  have q := fun x hx (ζ : ℂ) z => galois_image_membership cn g l hx (h.gamma_in_level3_implies_L_property (𝒲.smul_mem ζ m)) (d.ok x hx ζ z)
  simp only [mulVec_smul] at q
  refine ⟨fun y hy => ?_, fun y hy => ?_, fun y hy => ?_⟩ <;> obtain ⟨x, hx, rfl⟩ := g.2.ge hy
  · exact fun ζ z => (q x hx ζ z).1
  · exact fun m => by rw [(q x hx _ (ofReal_im _).ge).2, d.affine_transform x hx, l x hx, mul_comm]
  intro S b t t0
  have j := norm_pos_iff.2 (pow_ne_zero k ((cn D).1 _ (gamma_decomposition_galois_analytic_approximation g).1 x hx _ ((gamma_decomposition_galois_analytic_approximation g).2.2 x hx)).1)
  rw [(q x hx _ (t0.trans_eq (iterate_le_g_r t).symm)).2, norm_mul, ← le_div_iff₀ j, mul_div_assoc]
  exact d.max_bound_bounded_arithmetic_instances_3_2 x hx _ (fun s => (le_div_iff₀ j).2 (by rw [← norm_mul, ← (q x hx _ (ofReal_im _).ge).2]; exact b s)) t t0
theorem analytic_at_product_point (hψ : D.smooth_decay_condition ψ) (c : chart_data_structure D) {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E] {F : E → vec_2 D.n ℂ}
    {p : E} (analytic : AnalyticAt ℂ F p) (ga : ∀ q, is_good_transform D (D.e2 (F q))) {v : Fin c.N → ℂ} (boolean_component_weight : v ∈ c.Ω) (o : base_change_data (c.pt v) (F p)) :
    AnalyticAt ℂ (fun q : E × (Fin c.N → ℂ) => val ψ k (c.pt q.2) (F q.1)) (p, v) := by
  have property_N := eventual_algebraicity_holds
  have approx_of_leq_R : ∀ u, is_good_transform D (D.e2 (c.B *ᵥ u)) := fun u => (property_N D).1 _ (((property_N D).2.2 _ zero_mem_V).2.1 _ (by rw [mulVec_mulVec, c.op.2.2.2.2]))
  have span_of_algebra_map_image : ∀ q : E × (Fin c.N → ℂ), q.2 ∈ c.Ω → ∀ y, is_fixed_point_condition D (D.e2 (F q.1)) (c.pt q.2) y ↔
      is_fixed_point_condition D (D.e2 (F q.1) * D.e2 (c.B *ᵥ q.2)) D.y₀ y := fun q hu y => by
    have tr := (((arc_relation_property_instance D).1 _ zero_mem_V).2 _ (c.bij.1 _ hu).1).2.1
    rw [group_action_analytic_solution.bilinear_symplectic_bounds.co_composition_eq_B_mul c hu] at tr
    exact hom_composition_action property_N zero_mem_V (approx_of_leq_R _) tr (ga _)
  have aG : matrix_entrywise_polynomial_growth_bound (analytic_at_subalgebra_matrix_regularity_and_sqrt (p, v)) fun q : E × (Fin c.N → ℂ) => D.e2 (F q.1) * D.e2 (c.B *ᵥ q.2) :=
    (is_polynomial_function_analytic_geometry_and_lie_algebra.e2 (analytic_at_iff_subalgebra_membership.2 (AnalyticAt.comp (f := Prod.fst) (x := (p, v)) analytic analyticAt_fst))).mul
      (is_polynomial_function_analytic_geometry_and_lie_algebra.e2 (analytic_at_iff_subalgebra_membership.2 (AnalyticAt.comp (f := Prod.snd) (x := (p, v)) (group_action_analytic_solution.analytic_matrix_valued_functions.linear_combination_of_evaluations c.B.mulVecLin v) analyticAt_snd)))
  have t := (span_of_algebra_map_image (p, v) boolean_component_weight _).1 (inverse_branch_satisfies_equation o)
  obtain ⟨m1, -, double_poly_map⟩ := co_exp_ad_eq_xi property_N galois_span zero_mem_V aG (fun q => unit_product (ga _) (approx_of_leq_R _)) t
  refine ((analytic_composition_real_to_complex hψ (m1.mono fun q h => h.1) double_poly_map).div (AnalyticAt.pow (family_in_subalgebra aG D.y₀) k)
    (pow_ne_zero _ ((cn D).1 _ (unit_product (ga _) (approx_of_leq_R _)) _ zero_mem_V _ t).1)).congr ?_
  filter_upwards [m1, (continuous_snd.tendsto (p, v)).eventually (c.op.1.eventually_mem boolean_component_weight)] with q a b
  rw [val, trace_via_single_entries property_N (c.bij.1 _ b).1 (ga _) ((span_of_algebra_map_image q b _).2 a), shift_identity_analytic_inverse_branch _ (c.pt q.2), group_action_analytic_solution.bilinear_symplectic_bounds.co_composition_eq_B_mul c b]
  rfl

end almost_complex_lattice_automorphic.matrix_determinant_diophantine_approximation.modular_forms_units_bounds
