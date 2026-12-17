import Proofs.lie_adjugation_intertwining
import Proofs.matrix_ring_hom_map
import Proofs.holomorphic_domain_equivalence

set_option autoImplicit false
noncomputable section
namespace almost_complex_lattice_automorphic.lie_adjugation_intertwining.commutant_eigenvalue_transfer
open Matrix

theorem torsion_subgroup_trivial (ad : weight_decomposition_proximity.q_properties) : commutant_commutation_property := fun D _ β m ω c =>
  ((weight_decomposition_proximity.pure_shimura_bounds_composite_structure.group_G_membership.1 ((((ad D).2.1 3 _ (by norm_num)).2 dvd_rfl).1 ⟨β, m, rfl⟩).1.1).2 ω c).symm

theorem move (tr : matrix_determinant_diophantine_approximation.lie_algebra_padic_definitions) (cn : matrix_entrywise_analytic_complex_structure_analytic_matrices.image_density_property) (property_B_monotone_in_R : matrix_entrywise_analytic_complex_structure_analytic_matrices.algebra_closure_property) (lv : F.theta_abelian_variety_heights) : nonvanishing_jacobian_property := by
  intro D y₁ m
  have e := rebased_domain_same_X D y₁ m
  obtain ⟨-, -, -, h, j, -, delta_x_expansion_sum, delta_eq_difference, h_main_implication⟩ := tr (rebased_domain D y₁ m) D (1 : sq_matrix D.n ℝ) ⟨rank_one.trans (Fintype.card_fin _), rfl,
    fun x : vec_2 D.n ℝ => show (1 : sq_matrix D.n ℝ) * almost_complex_lattice_automorphic.ad D.L ℝ x = almost_complex_lattice_automorphic.ad D.L ℝ ((1 : sq_matrix D.n ℝ) *ᵥ x) * (1 : sq_matrix D.n ℝ) by simp, (congrArg (· ∈ D.X) (one_mulVec y₁)).mpr m⟩
  obtain ⟨𝓜, M⟩ := (property_B_monotone_in_R (rebased_domain D y₁ m)).1
  have z (y) (p : y ∈ D.X) : j y ≠ 0 := fun z => by
    obtain ⟨C, c, g, -⟩ := (cn (rebased_domain D y₁ m)).2.2.2.2
    exact (g y (e.ge p)).1.ne (by rw [← (delta_eq_difference y (e.ge p)).1, z]; simp)
  refine ⟨fun y => (j y)⁻¹, fun y p => inv_ne_zero (z y p), fun Γ l k f a => ⟨(M _).1 (mul_mem (pow_mem ((M _).2 delta_x_expansion_sum) k) ((M f).2
    ⟨(show (fun x => f ((1 : sq_matrix D.n ℝ) *ᵥ x)) = f from funext fun x => congrArg f (one_mulVec x)) ▸ (h f).1 a.1.1, e.symm ▸ a.1.2⟩)),
    fun (γ : gl_int D.n) g (y : vec_2 D.n ℝ) p => ?_⟩⟩
  have r := (cn D).2.2.1 γ (((lv D 3).1 γ).1 (l g)).1
  have commutator_prop_imp (h : sq_matrix D.n ℝ) (r : matrix_entrywise_analytic_complex_structure_analytic_matrices.uniformly_expressible_family D h) (G : sq_matrix D.n ℂ) (s : h.map Complex.ofReal = G) :
      D.twisted_determinant G y * j y = j (h *ᵥ y) * (rebased_domain D y₁ m).twisted_determinant G y := by
    subst s
    exact (congrArg (fun x => matrix_determinant_diophantine_approximation.real_part_of_2i_mu D h x * j y) (one_mulVec y)).symm.trans
      ((h_main_implication h h (show h * (1 : sq_matrix D.n ℝ) = (1 : sq_matrix D.n ℝ) * h by simp)).2.2 r y p)
  have q := (inv_mul_eq_iff_eq_mul₀ (z _ (r.2 y (e.le p)))).2 (((eq_mul_inv_iff_mul_eq₀ (z y (e.le p))).2
    (commutator_prop_imp _ r (γ.1.map (Int.cast : ℤ → ℂ)) (Matrix.ext fun _ _ => Complex.ofReal_intCast _))).trans (mul_assoc _ _ _))
  exact (congrArg ((j (multiplicative_action_instance γ y))⁻¹ ^ k * ·) (a.2 γ g y (e.le p))).trans ((mul_assoc _ _ _).symm.trans ((congrArg (· * f y)
    ((mul_pow _ _ k).symm.trans ((congrArg (· ^ k) q).trans (mul_pow _ _ k)))).trans (mul_assoc _ _ _)))

theorem residue_zero_iff_valuation_lt_one_etale_ring_hom (hc : Lie.main_structural_properties) (co : Lie.coefficient_integral_formula) (ad : weight_decomposition_proximity.q_properties) (tr : matrix_determinant_diophantine_approximation.lie_algebra_padic_definitions) (cn : matrix_entrywise_analytic_complex_structure_analytic_matrices.image_density_property) (property_B_monotone_in_R : matrix_entrywise_analytic_complex_structure_analytic_matrices.algebra_closure_property) (lv : F.theta_abelian_variety_heights) : eigenvalue_transfer_property :=
  main_result_lie_type hc co (move tr cn property_B_monotone_in_R lv) (lie_commutation_implies_target hc co (torsion_subgroup_trivial ad))
end almost_complex_lattice_automorphic.lie_adjugation_intertwining.commutant_eigenvalue_transfer
