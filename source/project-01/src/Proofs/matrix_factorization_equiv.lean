import Proofs.theta_abelian_heights
import Proofs.teichmuller_polarization
import Proofs.torsion_character_kernel
import Proofs.symplectic_sigma_decomposition
import Proofs.bidegree_group_descent
set_option autoImplicit false

open ring_automorphism_lifting.K

theorem theta_abelian_variety_heights.monomial_factorization_and_group_law_descent.matrix_content {g : ℕ} {W : Matrix (Fin g) (Fin g) ℂ} (h : symmetric_positive_definite_imaginary W) : Continuous (to_int_finsupp 4 W) := by
  have d : Differentiable ℂ (discrete_gaussian_lattice 4 W) := differentiableOn_univ.1
    (analytic_on_mth_order_derivative (Ω := fun _ => W) (z := fun u : Fin g → ℂ => u) isOpen_univ (fun _ _ => differentiableOn_const _) differentiableOn_id (fun _ _ => h) 4).differentiableOn
  refine continuous_pi fun b => structure_differentiable_at_zero.continuous_2 (Ω := W) (k := ((4 : ℕ) : ℝ) ^ 2) ⟨fun z => discrete_gaussian_lattice 4 W z b, differentiable_pi.1 d b, fun a => ?_⟩
  rw [Complex.ofReal_pow, Complex.ofReal_natCast]
  exact congrFun (h.gaussian_power_formula 4 a) b

theorem theta_abelian_variety_heights.P.matrix_factorization_consequence : theta_abelian_variety_heights.transcendence_basis_extension_main := by
  intro h e W c ε θ ex_mem_degree_sum
  obtain ⟨⟨L, hL⟩, T, x, τ, h1, h2, h3⟩ := theta_abelian_variety_heights.monomial_factorization_and_group_law_descent.index_type_constructor e (AddMonoidHom.mk' vanishing_ideal_cone_geometry.replace_form generic_point_structure.additive_sigma_decomposition_and_lattice) generic_point_structure.embedding_dense_range_sigma_decomposition_and_lattice (theta_abelian_variety_heights.monomial_factorization_and_group_law_descent.matrix_content ex_mem_degree_sum.sg) (group_action_lifting.T.teichmuller_lift_degree_bound ex_mem_degree_sum.sg).ne (lattice_reindexing_linear_maps.torsion_character_quotient_representation.kernel_evaluation_formula_torsion_character_quotient_representation ex_mem_degree_sum)
    (fun i i' => by
      obtain ⟨P, p, q⟩ := (group_action_lifting.T.teichmuller_lift_degree_bound ex_mem_degree_sum.sg).law i i' Fin.elim0
      obtain ⟨M, hM⟩ := theta_abelian_variety_heights.monomial_factorization_and_group_law_descent.tensor_product_sum p
      exact ⟨M, fun a b => (hM _ _).symm.trans ((q a b).trans (mul_one _))⟩)
    (group_action_lifting.T.fiber_structure h) fun v l m => by
      obtain ⟨l, rfl⟩ := group_action_lifting.T.polarization_lattice_membership.mem_implies_exists_l.1 m
      exact ⟨_, ex_mem_degree_sum.sg.gaussian_even_power_shift (by decide) v l⟩
  exact ⟨⟨L, fun a b => funext (hL a b)⟩, T, inferInstance, x, τ, T.subtype, Subtype.val_injective, h1, h2, fun v c η q => ⟨⟨_, h3 v c η q⟩, rfl⟩⟩
