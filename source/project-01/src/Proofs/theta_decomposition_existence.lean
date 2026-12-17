import Proofs.theta_abelian_heights_2
import Proofs.torsion_scalar_equiv_bounds
set_option autoImplicit false

namespace theta_abelian_variety_heights.P.matrix_constraint_torus
open theta_abelian_variety_heights.P.complex_analytic_structure

theorem move {g : ℕ} {I J G T : Type} [Fintype I] [Fintype J] [AddCommGroup G] [AddCommGroup T] {e : Q →+* ℂ} {Λ : AddSubgroup (Fin g → ℂ)}
    {u : AddSubgroup ((Fin g → ℂ) × G)} {H : Matrix (Fin g) (Fin g) ℂ} {ϑ : (Fin g → ℂ) → I → ℂ} {y : G → I → Q} (f : theta_structure_theta_abelian_variety_heights e Λ u H ϑ y)
    (θ : G ≃+ T) (σ : I ≃ J) (x : T → J → Q) (p : ∀ P, sieve_parameter_conditions (y P) (x (θ P) ∘ σ)) :
    ∃ u', theta_structure_theta_abelian_variety_heights e Λ u' H (fun z => ϑ z ∘ σ.symm) x := by
  obtain ⟨u', m⟩ : ∃ u' : AddSubgroup ((Fin g → ℂ) × T), ∀ z a, (z, a) ∈ u' ↔ (z, θ.symm a) ∈ u :=
    ⟨u.comap ((AddMonoidHom.id _).prodMap θ.symm.toAddMonoidHom), fun _ _ => Iff.rfl⟩
  have k : ∀ z, (∃ a, (z, a) ∈ u) → ∃ a, (z, a) ∈ u' := fun z ⟨a, h⟩ => ⟨θ a, (m _ _).2 (by rwa [θ.symm_apply_apply])⟩
  refine ⟨u', ⟨f.base.lattice_span, f.base.proj_comp_distrib, fun a => (f.base.mvpoly_eq_sum_monomials_from_support _).imp fun z h => (m z a).2 h, ⟨fun z => ?_, fun a h => ?_⟩,
      fun z n n0 h => k z (f.base.tor z n n0 h)⟩,
    ⟨f.fin_measurable.star_self_adjoint_expression, differentiable_pi.2 fun j => differentiable_pi.1 f.fin_measurable.diff (σ.symm j),
      fun l hl => (f.fin_measurable.affine_transform l hl).imp fun χ h => ⟨h.1, fun z => funext fun j => congrFun (h.2 z) (σ.symm j)⟩⟩,
    fun z h => f.ne z (lift_2 σ h), fun z a h => ?_, fun z w c h => f.inj z w c (lift_2 σ h), fun z c η h => k z (f.all z c _ (all e σ h))⟩
  · rw [m, map_zero]
    exact f.base.ker.1 z
  · exact θ.symm.map_eq_zero_iff.1 (f.base.ker.2 _ ((m _ _).1 h))
  · obtain ⟨κ, hκ⟩ := f.val z _ ((m _ _).1 h)
    obtain ⟨c, -, hc⟩ := p (θ.symm a)
    rw [θ.apply_symm_apply] at hc
    exact ⟨_, val e σ hκ hc⟩

theorem G_base_variable (mod : exists_reduction_family) (implies_4 : torus_fourier_theta_series) (vr : equivalence_of_conditions) (preliminaries_imply_period_matrix_exists : period_matrix_exists) {ι T D : Type} [Fintype ι] [AddCommGroup T] [AddCommGroup D] {k : irreducible_bounded_degree} [NumberField k]
    {R β : ℕ} {x : T → ι → Q} {ξ : D → ι → Q} {τ : D →+ T} (M : height_bound_setup k R β x ξ τ) (e : Q →+* ℂ) :
    ∃ (A : bounded_height_framework_2.gaussian_theta_transformations.proper_integral_group_scheme k) (_ : cover_data_theta_abelian_variety_heights A (Fintype.card ι)) (θ : main_structure_unitary_approximation_setup A ≃+ T), (∀ a, CompatibleResidueMapClass k (x a) → ∃ P, θ (up A P) = a) ∧
      ∃ (Λ : AddSubgroup (Fin A.dim → ℂ)) (u H ϑ : _), theta_structure_theta_abelian_variety_heights e Λ u H ϑ x := by
  obtain ⟨L, G, q, -⟩ := mod ι T D k R β x ξ τ M
  obtain ⟨A, c, θ, σ, h1, h2, -⟩ := vr k ι T x L q.box_set q.closure_under_ops_3 M.inj (fun y residual_vector h => M.cut y residual_vector fun p hp => by
    obtain ⟨P, hP⟩ := eval_2 p
    have := hP 1 y
    rw [one_smul, one_pow, one_mul] at this
    exact this.symm.trans (h P fun a c => (hP c _).trans (mul_eq_zero_of_right _ (hp a)))) M.map_aeval_2.join_adjoin_refinement fun γ a =>
      (implies_4 ι T D k R β x ξ τ M γ.toRingEquiv fun z m => γ.commutes ⟨z, m⟩).elim fun ρ h => ⟨ρ a, h a⟩
  obtain ⟨y, Ω, j, Λ, u, E⟩ := preliminaries_imply_period_matrix_exists k A _ c e
  obtain ⟨H, ϑ, t1, -, t2, bound_on_bind_one_pow_height_bound_parameters, symplectic_action_implies_matrix_en, height_decrease_and_nor_bound_conclusion⟩ := E.coefficient_true_branch
  obtain ⟨u', f⟩ := move ⟨E.base, t1, t2, bound_on_bind_one_pow_height_bound_parameters, symplectic_action_implies_matrix_en, height_decrease_and_nor_bound_conclusion⟩ θ σ x (h1 y E.main_result_3_2)
  exact ⟨A, c, θ, h2, Λ, u', H, _, f⟩

end theta_abelian_variety_heights.P.matrix_constraint_torus

theorem theta_abelian_variety_heights.P.mul_cancel_right_of_inv (mod : theta_abelian_variety_heights.exists_reduction_family) (implies_4 : theta_abelian_variety_heights.torus_fourier_theta_series) (vr : theta_abelian_variety_heights.equivalence_of_conditions) (preliminaries_imply_period_matrix_exists : theta_abelian_variety_heights.period_matrix_exists) : theta_abelian_variety_heights.existence_of_theta_decomposition := by
  intro ι T D _ _ _ k R β x ξ τ M e
  have : NumberField k := @NumberField.mk k _ _ M.fd
  obtain ⟨A, -, -, -, h⟩ := theta_abelian_variety_heights.P.matrix_constraint_torus.G_base_variable mod implies_4 vr preliminaries_imply_period_matrix_exists M e
  exact ⟨_, h⟩
