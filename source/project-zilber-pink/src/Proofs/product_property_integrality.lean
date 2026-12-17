import Proofs.proportional_cancellation

set_option autoImplicit false
noncomputable section
namespace automorphic_transfer_framework.T
open MvPolynomial almost_complex_lattice_automorphic almost_complex_lattice_automorphic.transfer_structure_congruence almost_complex_lattice_automorphic.transfer_structure_congruence.subspace_data_structure
open Finsupp (mapDomain)
open matrix_quadratic_form_bounds (triplet_structure valid_params_probabilistic_independence_bounds)
open matrix_quadratic_form_bounds.F (ring_like_structure_on_relation theta_specialization)
open theta_series_lie_algebra.C (monomial_to_poly eval_monomial_symmetric_algebra_coefficients)
variable {A κ κ' ι : Type} {X W : Set A} {φ : A → κ → ℂ} {φ' : A → κ' → ℂ} {ψ : A → ι → ℂ}

theorem lift (c : ring_like_structure_on_relation X (theta_specialization φ) W) (h : ∀ p ∈ X, ∃ (m : ℕ) (μ : A → ℂ), μ p ≠ 0 ∧ ∀ i, ∃ Q : MvPolynomial κ' ℂ,
    Q.IsHomogeneous m ∧ ∀ q ∈ X, eval (φ' q) Q = μ q * φ q i) : ring_like_structure_on_relation X (theta_specialization φ') W := separation_iff_pointwise.2 ⟨(separation_iff_pointwise.1 c).1, fun p a b => by
  obtain ⟨n, P, hP, z, z0⟩ := (separation_iff_pointwise.1 c).2 p a b
  obtain ⟨m, μ, m0, k⟩ := h p a
  choose Q hQ modular_e4 using k
  have e : ∀ q ∈ X, eval (φ' q) (bind₁ Q P) = μ q ^ n * eval (φ q) P := fun q u => by
    rw [theta_series_lie_algebra.eval_bind_eval, ← solution_constraints.hom_preserves_smul hP]
    exact congrArg (eval · P) (funext fun i => modular_e4 i q u)
  exact ⟨_, bind₁ Q P, hP.aeval _ hQ, fun q w => by rw [e q ((separation_iff_pointwise.1 c).1 w), z q w, mul_zero],
    (e p a).trans_ne (mul_ne_zero (pow_ne_zero _ m0) z0)⟩⟩
theorem product_property_transfer (c : ring_like_structure_on_relation X (theta_specialization fun p => top_level_sigma_equals_base (φ p) (ψ p)) W) (h : ∀ p ∈ X, φ' p ≠ 0 ∧ ψ p ≠ 0 ∧ ∃ (m : ℕ) (μ : A → ℂ), μ p ≠ 0 ∧
    ∀ i, ∃ Q : MvPolynomial κ' ℂ, Q.IsHomogeneous m ∧ ∀ q ∈ X, eval (φ' q) Q = μ q * φ q i) :
    ring_like_structure_on_relation X (theta_specialization fun p => top_level_sigma_equals_base (φ' p) (ψ p)) W := lift c fun p a => by
  obtain ⟨u, v, m, μ, m0, k⟩ := h p a
  obtain ⟨i, u⟩ := Function.ne_iff.1 u
  obtain ⟨j, v⟩ := Function.ne_iff.1 v
  refine ⟨m + 1, fun q => ψ q j ^ m * φ' q i ^ 1 * μ q, mul_ne_zero (mul_ne_zero (pow_ne_zero _ v) (pow_ne_zero _ u)) m0, fun t => ?_⟩
  obtain ⟨Q, hQ, modular_e4⟩ := k t.1
  obtain ⟨G, hG, e⟩ := pad_prefix {()} (fun _ => Q) (fun _ => MvPolynomial.X t.2) (fun _ _ => ⟨hQ, isHomogeneous_X _ _⟩) i j
  exact ⟨G, hG, fun q w => by rw [e, Finset.sum_singleton, modular_e4 q w, eval_X, top_level_sigma_equals_base]; ring⟩
theorem scalar_multiple_property_integrality_embedding_bounded (c : ring_like_structure_on_relation X (theta_specialization φ) W) (h : ∀ p ∈ X, ψ p ≠ 0) : ring_like_structure_on_relation X (theta_specialization fun p => top_level_sigma_equals_base (φ p) (ψ p)) W := lift c fun p a =>
  let ⟨j, v⟩ := Function.ne_iff.1 (h p a)
  ⟨1, fun q => ψ q j, v, fun i => ⟨MvPolynomial.X (i, j), isHomogeneous_X _ _, fun _ _ => (eval_X _).trans (mul_comm _ _)⟩⟩
theorem constant_factor_removal {v : κ → ℂ} (c : ring_like_structure_on_relation X (theta_specialization fun p => top_level_sigma_equals_base v (ψ p)) W) : ring_like_structure_on_relation X (theta_specialization ψ) W := lift c fun _ _ =>
  ⟨1, 1, one_ne_zero, fun i => ⟨C (v i.1) * MvPolynomial.X i.2, isHomogeneous_C_mul_X _ _, fun _ _ => by simp⟩⟩
theorem zmod_char_group_homomorphism {v : κ → ℂ} (v0 : v ≠ 0) (h : ∀ p ∈ X, φ p ≠ 0) : ring_like_structure_on_relation X (theta_specialization φ) {p ∈ X | valid_params_probabilistic_independence_bounds v (φ p)} :=
  separation_iff_pointwise.2 ⟨fun _ h => h.1, fun p a b => by_contra fun c => by
    obtain ⟨i, u⟩ := Function.ne_iff.1 v0
    have e : φ p = (φ p i / v i) • v := _root_.funext fun j => by_contra fun n => c ⟨1, C (v i) * MvPolynomial.X j - C (v j) * MvPolynomial.X i,
      (isHomogeneous_C_mul_X _ _).sub (isHomogeneous_C_mul_X _ _), fun q ⟨_, s, _, w⟩ => by
        simp only [w, map_sub, map_mul, eval_C, eval_X, Pi.smul_apply, smul_eq_mul]; ring, fun z => n (by
        simp only [map_sub, map_mul, eval_C, eval_X] at z
        rw [Pi.smul_apply, smul_eq_mul, div_mul_eq_mul_div, eq_div_iff u]
        linear_combination z)⟩
    exact b ⟨a, _, fun z => h p a (by rw [e, z, zero_smul]), e⟩⟩
theorem membership_propagation (c : ring_like_structure_on_relation X (theta_specialization φ) W) {p q : A} (m : p ∈ W) (a : q ∈ X) (h : valid_params_probabilistic_independence_bounds (φ p) (φ q)) : q ∈ W := by
  obtain ⟨T, s, rfl⟩ := c
  exact ⟨a, fun f u => (theta_series_lie_algebra.relation_at_zero (s u) h).2 (m.2 f u)⟩
theorem assoc_rewriting {g r M : ℕ} {𝔲 : theta_series_lie_algebra.Sub r} (D : theta_series_lie_algebra.cell_lifting_data g r M 𝔲) (t : A → triplet_structure (g + r)) (h : ∀ p ∈ X, theta_series_lie_algebra.co M (t p) ≠ 0 ∧ ψ p ≠ 0)
    (c : ring_like_structure_on_relation X (theta_specialization fun p => top_level_sigma_equals_base (D.θ (t p)) (ψ p)) W) : ring_like_structure_on_relation X (theta_specialization fun p => top_level_sigma_equals_base (theta_series_lie_algebra.co M (t p)) (ψ p)) W :=
  let ⟨N, hN⟩ := theta_series_lie_algebra.C.exists_uniform_degree D
  product_property_transfer c fun p a => ⟨(h p a).1, (h p a).2, N, 1, one_ne_zero, fun i =>
    ⟨monomial (D.α i) 1, isHomogeneous_monomial _ (hN i), fun _ _ => eval_monomial_symmetric_algebra_coefficients _ _ _⟩⟩
variable (x : full_theorem_hypotheses) {D E : data_bundle_almost_complex_lattice_automorphic} {e : Fin D.n ⊕ Fin D.n ≃ Fin E.n} (h : is_product_embedding e) {M : ℕ} (ad_J_is_idempotent_cubed : 3 ∣ M)
include x h ad_J_is_idempotent_cubed
theorem bounded_fn_prod {w : ℕ} {f f' : vec_2 D.n ℝ → ℂ} (u : D.symplectic_change_of_basis M w f) (u' : D.symplectic_change_of_basis M w f') :
    E.symplectic_change_of_basis M w fun z => f (fun i => z (e (.inl i))) * f' fun i => z (e (.inr i)) :=
  ⟨matrix_entrywise_analytic_complex_structure_analytic_matrices.P.membership_preserved_on_X ((matrix_entrywise_analytic_complex_structure_analytic_matrices.P.symplectic_family_condition E).mul_mem (x := fun z => f fun i => z (e (.inl i))) (y := fun z => f' fun i => z (e (.inr i)))
    (left_inclusion_preserves_class h x.ch u.1) (right_inclusion_preserves_class h x.ch u'.1)) fun _ _ => rfl, fun γ g z b => by
    obtain ⟨α, a, β, a', rfl⟩ := (mem_special_subset_iff_pair h x.lv ad_J_is_idempotent_cubed γ).1 g
    obtain ⟨y, y', rfl⟩ := sumElimReindex_surjective e z
    obtain ⟨c, c'⟩ := (product_domain_iff h y y').1 b
    dsimp only
    rw [action_pair_decompose, sumElimReindex_inl_recovers_x, sumElimReindex_inr_recovers_xprime, sumElimReindex_inl_recovers_x, sumElimReindex_inr_recovers_xprime, unit_pair_map_cast, product_map_multiplicative h x.ch c c', u.2 α a y c, u'.2 β a' y' c']
    ring⟩
theorem base_compatibility_under_embedding [Fintype κ] [Fintype κ'] {θ : vec_2 D.n ℝ → κ → ℂ} {Θ : vec_2 E.n ℝ → κ' → ℂ} {𝒯 𝒮} (B : D.Base M θ 𝒯) (B₂ : E.Base M Θ 𝒮)
    (y y' : A → vec_2 D.n ℝ) (hy : ∀ p ∈ X, y p ∈ D.X ∧ y' p ∈ D.X ∧ ψ p ≠ 0)
    (c : ring_like_structure_on_relation X (theta_specialization fun p => top_level_sigma_equals_base (top_level_sigma_equals_base (θ (y p)) (θ (y' p))) (ψ p)) W) : ring_like_structure_on_relation X (theta_specialization fun p => top_level_sigma_equals_base (Θ (vec_concat e (y p) (y' p))) (ψ p)) W := by
  obtain ⟨s, c⟩ := separation_iff_pointwise.1 c
  obtain ⟨k, -, triple_y_one_one_y_inv⟩ := B.full
  obtain ⟨l, p_adic_prime_nonzero, lift_to_zmod_p_pow⟩ := B₂.full
  have m := fun p a => (product_domain_iff h _ _).2 ⟨(hy p a).1, (hy p a).2.1⟩
  refine sub_2 (fun p => top_level_sigma_equals_base (θ (y p)) (θ (y' p))) s fun p a b => ?_
  obtain ⟨j, P, hP, z, z0⟩ := c p a b
  refine ⟨B₂.model.ne _ (m p a), (hy p a).2.2, (P ^ l).support, fun d => (P ^ l).coeff d, j * l, k * j, 1, one_ne_zero,
    fun d w => ⟨mv_poly_monomial_degree_bound (hP.pow _) w, ?_⟩, fun q w => by rw [← eval_as_sum_monomials, map_pow, z q w, zero_pow p_adic_prime_nonzero.ne'],
    by rw [← eval_as_sum_monomials, map_pow]; exact pow_ne_zero _ z0⟩
  have f : ∀ π : κ × κ → κ, D.symplectic_change_of_basis M (k * (j * l)) fun u => monomial_to_poly (θ u) (mapDomain π (mapDomain Prod.fst d)) := fun π => (triple_y_one_one_y_inv _ _).2
    ⟨_, isHomogeneous_monomial 1 ((map_domain_degree_preserved _ _).trans ((map_domain_degree_preserved _ d).trans (mv_poly_monomial_degree_bound (hP.pow _) w))), fun _ _ => by rw [eval_monomial_symmetric_algebra_coefficients, one_mul]⟩
  have f := bounded_fn_prod x h ad_J_is_idempotent_cubed (f Prod.fst) (f Prod.snd)
  rw [show k * (j * l) = l * (k * j) by ring] at f
  obtain ⟨Q, hQ, modular_e4⟩ := (lift_to_zmod_p_pow _ _).1 f
  exact ⟨Q, hQ, fun q w => by rw [← modular_e4 _ (m q w), sumElimReindex_inl_recovers_x, sumElimReindex_inr_recovers_xprime, monomial_factorization_pairwise, Pi.one_apply, one_mul]⟩
end automorphic_transfer_framework.T
