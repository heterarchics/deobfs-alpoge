import Proofs.span_submodule_heights
set_option autoImplicit false

namespace theta_abelian_variety_heights.P.stabilizer_of_intermediate_field
open Matrix
variable {ι κ : Type} (δ : Q →+* Q) {x x' y y' z : ι → Q}
theorem cross_term_matrix (h : sieve_parameter_conditions x y) : sieve_parameter_conditions y x := by
  obtain ⟨c, a, e⟩ := h
  exact ⟨c⁻¹, inv_ne_zero a, by rw [e, inv_smul_smul₀ a]⟩
theorem sqrt_eight_lambda_eta (h : sieve_parameter_conditions x y) (h' : sieve_parameter_conditions y z) : sieve_parameter_conditions x z := by
  obtain ⟨c, a, e⟩ := h
  obtain ⟨c', a', e'⟩ := h'
  exact ⟨c * c', mul_ne_zero a a', by rw [e, e', smul_smul]⟩
theorem map_subst_x (h : sieve_parameter_conditions x y) : sieve_parameter_conditions (δ ∘ x) (δ ∘ y) := by
  obtain ⟨c, a, rfl⟩ := h
  exact ⟨δ c, (_root_.map_ne_zero δ).2 a, funext fun i => δ.map_mul c (y i)⟩
theorem sigma_fst_is_type_fn [Fintype κ] (M : Matrix ι κ Q) (h : ∀ i j, δ (M i j) = M i j) (v : κ → Q) : M *ᵥ (δ ∘ v) = δ ∘ (M *ᵥ v) := funext fun i => by
  show ∑ j, M i j * δ (v j) = δ (∑ j, M i j * v j)
  rw [_root_.map_sum]
  exact Finset.sum_congr rfl fun j _ => by rw [δ.map_mul, h]
theorem equiv_fin_to_finsupp (e : ℕ) (x : ι → Q) : product_powers e (δ ∘ x) = δ ∘ product_powers e x := funext fun w => (_root_.map_prod δ (fun s => x (w s)) Finset.univ).symm
theorem delta_commutes_with_frac_ring_poly_relation_properties_3 (x : ι → Q) (y : κ → Q) : to_function (δ ∘ x) (δ ∘ y) = δ ∘ to_function x y := funext fun p => (δ.map_mul (x p.1) (y p.2)).symm
theorem mapped_generator [Fintype ι] (L : arithmetic_geometry_heights ι) (h : sieve_parameter_conditions x x') (h' : sieve_parameter_conditions y y') : sieve_parameter_conditions (ad_equiv_t_scalar_action L x y) (ad_equiv_t_scalar_action L x' y') := by
  obtain ⟨c, a, rfl⟩ := h
  obtain ⟨c', a', rfl⟩ := h'
  refine ⟨c * c * (c' * c'), mul_ne_zero (mul_ne_zero a a) (mul_ne_zero a' a'), Eq.trans (congrArg (L *ᵥ ·) (funext fun p => ?_)) (mulVec_smul L _ _)⟩
  simp only [to_function, product_powers, Fin.prod_univ_two, Pi.smul_apply, smul_eq_mul]
  ring
theorem matrix_power (h : sieve_parameter_conditions (to_function x y) (to_function x' y')) (x0 : x ≠ 0) (residual_vector : y ≠ 0) : sieve_parameter_conditions x x' := by
  obtain ⟨c, -, e⟩ := h
  obtain ⟨j, hj⟩ := Function.ne_iff.1 residual_vector
  have q : x = (c * y' j / y j) • x' := funext fun i => by
    have w : x i * y j = c * (x' i * y' j) := congrFun e (i, j)
    show x i = c * y' j / y j * x' i
    rw [div_mul_eq_mul_div, eq_div_iff hj, w]
    ring
  exact ⟨_, fun a => x0 (by rw [q, a, zero_smul]), q⟩
end theta_abelian_variety_heights.P.stabilizer_of_intermediate_field

open theta_abelian_variety_heights.P.stabilizer_of_intermediate_field in
theorem theta_abelian_variety_heights.P.implies_4 (ex_mem_degree_sum : theta_abelian_variety_heights.exists_reduction_family) : theta_abelian_variety_heights.torus_fourier_theta_series := by
  intro ι T D _ _ _ k R β x ξ τ m γ hγ
  obtain ⟨L₀, G, q, -⟩ := ex_mem_degree_sum ι T D k R β x ξ τ m
  obtain ⟨L, hL, curry_pair⟩ : ∃ L : theta_abelian_variety_heights.arithmetic_geometry_heights ι, (∀ i j, L i j ∈ k) ∧ theta_abelian_variety_heights.additive_characteroid_structure x L := by
    obtain ⟨c, pair_eliminate, hx⟩ := q.exact
    exact ⟨c • L₀, fun i j => k.mul_mem pair_eliminate (q.closure_under_ops_3 i j), m.ext _ hx⟩
  have nz : ∀ (δ : Q →+* Q) a, δ ∘ x a ≠ 0 := fun δ a z => curry_pair.ne a (funext fun i => (_root_.map_eq_zero δ).1 (congrFun z i))
  have ex : ∀ δ : Q →+* Q, (∀ z ∈ k, δ z = z) → ∀ a, ∃ b, sieve_parameter_conditions (δ ∘ x a) (x b) := fun δ h a => (q.cut _ (nz δ a)).1 (by
    rw [equiv_fin_to_finsupp, sigma_fst_is_type_fn δ G fun i j => h _ (q.closure_under_ops_2 i j), (q.cut _ (curry_pair.ne a)).2 ⟨a, 1, one_ne_zero, (one_smul _ _).symm⟩]
    exact funext fun _ => δ.map_zero)
  choose ρ hρ using ex γ.toRingHom hγ
  choose σ hσ using ex γ.symm.toRingHom fun z a => γ.injective ((γ.apply_symm_apply z).trans (hγ z a).symm)
  have l : ∀ a, σ (ρ a) = a := fun a => m.inj _ _ (theta_abelian_variety_heights.P.stabilizer_of_intermediate_field.sqrt_eight_lambda_eta (cross_term_matrix (hσ _)) (by
    have := map_subst_x γ.symm.toRingHom (cross_term_matrix (hρ a))
    rwa [show γ.symm.toRingHom ∘ γ.toRingHom ∘ x a = x a from funext fun i => γ.symm_apply_apply _] at this))
  have r : ∀ a, ρ (σ a) = a := fun a => m.inj _ _ (theta_abelian_variety_heights.P.stabilizer_of_intermediate_field.sqrt_eight_lambda_eta (cross_term_matrix (hρ _)) (by
    have := map_subst_x γ.toRingHom (cross_term_matrix (hσ a))
    rwa [show γ.toRingHom ∘ γ.symm.toRingHom ∘ x a = x a from funext fun i => γ.apply_symm_apply _] at this))
  have ad : ∀ a b, ρ (a + b) = ρ a + ρ b := fun a b => m.inj _ _ (theta_abelian_variety_heights.P.stabilizer_of_intermediate_field.sqrt_eight_lambda_eta (cross_term_matrix (hρ _)) (matrix_power (y' := x (ρ a - ρ b)) (by
    have := mapped_generator L (hρ a) (hρ b)
    rw [ad_equiv_t_scalar_action, equiv_fin_to_finsupp, equiv_fin_to_finsupp, delta_commutes_with_frac_ring_poly_relation_properties_3, sigma_fst_is_type_fn γ.toRingHom L fun i j => hγ _ (hL i j)] at this
    rw [delta_commutes_with_frac_ring_poly_relation_properties_3]
    exact theta_abelian_variety_heights.P.stabilizer_of_intermediate_field.sqrt_eight_lambda_eta (cross_term_matrix (map_subst_x _ (curry_pair.add a b))) (theta_abelian_variety_heights.P.stabilizer_of_intermediate_field.sqrt_eight_lambda_eta this (curry_pair.add _ _))) (nz γ.toRingHom (a + b)) (nz γ.toRingHom (a - b))))
  exact ⟨⟨⟨ρ, σ, l, r⟩, ad⟩, fun a => cross_term_matrix (hρ a)⟩
