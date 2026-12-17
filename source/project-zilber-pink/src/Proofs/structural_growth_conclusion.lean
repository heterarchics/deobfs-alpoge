import Proofs.cyclotomic_height_bounds
import Proofs.algebraic_closure_countability_3

set_option autoImplicit false
noncomputable section
namespace fast_growing_bounds_algebraic.transcendence_flatness_framework.main_hypotheses_bundle_automorphic_transfer_framework_2
open Matrix Complex MvPolynomial almost_complex_lattice_automorphic almost_complex_lattice_automorphic.data_bundle_almost_complex_lattice_automorphic automorphic_forms_lie_algebra.B almost_complex_lattice_automorphic.matrix_entrywise_analytic_complex_structure_analytic_matrices almost_complex_lattice_automorphic.matrix_entrywise_analytic_complex_structure_analytic_matrices.P almost_complex_lattice_automorphic.transfer_structure_congruence.Ab almost_complex_lattice_automorphic.H
open almost_complex_lattice_automorphic.transcendence_flatness_framework hiding vanishing_ideal_cone_geometry
open almost_complex_lattice_automorphic.transcendence_flatness_framework.P
open almost_complex_lattice_automorphic.transfer_structure_congruence (taylor_determinant SL determinant_cross_symmetry nonvanishing_jacobian_condition relation_M_transitive relation_M_symmetric congruent_mod_N_refl approx_cong_mul approx_cong_of_dvd)
open almost_complex_lattice_automorphic.transfer_structure_congruence.polynomial_vanishing_transfer (cons_vector_def eval_pair_in eval_map_eq_ev)
open almost_complex_lattice_automorphic.group_action_analytic_solution (chart_data_structure)
open scoped IntermediateField

theorem existence_sc_elements {D : data_bundle_almost_complex_lattice_automorphic} (C : D.galois_descent_data_approximation_admissibility) (c : chart_data_structure D) {k R : ℕ} (wz : nonvanishing_jacobian_condition) (disjoint_complement_and_subgroup : determinant_cross_symmetry) (w : good_tuple_structure_polynomial_representation_and_determinant_solvers.p_adic_condition D 3 (C.θ 3) k) {z ζ : ℂ}
    (hq : fast_growing_bounds_algebraic.transcendence_flatness_framework.height_pi_product C c k R z) (epsilon_M : is_admissible_algebraic_number C ζ) (hK : fast_growing_bounds_algebraic.transcendence_flatness_framework.cyclotomic_field_class R ≤ ℚ⟮ζ⟯) (σ : ℂ ≃+* ℂ) (x x' : vec_2 D.n ℝ) (e : σ ζ = ζ)
    (h : C.transfer_relation_at_N σ 1 3 x x') : ∃ s r, Sc C c 3 σ x x' s r ∧ z * r ^ k = σ z * s ^ ((c.N + 1) * k + 1) := by
  obtain ⟨s, r, a⟩ := scaled_matrix C c wz disjoint_complement_and_subgroup three_pos dvd_rfl w (ring_aut_fixes_primitive_root epsilon_M.2 e) h
  obtain ⟨hx, hx', -⟩ := C.wf _ _ _ _ h.choose_spec.1
  obtain ⟨I, hI⟩ : ∃ I, almost_complex_lattice_automorphic.transfer_structure_congruence.taylor_determinant c (coefficient_true_branch C ∘ I) x ≠ 0 := (wz D 3 _ _ _ three_pos dvd_rfl (C.base 3 three_pos dvd_rfl).1 c x hx).2
  obtain ⟨Q, hQ, box_theta_transform, modular_e4⟩ := hq.2 I
  have mQ : map (σ : ℂ →+* ℂ) Q = Q := MvPolynomial.ext _ _ fun ν => by
    rw [coeff_map]; exact ring_aut_fixes_primitive_root (hK (IntermediateField.subset_adjoin _ _ (box_theta_transform ν))) e
  have h1 := modular_e4 x' hx'
  rw [show C.θ 3 x' = s • fun i => σ (C.θ 3 x i) from funext a.2.2.1, solution_constraints.hom_preserves_smul hQ, ← mQ, ← eval_map_eq_ev, ← modular_e4 x hx,
    show almost_complex_lattice_automorphic.transfer_structure_congruence.taylor_determinant c (coefficient_true_branch C ∘ I) x' = r * σ (almost_complex_lattice_automorphic.transfer_structure_congruence.taylor_determinant c (coefficient_true_branch C ∘ I) x) from a.2.2.2 I, map_mul, map_pow] at h1
  refine ⟨s, r, a, mul_right_cancel₀ (pow_ne_zero k ((map_ne_zero σ).2 hI)) ?_⟩
  linear_combination h1

theorem main_structural_growth_conclusion (hc : Lie.main_structural_properties) (ce : Lie.coefficient_integral_formula) (cn : image_density_property) (lv : almost_complex_lattice_automorphic.F.theta_abelian_variety_heights) (wo : group_action_analytic_solution.jacobian_determinant_bound_group_action_analytic_solution) (wz : nonvanishing_jacobian_condition) (disjoint_complement_and_subgroup : determinant_cross_symmetry) (sl : SL) :
    fast_growing_bounds_algebraic.transcendence_flatness_framework.scaling_existence_property := fun D C c k w R z ζ hq epsilon_M hK => by
  have H := existence_sc_elements C c wz disjoint_complement_and_subgroup w hq epsilon_M hK
  have z0 : z ≠ 0 := hq.1
  refine ⟨epsilon_M, hq.1, fun σ u α β M e a b p U => ?_⟩
  have B := (C.base 3 three_pos dvd_rfl).1
  replace H := fun x x' v (m : C.is_Galois_equivariant_pair σ x x' v) => H σ x x' e ⟨v, m, (C.wf _ _ _ _ m).2.2.1⟩
  replace wz : ∀ x ∈ D.X, ∃ I, almost_complex_lattice_automorphic.transfer_structure_congruence.taylor_determinant c (coefficient_true_branch C ∘ I) x ≠ 0 := fun x h => (wz D 3 _ _ _ three_pos dvd_rfl B c x h).2
  obtain ⟨M₁, p₁, d₁, f₁, -⟩ := existence_of_divisibility_bound c lv wo sl w a
  obtain ⟨M₂, p₂, -, f₂, -⟩ := existence_of_divisibility_bound c lv wo sl w b
  have p₃ : 0 < M₁ * M₂ * M := by positivity
  have d₃ : 3 ∣ M₁ * M₂ * M := (d₁.mul_right _).mul_right _
  have f₀ : ∀ i, D.symplectic_change_of_basis (M₁ * M₂ * M) k (coefficient_true_branch C i) := fun i => divisibility_preserves_modular_property lv d₃ (componentwise_preserves_property w i)
  replace f₁ := fun i => divisibility_preserves_modular_property lv ((dvd_mul_right M₁ M₂).mul_right M) (f₁ i)
  replace f₂ := fun i => divisibility_preserves_modular_property lv ((dvd_mul_left M₂ M₁).mul_right M) (f₂ i)
  have J : ∀ x x', C.transfer_relation_at_N σ u M x x' → ∀ w (ι : Type) (F F' : ι → vec_2 D.n ℝ → ℂ), 
      (∀ i, D.symplectic_change_of_basis (M₁ * M₂ * M) w (F i) ∧ D.symplectic_change_of_basis (M₁ * M₂ * M) w (F' i)) →
      (∀ x x', C.transfer_relation_at_N σ u M x x' → ∃ s : ℂ, s ≠ 0 ∧ ∀ i, F' i x' = s * σ (F i x)) → ∀ I J : Fin (c.N + 1) → ι,
        σ (almost_complex_lattice_automorphic.transfer_structure_congruence.taylor_determinant c (F ∘ I) x) * almost_complex_lattice_automorphic.transfer_structure_congruence.taylor_determinant c (F' ∘ J) x' = σ (almost_complex_lattice_automorphic.transfer_structure_congruence.taylor_determinant c (F ∘ J) x) * almost_complex_lattice_automorphic.transfer_structure_congruence.taylor_determinant c (F' ∘ I) x' := fun x x' ⟨v, m, g⟩ w ι F F' f q =>
    disjoint_complement_and_subgroup D C c σ x x' v _ w ι F F' p₃ d₃ m f fun y y' r =>
      let ⟨v', m', g'⟩ := ((transfer_structure_congruence.zero_ring_subsingleton D (transfer_structure_congruence.transfer_from_class C) σ x x' v m).2.2.2 _ y y' p₃ d₃ r).1 M (dvd_mul_left _ _)
      let ⟨s, s0, h⟩ := q y y' ⟨v', m', relation_M_transitive g' g⟩
      ⟨s, s0, funext h⟩
  have n := fun x (h : x ∈ D.X) => (map_ne_zero σ).2 (eval_nonvanishing cn a h)
  have T : ∀ x ∈ D.X, ∀ x' s r, Sc C c 3 σ (map_submodule_by_linear D α x) (map_submodule_by_linear D β x') s r → ∀ i, e_is_idempotent β k (coefficient_true_branch C i) x' =
      s * σ (D.twisted_determinant (le_pow_base_bound α) x) ^ k / D.twisted_determinant (le_pow_base_bound β) x' ^ k * σ (e_is_idempotent α k (coefficient_true_branch C i) x) := fun x h x' s r q i => by
    have := n x h
    rw [almost_complex_lattice_automorphic.transcendence_flatness_framework.e_is_idempotent, almost_complex_lattice_automorphic.transcendence_flatness_framework.e_is_idempotent, show coefficient_true_branch C i (map_submodule_by_linear D β x') = s * σ (coefficient_true_branch C i (map_submodule_by_linear D α x)) from q.2.2.1 i, map_div₀, map_pow]
    field_simp
  have height_bound_implications : ∀ x x', C.transfer_relation_at_N σ u M x x' → ∃ s r, (Sc C c 3 σ x x' s r ∧ z * r ^ k = σ z * s ^ ((c.N + 1) * k + 1)) ∧
      ∀ i, e_is_idempotent β k (coefficient_true_branch C i) x' = s * σ (e_is_idempotent α k (coefficient_true_branch C i) x) := fun x x' m => by
    obtain ⟨hx, hx', -⟩ := C.wf _ _ _ _ m.choose_spec.1
    obtain ⟨s, r, q, q'⟩ := H _ _ _ m.choose_spec.1
    obtain ⟨s₁, r₁, q₁, q₁'⟩ := H _ _ _ (U x x' m).choose_spec
    obtain ⟨i, hi⟩ : ∃ i, coefficient_true_branch C i x ≠ 0 := Function.ne_iff.1 (B.model.ne x hx)
    obtain ⟨j, hj⟩ : ∃ i, coefficient_true_branch C i (map_submodule_by_linear D α x) ≠ 0 := Function.ne_iff.1 (B.model.ne _ (eval_preserves_domain a hx))
    obtain ⟨I, hI⟩ := wz _ (eval_preserves_domain a hx)
    obtain ⟨I', hI'⟩ := wz x hx
    have E := J x x' m (k + k) _ (fun (p : _ × _) x => coefficient_true_branch C p.1 x * e_is_idempotent α k (coefficient_true_branch C p.2) x)
      (fun p x => coefficient_true_branch C p.1 x * e_is_idempotent β k (coefficient_true_branch C p.2) x) (fun p => ⟨bounded_fn_mul (f₀ _) (f₁ _), bounded_fn_mul (f₀ _) (f₂ _)⟩) (fun y y' m => by
        obtain ⟨hy, hy', -⟩ := C.wf _ _ _ _ m.choose_spec.1
        obtain ⟨s, r, q, -⟩ := H _ _ _ m.choose_spec.1
        obtain ⟨s₁, r₁, q₁, -⟩ := H _ _ _ (U y y' m).choose_spec
        exact ⟨_, mul_ne_zero q.1 (div_ne_zero (mul_ne_zero q₁.1 (pow_ne_zero k (n y hy))) (pow_ne_zero k (eval_nonvanishing cn b hy'))),
          fun p => by rw [T y hy y' _ _ q₁, show coefficient_true_branch C p.1 y' = s * σ (coefficient_true_branch C p.1 y) from q.2.2.1 _, map_mul, mul_mul_mul_comm]⟩)
      (fun l => (I' l, j)) fun l => (i, I l)
    have w_of_EE_identity : ∀ γ, (∀ i, D.smooth_decay_condition (e_is_idempotent γ k (coefficient_true_branch C i))) → D.matroid_isomorphism D γ → ∀ y ∈ D.X,
        almost_complex_lattice_automorphic.transfer_structure_congruence.taylor_determinant c ((fun (p : _ × _) x => coefficient_true_branch C p.1 x * e_is_idempotent γ k (coefficient_true_branch C p.2) x) ∘ fun l => (I' l, j)) y =
          e_is_idempotent γ k (coefficient_true_branch C j) y ^ (c.N + 1) * almost_complex_lattice_automorphic.transfer_structure_congruence.taylor_determinant c (witt_vector_twist C 3 ∘ I') y ∧
        almost_complex_lattice_automorphic.transfer_structure_congruence.taylor_determinant c ((fun (p : _ × _) x => coefficient_true_branch C p.1 x * e_is_idempotent γ k (coefficient_true_branch C p.2) x) ∘ fun l => (i, I l)) y = witt_vector_twist C 3 i y ^ (c.N + 1) *
          (almost_complex_lattice_automorphic.transfer_structure_congruence.taylor_determinant c (witt_vector_twist C 3 ∘ I) (map_submodule_by_linear D γ y) / D.twisted_determinant (le_pow_base_bound γ) y ^ ((c.N + 1) * k + 1)) := fun γ o g y h =>
      ⟨(sum_family_eventually_eq c (fun _ _ _ => mul_comm _ _) h).trans (scalar_factor_pulls_from_vandermonde c hc ce cn (F := coefficient_true_branch C ∘ I') h (o j) fun _ => (f₀ _).1.1),
        (scalar_factor_pulls_from_vandermonde c hc ce cn (F := fun l => e_is_idempotent γ k (coefficient_true_branch C (I l))) h (f₀ i).1.1 fun _ => o _).trans
          (congrArg _ (composition_evaluation_identity c hc ce cn (F := coefficient_true_branch C ∘ I) g h fun _ => (f₀ _).1.1))⟩
    obtain ⟨e1, e2⟩ := w_of_EE_identity α (fun i => (f₁ i).1.1) a x hx
    obtain ⟨g_inverse_lipschitz, eventually_property_c_at_top⟩ := w_of_EE_identity β (fun i => (f₂ i).1.1) b x' hx'
    rw [e1, e2, g_inverse_lipschitz, eventually_property_c_at_top, T x hx x' _ _ q₁, q.2.2.1, q.2.2.2, q₁.2.2.2] at E
    refine ⟨s, r, ⟨q, q'⟩, fun l => (T x hx x' _ _ q₁ l).trans (congrArg (· * _) (insert_root q.1 q₁.1 (n x hx) (eval_nonvanishing cn b hx')
      ((map_ne_zero σ).2 z0) q' q₁' rfl (mul_left_cancel₀ ((map_ne_zero σ).2 (mul_ne_zero (mul_ne_zero hI hI') (pow_ne_zero
        (c.N + 1) (mul_ne_zero hi (div_ne_zero hj (pow_ne_zero k (eval_nonvanishing cn a hx))))))) ?_)))⟩
    generalize s₁ * σ (D.twisted_determinant (le_pow_base_bound α) x) ^ k / D.twisted_determinant (le_pow_base_bound β) x' ^ k = t at E ⊢
    change σ (almost_complex_lattice_automorphic.transfer_structure_congruence.taylor_determinant c (witt_vector_twist C 3 ∘ I) (map_submodule_by_linear D α x) * almost_complex_lattice_automorphic.transfer_structure_congruence.taylor_determinant c (witt_vector_twist C 3 ∘ I') x * (witt_vector_twist C 3 i x * e_is_idempotent α k (coefficient_true_branch C j) x) ^ (c.N + 1)) * _ =
      σ (almost_complex_lattice_automorphic.transfer_structure_congruence.taylor_determinant c (witt_vector_twist C 3 ∘ I) (map_submodule_by_linear D α x) * almost_complex_lattice_automorphic.transfer_structure_congruence.taylor_determinant c (witt_vector_twist C 3 ∘ I') x * (witt_vector_twist C 3 i x * e_is_idempotent α k (coefficient_true_branch C j) x) ^ (c.N + 1)) * _
    simp only [map_mul, map_pow, map_div₀, mul_pow] at E ⊢
    linear_combination E
  intro x x' m
  obtain ⟨s, r, ⟨q, q'⟩, t⟩ := height_bound_implications x x' m
  obtain ⟨I, hI⟩ := wz x (C.wf _ _ _ _ m.choose_spec.1).1
  have E := exists_beta_commutation (J x x' m k _ (Sum.elim (coefficient_true_branch C) fun i => e_is_idempotent α k (coefficient_true_branch C i)) (Sum.elim (coefficient_true_branch C) fun i => e_is_idempotent β k (coefficient_true_branch C i))
    (Sum.rec (fun i => ⟨f₀ i, f₀ i⟩) fun i => ⟨f₁ i, f₂ i⟩) fun y y' m =>
      let ⟨s, _, q, t⟩ := height_bound_implications y y' m; ⟨s, q.1.1, Sum.rec q.1.2.2.1 t⟩) (I := .inl ∘ I) hI (q.2.2.2 I)
  refine ⟨s, q.1, fun i => ⟨q.2.2.1 i, t i⟩, fun a => ?_⟩
  have e1 := E (Function.update (.inl ∘ a.1) a.2.1 (.inr a.2.2))
  simp only [Function.comp_update] at e1
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_one_of_ne_zero w.1.ne'
  rw [almost_complex_lattice_automorphic.transcendence_flatness_framework.sign_form, almost_complex_lattice_automorphic.transcendence_flatness_framework.sign_form, show almost_complex_lattice_automorphic.transfer_structure_congruence.taylor_determinant c (coefficient_true_branch C ∘ a.1) x' = r * σ (almost_complex_lattice_automorphic.transfer_structure_congruence.taylor_determinant c (coefficient_true_branch C ∘ a.1) x) from q.2.2.2 _, show almost_complex_lattice_automorphic.transfer_structure_congruence.taylor_determinant c (Function.update (coefficient_true_branch C ∘ a.1) a.2.1
    (e_is_idempotent β (k + 1) (coefficient_true_branch C a.2.2))) x' = r * σ (almost_complex_lattice_automorphic.transfer_structure_congruence.taylor_determinant c (Function.update (coefficient_true_branch C ∘ a.1) a.2.1 (e_is_idempotent α (k + 1) (coefficient_true_branch C a.2.2))) x) from e1,
    map_mul, map_mul, map_pow, ← mul_assoc (s ^ _), mul_comm (s ^ _), ← q', Nat.add_sub_cancel]
  ring

end fast_growing_bounds_algebraic.transcendence_flatness_framework.main_hypotheses_bundle_automorphic_transfer_framework_2
