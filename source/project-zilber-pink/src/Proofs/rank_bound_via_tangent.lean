import Proofs.bounded_integer_valuation
import Proofs.lie_algebra_analytic_extension
import Proofs.eigenvalue_polynomial_lie
import Proofs.bounded_lattice_approximation_2

set_option autoImplicit false
noncomputable section
namespace automorphic_transfer_framework.N
open Matrix Complex Filter Topology Metric MvPolynomial almost_complex_lattice_automorphic almost_complex_lattice_automorphic.N almost_complex_lattice_automorphic.N.matrix_regularity_and_sqrt almost_complex_lattice_automorphic.transfer_structure_congruence.subspace_data_structure augmented_filter_structure
open matrix_quadratic_form_bounds (triplet_structure is_algebraically_dependent smooth_decay_condition)
open almost_complex_lattice_automorphic.N.analytic_path_existence (polynomial_function_subalgebra scaled_y0 y0_in_domain_X)
open almost_complex_lattice_automorphic.N.conjugate_transpose_eigenvalue (h_lift_zmod hi_expand)
open almost_complex_lattice_automorphic.transcendence_degree (prod_X_sub_C)
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra

section
variable {ι σ : Type} [Fintype ι] [Fintype σ] {S : Set (ι ⊕ σ → ℂ)}
def structure_main_conditions (S : Set (ι ⊕ σ → ℂ)) (w : ι → ℂ) (s Δ : σ → ℂ) : Prop :=
  ∀ f ∈ polynomial_function_subalgebra (ι ⊕ σ), (∀ u ∈ S, f u = 0) → deriv (fun e : ℂ => f (Sum.elim w (s + e • Δ))) 0 = 0
theorem rank_bound_via_tangent (ta : matrix_quadratic_form_bounds.transcendence_degree_submodule_bound) {a : ℕ} {w : ℂ → ι → ℂ} {s : ℂ → σ → ℂ} (h1 : smooth_decay_condition w) (h2 : smooth_decay_condition s) (h3 : is_algebraically_dependent a w)
    (hS : ∀ t ∈ ball (0 : ℂ) 1, Sum.elim (w t) (s t) ∈ S) {U : Submodule ℂ (σ → ℂ)} (h4 : ∀ Δ, structure_main_conditions S (w 0) (s 0) Δ → Δ ∈ U) :
    is_algebraically_dependent (a + Module.finrank ℂ U) s := by
  let e := Fintype.equivFin σ
  let φ := LinearEquiv.funCongrLeft ℂ ℂ e
  have := ta ι {P : MvPolynomial (ι ⊕ σ) ℂ // ∀ u ∈ S, eval u P = 0} _ a w (fun t => s t ∘ e.symm)
    (fun P => rename (Sum.map id e) P.1) (U.map φ.symm.toLinearMap) h1 (fun i => h2 (e.symm i)) h3
    (fun P t ht => by simpa [eval_rename, Sum.elim_comp_map, Function.comp_assoc] using P.2 _ (hS t ht))
    fun y hy => ⟨φ y, h4 _ fun f ⟨P, hP⟩ z => by
      refine Eq.trans (congrArg (deriv · 0) (funext fun t => ?_)) (hy ⟨P, fun u m => (hP u).trans (z u m)⟩)
      rw [eval_rename, Sum.elim_comp_map, ← hP]
      exact congrArg (fun x => eval (Sum.elim (w 0) x) P) (funext fun p => by simp [φ]), φ.symm_apply_apply y⟩
  rw [LinearEquiv.finrank_map_eq] at this
  exact fun j => (this (e ∘ j)).imp fun P a => ⟨a.1, fun t ht => by simpa using a.2 t ht⟩
theorem row_update_single (s Δ : σ → ℂ) : HasDerivAt (fun e : ℂ => s + e • Δ) Δ 0 := by
  simpa using ((hasDerivAt_id' (0 : ℂ)).smul_const Δ).const_add s
variable {w : ι → ℂ} {s Δ : σ → ℂ}
theorem deriv_condition_from_path {β : ℂ → σ → ℂ} (h : HasDerivAt β Δ 0) (m : ∀ᶠ t in 𝓝 0, Sum.elim w (β t) ∈ S) : structure_main_conditions S w (β 0) Δ := by
  rintro f ⟨P, hP⟩ z
  have c := fun β (h : HasDerivAt β Δ 0) => (theta_series_lie_algebra.N.error_bound_for_injective_evaluation (x := fun t => Sum.elim w (β t)) (y := Sum.elim 0 Δ)
    (Sum.rec (fun i => hasDerivAt_const _ (w i)) (hasDerivAt_pi.1 h)) P).deriv
  simp only [hP] at c
  rw [c _ (row_update_single _ _), zero_smul, add_zero, ← c β h, EventuallyEq.deriv_eq (f := fun _ => 0) (m.mono fun t u => z _ u), deriv_const]
omit [Fintype ι] [Fintype σ] in
theorem coordinate_projection_in_subalgebra : is_polynomial_function_analytic_geometry_and_lie_algebra (polynomial_function_subalgebra (ι ⊕ σ)) fun x j => x (.inr j) := fun j => coordinate_projection_in_ring (Sum.inr j)
theorem subalgebra_closed_under_subtraction {X κ : Type} {𝓡 : Subalgebra ℂ (X → ℂ)} {f : X → κ → ℂ} (h : is_polynomial_function_analytic_geometry_and_lie_algebra 𝓡 f) (a : κ → ℂ) : is_polynomial_function_analytic_geometry_and_lie_algebra 𝓡 fun x => f x - a :=
  fun j => sub_mem (h j) (is_polynomial_function_analytic_geometry_and_lie_algebra.const a j)
omit [Fintype ι] in
theorem linear_vanishing_on_span {κ : Type} (h : structure_main_conditions S w s Δ) (L : (σ → ℂ) →ₗ[ℂ] κ → ℂ) (z : ∀ u ∈ S, L (fun j => u (.inr j)) = 0) : L Δ = 0 :=
  funext fun k => by
    have : deriv (fun e : ℂ => L (s + e • Δ) k) 0 = 0 := h _ (linear_map_preserves_ring coordinate_projection_in_subalgebra L k) fun u m => congrFun (z u m) k
    simpa using this
end
theorem rank_bounded_by_card {V W : Type} [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W] [FiniteDimensional ℂ V]
    [FiniteDimensional ℂ W] (φ : V →ₗ[ℂ] W) {T B : Submodule ℂ V} {A : Submodule ℂ W} (h : ∀ x ∈ T, φ x ∈ A ∧ (φ x = 0 → x ∈ B)) :
    Module.finrank ℂ T ≤ Module.finrank ℂ B + Module.finrank ℂ A := by
  rw [← (φ ∘ₗ T.subtype).finrank_range_add_finrank_ker, add_comm, ← Submodule.finrank_map_subtype_eq]
  exact add_le_add (Submodule.finrank_mono fun _ ⟨x, a, e⟩ => e ▸ (h _ x.2).2 a)
    (Submodule.finrank_mono fun _ ⟨x, e⟩ => e ▸ (h _ x.2).1)

section
variable {D : data_bundle_almost_complex_lattice_automorphic} {y y' : vec_2 D.n ℝ} {c : sq_matrix D.n ℂ} {ξ : vec_2 D.n ℂ}
def embed_to_r_vector (y : vec_2 D.n ℝ) (c : sq_matrix D.n ℂ) (ξ w : vec_2 D.n ℂ) : vec_2 D.n ℂ := D.pm y *ᵥ (h_lift_zmod (D.e2 ξ) *ᵥ (c *ᵥ w))
theorem subalgebra_membership_preserved {X : Type} {𝓡 : Subalgebra ℂ (X → ℂ)} {c : X → sq_matrix D.n ℂ} {ξ w : X → vec_2 D.n ℂ} (h1 : matrix_entrywise_polynomial_growth_bound 𝓡 c) (h2 : is_polynomial_function_analytic_geometry_and_lie_algebra 𝓡 ξ)
    (h3 : is_polynomial_function_analytic_geometry_and_lie_algebra 𝓡 w) : is_polynomial_function_analytic_geometry_and_lie_algebra 𝓡 fun x => embed_to_r_vector y (c x) (ξ x) (w x) := (matrix_entrywise_polynomial_growth_bound.const _).map_submodule_by_linear ((conjugate_preserves_meromorphic h2.e2).map_submodule_by_linear (h1.map_submodule_by_linear h3))
theorem subalgebra_membership_power {X : Type} {𝓡 : Subalgebra ℂ (X → ℂ)} {c : X → sq_matrix D.n ℂ} (h : matrix_entrywise_polynomial_growth_bound 𝓡 c) (N : ℕ) : matrix_entrywise_polynomial_growth_bound 𝓡 fun x => prod_X_sub_C N (c x) :=
  fun i j => sub_mem (matrix_entrywise_polynomial_growth_bound.const ((N : ℂ) • (1 : sq_matrix D.n ℂ)) i j) (h i j)
theorem theta_series_reduction (property_N : N.structural_axioms) (z : y ∈ D.X) (u : is_good_transform D (D.e2 ξ)) (t : is_fixed_point_condition D (D.e2 ξ) y y') (k : D.good_matrix_predicate c y') (N : ℕ) :
    embed_to_r_vector y (prod_X_sub_C N c) ξ (D.e2 ξ *ᵥ unit_conjugate y) = 0 := by
  have K_difference_in_span := (transcendence_degree.zero_eigenvec_exists y).pm (by ring)
  have pair_four_eq_neg_2 := congrArg (· *ᵥ unit_conjugate y) ((((((property_N D).2.2 _ z).2.2.2 _ _ u t).2.2 _).1 k).1)
  simp only [← mulVec_mulVec, sub_mulVec, one_mulVec, K_difference_in_span, sub_zero, zero_mulVec, inv_eq_right_inv (hi_expand u)] at pair_four_eq_neg_2
  rw [embed_to_r_vector, prod_X_sub_C, sub_mulVec, mulVec_sub, mulVec_sub, pair_four_eq_neg_2, sub_zero, smul_mulVec, one_mulVec, mulVec_smul, mulVec_mulVec (unit_conjugate _),
    mul_eq_one_comm.1 (hi_expand u), one_mulVec, mulVec_smul, K_difference_in_span, smul_zero]
theorem derivative_coefficient_valuation_bound (z : y ∈ D.X) (h1 : c * D.embed_right_real y = D.embed_right_real y * c) (h2 : c *ᵥ unit_conjugate y = 0)
    (e : ∀ i, deriv (fun e : ℂ => embed_to_r_vector y c (e • ξ) (D.e2 (e • ξ) *ᵥ unit_conjugate y) i) 0 = 0) : c *ᵥ (D.pm y *ᵥ ξ) = 0 := by
  have i0 : ∀ a b : vec_2 D.n ℂ, is_polynomial_function_analytic_geometry_and_lie_algebra (analytic_at_subalgebra_matrix_regularity_and_sqrt (0 : ℂ)) fun e => a + e • b := fun a b => analytic_at_iff_subalgebra_membership.2 (by fun_prop)
  have analytic := subalgebra_membership_preserved (y := y) (matrix_entrywise_polynomial_growth_bound.const c) (i0 0 ξ) (i0 (ad D.L ℂ ξ *ᵥ unit_conjugate y) ((2 : ℂ)⁻¹ • ad D.L ℂ ξ *ᵥ (ad D.L ℂ ξ *ᵥ unit_conjugate y)))
  have e0 : D.pm y *ᵥ (c *ᵥ (ad D.L ℂ ξ *ᵥ unit_conjugate y)) = 0 := funext fun i => by
    have := ((hasDerivAt_id' (0 : ℂ)).fun_mul (AnalyticAt.differentiableAt (analytic i)).hasDerivAt).deriv
    simp only [embed_to_r_vector, zero_smul, linear_combination_adjoint.e2_zero_eq_one, conjugate_transpose_eigenvalue.one_plus_re_sq_inv, one_mulVec, add_zero, zero_add, one_mul, zero_mul] at this
    refine this.symm.trans (Eq.trans (congrArg (deriv · 0) (funext fun t => ?_)) (e i))
    simp only [embed_to_r_vector, transcendence_degree.e2_action_expansion, transcendence_degree.ad_smul_linear_bilinear_symplectic_bounds, smul_mulVec, mulVec_add, mulVec_smul, h2, zero_add, Pi.add_apply, Pi.smul_apply,
      smul_eq_mul]
    ring
  rw [transcendence_degree.b_antisymmetric, mulVec_mulVec, ← show c * D.pm y = D.pm y * c from ((((show Commute c _ from h1).smul_right I).sub_right
    ((show Commute c _ from h1).pow_right 2)).smul_right _), ← mulVec_mulVec, mulVec_neg, mulVec_mulVec ξ, ← data_bundle_almost_complex_lattice_automorphic.embed_right_real,
    (transcendence_degree.pm_eigenvalue_relations z).2.1, smul_mulVec, neg_smul, neg_neg, mulVec_smul] at e0
  exact (smul_eq_zero.1 e0).resolve_left I_ne_zero
end

variable {g r : ℕ} {B : augmented_filter_structure g}
abbrev derivation_basis_structure (B : augmented_filter_structure g) (r : ℕ) := theta_series_lie_algebra.grid_pair (g + r) ⊕ Fin B.D.n → ℂ
def identity_map_ofReal : derivation_basis_structure B r →ₗ[ℂ] triplet_structure (g + r) := ⟨⟨fun Δ => of fun i j => Δ (.inl (i, j)), fun _ _ => rfl⟩, fun _ _ => rfl⟩
def double_poly_map : derivation_basis_structure B r →ₗ[ℂ] vec_2 B.D.n ℂ := LinearMap.funLeft ℂ ℂ .inr
def approx_norm (n : triplet_structure g →ₗ[ℂ] vec_2 B.transfer_structure_transfer_structure_and_integral_closure.n ℂ) : derivation_basis_structure B r →ₗ[ℂ] vec_2 B.E.n ℂ := matrix_sum_linear_map ℂ B.e ∘ₗ (n ∘ₗ linear_projection_from_sum ∘ₗ identity_map_ofReal).prod double_poly_map
def peirce_condition (B : augmented_filter_structure g) (r : ℕ) : Set (separating_model_data B r ⊕ (theta_series_lie_algebra.grid_pair (g + r) ⊕ Fin B.D.n) → ℂ) :=
  {u | ∃ x ∈ B.X r, ∃ d, B.E.good_matrix_predicate (vec_mul_matrix_col_expansion d) (B.shifted_value x) ∧ u = Sum.elim d (to_lex_ordering x)}
def topologically_nilpotent_approx (n : triplet_structure g →ₗ[ℂ] vec_2 B.transfer_structure_transfer_structure_and_integral_closure.n ℂ) (c : sq_matrix B.E.n ℂ) (p : B.P r) : Submodule ℂ (derivation_basis_structure B r) :=
  LinearMap.eqLocus ((transposeLinearEquiv _ _ ℂ ℂ).toLinearMap ∘ₗ identity_map_ofReal) identity_map_ofReal ⊓ LinearMap.eqLocus ((B.D.pm B.D.y₀).mulVecLin ∘ₗ double_poly_map) double_poly_map ⊓
    LinearMap.ker (c.mulVecLin ∘ₗ (B.E.pm (B.shifted_value p)).mulVecLin ∘ₗ approx_norm n)
theorem submodule_membership_characterization_subalgebra_preservation_and_linear_maps {n : triplet_structure g →ₗ[ℂ] vec_2 B.transfer_structure_transfer_structure_and_integral_closure.n ℂ} {c : sq_matrix B.E.n ℂ} {p : B.P r} (Δ : derivation_basis_structure B r) : Δ ∈ topologically_nilpotent_approx n c p ↔ (identity_map_ofReal Δ).IsSymm ∧
    B.D.pm B.D.y₀ *ᵥ double_poly_map Δ = double_poly_map Δ ∧ c *ᵥ (B.E.pm (B.shifted_value p) *ᵥ approx_norm n Δ) = 0 := and_assoc
variable (a : main_hypotheses_bundle_automorphic_transfer_framework_3) (b : full_theorem_hypotheses) {n : triplet_structure g →ₗ[ℂ] vec_2 B.transfer_structure_transfer_structure_and_integral_closure.n ℂ} (ν : structure_admissible_data B.transfer_structure_transfer_structure_and_integral_closure B.π n) {p x : B.P r} (hp : p ∈ B.X r) {Δ : derivation_basis_structure B r}
include b hp
section
include ν
theorem mem_open_map_mul (hx : x ∈ B.X r) :
    is_good_transform B.E (B.E.e2 (approx_norm n (to_lex_ordering x - to_lex_ordering p))) ∧ is_fixed_point_condition B.E (B.E.e2 (approx_norm n (to_lex_ordering x - to_lex_ordering p))) (B.shifted_value p) (B.shifted_value x) := by
  obtain ⟨matrix_right_inverse, matrix_left_inverse, unit_shift_lemma⟩ := transcendence_degree.p_adic_lift_bound b.ch b.aut y0_in_domain_X hp.2
  obtain ⟨l1, -, m_divisible_by_three⟩ := transcendence_degree.p_adic_lift_bound b.ch b.aut y0_in_domain_X hx.2
  have w : transcendence_degree.p_adic_condition B.D.y₀ (-I) (B.D.co B.D.y₀ x.2 - B.D.co B.D.y₀ p.2) := by rw [transcendence_degree.p_adic_condition, mulVec_sub, matrix_right_inverse, l1, smul_sub]
  have u := (b.aut _).1 _ ((pow_three _).trans (transcendence_degree.three_way_shifted_sum y0_in_domain_X w w w))
  rw [show approx_norm n (to_lex_ordering x - to_lex_ordering p) = vec_concat B.e (n (theta_series_lie_algebra.delta_i x.1 - theta_series_lie_algebra.delta_i p.1)) (B.D.co B.D.y₀ x.2 - B.D.co B.D.y₀ p.2) from rfl, product_map_commutes_with_e2 B.prod_card_bound]
  refine ⟨pair_preserves_subalgebra_preservation_and_linear_maps_2 B.prod_card_bound ((b.aut _).1 _ (ν.nil _)) u, pair_preserves_subalgebra_preservation_and_linear_maps_3 B.prod_card_bound (ν.tr _ hp.1.2 _ hx.1.2)
    (((((b.aut _).2.2 _ y0_in_domain_X).2.2.2 _ _ matrix_left_inverse unit_shift_lemma).2.1 _ _ u).2 ?_)⟩
  rwa [← transcendence_degree.e2_additive_on_fixed_points y0_in_domain_X w matrix_right_inverse, sub_add_cancel]

theorem power_solution_in_submodule {N : ℕ} {d : separating_model_data B r → ℂ} (h1 : prod_X_sub_C N (vec_mul_matrix_col_expansion d) * B.E.embed_right_real (B.shifted_value p) = B.E.embed_right_real (B.shifted_value p) * prod_X_sub_C N (vec_mul_matrix_col_expansion d))
    (h2 : prod_X_sub_C N (vec_mul_matrix_col_expansion d) *ᵥ unit_conjugate (B.shifted_value p) = 0) (h : structure_main_conditions (peirce_condition B r) d (to_lex_ordering p) Δ) : Δ ∈ topologically_nilpotent_approx n (prod_X_sub_C N (vec_mul_matrix_col_expansion d)) p := by
  have e1 := linear_vanishing_on_span h (option_bool_swap ∘ₗ ((transposeLinearEquiv _ _ ℂ ℂ).toLinearMap ∘ₗ identity_map_ofReal - identity_map_ofReal)) (by
    rintro _ ⟨x, hx, d, -, rfl⟩
    exact funext fun e => show x.1 e.2 e.1 - x.1 e.1 e.2 = 0 from sub_eq_zero.2 (hx.1.1.apply _ _))
  have e2 := linear_vanishing_on_span h ((B.D.pm B.D.y₀).mulVecLin ∘ₗ double_poly_map - double_poly_map) (by
    rintro _ ⟨x, hx, d, -, rfl⟩
    exact sub_eq_zero.2 (((b.ch _).1 _ y0_in_domain_X).2 _ hx.2).1)
  refine (submodule_membership_characterization_subalgebra_preservation_and_linear_maps _).2 ⟨IsSymm.ext fun i j => sub_eq_zero.1 (congrFun e1 (i, j)), sub_eq_zero.1 e2, derivative_coefficient_valuation_bound (maps_into_E_X hp) h1 h2 fun i => ?_⟩
  have q : is_polynomial_function_analytic_geometry_and_lie_algebra (polynomial_function_subalgebra (separating_model_data B r ⊕ (theta_series_lie_algebra.grid_pair (g + r) ⊕ Fin B.D.n))) fun u => approx_norm n ((fun j => u (.inr j)) - to_lex_ordering p) :=
    linear_map_preserves_ring (subalgebra_closed_under_subtraction coordinate_projection_in_subalgebra (to_lex_ordering p)) (approx_norm n)
  have q' : matrix_entrywise_polynomial_growth_bound (polynomial_function_subalgebra (separating_model_data B r ⊕ (theta_series_lie_algebra.grid_pair (g + r) ⊕ Fin B.D.n))) fun u => prod_X_sub_C N (vec_mul_matrix_col_expansion fun e => u (.inl e)) :=
    subalgebra_membership_power (fun i j => coordinate_projection_in_ring (Sum.inl (Sum.inr (i, j)))) N
  have := h _ (subalgebra_membership_preserved (y := B.shifted_value p) q' q (q.e2.map_submodule_by_linear (is_polynomial_function_analytic_geometry_and_lie_algebra.const (unit_conjugate (B.shifted_value p)))) i) (by
    rintro _ ⟨x, hx, d, k, rfl⟩
    simp only [Sum.elim_inl, Sum.elim_inr, theta_series_reduction b.aut (maps_into_E_X hp) (mem_open_map_mul b ν hp hx).1 (mem_open_map_mul b ν hp hx).2 k N, Pi.zero_apply])
  simpa only [Sum.elim_inl, Sum.elim_inr, add_sub_cancel_left, map_smul] using this

include a in
theorem lie_algebra_action_eigenvalue_property (choice_q_H_pi_bound : analytic_parametrization_property_automorphic_transfer_framework) {U : nat_le_mul_class B.E.n} {N : ℕ} {v : separating_model_data B r → ℤ} (pj : B.E.projection_structure_step_filtration_projection U N (vec_mul_matrix_col_expansion v)) (hU : B.E.good_sequence_properties U (B.shifted_value p))
    {𝔭 : matrix_quadratic_form_bounds.Lie (g + r)} (h1 : ∀ A, A ∈ 𝔭 ↔ theta_series_lie_algebra.is_block_upper_triangular A) (h2 : theta_series_lie_algebra.compatible_tau_lie 𝔭 p.1) (h3 : theta_series_lie_algebra.shifted_set 𝔭 p.1 = theta_series_lie_algebra.extended_siegel_domain g r)
    (h : structure_main_conditions (peirce_condition B r) (fun e => v e) (to_lex_ordering p) Δ) : B.D.pm B.D.y₀ *ᵥ double_poly_map Δ = double_poly_map Δ ∧ Δ ∈ augmented_filter_structure.tangent_space_def (shifted_set (𝔭, U) p) p := by
  have base_u_squared := transcendence_degree.membership_gives_decomposition hU
  obtain ⟨-, -, -, -, -, -, s1, -, s2⟩ := b.le_H_plus_one_times_pi _ U _ base_u_squared
  have t := fun Δ => power_solution_in_submodule b ν hp (Δ := Δ) (N := N) (d := fun e => v e) (transcendence_degree.commutes_with_integer_scalar b.aut hU.1 ((s2 N _ pj _ hU.1).2 base_u_squared))
    (transcendence_degree.complement_brackets_span_zero pj base_u_squared hU.2.2)
  refine ⟨((submodule_membership_characterization_subalgebra_preservation_and_linear_maps Δ).1 (t Δ h)).2.1, (Submodule.eq_of_le_of_finrank_le (Submodule.span_le.2 ?_) ?_).ge (t Δ h)⟩
  · rintro Δ ⟨β, rfl, m, u⟩
    exact t Δ (deriv_condition_from_path u (m.mono fun s m => ⟨β s, ⟨m.1.1, ((B.prod_card_bound.2.1 _ _).1 m.2.1).2⟩, fun e => v e,
      (s2 N _ pj _ m.2.1).2 ((b.galois_gl_finite_fiber_3 _ U _ base_u_squared).1 _ m.2).1, rfl⟩))
  refine (rank_bounded_by_card ((B.E.pm (B.shifted_value p)).mulVecLin ∘ₗ approx_norm n) (A := B.E.slice U (B.shifted_value p)) (B := augmented_filter_structure.tangent_space_def (shifted_set (𝔭, ⊥) p) p)
    fun Δ m => ⟨⟨transcendence_degree.orthogonal_complement_in_kernel pj ((submodule_membership_characterization_subalgebra_preservation_and_linear_maps Δ).1 m).2.2, _, rfl⟩, fun e => ?_⟩).trans_eq ?_
  · change B.E.pm (vec_concat B.e _ _) *ᵥ vec_concat B.e (n (theta_series_lie_algebra.delta_i (identity_map_ofReal Δ))) (double_poly_map Δ) = 0 at e
    rw [product_pm_compat B.prod_card_bound, block_diag_mul_vec, ← block_diag_zero (e := B.e), sum_embedding_injective] at e
    obtain ⟨witt_trunc_lift, submatrix_2, -⟩ := (submodule_membership_characterization_subalgebra_preservation_and_linear_maps Δ).1 m
    have e1 : linear_projection_from_sum (identity_map_ofReal Δ) = 0 := ν.inj _ hp.1.2 _ (witt_trunc_lift.submatrix _) e.1
    have e2 : double_poly_map Δ = 0 := eq_zero_of_mulVec_eq_zero (((b.ch _).1 _ y0_in_domain_X).2 _ hp.2).2.2.1 (by
      rw [add_mulVec, ← mulVec_mulVec, ← mulVec_mulVec, sub_mulVec 1 (B.D.pm B.D.y₀), one_mulVec, submatrix_2, e.2,
        sub_self, mulVec_zero, add_zero])
    have g_inverse_lipschitz : ∀ s : ℂ, theta_series_lie_algebra.delta_i (p.1 + s • identity_map_ofReal Δ) = theta_series_lie_algebra.delta_i p.1 := fun s => show linear_projection_from_sum _ = linear_projection_from_sum _ by
      rw [map_add, map_smul, e1, smul_zero, add_zero]
    refine Submodule.subset_span ⟨fun s => (p.1 + s • identity_map_ofReal Δ, p.2), by simp, Eventually.of_forall fun s =>
      ⟨h3.ge ⟨hp.1.1.add (witt_trunc_lift.smul s), (g_inverse_lipschitz s).symm.subst (motive := (· ∈ matrix_quadratic_form_bounds.symm_implies g)) hp.1.2⟩, ?_⟩,
      (row_update_single (to_lex_ordering p) Δ).congr_of_eventuallyEq (Eventually.of_forall fun s => funext (Sum.rec (fun _ => rfl) fun i => ?_))⟩
    · simp only [shifted_value, g_inverse_lipschitz]
      exact ⟨hU.1, by rw [sub_self]; exact zero_mem _⟩
    · change to_lex_ordering p (.inr i) = to_lex_ordering p (.inr i) + s * double_poly_map Δ i
      rw [e2, Pi.zero_apply, mul_zero, add_zero]
  · refine Eq.trans ?_ (choice_q_H_pi_bound g r B (𝔭, U) p ⟨h2, base_u_squared⟩).2.1.symm
    rw [(choice_q_H_pi_bound g r B (𝔭, ⊥) p ⟨h2, bounded_lattice_approximation.trivial_submodule_point_properties hU.1⟩).2.1, s1, product_height, product_height, bot_inf_eq, (inf_eq_left (a := U)).2, data_bundle_almost_complex_lattice_automorphic.product_height.eq_1 B.E ⊥,
      show real_span_lie (⊥ : nat_le_mul_class B.E.n) = ⊥ from Submodule.span_eq_bot.2 (Set.forall_mem_image.2 fun x (e : x = 0) => by
        rw [e]; exact funext fun _ => Rat.cast_zero), bot_inf_eq, finrank_bot]
    · rfl
    exact fun x _ => Submodule.subset_span ⟨theta_series_lie_algebra.submodule_of_sub 0 _ 0 0, (h1 _).2 ((((a.l.seminorm_axioms_2 g r).2.1 ℚ _ 0).2 ⟨_, 0, 0, (B.pi_single_one_degree_bound.2.1 _).2 ⟨_, rfl⟩,
      isSymm_zero, rfl⟩).imp_right fun u => ⟨_, u⟩), ((a.l.seminorm_axioms_2 g r).1 ℚ 0 0 0 _ 0 0 0 0 0).2.2.1⟩
end

include a in
theorem lie_algebra_membership_from_eigenvalue {𝔩 : matrix_quadratic_form_bounds.Lie (g + r)} (h1 : theta_series_lie_algebra.compatible_tau_lie 𝔩 p.1) (h2 : identity_map_ofReal Δ ∈ theta_series_lie_algebra.idempotent_trace_decomposition 𝔩 p.1) (h3 : B.D.pm B.D.y₀ *ᵥ double_poly_map Δ = double_poly_map Δ) :
    Δ ∈ augmented_filter_structure.tangent_space_def (shifted_set (𝔩, ⊤) p) p := by
  obtain ⟨Ω, Φ, Ξ, ⟨one_le_I_one, -, one_le_two_pow_nat, positive_definite_preserved_by, k_times_Co_le⟩, analytic, -, -, ta, -⟩ := a.l.chart_existence g r 𝔩 _ h1
  obtain ⟨w, hw⟩ := ((ta 0 one_le_two_pow_nat).2 _).1 (positive_definite_preserved_by.symm ▸ h2)
  obtain ⟨c1, -, -, c2⟩ := ((b.ch _).1 _ y0_in_domain_X).2 _ hp.2
  have perm_cond_apply : ∀ y ∈ B.D.X, scaled_y0 (B.D.e2 (B.D.co B.D.y₀ y)) B.D.y₀ = y := fun y m =>
    analytic_path_existence.eq_scaled_up b.aut y0_in_domain_X (transcendence_degree.p_adic_lift_bound b.ch b.aut y0_in_domain_X m).2.1 (transcendence_degree.p_adic_lift_bound b.ch b.aut y0_in_domain_X m).2.2
  have l1 := row_update_single (B.D.co B.D.y₀ p.2) (double_poly_map Δ)
  have choice_q_H_pi_bound := row_update_single 0 w
  have e1 : ∀ᶠ s : ℂ in 𝓝 0, B.D.co B.D.y₀ p.2 + s • double_poly_map Δ ∈ B.D.co B.D.y₀ '' B.D.X := (tendsto_nhdsWithin_iff.2
    ⟨by simpa using l1.continuousAt.tendsto, Eventually.of_forall fun s => by
      rw [Set.mem_setOf_eq, mulVec_add, mulVec_smul, c1, h3]⟩).eventually (c2 _ self_mem_nhdsWithin)
  have e2 : ∀ᶠ s : ℂ in 𝓝 0, 0 + s • w ∈ Ω := choice_q_H_pi_bound.continuousAt.eventually_mem (one_le_I_one.mem_nhds (by simpa using one_le_two_pow_nat))
  have d1 := HasFDerivAt.comp_hasDerivAt_of_eq (0 : ℂ) (matrix_entrywise_polynomial_growth_bound.analytic (x := 0) (A := Φ) fun i j => analytic i j 0 one_le_two_pow_nat).differentiableAt.hasFDerivAt
    choice_q_H_pi_bound (by simp)
  refine Submodule.subset_span ⟨fun s => (Φ (0 + s • w), scaled_y0 (B.D.e2 (B.D.co B.D.y₀ p.2 + s • double_poly_map Δ)) B.D.y₀),
    by simp only [zero_smul, add_zero, positive_definite_preserved_by, perm_cond_apply _ hp.2], ?_, hasDerivAt_pi.2 (Sum.rec (fun i => ?_) (hasDerivAt_pi.1
      (l1.congr_of_eventuallyEq (e1.mono fun s ⟨y, m, e⟩ => show B.D.co _ (scaled_y0 _ _) = _ by simp only [← e, perm_cond_apply y m]))))⟩
  · filter_upwards [e1, e2] with s ⟨y, m, e⟩ u
    have := k_times_Co_le.le ⟨_, u, rfl⟩
    exact ⟨this, maps_into_E_X ⟨this.1, by rwa [← e, perm_cond_apply y m]⟩, L.mem_real_span_top⟩
  · rw [show Δ (.inl i) = _ from congrFun (congrFun hw i.1) i.2]
    exact hasDerivAt_pi.1 (hasDerivAt_pi.1 d1 i.1) i.2

omit hp in
include a in
theorem analytic_continuation_in_lie_subalgebra (l1 : dimension_and_lattice_properties) (choice_q_H_pi_bound : analytic_parametrization_property_automorphic_transfer_framework) {l : B.L r} {Y v} (h : quaternion_structure l Y v) (hp : good_sequence_properties l p) {x : ℂ → B.P r} {d : ℂ → separating_model_data B r → ℂ}
    (h1 : is_good_embedding_p_adic_galois_framework x) (h2 : smooth_decay_condition d) (h3 : d 0 = fun e => (v e : ℂ)) (h4 : is_algebraically_dependent 1 d) (h5 : ∀ t ∈ ball (0 : ℂ) 1, respects_quadratic_scaling (path_bound_pair l p) (d t) (x t)) :
    x 0 ∈ shifted_set l p ∧ ∀ k, compatible_tau_lie k (x 0) → (∀ t ∈ ball (0 : ℂ) 1, x t ∈ shifted_set k (x 0)) → is_algebraically_dependent (1 + product_height (k ⊓ l) (x 0)) fun t => to_lex_ordering (x t) := by
  have hx : ∀ t ∈ ball (0 : ℂ) 1, x t ∈ B.X r := fun t m => ⟨h1.1.2 t m, h1.2.2.1 t m⟩
  have z0 := mem_ball_self (x := (0 : ℂ)) one_pos
  have ad := (vanishing_iff_conditions a b h hp (hx 0 z0)).1 (h3 ▸ h5 0 z0)
  have coordinate_cell := (((l1 g r B).2 l _).1 ad).1
  refine ⟨((((l1 g r B).2 l p).1 hp).2 _).2 ad, fun k matrix_right_inverse matrix_left_inverse => ?_⟩
  obtain ⟨-, -, i_two_ge_one, 𝒬, q_bracket_bound, pm_identity⟩ := choice_q_H_pi_bound g r B k _ matrix_right_inverse
  rw [← (choice_q_H_pi_bound g r B _ _ ((((l1 g r B).2 k _).2 matrix_right_inverse).2.2.2 l coordinate_cell).1).2.1, i_two_ge_one l coordinate_cell]
  refine rank_bound_via_tangent a.G.f.trans_degree_submodule h2 (Sum.rec h1.1.1 h1.2.1) h4 (S := {u | ∃ t ∈ ball (0 : ℂ) 1, u = Sum.elim (d t) (to_lex_ordering (x t))})
    (fun t m => ⟨t, m, rfl⟩) fun Δ u => ⟨pm_identity Δ fun P m => u _ (eval_polynomial_in_ring coordinate_projection_in_subalgebra P) ?_, ?_⟩
  · rintro _ ⟨t, ht, rfl⟩
    exact q_bracket_bound P m _ (matrix_left_inverse t ht)
  obtain ⟨n, ν⟩ := nonunit_iff_valuation_lt_one B.pi_single_one_degree_bound
  obtain ⟨N, pj⟩ := h.pj
  obtain ⟨𝔭, p1, p2⟩ := (a.l.orbit_stabilizer_axioms_2 g r).2.1
  have two_pow_le_ack_three := (((a.l.orbit_stabilizer_axioms_2 g r).2.2 _ ad.1.1).2.2.1 _ (p2 _ ad.1.1).1).1
  rw [h3] at u
  obtain ⟨s1, s2⟩ := lie_algebra_action_eigenvalue_property a b ν (hx 0 z0) choice_q_H_pi_bound pj ad.2 p1 two_pow_le_ack_three (p2 _ ad.1.1).2.1 fun f m z => u f m (by
    rintro _ ⟨t, ht, rfl⟩
    exact z _ ⟨_, hx t ht, _, (h5 t ht).2, rfl⟩)
  rw [show l = (l.1, ⊤) ⊓ (𝔭, l.2) from Prod.ext (inf_eq_left.2 fun A m => (p1 A).2 (ad.1.2.1 A m)).symm (top_inf_eq _).symm,
    (choice_q_H_pi_bound g r B (l.1, ⊤) _ ⟨coordinate_cell.1, ad.2.1, fun _ _ _ _ => trivial, fun _ _ => L.mem_real_span_top⟩).2.2.1 (𝔭, l.2) ⟨two_pow_le_ack_three, coordinate_cell.2⟩]
  refine ⟨lie_algebra_membership_from_eigenvalue a b (hx 0 z0) coordinate_cell.1 (theta_series_lie_algebra.N.lie_algebra_span_submodule_bound _ _ ?_) s1, s2⟩
  obtain ⟨L, _, R, hR⟩ := theta_series_lie_algebra.N.choose_bounded_ideal_data a.k (g + r) (path_bound_pair l p).1 (path_bound_pair l p).2 (matrix_quadratic_form_bounds.fin_g_coproduct (g + r) × matrix_quadratic_form_bounds.fin_g_coproduct (g + r))
  obtain ⟨matrix_right_inverse, -, matrix_left_inverse, unit_shift_lemma⟩ := (a.l.main_boundedness g r).1 _ _ ad.1
  have q : is_polynomial_function_analytic_geometry_and_lie_algebra (polynomial_function_subalgebra (separating_model_data B r ⊕ (theta_series_lie_algebra.grid_pair (g + r) ⊕ Fin B.D.n))) fun u => Sum.elim (fun e => u (.inl (.inl e))) fun e =>
      u (.inr (.inl e)) := by
    rintro (e | e)
    exacts [coordinate_projection_in_ring (Sum.inl (Sum.inl e)), coordinate_projection_in_ring (Sum.inr (Sum.inl e))]
  have := (hR (fun e => v (.inl e)) (x 0).1).2
  rw [h.sp] at this
  replace := this (le_antisymm ((((a.l.main_boundedness g r).1 _ _ hp.1).1 _ ad.1.1).1 ad.1).1 ((matrix_right_inverse _ hp.1.1).1 hp.1).1) (identity_map_ofReal Δ)
    (fun i => u _ (eval_polynomial_in_ring q (R i)) (by
      rintro _ ⟨t, ht, rfl⟩
      exact (hR (fun e => d t (.inl e)) (x t).1).1.2 (h5 t ht).1 i)) _ ad.1.2.2 matrix_left_inverse
  rwa [unit_shift_lemma, Submodule.smul_mem_iff _ (by simp)] at this
end automorphic_transfer_framework.N
