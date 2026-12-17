import Proofs.alg_closure_adjoin_properties
import Proofs.algebraic_independence_degree_3
import Proofs.dimension_covering_property
import Proofs.admissible_map_filter_dim
import Proofs.complex_exp_properties

set_option autoImplicit false
noncomputable section
namespace theta_series_lie_algebra.lie_ideal_dimension_bounds
open matrix_quadratic_form_bounds Matrix MvPolynomial good_triples_height
open approximation_growth_bounds (growth_param_conditions E definable_set_via_polynomials complex_structure_matrix Le approximate_function le_one_of_le_enum E_geq_R_monotone_lower_bound E_mono_left E_add_cancel)
open matrix_quadratic_form_bounds.linear_recurrence_and_polynomial_bounds (integer_matrix_properties)
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
variable {g r : ℕ}

variable {M : ℕ}
theorem bot_le_lie_ideal (l : symplectic_orbit_axioms_bundle) (𝔥 : Lie (g + r)) : pair_well_formed g ⊥ ≤ 𝔥 := LieSubalgebra.lieSpan_le.2 (by
  rintro _ ⟨S, h, rfl⟩
  rw [(Submodule.mem_bot ℚ).1 h]; simp)
theorem codimension_dim_inequality (l : symplectic_orbit_axioms_bundle) (L : lifting_condition_integrality_embedding_bounded g M) {𝔥 : Lie (g + r)} {T} (a : good_sequence_properties 𝔥 T) {W} (h : W ⊆ jet_universe_contains_special_set (star_preserves_lie_bracket g r M) (shifted_set 𝔥 T)) :
    relation_monotone_zero_level M W + good_dim M W ≤ product_height 𝔥 T := by
  have := Nat.sInf_le (s := {n | ∃ S, diophantine_approximation_structure_automorphic_transfer_framework M S ∧ W ⊆ S ∧ good_dim M S = n}) ⟨_, ⟨𝔥, T, a, bot_le_lie_ideal l 𝔥, rfl⟩, h, (L.main_existence_with_rank r 𝔥 T a).2.1⟩
  simp only [F.codimension_irreducible_component_dimension_3, sub_add_cancel]
  exact_mod_cast this
theorem sd_bounded_by_dim (G : composite_prop_bundle) (l : symplectic_orbit_axioms_bundle) (L : lifting_condition_integrality_embedding_bounded g M) {W : Set (triplet_structure (g + r))} (s : W ⊆ extended_siegel_domain g r) {x} (h : x ∈ W) :
    (sd x : ℤ) ≤ relation_monotone_zero_level M W + good_dim M W := by
  obtain ⟨𝔭, -, hp⟩ := (l.orbit_stabilizer_axioms_2 g r).2.1
  obtain ⟨_, ⟨𝔥, T, a, -, rfl⟩, u, e⟩ := Nat.sInf_mem (s := {n | ∃ S, diophantine_approximation_structure_automorphic_transfer_framework M S ∧ W ⊆ S ∧ good_dim M S = n})
    ⟨_, _, ⟨𝔭, x, (hp x (s h)).1, bot_le_lie_ideal l 𝔭, rfl⟩, fun y hy => element_in_closure _ ((hp x (s h)).2.1.ge (s hy)), rfl⟩
  obtain ⟨γ, hγ, y, hy, rfl⟩ := u h
  obtain ⟨𝔨, c⟩ := exists_equivariant_conjugate G γ 𝔥
  obtain ⟨-, t1, -, t2⟩ := (approx_trace_zero G l (bounded_element_satisfies_condition l hγ) c).2.2 y hy.1
  have m := lie_ideal_monotone ((t1 (a.kernel_membership_iff_stability.1 hy)).point_stabilizer_le_submodule l) (multiplicative_action_instance γ.1 y)
  rw [t2, a.rank_formula_two_times_dim l (a.kernel_membership_iff_stability.1 hy), ← (L.main_existence_with_rank r 𝔥 T a).2.1, e] at m
  simp only [F.codimension_irreducible_component_dimension_3, sub_add_cancel]
  exact_mod_cast m
theorem build_triple (l : symplectic_orbit_axioms_bundle) (L : lifting_condition_integrality_embedding_bounded g M) {𝔩 : Lie (g + r)} {τ₀ q} (n : compatible_tau_lie 𝔩 τ₀) {V} (h : V ⊆ jet_universe_contains_special_set (star_preserves_lie_bracket g r M) (shifted_set 𝔩 τ₀))
    (hq : q ∈ shifted_set 𝔩 τ₀) : relation_monotone_zero_level M V + good_dim M V + product_height (𝔩 ⊓ minimal_sub_object q) q ≤ product_height 𝔩 τ₀ + sd q := by
  obtain ⟨x1, c0_prime_bound, n0_times_c0_cubed_bound⟩ := (l.orbit_topology g r 𝔩 τ₀ n).2.1 q hq
  have a := ((l.orbit_stabilizer_axioms_2 g r).2.2 q hq.1).1
  obtain ⟨s1, s2⟩ := ((l.orbit_topology g r 𝔩 q x1).2.2.2.1 _ (a.top_divides_y0 l)).2.2.2.2 ((((l.orbit_stabilizer_axioms_2 g r).2.2 q hq.1).2.2.2.1 𝔩 x1.2.1).1 x1)
  have := codimension_dim_inequality l L (a.up le_sup_right s1.2.1) (h.trans (orbit_map_monotone _ (c0_prime_bound.ge.trans (lie_ideal_kernel_subset le_sup_left q))))
  unfold sd
  omega
theorem valuation_bound_on_level_set (k : transcendence_rank_axioms_bundle) {w Z : ℕ} {x : triplet_structure (g + r)} (h : x ∈ construct_step_element g r M w Z) (x0 : co M x ≠ 0) : rank_in_subset F.algebraic_closure_Q_in_C (co M x) ≤ w := by
  obtain ⟨c₀, h₀⟩ := Function.ne_iff.1 x0
  by_contra hn
  obtain ⟨j, hj⟩ := ((k.hRK _ _ F.algebraic_closure_Q_in_C _ _ x0 x0).1 c₀ h₀ (w + 1)).1 (by omega)
  obtain ⟨f, f_i_nonzero, -, ⟨e, f1⟩, f2⟩ := h.2 (Fin.cons c₀ j)
  refine f_i_nonzero (map_injective (algebraMap ℤ F.algebraic_closure_Q_in_C) (algebraMap ℤ F.algebraic_closure_Q_in_C).injective_int
    ((good_triples_height.A.specialized_aeval hj (f1.map _) ?_).trans (map_zero _).symm))
  have : (Fin.cons 1 fun i => co M x (j i) / co M x c₀ : Fin (w + 1 + 1) → ℂ) = (co M x c₀)⁻¹ • (co M x ∘ Fin.cons c₀ j) :=
    funext fun i => Fin.cases (inv_mul_cancel₀ h₀).symm (fun i => div_eq_inv_mul _ _) i
  rw [aeval_map_algebraMap, this, ← eval_eq_aeval_int, hom_preserves_smul (f1.map _), eval_eq_aeval_int, f2, mul_zero]
theorem gen_set_at_j (G : composite_prop_bundle) (k : transcendence_rank_axioms_bundle) (b : frobenius_lift_theta_axioms_bundle) (L : lifting_condition_integrality_embedding_bounded g M) {w Z : ℕ} (K : Subfield ℂ) [IsAlgClosed K]
    (c : F.ring_like_structure_on_relation (extended_siegel_domain g r) (F.homogeneous_poly_eval_set_irreducible_component_dimension_3 (co M) F.algebraic_closure_Q_in_C) (construct_step_element g r M w Z)) {x} (h : x ∈ construct_step_element g r M w Z) :
    ∃ W, good_pair_relation M (construct_step_element g r M w Z) W ∧ x ∈ W ∧ relation_monotone_zero_level M W + good_dim M W + rank_in_subset K (co M x) ≤ sd x + w := by
  obtain ⟨⟨𝒯, monomial_to_poly⟩, -⟩ := b.exists_reduction_family_2 g r M _ _ L.good
  have no := (G.f.dimension_equals_height _ _ _ _ _ monomial_to_poly).1
  obtain ⟨g1, g2, eta2_over_eta3_cubed⟩ := L.gen r K inferInstance x h.1
  have analytic_zeta_polynomial_dependence_result := eta2_over_eta3_cubed (cluster_set_def M K x) (element_in_own_fiber _ _ h.1) subset_rfl
  obtain ⟨W, w_of_EE_identity, w_of_WEx_identity, W_cubed_zero⟩ := exists_extension_with_bounded_dim (is_toric_image_set := diophantine_approximation_structure_automorphic_transfer_framework M) (⟨Nat.sSup_mem ⟨0, theta_series_lie_algebra.K.admissible_map_filter.star_filter_monotone (theta_series_lie_algebra.siegel_parabolic_covering.v_subset_x g1.1)
    (theta_series_lie_algebra.K.admissible_map_filter.zero_mem_domain g1)⟩ no.bdd, fun _ => le_csSup no.bdd⟩ : IsGreatest (F.irreducible_chain_indices (extended_siegel_domain g r) (F.theta_specialization (co M)) (extended_siegel_domain g r)) _)
    g1 (trunc_sub_x (uniform_eqicontinuity_widen_family (algebraic_closure_le_intermediate K) c) h)
  have W_Ex_zero_if_EE_eigen : relation_monotone_zero_level M W ≤ relation_monotone_zero_level M (cluster_set_def M K x) := W_cubed_zero
  obtain ⟨y, one_le_y_x, y2⟩ := (G.f.lie_adjoint_bilinear_forms _ _ _ _ _ monomial_to_poly).1 W F.algebraic_closure_Q_in_C w_of_EE_identity.1 (Algebraic.countable ℚ ℂ |>.mono fun _ h => mem_algebraicClosure_iff.1 h)
  have h_zero_set_cover : good_dim M W ≤ good_dim M (cluster_set_def M F.algebraic_closure_Q_in_C y) := (G.f.height_bound_implies_2 _ _ _ no).2.2.2.1 _ _ y2
  have def_delta_weighted_term := (L.gen r F.algebraic_closure_Q_in_C inferInstance y (w_of_EE_identity.2.1 one_le_y_x).1).2.1
  have h_self_of_nhds_2 := valuation_bound_on_level_set k (w_of_EE_identity.2.1 one_le_y_x) (monomial_to_poly.ne _ (w_of_EE_identity.2.1 one_le_y_x).1)
  exact ⟨W, w_of_EE_identity, w_of_WEx_identity (element_in_own_fiber _ _ h.1), by omega⟩
def snoc_extend {m v : ℕ} (y : Fin m × Fin v → ℂ) (u : Fin v → ℂ) (x : Fin (m + 1) × Fin v) : ℂ :=
  Fin.lastCases (u x.2) (fun i => y (i, x.2)) x.1
theorem degree_preservation_under_split {m v D : ℕ} {Φ : (Fin (m + 1) × Fin v → ℂ) → ℂ} (h : matrix_entries_are_polynomials_of_degree_le D Φ) :
    (∀ u, matrix_entries_are_polynomials_of_degree_le D fun y => Φ (snoc_extend y u)) ∧ ∀ y, matrix_entries_are_polynomials_of_degree_le D fun u => Φ (snoc_extend y u) := by
  refine ⟨fun u => ?_, fun y => ?_⟩
  · convert h.sub_2 fun x => Fin.lastCases (.inl (u x.2)) (fun i => .inr (i, x.2)) x.1 using 3
    ext ⟨i, x⟩
    induction i using Fin.lastCases <;> simp [snoc_extend]
  · convert h.sub_2 fun x => Fin.lastCases (.inr x.2) (fun i => .inl (y (i, x.2))) x.1 using 3
    ext ⟨i, x⟩
    induction i using Fin.lastCases <;> simp [snoc_extend]
theorem split_reconstruction_identity {m v : ℕ} (y : Fin (m + 1) × Fin v → ℂ) : snoc_extend (fun x => y (x.1.castSucc, x.2)) (fun i => y (Fin.last m, i)) = y := by
  ext ⟨i, x⟩
  induction i using Fin.lastCases <;> simp [snoc_extend]
theorem matrix_entries_are_polynomials_of_degree_le.mono {σ : Type} {d d' : ℕ} {f : (σ → ℂ) → ℂ} (h : matrix_entries_are_polynomials_of_degree_le d f) (l : d ≤ d') : matrix_entries_are_polynomials_of_degree_le d' f :=
  let ⟨P, a, b⟩ := h; ⟨P, a.trans l, b⟩
theorem polynomial_surjectivity_property.mono {R R' : ℕ} (h : polynomial_surjectivity_property g r M R) (l : R ≤ R') : polynomial_surjectivity_property g r M R' := fun c =>
  let ⟨𝓔, a, b⟩ := h c
  ⟨𝓔, fun f x => ⟨(a f x).1.mono l (pow_le_pow_right₀ one_le_two l), (a f x).2⟩, b⟩

theorem bound_chain_for {R μ j v n e M : ℕ} (b : approximation_growth_bounds.growth_param_conditions R) (h1 : μ ≤ R) (h2 : j ≤ R) (h3 : v ≤ R) (h4 : n ≤ R) (h5 : e ≤ R) (reduction_coordinate_height_dichotomy : M ≤ R) :
    8 * M ^ 2 ≤ E 1 R ∧ μ + j * v + 2 + j * n ≤ E 1 R ∧ (e + 1) ^ (v + 1) ≤ E 1 R ∧ 1 + (v + 1) * e ≤ E 1 R ∧ 1 + j ≤ E 1 R :=
  ⟨le_one_of_le_enum b (Le.mul Le.rational_num_bound (Le.pow (Le.le_of_le_R reduction_coordinate_height_dichotomy) Le.rational_num_bound)), le_one_of_le_enum b (Le.add (Le.add (Le.add (Le.le_of_le_R h1)
    (Le.mul (Le.le_of_le_R h2) (Le.le_of_le_R h3))) Le.rational_num_bound) (Le.mul (Le.le_of_le_R h2) (Le.le_of_le_R h4))),
    le_one_of_le_enum b (Le.pow (Le.add (Le.le_of_le_R h5) Le.rational_num_bound) (Le.add (Le.le_of_le_R h3) Le.rational_num_bound)),
    le_one_of_le_enum b (Le.add Le.rational_num_bound (Le.mul (Le.add (Le.le_of_le_R h3) Le.rational_num_bound) (Le.le_of_le_R h5))), le_one_of_le_enum b (Le.add Le.rational_num_bound (Le.le_of_le_R h2))⟩
theorem exponential_growth_bounds_4 {R n : ℕ} (b : approximation_growth_bounds.growth_param_conditions R) (h : n ≤ R) : (R + 2) ^ good_triples_height.A.ceil_t_pow n ≤ E 1 R ∧ R + 1 ≤ E 1 R ∧ (R + 1) ^ n ≤ E 1 R :=
  ⟨le_one_of_le_enum b (Le.pow (Le.add (Le.le_of_le_R le_rfl) Le.rational_num_bound) (Le.mul (Le.pow Le.rational_num_bound (Le.mul (Le.add (Le.le_of_le_R h) Le.rational_num_bound)
    (Le.add (Le.le_of_le_R h) Le.rational_num_bound))) (Le.pow (Le.add (Le.le_of_le_R h) Le.rational_num_bound) Le.rational_num_bound))), le_one_of_le_enum b (Le.add (Le.le_of_le_R le_rfl) Le.rational_num_bound),
    le_one_of_le_enum b (Le.pow (Le.add (Le.le_of_le_R le_rfl) Le.rational_num_bound) (Le.le_of_le_R h))⟩
theorem indexed_case {R j v n : ℕ} (b : approximation_growth_bounds.growth_param_conditions R) (h2 : j ≤ R) (h3 : v ≤ R) (h4 : n ≤ R) :
    R * R + R * R + j * v ≤ E 1 R ∧ j * n + 1 ≤ E 1 R ∧ (j + 1) * R ≤ E 1 R :=
  ⟨le_one_of_le_enum b (Le.add (Le.add (Le.mul (Le.le_of_le_R le_rfl) (Le.le_of_le_R le_rfl)) (Le.mul (Le.le_of_le_R le_rfl) (Le.le_of_le_R le_rfl)))
    (Le.mul (Le.le_of_le_R h2) (Le.le_of_le_R h3))), le_one_of_le_enum b (Le.add (Le.mul (Le.le_of_le_R h2) (Le.le_of_le_R h4)) Le.rational_num_bound),
    le_one_of_le_enum b (Le.mul (Le.add (Le.le_of_le_R h2) Le.rational_num_bound) (Le.le_of_le_R le_rfl))⟩
theorem bound_on_exponential_expression {Z R c n e : ℕ} (b : approximation_growth_bounds.growth_param_conditions Z) (h1 : R ≤ Z) (h2 : c ≤ Z) (h3 : n ≤ Z) (h4 : e ≤ Z) :
    2 * (n * e + c * ((2 ^ Z + 2 ^ Z + 1) ^ (Z + 1) ^ R * Z)) + 1 ≤ E 1 Z :=
  le_one_of_le_enum b (Le.add (Le.mul Le.rational_num_bound (Le.add (Le.mul (Le.le_of_le_R h3) (Le.le_of_le_R h4)) (Le.mul (Le.le_of_le_R h2) (Le.mul (Le.pow
    (Le.add (Le.add (Le.pow Le.rational_num_bound (Le.le_of_le_R le_rfl)) (Le.pow Le.rational_num_bound (Le.le_of_le_R le_rfl))) Le.rational_num_bound)
    (Le.pow (Le.add (Le.le_of_le_R le_rfl) Le.rational_num_bound) (Le.le_of_le_R h1))) (Le.le_of_le_R le_rfl))))) Le.rational_num_bound)
end theta_series_lie_algebra.lie_ideal_dimension_bounds
