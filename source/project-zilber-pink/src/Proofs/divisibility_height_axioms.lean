import Proofs.bounded_approximation_2
import Proofs.congruence_subgroup_invariance
import Proofs.ring_equiv_matrix_analytic
import Proofs.adjoint_invariant_subspace
import Proofs.special_submodule_idempotent
import Proofs.cayley_transform_eigenvalues

set_option autoImplicit false
noncomputable section
namespace fast_growing_bounds_algebraic.irreducible_triple_structure.main_hypotheses_bundle_automorphic_transfer_framework_2
open almost_complex_lattice_automorphic almost_complex_lattice_automorphic.data_bundle_almost_complex_lattice_automorphic almost_complex_lattice_automorphic.galois_descent_framework almost_complex_lattice_automorphic.galois_descent_framework.matrix_flow_and_coordinate_transform Matrix Complex Filter Topology
open matrix_quadratic_form_bounds (valid_params_probabilistic_independence_bounds)
open matrix_entrywise_analytic_complex_structure_analytic_matrices (integer_cast_bound_at_level uniformly_expressible_family)
open matrix_entrywise_analytic_complex_structure_analytic_matrices.P (zero_mem_V)
open group_action_analytic_solution.polynomial_data_structure (membership_implies_condition)

structure good_element_structure_graded_factorization_step : Prop where
  cn : matrix_entrywise_analytic_complex_structure_analytic_matrices.image_density_property
  ch : almost_complex_lattice_automorphic.N.arc_relation_property
  property_N : almost_complex_lattice_automorphic.N.structural_axioms
  cast_to_complex : galois_descent_framework.trivial_spectrum
  over_matrix_identity : jet_bundle_axioms
  minimal_bound_implies_main : structure_full_axioms
  it : analytic_function_axioms
  property_B_monotone_in_R : matrix_entrywise_analytic_complex_structure_analytic_matrices.algebra_closure_property
  fintype_index : good_tuple_structure_polynomial_representation_and_determinant_solvers.refined_iterate_covering
  witt_trunc_lift : uniform_growth_bound
  pf : is_bounded_degree_poly_eval
  relation_monotone_zero_level : uniform_property
  sp : universal_equivalence_and_implication_subgroup_valuation_equivalence
  p_lifts_to_ring : local_jet_extension_axioms
  mul_e2_eq_self : contractible_trace_balls_covering
  k_leq_R_bound : ball_system_axioms
  extract_witness_from_existential_bounded_field_degree_framework : special_submodule_idempotent.orbit_boundedness
  gp : matrix_determinant_diophantine_approximation.gl_n_over_l
  embed_to_r_vector : extension_step_statement
  li : bounded_coefficient_growth
section
variable {κ : Type} {a b c : κ → ℂ}
theorem relation_symmetry_theta_evaluation_matrix_construction : valid_params_probabilistic_independence_bounds a b → valid_params_probabilistic_independence_bounds b a := fun ⟨s, h, e⟩ => ⟨s⁻¹, inv_ne_zero h, by rw [e, inv_smul_smul₀ h]⟩
theorem relation_transitivity_theta_evaluation_matrix_construction : valid_params_probabilistic_independence_bounds a b → valid_params_probabilistic_independence_bounds b c → valid_params_probabilistic_independence_bounds a c := fun ⟨s, h, e⟩ ⟨t, h', e'⟩ => ⟨t * s, mul_ne_zero h' h, by rw [e', e, smul_smul]⟩
theorem divisibility_scalar_mult {s : ℂ} (n : b ≠ 0) (e : b = s • a) : valid_params_probabilistic_independence_bounds a b := ⟨s, fun z => n (by rw [e, z, zero_smul]), e⟩
theorem divisibility_ring_equiv (σ : ℂ ≃+* ℂ) : valid_params_probabilistic_independence_bounds (σ ∘ a) (σ ∘ b) → valid_params_probabilistic_independence_bounds a b := fun ⟨s, h, e⟩ =>
  ⟨σ.symm s, (map_ne_zero _).2 h, funext fun i => σ.injective ((congrFun e i).trans (by simp))⟩
theorem divisibility_product_criterion {n : ℕ} {t : ℂ} (n0 : 0 < n) (z : b ≠ 0) (h : ∀ I : Fin n → κ, ∏ l, b (I l) = t * ∏ l, a (I l)) : valid_params_probabilistic_independence_bounds a b := by
  obtain ⟨i, hi⟩ := Function.ne_iff.1 z
  obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero n0.ne'
  refine divisibility_scalar_mult (s := t * a i ^ n / b i ^ n) z (funext fun j => ?_)
  have := h (Fin.cons j fun _ => i)
  simp only [Fin.prod_univ_succ, Fin.cons_zero, Fin.cons_succ, Fin.prod_const] at this
  rw [Pi.smul_apply, smul_eq_mul, div_mul_eq_mul_div, eq_div_iff (pow_ne_zero _ hi), this]
  ring
theorem factorization_exponent_stability_result {𝓕 : Filter κ} {n : ℕ} {t u : ℂ} (n0 : 0 < n) (l : Tendsto a 𝓕 (𝓝 u)) (h : ∀ᶠ x in 𝓕, a x ^ n = t) : ∀ᶠ x in 𝓕, a x = u := by
  have := (((Polynomial.nthRoots n t).toFinset.finite_toSet.sdiff (t := {u})).isClosed.isOpen_compl.mem_nhds fun m => m.2 rfl)
  filter_upwards [l this, h] with x p q
  exact by_contra fun z => p ⟨by simpa [Polynomial.mem_nthRoots n0] using q, z⟩
end
section
variable {D : data_bundle_almost_complex_lattice_automorphic} {K : matrix_inverse_data D} (H : good_element_structure_graded_factorization_step) {k w r M : ℕ} {θ θ' : vec_2 D.n ℝ → Fin r → ℂ} {ψ : vec_2 D.n ℝ → vec_2 D.n ℝ} {J f f' : function_fin_to_complex D}
  {x y : vec_2 D.n ℝ} {z z' : ℂ × vec_2 D.n ℂ} {ξ : vec_2 D.n ℂ} {s s' : ℂ} {d : compatible_data D} {g : sq_matrix D.n ℝ}
variable (K k z f) in
def hat_map_def : function_fin_to_complex D := fun y => dvd_map K.V z (K.hat k f) (1, K.cd y)
theorem hat_eval_formula (hy : y ∈ D.X) : K.hat k f (s, K.cd y) = s ^ k * f y := congrArg (s ^ k * f ·) (K.bij.2 y hy).2.1
theorem hat_local_congruence (e : f =ᶠ[𝓝[D.X] y] f') : hat_map_def K k f z =ᶠ[𝓝[D.X] y] hat_map_def K k f' z :=
  ((eventually_eventually_nhdsWithin.2 e).and self_mem_nhdsWithin).mono fun _ m => (frechet_analytic_derivatives.derivative_respects_eventual_eq (hat_local_agreement K m.2 m.1 1)).eq_of_nhds
theorem pt_continuous_at_cd (hy : y ∈ D.X) (s : ℂ) : Tendsto (fun p : ℂ × _ => K.pt p.2) (𝓝 (s, K.cd y)) (𝓝[D.X] y) :=
  (kauffman_pt_tendsto K hy).comp (continuous_snd.tendsto (s, K.cd y))
theorem group_action_continuous_analytic_rigidity_jet_transfer (a : uniformly_expressible_family D g) (hy : y ∈ D.X) : Tendsto (g *ᵥ ·) (𝓝[D.X] y) (𝓝[D.X] (g *ᵥ y)) :=
  have := hy; (continuous_const.matrix_mulVec continuous_id).continuousWithinAt.tendsto_nhdsWithin a.2
variable (K k θ s y) in
def injective_derivative_criterion : Prop := ∀ u, (∀ i, fderiv ℂ (K.hat k (θ · i)) (s, K.cd y) u = 0) → u = 0
variable (K k θ θ' ψ J x) in
structure good_point_structure_analytic_rigidity_jet_transfer : Prop where
  m : x ∈ D.X
  j : analytic_at_point_galois_descent_framework D J x
  p : ∀ i, analytic_at_point_galois_descent_framework D (fun y => K.cd (ψ y) i) x
  e : ∀ᶠ y in 𝓝[D.X] x, ψ y ∈ D.X ∧ θ' y = J y ^ k • θ (ψ y)
  n : J x ≠ 0
variable (K ψ J) in
def analytic_path_structure (p : ℂ × (Fin K.N → ℂ)) : ℂ × (Fin K.N → ℂ) := (p.1 * J (K.pt p.2), K.cd (ψ (K.pt p.2)))
variable (w ψ J f) in
def p_is_unit : function_fin_to_complex D := fun y => J y ^ w * f (ψ y)
namespace good_point_structure_analytic_rigidity_jet_transfer
variable (l : good_point_structure_analytic_rigidity_jet_transfer K k θ θ' ψ J x)
include l
theorem analytic (s : ℂ) : AnalyticAt ℂ (analytic_path_structure K ψ J) (s, K.cd x) := (analyticAt_fst.mul (((analyticity_equiv K l.m).1 l.j).comp_of_eq analyticAt_snd rfl)).prod
  ((analyticAt_pi_iff.2 fun i => (analyticity_equiv K l.m).1 (l.p i)).comp_of_eq analyticAt_snd rfl)
theorem val (s : ℂ) : analytic_path_structure K ψ J (s, K.cd x) = (s * J x, K.cd (ψ x)) := by rw [analytic_path_structure, (K.bij.2 x l.m).2.1]
theorem lift_zero_mem : ψ x ∈ D.X := (l.e.self_of_nhdsWithin l.m).1
theorem hat (s : ℂ) : K.hat w (p_is_unit w ψ J f) =ᶠ[𝓝 (s, K.cd x)] K.hat w f ∘ analytic_path_structure K ψ J :=
  ((pt_continuous_at_cd l.m s).eventually l.e).mono fun p m => ((hat_eval_formula m.1).trans (by rw [mul_pow, mul_assoc]; rfl)).symm
theorem jet_implies (h : analytic_at_point_galois_descent_framework D f (ψ x)) : analytic_at_point_galois_descent_framework D (p_is_unit w ψ J f) x :=
  hat_k_analytic_converse K l.m one_ne_zero (((hat_analytic_at_cd K l.lift_zero_mem h _).comp_of_eq (l.analytic 1) (l.val 1)).congr (l.hat 1).symm)
theorem coefficient_true_branch (i : Fin r) : (θ' · i) =ᶠ[𝓝[D.X] x] p_is_unit k ψ J (θ · i) := l.e.mono fun _ m => congrFun m.2 i
theorem theta_proportionality : valid_params_probabilistic_independence_bounds (θ (ψ x)) (θ' x) := ⟨_, pow_ne_zero k l.n, (l.e.self_of_nhdsWithin l.m).2⟩
theorem inj (h : ∀ i, analytic_at_point_galois_descent_framework D (θ · i) (ψ x)) (i : injective_derivative_criterion K k θ' x 1) : Function.Injective (fderiv ℂ (analytic_path_structure K ψ J) (1, K.cd x)) :=
  (injective_iff_map_eq_zero _).2 fun u e => i u fun j => by
    rw [((hat_local_agreement K l.m (l.coefficient_true_branch j) 1).trans (l.hat 1)).fderiv_eq, fderiv_comp _ (l.val 1 ▸ (hat_analytic_at_cd K l.lift_zero_mem (h j) _).differentiableAt)
      (l.analytic 1).differentiableAt, ContinuousLinearMap.comp_apply, e, map_zero]
theorem cocycle_ray_open (i : Function.Injective (fderiv ℂ (analytic_path_structure K ψ J) (1, K.cd x))) {P : ℂ × (Fin K.N → ℂ) → Prop}
    (h : ∀ᶠ p in 𝓝 (1, K.cd x), P (analytic_path_structure K ψ J p)) : ∀ᶠ y in 𝓝[D.X] ψ x, P (J x, K.cd y) := by
  have := (l.analytic 1).hasStrictFDerivAt.map_nhds_eq_of_surj (LinearMap.range_eq_top.2 (LinearMap.injective_iff_surjective.1 i))
  rw [← eventually_map (P := P), this, l.val, one_mul] at h
  exact (tendsto_const_nhds.prodMk_nhds (K.analytic.2 _ l.lift_zero_mem)).eventually h
include H
theorem ultralimit : Tendsto ψ (𝓝[D.X] x) (𝓝[D.X] ψ x) := ((kauffman_pt_tendsto K l.lift_zero_mem).comp (tendsto_pi_nhds.2 fun i =>
  ((H.it D _).2.1 x l.m (l.p i)).1)).congr' (l.e.mono fun _ m => (K.bij.2 _ m.1).2.1)
theorem Z_satisfies_relation : ∀ᶠ y in 𝓝[D.X] x, good_point_structure_analytic_rigidity_jet_transfer K k θ θ' ψ J y := by
  have := (H.it D _).2.1 x l.m l.j
  filter_upwards [self_mem_nhdsWithin, this.2.1, eventually_all.2 fun i => ((H.it D _).2.1 x l.m (l.p i)).2.1,
    eventually_eventually_nhdsWithin.2 l.e, this.1.tendsto.eventually_ne l.n] with y a b c d e using ⟨a, b, c, d, e⟩
end good_point_structure_analytic_rigidity_jet_transfer
include H
def NonnegMulHom (p : ℂ × (Fin K.N → ℂ)) : (ℂ × vec_2 D.n ℂ) →ₗ[ℂ] ℂ × (Fin K.N → ℂ) := IsLinearMap.mk' _ ((H.minimal_bound_implies_main D K).2.1 p).1
theorem linearity_of_operator (a : ℂ) : hat_map_def K k f (a • z + z') y = a * hat_map_def K k f z y + hat_map_def K k f z' y :=
  (congrArg _ (((NonnegMulHom H _).map_add _ _).trans (congrArg (· + _) ((NonnegMulHom H _).map_smul _ _)))).trans (by rw [map_add, map_smul]; rfl)
theorem hat_local_equality (hy : y ∈ D.X) (h : analytic_at_point_galois_descent_framework D f y) (s : ℂ) : dvd_map K.V z (K.hat k f) =ᶠ[𝓝 (s, K.cd y)] K.hat k (hat_map_def K k f z) :=
  (hat_k_vector_field_identity K hy h s z).trans (hat_local_agreement K hy ((((H.it D f).2.1 y hy h).2.1.and self_mem_nhdsWithin).mono fun _ m =>
    ((hat_k_vector_field_identity K m.2 m.1 1 z).eq_of_nhds.trans ((hat_eval_formula m.2).trans (by rw [one_pow, one_mul]))).symm) s)
theorem operator_preserves_differentiability (hy : y ∈ D.X) (h : analytic_at_point_galois_descent_framework D f y) : analytic_at_point_galois_descent_framework D (hat_map_def K k f z) y :=
  hat_k_analytic_converse K hy one_ne_zero ((frechet_analytic_derivatives.frechet_deriv_analytic (V_analytic_at K) (hat_analytic_at_cd K hy h 1)).congr (hat_local_equality H hy h 1))
theorem alg_hom_rename (j : K.J d k f f') : analytic_at_point_galois_descent_framework D f d.y ∧ analytic_at_point_galois_descent_framework D f' d.y' ∧ ∀ f'', K.J d k f f'' ↔ f' =ᶠ[𝓝[D.X] d.y'] f'' :=
  let a := (H.over_matrix_identity D K d).2.2.2.1 _ _ _ j; ⟨a.1, a.2.1, a.2.2.2.1⟩
theorem jet_compatibility_with_map (j : K.J d k f f') : K.J d k (hat_map_def K k f z) (hat_map_def K k f' (d.τ z)) :=
  frechet_analytic_derivatives.analytic_equivariance.congr (frechet_analytic_derivatives.analytic_equivariance.dvd_map (V_analytic_at K) j z) (hat_local_equality H d.ok.1 (alg_hom_rename H j).1 1) (hat_local_equality H d.ok.2.1 (alg_hom_rename H j).2.1 _)
theorem jet_implies (m : f ∈ D.tempered_analytic_functions) (hx : x ∈ D.X) : analytic_at_point_galois_descent_framework D f x := (H.it D f).1.1 m.1 x hx
theorem map_ofreal_compatibility (K : matrix_inverse_data D) (a : uniformly_expressible_family D g) (hx : x ∈ D.X) : rescaled_function D (g.map ofReal) k f x = fiber_set_bounded_dependence_structure D g k f x :=
  congrArg (f · / _) (H.cast_to_complex D K _ (invertibility_preserved_under_ofReal a.1) x hx _ (mapped_matrix_preserves_domain (a.2 x hx))).1
theorem exchange_2 (a : uniformly_expressible_family D g) (hy : y ∈ D.X) (h : analytic_at_point_galois_descent_framework D f (g *ᵥ y)) :
    hat_map_def K k (fiber_set_bounded_dependence_structure D g k f) (0, ξ) y = fiber_set_bounded_dependence_structure D g k (hat_map_def K k f (0, g.map ofReal *ᵥ ξ)) y :=
  ((hat_local_congruence (eventually_mem_nhdsWithin.mono fun _ => map_ofreal_compatibility H K a)).self_of_nhdsWithin hy).symm.trans
    ((((H.cast_to_complex D K _ (invertibility_preserved_under_ofReal a.1) y hy _ (mapped_matrix_preserves_domain (a.2 y hy))).2.2.2 k f h).2 ξ).trans (map_ofreal_compatibility H K a hy))
theorem existence_of_jet_data (d : compatible_data D) (a : uniformly_expressible_family D g) (hy : y ∈ D.X) : ∃ m : compatible_data D, m.σ = .refl ℂ ∧ m.y = y ∧ m.y' = g *ᵥ y ∧ m.h = g.map ofReal ∧
    ∀ k f, analytic_at_point_galois_descent_framework D f (g *ᵥ y) → K.J m k (fiber_set_bounded_dependence_structure D g k f) f := by
  obtain ⟨t, t1, t2, sum_bounded_by_next_growth, opaque_implication_3, implies_four_properties⟩ := (H.over_matrix_identity D K d).2.2.2.2.2.2.2.2.2 _ (invertibility_preserved_under_ofReal a.1) _ hy _ (mapped_matrix_preserves_domain (a.2 y hy))
  exact ⟨t, t1, t2, sum_bounded_by_next_growth, opaque_implication_3, fun k f o => (((H.over_matrix_identity D K t).2.2.2.2.2.2.2.2.1 t1).2 _ _ _).2 ⟨sum_bounded_by_next_growth ▸ o,
    eventually_mem_nhdsWithin.mono fun x hx => by rw [implies_four_properties, one_pow, one_smul, opaque_implication_3, map_ofreal_compatibility H K a hx]⟩⟩
theorem injective_derivative_criterion.scaled_matrix (i : injective_derivative_criterion K k θ y s) (hy : y ∈ D.X) (h : ∀ i, analytic_at_point_galois_descent_framework D (θ · i) y) (n : s ≠ 0) (n' : s' ≠ 0) : injective_derivative_criterion K k θ y s' := fun u e => by
  have a := fun s j => (hat_local_equality (K := K) (k := k) (z := (u.1 / s', K.B *ᵥ u.2)) H hy (h j) s).eq_of_nhds.trans (hat_eval_formula hy)
  simp only [dvd_map, V_B_v_formula] at a
  have := i _ fun j => (a s j).trans (by
    rw [(mul_eq_zero.1 ((a s' j).symm.trans (by rw [mul_div_cancel₀ _ n']; exact e j))).resolve_left (pow_ne_zero _ n'), mul_zero])
  simpa [Prod.ext_iff, n, n'] using this
theorem unit_scale (M0 : 0 < M) (block_matrix_type : 3 ∣ M) (B : cartan_matrix_condition M k θ) (hy : y ∈ D.X) : injective_derivative_criterion K k θ y 1 := fun u e =>
  (injective_iff_map_eq_zero _).1 (H.embed_to_r_vector D K M k r θ M0 block_matrix_type B y hy).1 u (by
    rw [fderiv_pi fun i => (hat_analytic_at_cd K hy (jet_implies H (B.2.2.1 i).1 hy) 1).differentiableAt]; exact funext e)
theorem injective_derivative_criterion.matrix_conjugate (i : injective_derivative_criterion K k θ d.y 1) (j : K.flat_up_to_order d k θ θ') : injective_derivative_criterion K k θ' d.y' 1 := by
  refine injective_derivative_criterion.scaled_matrix H (fun u e => ?_) d.ok.2.1 (fun i => (alg_hom_rename H (j i)).2.1) d.ok.2.2.2.1 one_ne_zero
  let L := NonnegMulHom H (d.s, K.cd d.y') ∘ₗ LinearMap.prodMap .id (d.h * K.B.map d.σ).mulVecLin
  have a : ∀ u, (∀ i, fderiv ℂ (K.hat k (θ' · i)) (d.s, K.cd d.y') (L u) = 0) → u = 0 := fun u e => by
    have t : d.τ (d.σ.symm u.1, K.B *ᵥ (d.σ.symm ∘ u.2)) = (u.1, (d.h * K.B.map d.σ) *ᵥ u.2) := Prod.ext (d.σ.apply_symm_apply _) (by
      rw [← mulVec_mulVec]; exact congrArg (d.h *ᵥ ·) (funext fun i => by simp [mulVec, dotProduct]))
    have := i _ fun l => (map_eq_zero d.σ).1 ((frechet_analytic_derivatives.analytic_equivariance.val (frechet_analytic_derivatives.analytic_equivariance.dvd_map (V_analytic_at K) (j l) _)).trans ((congrArg (dvd_map K.V · _ _) t).trans (e l)))
    simpa [V_B_v_formula, Prod.ext_iff, funext_iff] using this
  obtain ⟨u, rfl⟩ := LinearMap.injective_iff_surjective.1 ((injective_iff_map_eq_zero L).2 fun u e => a u fun _ => by rw [e, map_zero]) u
  rw [a u e, map_zero]
theorem count_in_set {U : Set (vec_2 D.n ℝ)} (hy : y ∈ D.X) (u : U ∈ 𝓝[D.X] y) : ∃ S ⊆ U, growth_bound_structure D S ∧ IsPreconnected S ∧ y ∈ S :=
  let ⟨ρ, _, a, _, b, _⟩ := (H.mul_e2_eq_self D y hy).2.2.2 U u
  ⟨_, b, (H.k_leq_R_bound D y hy ρ).1, Set.inter_self (reindex_family_via_equiv_structure_transfer_via_reindexing D y ρ) ▸ (H.mul_e2_eq_self D y hy).2.2.1 y hy ρ, ((H.k_leq_R_bound D y hy ρ).2.1 a).1⟩
theorem energy_minus_max_def {k' r' a : ℕ} {lattice_height_bound : _ → Fin r' → ℂ} (B₀ : cartan_matrix_condition (D := D) 3 k' lattice_height_bound) (e : k = k' * a) (M0 : 0 < M) (block_matrix_type : 3 ∣ M) (B : cartan_matrix_condition M k θ)
    (S : sigma_conjugation_pairing d.σ θ) (hx : x ∈ D.X) (p : valid_params_probabilistic_independence_bounds (d.σ ∘ θ d.y) (θ x)) : ∃ θ' ψ J, K.flat_up_to_order d k θ θ' ∧ good_point_structure_analytic_rigidity_jet_transfer K k θ θ' ψ J d.y' ∧ ψ d.y' = x := by
  subst e
  choose f j using fun i => (H.relation_monotone_zero_level D K _ _ _ d.ok.1 ((H.pf D K _ _ _ B₀ _ d.ok.1 a).1 _
    (galois_congruence_uniqueness.rank_in_subset H.cn H.property_B_monotone_in_R H.fintype_index M0 (B.2.2.1 i) (one_mem _)).2)).1 d rfl
  replace j : K.flat_up_to_order d (k' * a) θ fun y i => f i y := j
  have q := relation_symmetry_theta_evaluation_matrix_construction (relation_transitivity_theta_evaluation_matrix_construction (galois_congruence_uniqueness.relation_implies_conjugation H.over_matrix_identity j) p)
  obtain ⟨ψ, J, a, b, c, l⟩ := (H.embed_to_r_vector D K M _ r θ M0 block_matrix_type B x hx).2.2 _ d.ok.2.1 _ (fun i => (alg_hom_rename H (j i)).2.1) q fun n P u v => by
    obtain ⟨P, rfl⟩ := MvPolynomial.map_surjective (d.σ : ℂ →+* ℂ) d.σ.surjective P
    have t := j_homogeneous_polynomial_eval K d j (u.of_map d.σ.injective)
    refine (((alg_hom_rename H t).2.2 _).1 (galois_congruence_uniqueness.J_relation_respects_eq H.over_matrix_identity (galois_congruence_uniqueness.relation_scalar_compat_galois_congruence_uniqueness H.over_matrix_identity t 0) (fun y m => ?_) fun _ _ => rfl)).mono fun y m => m.trans (by simp)
    obtain ⟨x, o, s, s0, e⟩ := (S y m).1
    have := (hom u s _).trans ((congrArg (MvPolynomial.eval · _) e).symm.trans (v x o))
    rw [mul_eq_zero_iff_left (pow_ne_zero _ s0)] at this
    rw [zero_smul, eq_comm]
    exact (map_eq_zero (d.σ : ℂ →+* ℂ)).1 ((MvPolynomial.map_eval _ _ _).trans this)
  refine ⟨_, ψ, J, j, ⟨d.ok.2.1, b, c, l, fun z => ?_⟩, a⟩
  obtain ⟨s, s0, e⟩ := q
  obtain ⟨_, o, -⟩ := B.1
  exact smul_ne_zero s0 (o.model.ne x hx) (e.symm.trans ((l.self_of_nhdsWithin d.ok.2.1).2.trans (by rw [z, zero_pow B.2.1.ne', zero_smul])))
end

end fast_growing_bounds_algebraic.irreducible_triple_structure.main_hypotheses_bundle_automorphic_transfer_framework_2
