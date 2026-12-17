import Proofs.lie_group_action_analytic
import Proofs.nonsingular_jacobian_condition
import Proofs.galois_analytic_approximation
import Proofs.directional_derivative_analytic

set_option autoImplicit false
noncomputable section
namespace almost_complex_lattice_automorphic.galois_descent_framework.K
open Matrix Complex Filter Topology Polynomial Lagrange
open almost_complex_lattice_automorphic.L (gl_int_to_matrix_R gl_int_to_matrix_R_mul)
open matrix_entrywise_analytic_complex_structure_analytic_matrices (uniformly_expressible_family image_density_property integer_cast_bound_at_level)
open matrix_entrywise_analytic_complex_structure_analytic_matrices.P (symplectic_family_condition membership_preserved_on_X lam_ge_1 vector_x action_composition_group_action_height_bounds_2 group_action_preserves_subset)
open group_action_analytic_solution (chart_data_structure)
open group_action_analytic_solution.polynomial_data_structure (membership_implies_condition)
variable {D : data_bundle_almost_complex_lattice_automorphic} {f : function_fin_to_complex D} {y : vec_2 D.n ℝ} {k M : ℕ} {γ : gl_int D.n}

theorem scaled_matrix {ι : Type} (s : Finset ι) (x : ι → ℂ) (t : ℂ) {n} (h : n ≤ s.card) :
    (∏ i ∈ s, (X - C (t * x i))).coeff n = t ^ (s.card - n) * (∏ i ∈ s, (X - C (x i))).coeff n := by
  have : ∀ x : ι → ℂ, (∏ i ∈ s, (X - C (x i))).coeff n = (-1) ^ (s.card - n) * (s.1.map x).esymm (s.card - n) := fun x => by
    have := Multiset.prod_X_sub_C_coeff (s.1.map x) (k := n) (h.trans_eq (Multiset.card_map _ _).symm)
    rwa [Multiset.map_map, Multiset.card_map] at this
  rw [this, this, mul_left_comm, ← smul_eq_mul (t ^ _), Multiset.pow_smul_esymm, Multiset.map_map]
  rfl

theorem root_bound_via_coefficients {d : ℕ} {a : Fin d → ℂ} {z : ℂ} (h : z ^ d + ∑ i, a i * z ^ (i : ℕ) = 0) (o : 1 ≤ ‖z‖) :
    ‖z‖ ≤ ∑ i, ‖a i‖ := by
  obtain _ | d := d
  · simp at h
  refine le_of_mul_le_mul_right ?_ (pow_pos (one_pos.trans_le o) d)
  rw [← pow_succ', ← norm_pow, eq_neg_of_add_eq_zero_left h, norm_neg, Finset.sum_mul]
  exact norm_sum_le_of_le _ fun i _ => (norm_mul _ _).trans_le (mul_le_mul_of_nonneg_left
    ((norm_pow _ _).trans_le (pow_le_pow_right₀ o i.is_le)) (norm_nonneg _))

theorem homogeneous_mv_poly_bound {κ : Type} {θ : vec_2 D.n ℝ → κ → ℂ} (h : ∀ i, D.symplectic_change_of_basis M k (θ · i)) {P : MvPolynomial κ ℂ} {m}
    (p : P.IsHomogeneous m) : D.symplectic_change_of_basis M (k * m) fun y => MvPolynomial.eval (θ y) P :=
  ⟨membership_preserved_on_X (MvPolynomial.eval₂_mem (f := algebraMap ℂ _) (s := symplectic_family_condition D) (p := P) (fun _ _ => algebraMap_mem _ _)
    fun i => (h i).1) fun y _ => (matrix_entrywise_analytic_complex_structure_analytic_matrices.graded_finite_generation.aeval_eval_pointwise (fun i y => θ y i) P y).symm, fun γ a y hy =>
    (congrArg (MvPolynomial.eval · P) (funext fun i => ((h i).2 γ a y hy).trans (mul_comm _ _))).trans
      ((matrix_entrywise_analytic_complex_structure_analytic_matrices.graded_finite_generation.aeval_scaled_homogeneous_graded_module_integrality _ _ p).trans (by rw [mul_comm, pow_mul]; rfl))⟩

theorem sc' {ι : Type} (s : Finset ι) (x : ι → ℂ) (t : ℂ) (n) :
    (nodal s fun i => t * x i).coeff n = t ^ (s.card - n) * (nodal s x).coeff n := (le_or_gt n s.card).elim (scaled_matrix s x t)
  fun h => by rw [coeff_eq_zero_of_natDegree_lt (natDegree_nodal.trans_lt h),
    coeff_eq_zero_of_natDegree_lt (natDegree_nodal.trans_lt h), mul_zero]

theorem nodal_derivative_expansion {ι : Type} [Fintype ι] [DecidableEq ι] (u v : ι → ℂ) (i : ι) {a b} (p : u i = a) (q : v i = b) :
    a * (nodal Finset.univ v).derivative.eval b = (∑ β, C (u β) * nodal (Finset.univ.erase β) v).eval b := by
  rw [← p, ← q, eval_finsetSum, Finset.sum_eq_single i (fun β _ n => by
    rw [eval_mul, eval_nodal_at_node (Finset.mem_erase.2 ⟨n.symm, Finset.mem_univ _⟩), mul_zero]) (by simp),
    eval_mul, eval_C, eval_nodal_derivative_eval_node_eq (Finset.mem_univ _)]

theorem small_truncation_span {G T : Type} [Group G] (Λ : Subgroup G) (φ : G → T) (proper_subgroup_existence : (φ '' Λ).Finite)
    (h : ∀ a b, ∀ c ∈ Λ, φ a = φ b → φ (a * c) = φ (b * c)) : ∃ Γ ≤ Λ, ∃ 𝒪 : Finset G, 1 ∈ 𝒪 ∧ (∀ β ∈ 𝒪, β ∈ Λ) ∧
      (∀ γ ∈ Λ, ∃ β ∈ 𝒪, γ * β⁻¹ ∈ Γ) ∧ (∀ a ∈ 𝒪, ∀ b ∈ 𝒪, a * b⁻¹ ∈ Γ → a = b) ∧ ∀ γ ∈ Γ, φ γ = φ 1 := by
  choose! g g1 g2 eta2_over_eta3_cubed using show ∀ t ∈ φ '' Λ, ∃ β ∈ Λ, φ β = t ∧ (t = φ 1 → β = 1) from fun t ⟨a, b, c⟩ =>
    (em (t = φ 1)).elim (fun e => ⟨1, one_mem _, e.symm, fun _ => rfl⟩) fun n => ⟨a, b, c, (n · |>.elim)⟩
  obtain ⟨𝒪, o⟩ := (proper_subgroup_existence.image g).exists_finset_coe
  refine ⟨⟨⟨⟨{γ | γ ∈ Λ ∧ φ γ = φ 1}, fun a b => ⟨mul_mem a.1 b.1, (h _ _ _ b.1 a.2).trans (by rw [one_mul, b.2])⟩⟩,
    one_mem _, rfl⟩, fun a => ⟨inv_mem a.1, by simpa using (h _ _ _ (inv_mem a.1) a.2).symm⟩⟩, fun _ a => a.1, 𝒪,
    o.ge ⟨_, ⟨1, one_mem _, rfl⟩, eta2_over_eta3_cubed _ ⟨1, one_mem _, rfl⟩ rfl⟩, fun β b => (o.le b).elim fun t a => a.2 ▸ g1 t a.1,
    fun γ a => ⟨_, o.ge ⟨_, ⟨γ, a, rfl⟩, rfl⟩, mul_mem a (inv_mem (g1 _ ⟨γ, a, rfl⟩)), (h _ _ _ (inv_mem (g1 _ ⟨γ, a, rfl⟩))
      (g2 _ ⟨γ, a, rfl⟩).symm).trans (by rw [mul_inv_cancel])⟩, fun a p b q e => ?_, fun _ a => a.2⟩
  obtain ⟨t, p', rfl⟩ := o.le p
  obtain ⟨t', q', rfl⟩ := o.le q
  have := h _ _ _ (g1 _ q') e.2
  rw [inv_mul_cancel_right, one_mul, g2 _ p', g2 _ q'] at this
  rw [this]

theorem homogeneous_eval_scalar_mul {κ : Type} {P : MvPolynomial κ ℂ} {m} (p : P.IsHomogeneous m) (s : ℂ) (v) :
    MvPolynomial.eval (s • v) P = s ^ m * MvPolynomial.eval v P := ((congrArg (MvPolynomial.eval · P)
  (funext fun _ => mul_comm _ _)).trans (matrix_entrywise_analytic_complex_structure_analytic_matrices.graded_finite_generation.aeval_scaled_homogeneous_graded_module_integrality v s p)).trans (mul_comm _ _)

def ev (x : vec_2 D.n ℝ) : symplectic_family_condition D →+* ℂ := (Pi.evalRingHom _ x).comp (symplectic_family_condition D).val.toRingHom

theorem lift {r} {θ : vec_2 D.n ℝ → Fin r → ℂ} (b : cartan_matrix_condition 3 k θ) (p : (symplectic_family_condition D)[X]) (e : ℕ → ℕ) (h : ∀ n, ∀ γ ∈ D.tag_of 3, ∀ y ∈ D.X,
    (p.map (ev (multiplicative_action_instance γ y))).coeff n = (D.twisted_determinant (integer_cast_bound_at_level D γ) y ^ k) ^ e n * (p.map (ev y)).coeff n) :
    ∃ P : (MvPolynomial (Fin r) ℂ)[X], ∀ s, ∀ x ∈ D.X, ∀ n,
      (P.map (MvPolynomial.eval (s • θ x))).coeff n = s ^ e n * (p.map (ev x)).coeff n := by
  simp only [coeff_map, ← pow_mul] at h ⊢
  choose P p1 p2 using fun n => b.2.2.2.2 (e n) (p.coeff n).1 ⟨(p.coeff n).2, h n⟩
  refine ⟨∑ n ∈ p.support, monomial n (P n), fun s x hx n => ?_⟩
  simp only [finsetSum_coeff, coeff_monomial, Finset.sum_ite_eq']
  split_ifs with a
  · exact (homogeneous_eval_scalar_mul (p1 n) s _).trans (congrArg _ (p2 n x hx).symm)
  · rw [notMem_support_iff.1 a, map_zero, map_zero, mul_zero]

variable (D) in
def lift_zmod_equidistribution_approximation : symplectic_family_condition D →+* (D.X → ℂ) := (RingHom.pi fun y => Pi.evalRingHom _ y.1).comp (symplectic_family_condition D).val.toRingHom

theorem affine_set (le_H_plus_one_times_pi : F.gram_matrix_determinant) : IsDomain (lift_zmod_equidistribution_approximation D).range := by
  have : Nonempty D.X := ⟨⟨_, matrix_entrywise_analytic_complex_structure_analytic_matrices.P.zero_mem_V⟩⟩
  have : NoZeroDivisors (lift_zmod_equidistribution_approximation D).range := ⟨by
    rintro ⟨_, u, rfl⟩ ⟨_, v, rfl⟩ z
    exact ((le_H_plus_one_times_pi D _ _ matrix_entrywise_analytic_complex_structure_analytic_matrices.graded_finite_generation.top_divides_y0).2.2.2.2.2.2.2.1 u.1 v.1 u.2.1 v.2.1 fun y m => congrFun (Subtype.ext_iff.1 z) ⟨y, m.1⟩).imp
      (fun z => Subtype.ext (funext fun x => z x.1 ⟨x.2, L.mem_real_span_top⟩)) fun z =>
        Subtype.ext (funext fun x => z x.1 ⟨x.2, L.mem_real_span_top⟩)⟩
  exact NoZeroDivisors.to_isDomain _

variable (hc : Lie.main_structural_properties) (ce : Lie.coefficient_integral_formula) (cn : image_density_property) (c : chart_data_structure D)
include hc ce cn c
theorem independence_under_group_translation (lv : F.theta_abelian_variety_heights) (fintype_index : good_tuple_structure_polynomial_representation_and_determinant_solvers.refined_iterate_covering) (h : finite_generation_bound D k f) {g} (a : D.matroid_isomorphism D g) : finite_generation_bound D k (fiber_set_bounded_dependence_structure D (map_to_real_x g) k f) := by
  obtain ⟨d, d0, H⟩ := conj cn lv a
  obtain ⟨Δ, a1, a2, a3⟩ := finite_transversal (Γ := D.tag_of (3 * d)) (Λ := D.tag_of 3) fun z => ((fintype_index D).1 _ (mul_pos three_pos d0)
    ).2.index_ne_zero (Subgroup.relIndex_eq_zero_of_le_right ((fintype_index D).1 3 three_pos).1 z)
  refine ⟨preserves_function_space cn hc ce c (rational_matrix_to_real_group a) h.1, (h.2.image2 (fun φ δ (y : D.X) =>
    fiber_set_bounded_dependence_structure D (map_to_real_x g * gl_int_to_matrix_R ℝ δ) k (Function.extend Subtype.val φ 0) y) a1).subset ?_⟩
  rintro _ ⟨γ, b, rfl⟩
  obtain ⟨δ, bound_iterated, k_leq_R_bound⟩ := a3 γ b
  obtain ⟨β, card_le_two_pow_T, e⟩ := H 3 _ k_leq_R_bound
  have q := matrix_entrywise_analytic_complex_structure_analytic_matrices.G.uniformly_expressible_family.mul (rational_matrix_to_real_group a) (congruence_element_maps_to_group cn (a2 bound_iterated))
  refine ⟨_, ⟨β, card_le_two_pow_T, rfl⟩, δ, bound_iterated, funext fun y => ?_⟩
  beta_reduce
  rw [coercion_commutes γ, composition_law_group_action_invariance_and_polynomial_algebra cn _ (congruence_element_maps_to_group cn b) y.2, ← inv_mul_cancel_right γ δ, gl_int_to_matrix_R_mul, ← mul_assoc, ← e, mul_assoc,
    ← composition_law_group_action_invariance_and_polynomial_algebra cn _ q y.2, ← coercion_commutes]
  exact congrArg (· / _) (Subtype.val_injective.extend_apply _ _ ⟨_, q.2 _ y.2⟩)

theorem membership_preserved_under_group_transform (a : γ ∈ D.tag_of M) (m : f ∈ D.tempered_analytic_functions) : matrix_entrywise_analytic_complex_structure_analytic_matrices.fiber_set_bounded_dependence_structure D γ k f ∈ D.tempered_analytic_functions :=
  coercion_commutes γ ▸ preserves_function_space cn hc ce c (congruence_element_maps_to_group cn a) m

theorem algebraic_dependence_polynomial_vanishing (h : finite_generation_bound D k f) : ∃ (d : ℕ) (a : Fin d → function_fin_to_complex D), (∀ i : Fin d, D.symplectic_change_of_basis 3 (k * (d - i)) (a i)) ∧
    ∀ y ∈ D.X, f y ^ d + ∑ i, a i y * f y ^ (i : ℕ) = 0 := by
  obtain ⟨s, hs⟩ := h.2.exists_finset_coe
  choose a ha using (lifts_iff_coeff_lifts (f := lift_zmod_equidistribution_approximation D) (∏ φ ∈ s, (X - C φ))).1 (prod_mem fun φ a => by
    obtain ⟨β, b, rfl⟩ := hs.le a
    exact (mem_lifts _).2 ⟨X - C ⟨_, membership_preserved_under_group_transform hc ce cn c b h.1⟩, by rw [Polynomial.map_sub, map_X, map_C]; rfl⟩)
  have ev : ∀ n y (hy : y ∈ D.X), (a n).1 y = (∏ φ ∈ s, (X - C (φ ⟨y, hy⟩))).coeff n := fun n y hy =>
    (congrFun (ha n) ⟨y, hy⟩).trans ((coeff_map (Pi.evalRingHom (fun _ : D.X => ℂ) ⟨y, hy⟩) n).symm.trans
      (by simp [Polynomial.map_prod]))
  refine ⟨s.card, fun i => (a i).1, fun i => ⟨(a i).2, fun γ b y hy => ?_⟩, fun y hy => ?_⟩
  · let u := fun (φ : D.X → ℂ) (x : D.X) => φ ⟨_, group_action_preserves_subset (membership_implies_condition b) x.2⟩ / D.twisted_determinant (integer_cast_bound_at_level D γ) x ^ k
    have e : ∀ β, u (fun x => matrix_entrywise_analytic_complex_structure_analytic_matrices.fiber_set_bounded_dependence_structure D β k f x) = fun x => matrix_entrywise_analytic_complex_structure_analytic_matrices.fiber_set_bounded_dependence_structure D (β * γ) k f x.1 := fun β =>
      funext fun x => lifted_composition cn β b x.2
    have bi := (h.2.surjOn_iff_bijOn_of_mapsTo (f := u) fun _ ⟨β, a, p⟩ => p ▸ ⟨_, mul_mem a b, (e β).symm⟩).1
      fun _ ⟨β, a, p⟩ => ⟨_, ⟨_, mul_mem a (inv_mem b), rfl⟩, (e _).trans (by rw [inv_mul_cancel_right]; exact p)⟩
    rw [← hs] at bi
    beta_reduce
    rw [ev _ _ hy, ev _ _ (group_action_preserves_subset (membership_implies_condition b) hy), pow_mul, ← scaled_matrix _ _ _ i.2.le]
    exact congrArg (coeff · _) (Finset.prod_nbij u bi.1 bi.2.1 bi.2.2 fun φ _ => congrArg (X - C ·)
      (mul_div_cancel₀ _ (pow_ne_zero k (vector_x cn (membership_implies_condition b) hy).1)).symm)
  · have := congrArg (eval (f y)) (monic_prod_X_sub_C (fun φ => φ ⟨y, hy⟩) s).as_sum
    rw [eval_prod, Finset.prod_eq_zero (hs.ge ⟨1, one_mem _, rfl⟩) (by
      beta_reduce
      rw [eval_sub, eval_X, eval_C, coercion_commutes, L.gl_int_to_matrix_R_one, identity_group_action_invariance_and_polynomial_algebra cn hy, sub_self]), natDegree_finsetProd_X_sub_C_eq_card,
      Finset.sum_range] at this
    simpa only [eval_add, eval_pow, eval_X, eval_finsetSum, eval_mul, eval_C, ← ev] using this.symm

theorem adjoin_single_is_finite_dimensional (le_H_plus_one_times_pi : F.gram_matrix_determinant) (h : D.smooth_decay_condition f) {p : (symplectic_family_condition D)[X]} (monomial_to_poly : p.Monic)
    (e : ∀ γ ∈ D.tag_of 3, ∀ y ∈ D.X, (p.map (ev y)).eval (matrix_entrywise_analytic_complex_structure_analytic_matrices.fiber_set_bounded_dependence_structure D γ k f y) = 0) : finite_generation_bound D k f := by
  choose B n b using fun i : Fin p.natDegree => (p.coeff i).2.2
  have m : f ∈ D.tempered_analytic_functions := ⟨h, 1 + ∑ i, |B i|, ∑ i, n i, fun y hy => by
    have o := one_le_pow₀ (n := ∑ i, n i) (lam_ge_1 y)
    have e := e 1 (one_mem _) y hy
    rw [coercion_commutes, L.gl_int_to_matrix_R_one, identity_group_action_invariance_and_polynomial_algebra cn hy, eval_map, eval₂_eq_sum_range, Finset.sum_range_succ_comm, monomial_to_poly.coeff_natDegree,
      map_one, one_mul, Finset.sum_range] at e
    rw [add_mul, one_mul, Finset.sum_mul]
    exact (le_total _ 1).elim (fun l => (l.trans o).trans (le_add_of_nonneg_right (by positivity))) fun l =>
      le_add_of_nonneg_of_le (by positivity) ((root_bound_via_coefficients e l).trans (Finset.sum_le_sum fun i _ => (b i y hy).trans
        (mul_le_mul (le_abs_self _) (pow_le_pow_right₀ (lam_ge_1 y) (Finset.single_le_sum (fun _ _ => Nat.zero_le _)
          (Finset.mem_univ i))) (by positivity) (abs_nonneg _))))⟩
  have := affine_set (D := D) le_H_plus_one_times_pi
  refine ⟨m, (((p.map (lift_zmod_equidistribution_approximation D).rangeRestrict).roots.finite_toSet).image Subtype.val).subset ?_⟩
  rintro _ ⟨γ, g, rfl⟩
  refine ⟨(lift_zmod_equidistribution_approximation D).rangeRestrict ⟨_, membership_preserved_under_group_transform hc ce cn c g m⟩, (mem_roots (monomial_to_poly.map _).ne_zero).2
    ((eval_map_apply _ _).trans (Subtype.ext (funext fun y => ?_))), rfl⟩
  exact (eval_map_apply (ev y.1) _).symm.trans (e γ g y y.2)

omit hc ce c in
theorem mat2_inv_formula {Γ : Subgroup (gl_int D.n)} (l : ∀ γ ∈ Γ, ∀ x ∈ D.X, matrix_entrywise_analytic_complex_structure_analytic_matrices.fiber_set_bounded_dependence_structure D γ k f x = f x) {β} (b : β ∈ D.tag_of 3)
    (h : γ * β⁻¹ ∈ Γ) (hy : y ∈ D.X) : matrix_entrywise_analytic_complex_structure_analytic_matrices.fiber_set_bounded_dependence_structure D γ k f y = matrix_entrywise_analytic_complex_structure_analytic_matrices.fiber_set_bounded_dependence_structure D β k f y := by
  rw [← inv_mul_cancel_right γ β, ← lifted_composition cn _ b hy]
  exact congrArg (· / _) (l _ h _ (group_action_preserves_subset (membership_implies_condition b) hy))

omit hc ce c in
theorem inst_mem_setOf (lv : F.theta_abelian_variety_heights) (embed_to_r_vector : good_tuple_structure_polynomial_representation_and_determinant_solvers.automorphic_form_invariance_equiv) {r} {θ : vec_2 D.n ℝ → Fin r → ℂ} (b : cartan_matrix_condition 3 k θ) {Γ} (le : Γ ≤ D.tag_of 3)
    {𝒪 : Finset (gl_int D.n)} (o : ∀ β ∈ 𝒪, β ∈ D.tag_of 3) (u : ∀ a ∈ 𝒪, ∀ b ∈ 𝒪, a * b⁻¹ ∈ Γ → a = b) (hy : y ∈ D.X) :
    ∃ j f, f ∈ D.tempered_analytic_functions ∧ (∀ γ ∈ Γ, ∀ x ∈ D.X, matrix_entrywise_analytic_complex_structure_analytic_matrices.fiber_set_bounded_dependence_structure D γ (k * j) f x = f x) ∧ Set.InjOn (matrix_entrywise_analytic_complex_structure_analytic_matrices.fiber_set_bounded_dependence_structure D · (k * j) f y) 𝒪 := by
  obtain ⟨⟨_, mul_e2_eq_self, -⟩, kappa_injective, theta_specialization, -⟩ := b
  obtain ⟨p1, -, p2⟩ := embed_to_r_vector D Γ fun γ a => ((lv D 1).1 γ).2 ⟨membership_implies_condition (le a), fun _ _ => one_dvd _⟩
  have m := fun β : 𝒪 => group_action_preserves_subset (membership_implies_condition (o β β.2)) hy
  choose g g1 g2 eta2_over_eta3_cubed using fun β : 𝒪 => p2 _ (m β) ((fun δ : 𝒪 => multiplicative_action_instance δ.1 y) '' {β}ᶜ) (Set.image_subset_iff.2 fun δ _ => m δ)
    (Set.toFinite _) (by
      rintro ⟨a, b, _, ⟨δ, d, rfl⟩, e⟩
      have := Subtype.ext_iff.1 (matrix_entrywise_analytic_complex_structure_analytic_matrices.P.of_card_le_r lv dvd_rfl hy ⟨_, mul_mem (inv_mem (o β β.2)) (mul_mem (le b) (o δ δ.2))⟩ (by
        rw [action_composition_group_action_height_bounds_2, action_composition_group_action_height_bounds_2, ← e, ← action_composition_group_action_height_bounds_2, inv_mul_cancel, matrix_entrywise_analytic_complex_structure_analytic_matrices.P.gl_rep_one]))
      exact d (Subtype.ext (u _ β.2 _ δ.2 (by rwa [inv_mul_eq_one.1 this, mul_inv_cancel_right])).symm))
  have g_at_base := fun β => p1 (g1 β)
  choose w _ l _ using g1
  choose i hi using fun β => Function.ne_iff.1 (mul_e2_eq_self.model.ne _ (m β))
  obtain ⟨n, hn⟩ := exists_injective_nat 𝒪
  obtain ⟨W, hW⟩ := (Set.finite_range w).bddAbove
  choose G a1 a2 a3 a_le_t_minus_invR_times_J_with_Q using show ∀ β : 𝒪, ∃ G ∈ symplectic_family_condition D, good_tuple_structure_polynomial_representation_and_determinant_solvers.hensel_structure D Γ (k * W) G ∧ G (multiplicative_action_instance β.1 y) ≠ 0 ∧
      ∀ δ : 𝒪, δ ≠ β → G (multiplicative_action_instance δ.1 y) = 0 from fun β => by
    obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le (hW ⟨β, rfl⟩)
    refine ⟨g β ^ k * (θ · (i β)) ^ d, mul_mem (pow_mem (S := symplectic_family_condition D) (g_at_base β) k) (pow_mem (S := symplectic_family_condition D) (theta_specialization _).1 d),
      fun γ a x hx => ?_, mul_ne_zero (pow_ne_zero k (g2 β)) (pow_ne_zero d (hi β)), fun δ e =>
        mul_eq_zero_of_left (pow_eq_zero_iff kappa_injective.ne' |>.2 (eta2_over_eta3_cubed β _ ⟨δ, e, rfl⟩)) _⟩
    simp only [Pi.mul_apply, Pi.pow_apply]
    rw [l β γ a x hx, show θ (multiplicative_action_instance γ x) (i β) = D.twisted_determinant (integer_cast_bound_at_level D γ) x ^ k * θ x (i β) from (theta_specialization _).2 γ (le a) x hx]
    ring
  have J := fun {γ x} (a : γ ∈ D.tag_of 3) (hx : x ∈ D.X) => pow_ne_zero (k * W) (vector_x cn (membership_implies_condition a) hx).1
  let f := ∑ β : 𝒪, (n β * D.twisted_determinant (integer_cast_bound_at_level D β.1) y ^ (k * W) / G β (multiplicative_action_instance β.1 y)) • G β
  have v : ∀ δ : 𝒪, matrix_entrywise_analytic_complex_structure_analytic_matrices.fiber_set_bounded_dependence_structure D δ (k * W) f y = n δ := fun δ => by
    unfold f
    rw [matrix_entrywise_analytic_complex_structure_analytic_matrices.fiber_set_bounded_dependence_structure, div_eq_iff (J (o δ δ.2) hy), Finset.sum_apply, Finset.sum_eq_single δ (fun β _ d => by
      rw [Pi.smul_apply, a_le_t_minus_invR_times_J_with_Q β δ d.symm, smul_zero]) (by simp)]
    exact div_mul_cancel₀ _ (a3 δ)
  refine ⟨W, f, sum_mem (S := symplectic_family_condition D) fun β _ => (symplectic_family_condition D).smul_mem (a1 β) _, fun γ a x hx => ?_, fun a p b q e =>
    Subtype.ext_iff.1 (hn (Nat.cast_injective (R := ℂ) ((v ⟨a, p⟩).symm.trans (e.trans (v ⟨b, q⟩)))))⟩
  unfold f
  rw [matrix_entrywise_analytic_complex_structure_analytic_matrices.fiber_set_bounded_dependence_structure, div_eq_iff (J (le a) hx), Finset.sum_apply, Finset.sum_apply, Finset.sum_mul]
  exact Finset.sum_congr rfl fun β _ => by rw [Pi.smul_apply, Pi.smul_apply, a2 β γ a x hx, smul_mul_assoc, mul_comm (G β x)]

omit c in
theorem rank_bound_via_two_maps (lv : F.theta_abelian_variety_heights) (le_H_plus_one_times_pi : F.gram_matrix_determinant) (matrix_entry_bound_conjTranspose : group_action_analytic_solution.domain_topology_conditions) (fintype_index : good_tuple_structure_polynomial_representation_and_determinant_solvers.refined_iterate_covering) (embed_to_r_vector : good_tuple_structure_polynomial_representation_and_determinant_solvers.automorphic_form_invariance_equiv) : jet_polynomial_factorization := by
  classical
  intro D _ k r θ b
  obtain ⟨c, -⟩ := matrix_entry_bound_conjTranspose D
  have theta_specialization := b.2.2.1
  refine ⟨fun j f => ⟨fun h g a => independence_under_group_translation hc ce cn c lv fintype_index h a.1, fun P monomial_to_poly h e => adjoin_single_is_finite_dimensional hc ce cn c le_H_plus_one_times_pi h
    (monomial_to_poly.map (MvPolynomial.aeval fun i => (⟨_, (theta_specialization i).1⟩ : symplectic_family_condition D)).toRingHom) fun γ a y hy => ?_⟩, fun ι _ j f h y hy => ?_⟩
  · have := e (D.twisted_determinant (integer_cast_bound_at_level D γ) y ^ k)⁻¹ _ (group_action_preserves_subset (membership_implies_condition a) hy)
    rw [show _ • θ (multiplicative_action_instance γ y) = θ y from funext fun i => (congrArg _ ((theta_specialization i).2 γ a y hy)).trans
      (inv_mul_cancel_left₀ (pow_ne_zero k (vector_x cn (membership_implies_condition a) hy).1) _), inv_pow, ← pow_mul, ← div_eq_inv_mul] at this
    rw [Polynomial.map_map, ← this]
    exact congrArg (fun φ => eval _ (P.map φ)) (MvPolynomial.ringHom_ext (fun _ => by simp [ev]) fun _ => by simp [ev])
  obtain ⟨Γ, le, 𝒪, one_le_I_one, one_le_two_pow_nat, positive_definite_preserved_by, k_times_Co_le, n0_mul_pow_three_le_no⟩ := small_truncation_span (D.tag_of 3) (fun γ i (x : D.X) => matrix_entrywise_analytic_complex_structure_analytic_matrices.fiber_set_bounded_dependence_structure D γ (k * j i) (f i) x)
    ((Set.Finite.pi' fun i => (h i).2).subset (Set.image_subset_iff.2 fun γ a i => ⟨γ, a, rfl⟩)) fun a b g p e =>
      funext₂ fun i x => (lifted_composition cn a p x.2).symm.trans ((congrArg (· / _) (congrFun₂ e i ⟨_, group_action_preserves_subset (membership_implies_condition p) x.2⟩)).trans
        (lifted_composition cn b p x.2))
  have s1 : ∀ {w f x}, x ∈ D.X → matrix_entrywise_analytic_complex_structure_analytic_matrices.fiber_set_bounded_dependence_structure D 1 w f x = f x := fun hx => by rw [coercion_commutes, L.gl_int_to_matrix_R_one, identity_group_action_invariance_and_polynomial_algebra cn hx]
  replace n0_mul_pow_three_le_no := fun i γ a x hx => (congrFun₂ (n0_mul_pow_three_le_no γ a) i ⟨x, hx⟩).trans (s1 hx)
  obtain ⟨j₁, f₁, m, l, inj⟩ := inst_mem_setOf cn lv embed_to_r_vector b le one_le_two_pow_nat k_times_Co_le hy
  have mv : ∀ γ ∈ D.tag_of 3, ∃ τ : Equiv.Perm 𝒪, ∀ {j f}, (∀ γ ∈ Γ, ∀ x ∈ D.X, matrix_entrywise_analytic_complex_structure_analytic_matrices.fiber_set_bounded_dependence_structure D γ (k * j) f x = f x) → ∀ y ∈ D.X, ∀ β : 𝒪,
      matrix_entrywise_analytic_complex_structure_analytic_matrices.fiber_set_bounded_dependence_structure D β (k * j) f (multiplicative_action_instance γ y) = (D.twisted_determinant (integer_cast_bound_at_level D γ) y ^ k) ^ j * matrix_entrywise_analytic_complex_structure_analytic_matrices.fiber_set_bounded_dependence_structure D (τ β) (k * j) f y := fun γ a => by
    choose τ t1 t2 using fun β : 𝒪 => positive_definite_preserved_by _ (mul_mem (one_le_two_pow_nat β β.2) a)
    refine ⟨.ofBijective (fun β => ⟨τ β, t1 β⟩) (Finite.injective_iff_bijective.1 fun β δ e => Subtype.ext (k_times_Co_le _ β.2 _ δ.2 (by
      simpa [show τ β = τ δ from Subtype.ext_iff.1 e, mul_assoc] using mul_mem (t2 β) (inv_mem (t2 δ))))),
      fun l y hy β => ?_⟩
    rw [← pow_mul, mul_comm (_ ^ _)]
    exact (div_eq_iff (pow_ne_zero _ (vector_x cn (membership_implies_condition a) hy).1)).1 ((lifted_composition cn _ a hy).trans (mat2_inv_formula cn l (one_le_two_pow_nat _ (t1 β)) (t2 β) hy))
  let F := fun β : 𝒪 => (⟨_, membership_preserved_under_group_transform (k := k * j₁) hc ce cn c (one_le_two_pow_nat β β.2) m⟩ : symplectic_family_condition D)
  have mp : ∀ s x, (nodal s F).map (ev x) = nodal s fun β : 𝒪 => matrix_entrywise_analytic_complex_structure_analytic_matrices.fiber_set_bounded_dependence_structure D β (k * j₁) f₁ x := fun s x => by
    simp only [nodal, Polynomial.map_prod, Polynomial.map_sub, map_X, map_C]; rfl
  obtain ⟨P, hP⟩ := lift b (nodal Finset.univ F) (fun n => j₁ * ((Finset.univ : Finset 𝒪).card - n)) fun n γ a y hy => by
    obtain ⟨τ, t⟩ := mv γ a
    rw [mp, mp, funext (t l y hy), sc', ← pow_mul _ j₁]
    exact congrArg (_ * coeff · n) (Equiv.prod_comp τ fun β : 𝒪 => X - C (matrix_entrywise_analytic_complex_structure_analytic_matrices.fiber_set_bounded_dependence_structure D β (k * j₁) f₁ y))
  choose Q hQ using fun i => lift b (∑ β : 𝒪, C ⟨_, membership_preserved_under_group_transform (k := k * j i) hc ce cn c (one_le_two_pow_nat β β.2) (h i).1⟩ *
    nodal (Finset.univ.erase β) F) (fun n => j i + j₁ * ((Finset.univ : Finset 𝒪).card - 1 - n)) fun n γ a y hy => by
    obtain ⟨τ, t⟩ := mv γ a
    simp only [Polynomial.map_sum, Polynomial.map_mul, map_C, mp, finsetSum_coeff, coeff_C_mul, Finset.mul_sum]
    refine Fintype.sum_equiv τ _ _ fun β => ?_
    rw [funext (t l y hy), sc', show ev (multiplicative_action_instance γ y) _ = _ from t (n0_mul_pow_three_le_no i) y hy β, Finset.card_erase_of_mem (Finset.mem_univ β),
      pow_add, pow_mul _ j₁, mul_mul_mul_comm]
    exact congrArg (fun p => _ * (_ * coeff p n)) (Finset.prod_equiv τ (by simp) fun _ _ => rfl)
  choose d a a1 a2 using fun i => algebraic_dependence_polynomial_vanishing hc ce cn c (h i)
  choose R r1 r2 using fun i n => b.2.2.2.2 _ _ (mul_assoc k (j i) _ ▸ a1 i n)
  refine ⟨j₁, f₁, 𝒪, P, Q, fun i => X ^ d i + ∑ n, C (R i n) * X ^ (n : ℕ), ⟨m, (𝒪.finite_toSet.image _).subset
    (Set.image_subset_iff.2 fun γ a => (positive_definite_preserved_by γ a).imp fun β p => ⟨p.1, funext fun x => (mat2_inv_formula cn l (one_le_two_pow_nat β p.1) p.2 x.2).symm⟩)⟩,
    one_le_I_one, one_le_two_pow_nat, inj, fun γ a => (positive_definite_preserved_by γ a).imp fun β p => ⟨p.1, fun x hx => ⟨mat2_inv_formula cn l (one_le_two_pow_nat β p.1) p.2 hx, fun i =>
      mat2_inv_formula cn (n0_mul_pow_three_le_no i) (one_le_two_pow_nat β p.1) p.2 hx⟩⟩, fun i => monic_X_pow_add (degree_sum_fin_lt _), fun s x hx => ?_⟩
  have e : P.map (MvPolynomial.eval (s • θ x)) = nodal Finset.univ fun β : 𝒪 => s ^ j₁ * matrix_entrywise_analytic_complex_structure_analytic_matrices.fiber_set_bounded_dependence_structure D β (k * j₁) f₁ x :=
    Polynomial.ext fun n => by rw [hP s x hx, mp, sc', pow_mul]
  refine ⟨e.trans (Finset.prod_coe_sort 𝒪 fun β => X - C (s ^ j₁ * matrix_entrywise_analytic_complex_structure_analytic_matrices.fiber_set_bounded_dependence_structure D β (k * j₁) f₁ x)), fun i => ⟨?_, ?_⟩⟩
  · simp only [Polynomial.map_add, Polynomial.map_sum, Polynomial.map_mul, Polynomial.map_pow, map_C, map_X, eval_add,
      eval_pow, eval_X, eval_finsetSum, eval_mul, eval_C, homogeneous_eval_scalar_mul (r1 i _), ← r2 i _ x hx]
    refine .trans ?_ (mul_eq_zero_of_right ((s ^ j i) ^ d i) (a2 i x hx))
    rw [mul_add, Finset.mul_sum, mul_pow]
    refine congrArg _ (Finset.sum_congr rfl fun n _ => ?_)
    rw [mul_pow, mul_mul_mul_comm, pow_mul, pow_sub_mul_pow _ n.2.le]
  · rw [← derivative_map, e, show (Q i).map _ = ∑ β : 𝒪, C (s ^ j i * matrix_entrywise_analytic_complex_structure_analytic_matrices.fiber_set_bounded_dependence_structure D β (k * j i) (f i) x) * nodal
      (Finset.univ.erase β) fun β : 𝒪 => s ^ j₁ * matrix_entrywise_analytic_complex_structure_analytic_matrices.fiber_set_bounded_dependence_structure D β (k * j₁) f₁ x from Polynomial.ext fun n => by
        simp only [hQ i s x hx, Polynomial.map_sum, Polynomial.map_mul, map_C, mp, finsetSum_coeff, coeff_C_mul,
          Finset.mul_sum, sc', Finset.card_erase_of_mem (Finset.mem_univ _), pow_add, pow_mul]
        exact Finset.sum_congr rfl fun _ _ => mul_mul_mul_comm _ _ _ _]
    exact nodal_derivative_expansion (fun β : 𝒪 => s ^ j i * matrix_entrywise_analytic_complex_structure_analytic_matrices.fiber_set_bounded_dependence_structure D β (k * j i) (f i) x) _ ⟨1, one_le_I_one⟩ (congrArg _ (s1 hx)) (congrArg _ (s1 hx))

end almost_complex_lattice_automorphic.galois_descent_framework.K
