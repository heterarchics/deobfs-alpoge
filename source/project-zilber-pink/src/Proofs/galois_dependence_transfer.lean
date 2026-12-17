import Proofs.polynomial_interpolation_transfer
import Proofs.ring_aut_monomial_bound
import Proofs.zariski_closure_saturation
import Proofs.countability_automorphism_extension

set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
namespace almost_complex_lattice_automorphic.analytic_functions_and_graded_rings.A
open MvPolynomial
attribute [local instance] MvPolynomial.algebraMvPolynomial

theorem span_implies (aut : matrix_quadratic_form_bounds.F.structural_axioms) {c : ℂ} (h : ∀ σ : ℂ ≃+* ℂ, (∀ a ∈ bounded_degree_at_power, σ a = a) → σ c = c) : c ∈ bounded_degree_at_power := by_contra fun n => by
  haveI : Countable bounded_degree_at_power := W.countability_and_automorphisms.box_theta_transform
  haveI := W.countability_and_automorphisms.countable_polynomial bounded_degree_at_power
  have k : ∀ c ∉ bounded_degree_at_power, Function.Injective (Polynomial.aeval c : Polynomial bounded_degree_at_power →ₐ[bounded_degree_at_power] ℂ).toRingHom := fun c n =>
    transcendental_iff_injective.1 fun a => n (algebraic_over_Q_iff_membership.2 ((IsFractionRing.isAlgebraic_iff ℤ ℚ ℂ).1 (a.restrictScalars ℤ)))
  obtain ⟨σ, e⟩ := W.countability_and_automorphisms.pad_index_with_zeros aut _ _ (k c n) (k (c + 1) fun m => n ((add_mem_cancel_right (one_mem _)).1 m))
  exact one_ne_zero (left_eq_add.1 ((h σ fun a m => show σ (algebraMap bounded_degree_at_power ℂ ⟨a, m⟩) = algebraMap bounded_degree_at_power ℂ ⟨a, m⟩ by
    simpa using e (.C ⟨a, m⟩)).symm.trans (by simpa using e .X)))
section
variable {σ R : Type} [Fintype σ] [CommRing R] [Algebra ℂ R] {V : ℕ → Submodule ℂ R} {x : σ → R} {δ : σ → Derivation ℂ R R}
  {𝔇 : MvPolynomial σ ℂ} {d q : ℕ} (h : auxiliary_structure_analytic_functions_and_graded_rings V x δ 𝔇 d)
include h
theorem ring_hom_agreement_on_vanishing_elements (i₀ : σ) {G : σ → R} (m : ∀ i, G i ∈ V q) (e : ∀ j, G i₀ * x j ^ q = G j * x i₀ ^ q) : ∃ c : ℂ, G i₀ = c • x i₀ ^ q := by
  haveI := h.dom.1
  have x0 : ∀ i, algebraMap R (FractionRing R) (x i) ^ q ≠ 0 := fun i => pow_ne_zero _
    ((map_ne_zero_iff _ (IsFractionRing.injective R _)).2 ((indep_2 h).ne_zero i))
  have i : IsIntegral ℂ (algebraMap R (FractionRing R) (G i₀) / algebraMap R _ (x i₀) ^ q) := by_contra fun n => by
    obtain ⟨O, o, n⟩ := Subring.exists_le_valuationSubring_of_isIntegrallyClosedIn (R := (integralClosure ℂ _).toSubring) n
    obtain ⟨v, boolean_component_weight⟩ : ∃ v : Valuation R O.ValueGroup, ∀ r, O.valuation (algebraMap R _ r) = v r := ⟨O.valuation.comap _, fun _ => rfl⟩
    obtain ⟨j, -, hj⟩ := Finset.univ.exists_max_image (fun i => v (x i)) ⟨i₀, Finset.mem_univ _⟩
    rw [(div_eq_div_iff (x0 i₀) (x0 j)).2 (by simpa only [map_mul, map_pow] using congrArg (algebraMap R (FractionRing R)) (e j)),
      ← O.valuation_le_one_iff, map_div₀, map_pow, boolean_component_weight, boolean_component_weight] at n
    have lt : v (x j) ^ q < v (G j) := lt_of_not_ge fun l => n (div_le_one_of_le₀ l zero_le)
    have t0 := zero_le.trans_lt lt
    have monomial_to_poly : ∀ μ, v (aeval x (monomial μ (1 : ℂ))) ≤ v (x j) ^ μ.degree := fun μ => by
      induction μ using Finsupp.induction_linear with
      | zero => simp
      | add a b ha hb => rw [map_add, ← one_mul (1 : ℂ), ← monomial_mul, map_mul, map_mul, pow_add]; exact mul_le_mul' ha hb
      | single i n =>
        rw [← X_pow_eq_monomial, map_pow, aeval_X, Finsupp.degree_single, map_pow]
        exact pow_le_pow_left' (hj i (Finset.mem_univ _)) n
    obtain ⟨P, p1, p2⟩ := h.dom.2 (G j)
    rw [Polynomial.eval₂_eq_sum_range, Finset.sum_range_succ, p1.coeff_natDegree, map_one, one_mul, Finset.sum_range] at p2
    refine (map_pow v (G j) P.natDegree).not_lt (AddSubmonoid.closure_induction (motive := fun r _ => v r < v (G j) ^ P.natDegree) ?_
      (v.map_zero.trans_lt (pow_pos t0 _)) (fun _ _ _ _ => v.map_add_lt) (evaluation_represents_element h ⊤ (φ := fun i : Fin P.natDegree => G j ^ i.1)
        (fun i => power_in_scaled_valuation h (m j) i) (power_in_scaled_valuation h (m j) _) (fun i => -P.coeff i) (by
          simp only [map_neg, neg_mul, Finset.sum_neg_distrib]; exact neg_eq_of_add_eq_zero_right p2)))
    rintro _ ⟨c, -, _, ⟨i, μ, e, rfl⟩, rfl⟩
    obtain ⟨l, hl⟩ := Nat.exists_eq_add_of_lt i.2
    replace e : μ.degree + i * q = (i + l + 1) * q := e.trans (congrArg (· * q) hl)
    rw [Algebra.smul_def, map_mul, map_mul, map_pow]
    generalize i.1 = a at e hl
    refine (mul_le_of_le_one_left' ((boolean_component_weight _).ge.trans ((O.valuation_le_one_iff _).2 (o isIntegral_algebraMap)))).trans_lt ?_
    rw [hl, add_assoc, add_comm, pow_add]
    exact mul_lt_mul_of_pos_right ((monomial_to_poly μ).trans_lt (by
      rw [show μ.degree = q * (l + 1) by linarith, pow_mul]; exact pow_lt_pow_left₀ lt zero_le l.succ_ne_zero)) (pow_pos t0 _)
  obtain ⟨c, e⟩ := minpoly.mem_range_of_degree_eq_one ℂ _ (IsAlgClosed.degree_eq_one_of_irreducible ℂ (minpoly.irreducible i))
  exact ⟨c, IsFractionRing.injective R (FractionRing R) (by
    rw [Algebra.smul_def, map_mul, map_pow, ← IsScalarTower.algebraMap_apply, e, div_mul_cancel₀ _ (x0 i₀)])⟩
theorem eval2_U_j_scaling (aut : matrix_quadratic_form_bounds.F.structural_axioms) {I : Type} (t : I → R) (H : ∀ τ : ℂ ≃+* ℂ, (∀ a ∈ bounded_degree_at_power, τ a = a) → ∃ χ : ℂ, χ ≠ 0 ∧ ∀ i
    (P : Polynomial (MvPolynomial σ ℂ)), P.eval₂ (aeval x).toRingHom (t i) = 0 →
      (P.map (map τ.toRingHom)).eval₂ (aeval x).toRingHom (χ • t i) = 0) : ∃ ρ : ℂ, ρ ≠ 0 ∧ ∀ i, integral_matrix x bounded_degree_at_power (ρ • t i) :=
  existence_of_G0_under_T h bounded_degree_at_power fun _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ e e₀ => by
  have I := fun r : R => Algebra.IsIntegral.isIntegral (R := MvPolynomial σ ℂ) r
  have submatrix_2 : ∀ (c : ℂ) (r : R), (C c : MvPolynomial σ ℂ) • r = c • r := fun c r => by simp [Algebra.smul_def, e]
  have mp : ∀ c ≠ 0, ∀ r : R, minpoly (MvPolynomial σ ℂ) (c • r) = (minpoly _ r).scaleRoots (C c) := fun c c0 r =>
    submatrix_2 c r ▸ IsIntegrallyClosed.minpoly_smul (C_ne_zero.2 c0) (I r)
  rw [← e] at H
  choose! χ chi_zero_eq_y H using H
  have co : ∀ τ : ℂ ≃+* ℂ, (∀ a ∈ bounded_degree_at_power, τ a = a) → ∀ i m μ, τ (((minpoly (MvPolynomial σ ℂ) (t i)).coeff m).coeff μ) =
      χ τ ^ ((minpoly (MvPolynomial σ ℂ) (t i)).natDegree - m) * ((minpoly (MvPolynomial σ ℂ) (t i)).coeff m).coeff μ :=
    fun τ a i m μ => by
    have := Polynomial.eq_of_monic_of_dvd_of_natDegree_le (minpoly.monic (I _)) ((minpoly.monic (I _)).map _)
      (minpoly.isIntegrallyClosed_dvd (I _) (H τ a i _ (minpoly.aeval _ _)))
      (by rw [mp _ (chi_zero_eq_y τ a), Polynomial.natDegree_scaleRoots]; exact Polynomial.natDegree_map_le)
    rw [← coeff_C_mul, map_pow, mul_comm, ← Polynomial.coeff_scaleRoots, ← mp _ (chi_zero_eq_y τ a), ← this, Polynomial.coeff_map, coeff_map]
    rfl
  by_cases! z : ∀ i, t i = 0
  · exact ⟨1, one_ne_zero, fun i => by rw [z, smul_zero]; exact (eval2_hom_from_subring x bounded_degree_at_power).isIntegralElem_zero⟩
  obtain ⟨i₀, z⟩ := z
  obtain ⟨μ₀, c0⟩ := ne_zero_iff.1 fun o : (minpoly (MvPolynomial σ ℂ) (t i₀)).coeff 0 = 0 => z (by
    simpa using Polynomial.aeval_eq_zero_of_dvd_aeval_eq_zero (Polynomial.irreducible_X.dvd_symm (minpoly.irreducible (I _))
      (Polynomial.X_dvd_iff.2 o)) (minpoly.aeval _ (t i₀)))
  have n0 := minpoly.natDegree_pos (I (t i₀))
  obtain ⟨ρ, hρ⟩ := IsAlgClosed.exists_pow_nat_eq (((minpoly (MvPolynomial σ ℂ) (t i₀)).coeff 0).coeff μ₀)⁻¹ n0
  have product_triple_homomorphism := ne_zero_pow n0.ne' (hρ.trans_ne (inv_ne_zero c0))
  refine ⟨ρ, product_triple_homomorphism, fun i => ?_⟩
  obtain ⟨Q, q_bracket_bound, -, pm_identity⟩ := Polynomial.lifts_and_natDegree_eq_and_monic ((Polynomial.lifts_iff_coeff_lifts (f := map bounded_degree_at_power.subtype) _).2
    fun m => mem_range_map_iff_coeffs_subset.2 fun c hc => ⟨⟨c, integral_over_Z_implies_in c (IsIntegral.of_pow n0 (isIntegral_algebraMap
      (x := (⟨c ^ (minpoly (MvPolynomial σ ℂ) (t i₀)).natDegree, span_implies aut fun τ a => by
        obtain ⟨μ, -, rfl⟩ := mem_coeffs_iff.1 hc
        have := congrArg τ hρ
        rw [map_inv₀, co τ a, Nat.sub_zero, mul_inv, ← hρ, map_pow, eq_inv_mul_iff_mul_eq₀ (pow_ne_zero _ (chi_zero_eq_y τ a)), ← mul_pow] at this
        rw [mp ρ product_triple_homomorphism, Polynomial.coeff_scaleRoots, mul_comm, ← map_pow C, coeff_C_mul, map_pow, map_mul, co τ a, map_pow,
          ← mul_assoc, ← mul_pow, mul_comm (τ ρ), mul_pow, pow_right_comm, this, pow_right_comm, mul_pow]⟩ : bounded_degree_at_power))))⟩, rfl⟩)
    (minpoly.monic (I (ρ • t i)))
  exact ⟨Q, pm_identity, by rw [aeval_factorization_galois_dependence_and_integrality_transfer, ← Polynomial.eval₂_map, q_bracket_bound, ← e]; exact minpoly.aeval _ _⟩
end
theorem ev_conj_map_identity {κ : Type} (τ : ℂ ≃+* ℂ) {P : MvPolynomial κ ℂ} {j : ℕ} (h : P.IsHomogeneous j) {u v : κ → ℂ} {a : ℂ}
    (e : τ ∘ u = a • v) : τ (eval u P) = a ^ j * eval v (map τ.toRingHom P) := by
  rw [show τ (eval u P) = _ from map_eval τ.toRingHom u P, show τ.toRingHom ∘ u = _ from e]
  exact W.scaled_power_adjoin_integral.linear_bound_by_E (RingHom.id ℂ) (h.map _) a v
theorem make_tuple {κ : Type} (τ : ℂ ≃+* ℂ) {u v : κ → ℂ} (h : matrix_quadratic_form_bounds.valid_params_probabilistic_independence_bounds (fun i => τ.symm (v i)) u) : ∃ a : ℂ, a ≠ 0 ∧ τ ∘ u = a • v :=
  h.elim fun a e => ⟨τ a, (_root_.map_ne_zero τ).2 e.1, funext fun i => by simp [e.2]⟩
open lie_adjugation_intertwining.etale_subring_valuation Z.OpSubgroupStructure
section
variable {D : data_bundle_almost_complex_lattice_automorphic} {Γ : Subgroup (gl_int D.n)} {M w : ℕ}
theorem hom (h_algebraic_props : algebraic_properties) : ∀ Γ ≤ D.tag_of 3, ∀ k, ∀ r ∈ upper_triangle_function M w Γ k, ∀ (y : D.X) t, evaluation_equivariance y t r = t ^ k * evaluation_equivariance y 1 r :=
  fun Γ l k r m y t => (congrFun (((h_algebraic_props D M w).2.2.2.2 Γ l k r).1 m).2 (y, t)).trans (congrArg _ (evaluation_eq_specialization y.2 r))
theorem unit_sum_mod_p (cn : matrix_entrywise_analytic_complex_structure_analytic_matrices.image_density_property) (matrix_entry_bound_conjTranspose : group_action_analytic_solution.domain_topology_conditions) (h_algebraic_props : algebraic_properties) (lv : lie_adjugation_intertwining.filtration_pair D Γ M) : ∃ (I : Type) (_ : Fintype I)
    (ε : I → D.X → ℂ → PerfectoidData D M w →ₐ[ℂ] ℂ), (∀ Γ' ≤ D.tag_of 3, Γ ≤ Γ' → ∀ k, ∀ r ∈ upper_triangle_function M w Γ' k, ∀ i y t, ε i y t r = evaluation_equivariance y t r) ∧
      (∃ i, ∀ k, ∀ r ∈ upper_triangle_function M w (D.tag_of M) k, ∀ y t, ε i y t r = evaluation_equivariance y t r) ∧ ∀ k, ∀ u ∈ upper_triangle_function M w (D.tag_of M) k,
        (∃ u' ∈ upper_triangle_function M w Γ k, ∀ y t, evaluation_equivariance y t u' = ∑ i, ε i y t u) ∧ ∀ i, ∃ v : PerfectoidData D M w, ∀ y t, evaluation_equivariance y t v = ε i y t u := by
  obtain ⟨c, -⟩ := matrix_entry_bound_conjTranspose D
  have m_divisible_by_three := lv.2.2.1.trans lv.2.2.2
  have theta_specialization := fun Γ l k r => ((h_algebraic_props D M w).2.2.2.2 Γ l k r).1
  obtain ⟨I, _, γ, h_gamma_lt, h_intro_104, h_size_bound_6⟩ := exists_separated_finite_subset lv.1 (le_refl (D.tag_of M)) lv.2.2.2
  obtain ⟨ε, hε⟩ : ∃ ε : I → D.X → ℂ → PerfectoidData D M w →ₐ[ℂ] ℂ, ∀ Γ ≤ D.tag_of 3, ∀ k, ∀ r ∈ upper_triangle_function M w Γ k, ∀ i y t,
      ε i y t r = t ^ k * galois_descent_framework.fiber_set_bounded_dependence_structure D (L.gl_int_to_matrix_R ℝ (γ i)) (w * k) (of_Over_pair r) y :=
    ⟨fun i y t => evaluation_equivariance ⟨_, scaled_sum_in_lattice (lv.2.2.2 (h_gamma_lt i)) y.2⟩ (t / D.twisted_determinant ((L.gl_int_to_matrix_R ℝ (γ i)).map Complex.ofReal) y ^ w), fun Γ l k r m i y t => by
      rw [hom h_algebraic_props Γ l k r m, ← evaluation_eq_specialization, div_pow, ← pow_mul, div_mul_eq_mul_div, mul_div_assoc]; rfl⟩
  have inv_apply_2 : ∀ Γ' ≤ D.tag_of 3, ∀ i, γ i ∈ Γ' → ∀ k, ∀ r ∈ upper_triangle_function M w Γ' k, ∀ y t, ε i y t r = evaluation_equivariance y t r := fun Γ' l i l' k r m y t => by
    rw [hε _ l k r m, hom h_algebraic_props _ l k r m, ← evaluation_eq_specialization y.2]
    refine congrArg _ ((div_eq_iff (pow_ne_zero _ (galois_descent_framework.K.cocycle_property cn (galois_descent_framework.K.congruence_element_maps_to_group cn (l l')) y.2).1)).2
      (((theta_specialization _ l k r m).1.2 _ l' y y.2).trans ((mul_comm _ _).trans ?_)))
    exact congrArg (fun A => _ * D.twisted_determinant A y ^ _) (Matrix.ext fun _ _ => (Complex.ofReal_intCast _).symm)
  refine ⟨I, inferInstance, ε, fun Γ' l l' k r m i => inv_apply_2 Γ' l i (l' (h_gamma_lt i)) k r m, (h_intro_104 1 (one_mem _)).imp fun i a =>
    inv_apply_2 _ m_divisible_by_three i (inv_mem_iff.1 (one_mul (γ i)⁻¹ ▸ a)), fun k u m => ⟨(mk lv (trace cn c lv.2.2.2 h_gamma_lt h_intro_104 h_size_bound_6 (theta_specialization _ m_divisible_by_three _ u m).1)).imp
      fun u' a => ⟨a.1, fun y t => ?_⟩, fun i => (mk ⟨lv.1, lv.2.1, le_rfl, m_divisible_by_three⟩ (action_preserves_module cn c (lv.2.2.2 (h_gamma_lt i))
        (theta_specialization _ m_divisible_by_three _ u m).1)).imp fun v a y t => by rw [hom h_algebraic_props _ m_divisible_by_three _ _ a.1, a.2, hε _ m_divisible_by_three _ u m]⟩⟩
  simp only [hom h_algebraic_props _ lv.2.2.2 _ _ a.1 y t, a.2, hε _ m_divisible_by_three _ u m, Finset.mul_sum]
end

set_option maxHeartbeats 800000 in
theorem matrix_image {S : zeta_measure_structure} (aut : matrix_quadratic_form_bounds.F.structural_axioms) (cn : matrix_entrywise_analytic_complex_structure_analytic_matrices.image_density_property) (matrix_entry_bound_conjTranspose : group_action_analytic_solution.domain_topology_conditions) (h_algebraic_props : algebraic_properties) (commutator_span : existence_claim S) : hypothesis_pairwise S := fun n =>
  ⟨0, fun D Γ M w Ξ Y s 𝔇 β h x _ _ ch dl _ => by
  obtain ⟨lv, iterated_schwartz_lemma_alg_closed⟩ := ch.tag_of
  have m_divisible_by_three := lv.2.2.1.trans lv.2.2.2
  have fin_n_vector : ∀ Γ, lie_adjugation_intertwining.filtration_pair D Γ M → ∃ δ, auxiliary_structure_analytic_functions_and_graded_rings (upper_triangle_function M w Γ) x δ 𝔇 (𝔇.totalDegree - 1) := fun Γ l => by
    obtain ⟨x', δ, a, b⟩ := commutator_span D Γ M w Ξ Y s 𝔇 β h ⟨ch.emb, ch.growth_rate_existence, l, iterated_schwartz_lemma_alg_closed⟩
    exact ⟨δ, (funext fun i => Subtype.ext ((a i).1.trans (dl i).1.symm) : x' = x) ▸ b⟩
  have iterated_schwartz_lemma_alg_closed : lie_adjugation_intertwining.filtration_pair D (D.tag_of M) M := ⟨lv.1, lv.2.1, le_rfl, m_divisible_by_three⟩
  obtain ⟨⟨δ, submodule_bound⟩, _, minimum_exponential_sum_implies_zero_derivative⟩ := And.intro (fin_n_vector _ iterated_schwartz_lemma_alg_closed) (fin_n_vector _ ⟨lv.1, lv.2.1, m_divisible_by_three, le_rfl⟩)
  haveI := submodule_bound.dom.1
  letI := (eval2_hom_from_subring x bounded_degree_at_power).toAlgebra
  have theta_specialization := fun Γ l k r => ((h_algebraic_props D M w).2.2.2.2 Γ l k r).1
  have hom := hom (D := D) (M := M) (w := w) h_algebraic_props
  have ext : ∀ {a b : PerfectoidData D M w}, (∀ y t, evaluation_equivariance y t a = evaluation_equivariance y t b) → a = b := fun e => Subtype.ext (funext fun p => e p.1 p.2)
  have ex : ∀ (y : D.X) t, evaluation_equivariance y t ∘ x = t • s y := fun y t => funext fun i => (congrFun (dl i).1 _).trans (by simp [hat])
  obtain ⟨ρ, _, z, -, -, ⟨w_is_grade_zero, -, e, P, hP, ⟨y₀, m₀, i₀, n₀⟩, par⟩, ⟨A, -, hA⟩, -⟩ := ch.emb
  generalize S.C D = C at *
  obtain ⟨⟨-, ⟨q, q0, wt⟩, -⟩, matrix_M_is_positive⟩ := C.base M lv.1 lv.2.1
  obtain ⟨⟨-, ⟨q', -, conditional_weight_sq⟩, -⟩, a3⟩ := C.base 3 three_pos dvd_rfl
  have h_aeval : ∀ j (Q : MvPolynomial _ ℂ), Q.IsHomogeneous (w * j) → ∃ r ∈ upper_triangle_function M w (D.tag_of M) (q * j), ∀ (y : D.X) t,
      evaluation_equivariance y t r = t ^ (q * j) * eval (C.θ M y) Q := fun j Q a => (mk iterated_schwartz_lemma_alg_closed (f := fun y => eval (C.θ M y) Q)
    (mul_left_comm q w j ▸ (wt _ _).2 ⟨Q, a, fun _ _ => rfl⟩)).imp fun r b => ⟨b.1, fun y t => by rw [hom _ m_divisible_by_three _ r b.1, b.2]⟩
  have x_max : ∀ j, ∀ r ∈ upper_triangle_function M w (D.tag_of M) (q * j), ∃ Q : MvPolynomial _ ℂ, Q.IsHomogeneous (w * j) ∧ ∀ y : D.X,
      evaluation_equivariance y 1 r = eval (C.θ M y) Q := fun j r a => ((wt _ _).1 (mul_left_comm w q j ▸ (theta_specialization _ m_divisible_by_three _ r a).1)).imp fun Q b =>
    ⟨b.1, fun y => (evaluation_eq_specialization y.2 r).symm.trans (b.2 y y.2)⟩
  obtain ⟨g, gl_int_to_matrix_R, hg⟩ := mk (k := q' * e) ⟨lv.1, lv.2.1, m_divisible_by_three, le_rfl⟩ (f := fun y => eval (C.θ 3 y) (P i₀ ^ w))
    ((by ring : q' * (e * w) = w * (q' * e)) ▸ (conditional_weight_sq _ _).2 ⟨_, (hP i₀).1.pow w, fun _ _ => rfl⟩)
  have g_at_base : g * x 0 ≠ 0 := mul_ne_zero (fun o => pow_ne_zero w n₀ (by rw [← map_pow, ← hg ⟨y₀, m₀⟩, o, map_zero]))
    ((indep_2 submodule_bound).ne_zero 0)
  have bounded_of_succ : ∀ r : PerfectoidData D M w, (∀ y : D.X, eval (C.θ 3 y) (P i₀) ≠ 0 → s y 0 ≠ 0 → ∀ t, evaluation_equivariance y t r = 0) → r = 0 := fun r a => by
    have k : ∀ t, ∀ y : D.X, evaluation_equivariance y 1 (g * x 0) * evaluation_equivariance y t r = 0 := fun t y => mul_eq_zero.2 (or_iff_not_imp_left.2 fun o => by
      rw [map_mul, hg, map_pow, mul_eq_zero, not_or] at o
      exact a y (ne_zero_pow w_is_grade_zero.ne' o.1) (congrFun (matrix_eval_commute dl y) 0 ▸ o.2) t)
    exact (mul_eq_zero.1 (ext fun y t => by
      rw [map_mul, hom _ le_rfl _ _ (minimum_exponential_sum_implies_zero_derivative.to_onnf_abbrev.2.2 _ _ _ gl_int_to_matrix_R _ (minimum_exponential_sum_implies_zero_derivative.to_onnf_abbrev.2.1 0)), mul_assoc, k, mul_zero, map_zero])).resolve_left g_at_base
  choose t t1 t2 using fun i => h_aeval 1 (X i ^ w) (mul_comm 1 w ▸ (isHomogeneous_X ℂ i).pow w)
  obtain ⟨ρ, product_triple_homomorphism, it⟩ := eval2_U_j_scaling submodule_bound aut t fun τ a => by
    have fx : ∀ c, IsAlgebraic ℚ c → τ.symm c = c := fun c m => τ.symm_apply_eq.2 (a c (algebraic_over_Q_iff_membership.2 m)).symm
    have key : ∀ y' : D.X, eval (C.θ 3 y') (P i₀) ≠ 0 → ∃ (y : D.X) (a b : ℂ), a ≠ 0 ∧ b ≠ 0 ∧ τ ∘ C.θ M y = a • C.θ M y' ∧
        τ ∘ s y = b • s y' := fun y' n => by
      obtain ⟨y, u, m, c⟩ := (C.ex M _ lv.1 lv.2.1 (fx _ matrix_M_is_positive)).1 y' y'.2
      obtain ⟨-, hy, p⟩ := (C.ex M _ lv.1 lv.2.1 (fx _ matrix_M_is_positive)).2 _ _ u m c
      obtain ⟨⟨a₁, n1, e1⟩, a₃, degree_triple, g_inverse_lipschitz⟩ := And.intro (make_tuple τ p)
        (make_tuple τ ((C.ex 3 _ three_pos dvd_rfl (fx _ a3)).2 _ _ u m (C.wf _ _ _ _ m).2.2.1).2.2)
      obtain ⟨⟨l, hl⟩, l', hl'⟩ := And.intro (par y hy) (par y' y'.2)
      have k : ∀ i, τ l * τ (z y i) = a₃ ^ e * (l' * z y' i) := fun i => by
        have := ev_conj_map_identity τ (hP i).1 g_inverse_lipschitz
        rwa [show map τ.toRingHom (P i) = P i from MvPolynomial.ext _ _ fun μ => (coeff_map _ _ _).trans
          (a _ (algebraic_over_Q_iff_membership.2 ((hP i).2 μ))), congrFun hl i, congrFun hl' i, Pi.smul_apply, smul_eq_mul, map_mul] at this
      replace n : l' * z y' i₀ ≠ 0 := (congrFun hl' i₀).symm.trans_ne n
      have p_adic_prime_nonzero := left_ne_zero_of_mul ((k i₀).trans_ne (mul_ne_zero (pow_ne_zero _ degree_triple) n))
      refine ⟨⟨y, hy⟩, a₁, (τ l)⁻¹ * (a₃ ^ e * l'), n1, mul_ne_zero (inv_ne_zero p_adic_prime_nonzero) (mul_ne_zero (pow_ne_zero _ degree_triple)
        (left_ne_zero_of_mul n)), e1, funext fun i => ?_⟩
      simp only [hA, Function.comp, Matrix.mulVec, dotProduct, Matrix.map_apply, map_sum, map_mul, map_intCast, Pi.smul_apply,
        smul_eq_mul, Finset.mul_sum, (eq_inv_mul_iff_mul_eq₀ p_adic_prime_nonzero).2 (k _)]
      exact Finset.sum_congr rfl fun _ _ => by ring
    choose Q q_bracket_bound pm_identity using fun i => x_max 1 _ (power_in_scaled_valuation submodule_bound (submodule_bound.to_onnf_abbrev.2.1 i) q)
    choose G g1 g2 using fun i => h_aeval 1 _ ((q_bracket_bound i).map τ.toRingHom)
    choose! y a b a0 index_three idempotent_commutes_with_a prime_bound using key
    simp only [mul_one] at q_bracket_bound g1 g2 t2
    have xs : ∀ (y : D.X) t i, evaluation_equivariance y t (x i) = t * s y i := fun y t => congrFun (ex y t)
    have k : ∀ y' : D.X, eval (C.θ 3 y') (P i₀) ≠ 0 → ∀ t i, evaluation_equivariance y' t (G i) = (b y' ^ q / a y' ^ w) * evaluation_equivariance y' t (x i) ^ q :=
      fun y' n t i => by
      have := ev_conj_map_identity τ (q_bracket_bound i) (idempotent_commutes_with_a y' n)
      rw [← pm_identity, map_pow, xs, one_mul, map_pow, show τ _ = b y' * s y' i from congrFun (prime_bound y' n) i] at this
      rw [g2, xs, div_mul_eq_mul_div, eq_div_iff (pow_ne_zero _ (a0 y' n))]
      linear_combination (exp := 1) -t ^ q * this
    obtain ⟨c, hc⟩ := ring_hom_agreement_on_vanishing_elements submodule_bound 0 g1 fun j => sub_eq_zero.1 (bounded_of_succ _ fun y' n _ t => by
      simp only [map_sub, map_mul, map_pow, k y' n]; ring)
    replace hc : ∀ y' : D.X, eval (C.θ 3 y') (P i₀) ≠ 0 → s y' 0 ≠ 0 → c = b y' ^ q / a y' ^ w := fun y' n n' =>
      mul_right_cancel₀ (pow_ne_zero q n') (by simpa [hc, xs] using k y' n 1 0)
    refine ⟨c⁻¹, inv_ne_zero fun o => one_ne_zero (bounded_of_succ 1 fun y' n n' _ => absurd ((hc y' n n').symm.trans o)
      (div_ne_zero (pow_ne_zero _ (index_three y' n)) (pow_ne_zero _ (a0 y' n)))), fun i R o => bounded_of_succ _ fun y' n n' l => ?_⟩
    have := congrArg (τ.toRingHom.comp (evaluation_equivariance (y y') (τ.symm (l / b y'))).toRingHom) o
    rw [map_zero, Polynomial.hom_eval₂] at this
    refine (Polynomial.hom_eval₂ _ _ (evaluation_equivariance y' l).toRingHom _).trans (.trans ?_ this)
    have := index_three y' n
    rw [Polynomial.eval₂_map]
    congr 1
    · refine ringHom_ext (fun c => by simp) fun j => ?_
      simp [xs, show τ _ = b y' * s y' j from congrFun (prime_bound y' n) j]
      field_simp
    · simp [t2, hc y' n n', show τ _ = a y' * C.θ M y' i from congrFun (idempotent_commutes_with_a y' n) i, mul_pow, div_pow]
      ring
  refine ⟨q, q0, ?_⟩
  rintro _ ⟨j, rfl⟩ r m
  obtain ⟨I, _, ε, inv_apply_2, ⟨i₁, -⟩, term_soudpy⟩ := unit_sum_mod_p (w := w) cn matrix_entry_bound_conjTranspose h_algebraic_props lv
  have tr : ∀ u ∈ upper_triangle_function M w (D.tag_of M) (q * j), integral_matrix x bounded_degree_at_power u → ∃ u' ∈ upper_triangle_function M w Γ (q * j), integral_matrix x bounded_degree_at_power u' ∧ ∀ y t, evaluation_equivariance y t u' = ∑ i, ε i y t u :=
    fun u m ⟨R, r1, r2⟩ => by
    obtain ⟨⟨u', u1, double_submodule_via_product⟩, v⟩ := term_soudpy _ u m
    choose v v2 using v
    refine ⟨u', u1, (ext fun y t => by simp only [double_submodule_via_product, map_sum, v2] : ∑ i, v i = u') ▸ IsIntegral.sum _ fun i _ =>
      ⟨R, r1, ext fun y t => ?_⟩, double_submodule_via_product⟩
    have := congrArg (ε i y t).toRingHom r2
    rw [map_zero, Polynomial.hom_eval₂] at this
    refine (Polynomial.hom_eval₂ _ (eval2_hom_from_subring x bounded_degree_at_power) (evaluation_equivariance y t).toRingHom _).trans (.trans ?_ (this.trans (map_zero _).symm))
    congr 1
    exacts [ringHom_ext (fun c => by simp [eval2_hom_from_subring]) fun l => by simp [eval2_hom_from_subring, inv_apply_2 _ le_rfl lv.2.2.2 _ _ (minimum_exponential_sum_implies_zero_derivative.to_onnf_abbrev.2.1 l)], v2 i y t]
  obtain ⟨Q, q_bracket_bound, pm_identity⟩ := x_max j r (Submodule.span_mono (by exact fun _ ⟨f, a, b⟩ => ⟨f, subset_reverses_with_subgroup_order lv.2.2.1 a, b⟩) m)
  have dg : ∀ μ ∈ Q.support, μ.degree = w * j := fun μ a => by_contra fun o => mem_support_iff.1 a (q_bracket_bound.coeff_eq_zero o)
  choose! u u1 double_submodule_via_product using fun μ (a : μ ∈ Q.support) => h_aeval j _ (isHomogeneous_monomial (ρ ^ j) (dg μ a))
  choose! u' v1 v2 v3 using fun μ (a : μ ∈ Q.support) => tr _ (u1 μ a) (IsIntegral.of_pow w_is_grade_zero ((ext fun y l => by
    simp only [map_prod, map_pow, map_smul, smul_eq_mul, t2, double_submodule_via_product μ a, eval_monomial, eval_X, Finsupp.prod_pow, mul_pow,
      Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum, ← Finsupp.degree_eq_sum, dg μ a]
    rw [Finset.prod_congr rfl fun i _ => pow_right_comm _ _ _, Finset.prod_pow]
    ring : ∏ i, (ρ • t i) ^ μ i = u μ ^ w) ▸ IsIntegral.prod _ fun i _ => IsIntegral.pow (it i) _))
  have r1 : r = ∑ μ ∈ Q.support, (Q.coeff μ / ρ ^ j) • u μ := ext fun y l => by
    rw [hom _ lv.2.2.2 _ r m, pm_identity, map_sum, eval_eq, Finset.mul_sum]
    exact Finset.sum_congr rfl fun μ a => by rw [map_smul, double_submodule_via_product μ a, eval_monomial, smul_eq_mul, Finsupp.prod]; field_simp
  haveI : Nonempty I := ⟨i₁⟩
  refine (Submodule.smul_mem_iff _ (Nat.cast_ne_zero.2 Fintype.card_ne_zero : (Fintype.card I : ℂ) ≠ 0)).1 ((ext fun y l => ?_ :
    ∑ μ ∈ Q.support, (Q.coeff μ / ρ ^ j) • u' μ = (Fintype.card I : ℂ) • r) ▸ sum_mem fun μ a => Submodule.smul_mem _ _
      (Submodule.subset_span (by exact ⟨v1 μ a, v2 μ a⟩)))
  rw [map_smul, smul_eq_mul, ← nsmul_eq_mul, ← Finset.card_univ, ← Finset.sum_const,
    Finset.sum_congr rfl fun i _ => (inv_apply_2 _ lv.2.2.2 le_rfl _ r m i y l).symm, map_sum,
    Finset.sum_congr rfl fun μ a => (map_smul _ _ _).trans ((congrArg _ (v3 μ a y l)).trans Finset.smul_sum), Finset.sum_comm]
  exact Finset.sum_congr rfl fun i _ => by rw [congrArg (ε i y l) r1]; simp only [map_sum, map_smul]⟩

end almost_complex_lattice_automorphic.analytic_functions_and_graded_rings.A
