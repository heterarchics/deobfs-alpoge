import Proofs.integral_cauchy_schwarz_bound
import Proofs.homogeneous_component_scaling
import Proofs.hilbert_irred_kolmogorov
import Proofs.algebraic_dependence_eval
import Proofs.integral_dependence_zero_locus

set_option autoImplicit false
noncomputable section
namespace fast_growing_bounds_algebraic.K.seminorm_structure
open MvPolynomial almost_complex_lattice_automorphic.W almost_complex_lattice_automorphic.W.weighted_homogeneous_constructions almost_complex_lattice_automorphic.smoothness_elimination_density.A almost_complex_lattice_automorphic.matrix_determinant_diophantine_approximation.algebraic_dependence_evaluation
variable {A κ : Type} [Fintype κ] {Y : Set A} {z : A → κ → ℂ} {e Δ : ℕ} [IsDomain (PerfectoidData Y 1 z)]

theorem existence_of_approximation_integral_element_scaling_ackermann (hd : filtered_ring_structure_witt_verschiebung_filtration Y 1 z e Δ) : ∃ a : Option (Fin (e + 1)) × κ → ℂ, topologically_generates Y z a := by
  classical
  obtain ⟨M, -, m⟩ := proj (τ := Fin (e + 1)) (fun i => approximation_by_integer_combinations_orthogonal_idempotent_eigen_decomposition Y 1 z (X i)) ((e + 1) * (Δ * (e + 1) ^ e)) (fun M i => by
    obtain ⟨F, f_i_nonzero, f1, -, f2⟩ := floor_log_theta_inverse_over_f hd 1 (fun o => o.elim (X i) (p_lifts_to_ring M X)) fun o =>
      o.rec (isHomogeneous_X ℂ i) (determinant_weighted_homogeneous 1 M X (isHomogeneous_X ℂ))
    rw [mul_one, show (fun o : Option (Fin (e + 1)) => o.elim 1 fun _ => 1) = 1 from option_tau_card_one] at f1
    have := alg_hom_aeval_option_commute (approximation_by_integer_combinations_orthogonal_idempotent_eigen_decomposition Y 1 z) (height_ratio_of_proportional.2 f2)
    simp only [map_ex_commutes_with] at this
    exact ⟨F, f_i_nonzero, f1, this⟩) Finset.univ
  refine ⟨fun p => p.1.elim 0 fun j => M j p.2, fun T t s => gen T fun i => m T t (fun j => ?_) i (Finset.mem_univ i)⟩
  simpa [p_lifts_to_ring, e2_matrix_product, L] using s j

theorem def_dense_subspace_set (hd : filtered_ring_structure_witt_verschiebung_filtration Y 1 z e Δ) {γ : Fin (e + 1) → PerfectoidData Y 1 z} (hγ : AlgebraicIndependent ℂ γ) {R : ℕ} (r1 : 16 ≤ R) (r2 : e + 1 ≤ R)
    (minimum_exponential_sum_implies_zero_derivative : Δ * (e + 1) ^ e ≤ R) : ∃ δ ≤ Δ * (e + 1) ^ e, ∃ D : MvPolynomial κ ℂ, D.IsHomogeneous δ ∧ approximation_by_integer_combinations_orthogonal_idempotent_eigen_decomposition Y 1 z D ≠ 0 ∧
      ∀ x, (apply_group_element_at_index (approximation_by_integer_combinations_orthogonal_idempotent_eigen_decomposition Y 1 z)).IsIntegralElem x → ∃ (m : ℕ) (c T : Fin m → _), (∀ a, (T a).totalDegree ≤ (ack 5)^[7] R + R ∧
        polynomial_system_condition (approximation_by_integer_combinations_orthogonal_idempotent_eigen_decomposition Y 1 z) (T a) D) ∧ x = apply_group_element_at_index (approximation_by_integer_combinations_orthogonal_idempotent_eigen_decomposition Y 1 z) (∑ a, T a * c a) / apply_group_element_at_index (approximation_by_integer_combinations_orthogonal_idempotent_eigen_decomposition Y 1 z) D := by
  obtain ⟨a, nn⟩ := existence_of_approximation_integral_element_scaling_ackermann hd
  let _ := (aeval (e2_matrix_product Y z a) : MvPolynomial (Fin (e + 1)) ℂ →ₐ[ℂ] _).toRingHom.toAlgebra
  have : IsScalarTower ℂ (MvPolynomial (Fin (e + 1)) ℂ) (PerfectoidData Y 1 z) := IsScalarTower.of_algebraMap_eq fun r => ((aeval _).commutes r).symm
  have : FaithfulSMul (MvPolynomial (Fin (e + 1)) ℂ) (PerfectoidData Y 1 z) := (faithfulSMul_iff_algebraMap_injective _ _).2 (hom_zero_case _ _ hγ nn 0).1
  have : Algebra.IsIntegral (MvPolynomial (Fin (e + 1)) ℂ) (PerfectoidData Y 1 z) := ⟨nn.int⟩
  have : Algebra.FiniteType ℂ (PerfectoidData Y 1 z) := .of_surjective (approximation_by_integer_combinations_orthogonal_idempotent_eigen_decomposition Y 1 z) weighted_eval_alg_hom_surjective
  have := Algebra.FiniteType.of_restrictScalars_finiteType ℂ (MvPolynomial (Fin (e + 1)) ℂ) (PerfectoidData Y 1 z)
  have : Module.Finite (MvPolynomial (Fin (e + 1)) ℂ) (PerfectoidData Y 1 z) := Algebra.IsIntegral.finite
  obtain ⟨b, hb⟩ := pair_action_identity (P := MvPolynomial (Fin (e + 1)) ℂ) (fun i => approximation_by_integer_combinations_orthogonal_idempotent_eigen_decomposition Y 1 z (X i)) fun T hT => gen (T.restrictScalars ℂ) hT
  obtain ⟨-, n, n1, H, monomial_to_poly, dvd_map⟩ := base_case_zero_index hd _ hγ 1 (L (rho_of_Dw a b)) (fun o => by rw [option_tau_card_one]; exact linear_form_is_homogeneous_one_algebraic_dependence_evaluation _ o) nn
  have tr : ∀ H, (optionEquivLeft ℂ _ H).aeval (approximation_by_integer_combinations_orthogonal_idempotent_eigen_decomposition Y 1 z (L (rho_of_Dw a b) none)) = approximation_by_integer_combinations_orthogonal_idempotent_eigen_decomposition Y 1 z (aeval (L (rho_of_Dw a b)) H) := fun H => by
    refine (opt _ _ H).trans ?_
    rw [comp_aeval_apply]
    exact congrArg (aeval · H) (funext fun o => by cases o <;> rfl)
  have hb := hb (approximation_by_integer_combinations_orthogonal_idempotent_eigen_decomposition Y 1 z (L (rho_of_Dw a b) none)) (by
    simp only [L, map_sum, algebraMap_smul, ← smul_eq_C_mul, map_smul]
    rfl) (apply_group_element_at_index (approximation_by_integer_combinations_orthogonal_idempotent_eigen_decomposition Y 1 z) (L (rho_of_Dw a b) none)) rfl
  have valuation_prime_not_dvd := Algebra.IsIntegral.isIntegral (R := MvPolynomial (Fin (e + 1)) ℂ) (approximation_by_integer_combinations_orthogonal_idempotent_eigen_decomposition Y 1 z (L (rho_of_Dw a b) none))
  have ir := minpoly.irreducible valuation_prime_not_dvd
  have z0 := (tr H).trans ((dvd_map H).2 dvd_rfl)
  rw [Polynomial.eq_of_monic_of_associated (minpoly.monic valuation_prime_not_dvd) monomial_to_poly.mon (associated_of_dvd_dvd (minpoly.isIntegrallyClosed_dvd valuation_prime_not_dvd z0) (by
    obtain ⟨F, hF⟩ := (optionEquivLeft ℂ _).surjective (minpoly (MvPolynomial (Fin (e + 1)) ℂ) (approximation_by_integer_combinations_orthogonal_idempotent_eigen_decomposition Y 1 z (L (rho_of_Dw a b) none)))
    rw [← hF]
    exact map_dvd _ ((dvd_map F).1 (by rw [← tr, hF, minpoly.aeval]))))] at hb ir
  have t2 : ∀ H, (optionEquivLeft ℂ _ H).aeval (apply_group_element_at_index (approximation_by_integer_combinations_orthogonal_idempotent_eigen_decomposition Y 1 z) (L (rho_of_Dw a b) none)) = apply_group_element_at_index (approximation_by_integer_combinations_orthogonal_idempotent_eigen_decomposition Y 1 z) (aeval (L (rho_of_Dw a b)) H) := fun H =>
    (Polynomial.aeval_algebraMap_apply _ _ _).trans (congrArg _ (tr H))
  have fa : ∀ g, apply_group_element_at_index (approximation_by_integer_combinations_orthogonal_idempotent_eigen_decomposition Y 1 z) (aeval (fun j => L a (some j)) g) = algebraMap (MvPolynomial (Fin (e + 1)) ℂ) _ g := fun g =>
    (congrArg (algebraMap (PerfectoidData Y 1 z) _) (comp_aeval_apply _ (approximation_by_integer_combinations_orthogonal_idempotent_eigen_decomposition Y 1 z) g)).trans (IsScalarTower.algebraMap_apply _ (PerfectoidData Y 1 z) _ g).symm
  have no := integral_element_degree_bound_integral_element_scaling_ackermann_3 (b := (ack 5)^[7] R) (apply_group_element_at_index (approximation_by_integer_combinations_orthogonal_idempotent_eigen_decomposition Y 1 z) (L (rho_of_Dw a b) none)) _ r1 (by simpa using r2) (FaithfulSMul.algebraMap_injective _ _)
    monomial_to_poly.mon ir (by rw [monomial_to_poly.deg]; omega) (fun i => (monomial_to_poly.co i).totalDegree_le.trans (by omega)) ((t2 H).trans (zero_is_bounded_ratio.2 ((dvd_map H).2 dvd_rfl))) le_rfl
  rw [← option_equiv_commutes_with_pderiv_none, t2] at hb no
  refine ⟨n - 1, by omega, _, aeval_preserves_homogeneity_algebraic_dependence_evaluation (rho_of_Dw a b) (IsHomogeneous.pderiv (i := none) (φ := H) (by
    simpa only [option_tau_card_one, mul_one, IsHomogeneous] using monomial_to_poly.hom)), fun e0 => ?_, fun x ⟨p, p1, p2⟩ => ?_⟩
  · have h1 := map_dvd (optionEquivLeft ℂ _) ((dvd_map _).1 e0)
    have h2 := (monomial_to_poly.deg ▸ monomial_to_poly.pos).ne'
    rw [option_equiv_commutes_with_pderiv_none] at h1
    exact h2 (Polynomial.derivative_eq_zero.1 (Polynomial.eq_zero_of_dvd_of_natDegree_lt h1 (Polynomial.natDegree_derivative_lt h2)))
  have hx : IsIntegral (MvPolynomial (Fin (e + 1)) ℂ) x := isIntegral_trans (A := PerfectoidData Y 1 z) x
    ⟨p.map (approximation_by_integer_combinations_orthogonal_idempotent_eigen_decomposition Y 1 z).toRingHom, p1.map _, (Polynomial.eval₂_map _ _ _).trans p2⟩
  obtain ⟨g, rfl⟩ := hb x hx
  obtain ⟨m, c, w, rfl⟩ := Submodule.mem_span_set'.1 (no g hx)
  refine ⟨m, fun t => aeval (fun j => L a (some j)) (c t), fun t => ∑ i, aeval (fun j => L a (some j)) ((w t).1 i) *
    L (rho_of_Dw a b) none ^ (i : ℕ), fun t => ⟨totalDegree_finsetSum_le fun i _ => (totalDegree_mul _ _).trans (add_le_add
      ((aeval_degree_bound_integral_element_scaling_ackermann (fun j => linear_form_is_homogeneous_one_algebraic_dependence_evaluation a _) _).trans ((w t).2.2 i)) (((linear_form_is_homogeneous_one_algebraic_dependence_evaluation _ _).pow _).totalDegree_le.trans ?_)), ?_⟩, congrArg (· / _) ?_⟩
  · have := i.2.trans_eq monomial_to_poly.deg
    omega
  · obtain ⟨q, q_bracket_bound, pm_identity⟩ := (w t).2.1
    refine ⟨q.map (aeval fun j => L a (some j)).toRingHom, q_bracket_bound.map _, ?_⟩
    rw [Polynomial.eval₂_map, show RingHom.comp _ _ = algebraMap (MvPolynomial (Fin (e + 1)) ℂ) _ from RingHom.ext fa]
    simpa only [map_sum, map_mul, map_pow, fa, Algebra.smul_def] using pm_identity
  · simp only [map_sum, map_mul, map_pow, fa, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_smul, Finset.sum_mul]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by rw [Algebra.smul_def, map_mul]; ring

theorem iterated_ackermann_bound_integral_element_scaling_ackermann : finite_index_zero_locus_transfer fun e Δ => (ack 5)^[8] (Δ * (e + 1) ^ e + e + 16) := by
  intro e Δ A κ _ Y z divisor_x_is_variable hd ⟨M, ind⟩
  have : IsDomain (PerfectoidData Y 1 z) := weighted_eval_range_is_domain divisor_x_is_variable (by_contra fun hn => one_ne_zero (ind 0 1 (isHomogeneous_one _ _) fun y hy => absurd ⟨y, hy⟩ hn))
  obtain ⟨δ, intermediate_field_witness, D, d, d0, h⟩ := def_dense_subspace_set (Y := Y) (z := z) (R := Δ * (e + 1) ^ e + e + 16) hd ((alg_indep_iff_poly_vanishes (g := L fun p => M p.1 p.2) (linear_form_is_homogeneous_one_algebraic_dependence_evaluation _)).2 (by
    simp only [eval_linear_form_eq_linear_form_eval]; exact ind)) (by omega) (by omega) (by omega)
  have zc : ∀ y ∈ Y, ∀ l : ℂ, l • z y ∈ polynomial_closure Y 1 z := fun y m l P hP => hP _ ⟨y, m, l, by simp [funext_iff]⟩
  refine ⟨δ, D, intermediate_field_witness, d, by simpa using mt (weighted_homogeneous_kernel_iff_vanishes_on_u d).2 d0, fun k f i P Q ⟨H, h1, h2, h3⟩ hP hQ ⟨y₀, m₀, q₀⟩ hf => ?_⟩
  have q0 : approximation_by_integer_combinations_orthogonal_idempotent_eigen_decomposition Y 1 z Q ≠ 0 := fun c => q₀ ((weighted_homogeneous_kernel_iff_vanishes_on_u hQ).1 c y₀ m₀)
  obtain ⟨m, j, c, T, t1, t2⟩ := integral_decomposition_main (fun P => vanishing_iff_on_variety) int_matrix_to_R_smul d d0 h hP hQ q0 ((integral_ratio_iff_monic_scale_roots q0).2 ⟨H, h1, cayley_transform_equation.2 (by
    rintro _ ⟨y, hy, l, rfl⟩
    rw [show (fun o => l ^ (1 : κ → ℕ) o * z y o) = l • z y by simp [funext_iff], ← Polynomial.eval₂_at_apply,
      show eval (l • z y) P = eval (l • z y) Q * (l ^ k * f y) by rw [homogeneous_eval_scalar_mul hP, homogeneous_eval_scalar_mul hQ, ← hf y hy]; ring]
    exact Polynomial.scaleRoots_eval₂_eq_zero _ ((countability_and_automorphisms.homogeneous_scaling_identity (RingHom.id ℂ) (fun m => (h2 m).1) l (f y) (z y)).trans
      (mul_eq_zero_of_right _ (h3 y hy))))⟩)
  refine ⟨m, j, c, T, fun a => ?_, fun y hy q => mul_right_cancel₀ q ?_⟩
  · obtain ⟨a1, a2, a3, a_le_t_minus_invR_times_J_with_Q, ackermann_bound_by_A⟩ := t1 a
    obtain ⟨G, g1, g2⟩ := (integral_ratio_iff_monic_scale_roots d0).1 ackermann_bound_by_A
    refine ⟨a1.trans ?_, a2, a3, a_le_t_minus_invR_times_J_with_Q, almost_complex_lattice_automorphic.descent_approximation_framework.filtered_ring_approximation.hint g1 fun y hy l p_adic_prime_nonzero => ?_⟩
    · have : _ ≤ _ := Function.id_le_iterate_of_id_le (f := ack 5) (fun n => (lt_ack_right 5 n).le) 7 (Δ * (e + 1) ^ e + e + 16)
      exact ((Nat.add_le_add_left this _).trans ((two_mul _).ge.trans (Nat.le_add_right _ 3))).trans
        ((ack_monotone_add 2 _).2.trans (Function.iterate_succ_apply' _ 7 _).ge)
    · have := (bound_sum_fintype (eval (l • z y)) G (T a) D (by rw [homogeneous_eval_scalar_mul d]; exact mul_ne_zero (pow_ne_zero _ p_adic_prime_nonzero) hy.2)).1
        (vanishing_iff_on_variety.1 g2 _ (zc y hy.1 l))
      rwa [homogeneous_eval_scalar_mul d, homogeneous_eval_scalar_mul a_le_t_minus_invR_times_J_with_Q, pow_add, mul_assoc, mul_div_mul_left _ _ (pow_ne_zero _ p_adic_prime_nonzero), mul_div_assoc] at this
  · have := vanishing_iff_on_variety.1 t2 _ (zc y hy 1)
    simp only [one_smul, map_sub, map_mul, map_sum, ← hf y hy] at this
    linear_combination this

end fast_growing_bounds_algebraic.K.seminorm_structure
