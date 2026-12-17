module
public import Proofs.theta_series_evaluation
public import Proofs.local_holomorphic_section
public import Proofs.nonvanishing_set_connected
public import Proofs.fiber_root_branches
public import Proofs.gaussian_theta_good_pair

@[expose] public section

noncomputable section

namespace bounded_height_framework.gaussian_theta_transformations

open Matrix Complex

variable {g : ℕ}

open bounded_height_framework.ring_localization_derivation

def integral_frame_structure.fiber_of_map_gaussian_theta_transformations {M : ℕ} (N : integral_frame_structure g M) (y : localized_ring_gaussian_theta_transformations g) (w₀ : extended_domain_as_option g → ℂ) :
    Set ℂ :=
  {v | ∃ x : invertible_matrix_opens g, (∀ i, (N.four_point_cayley_matrix i).1 x = w₀ i) ∧ y.1 x = v}

open Classical in
def integral_frame_structure.fiber_elementary_symmetric {M : ℕ} (N : integral_frame_structure g M) (y : localized_ring_gaussian_theta_transformations g) (j : ℕ)
    (w₀ : extended_domain_as_option g → ℂ) : ℂ :=
  if hf : (N.fiber_of_map_gaussian_theta_transformations y w₀).Finite then hf.toFinset.val.esymm j else 0

private theorem coordinate_map_in_ring {M : ℕ} (N : integral_frame_structure g M) (i : extended_domain_as_option g) :
    N.four_point_cayley_matrix i ∈ adjoin_theta_series_subalgebra g M :=
  Subalgebra.sum_mem _ fun a _ => Subalgebra.smul_mem _ (Algebra.subset_adjoin (eisenstein_series_in_lattice M a)) _

private theorem mv_poly_aeval_in_ring {M : ℕ} (N : integral_frame_structure g M) (p : MvPolynomial (extended_domain_as_option g) ℂ) :
    MvPolynomial.aeval N.four_point_cayley_matrix p ∈ adjoin_theta_series_subalgebra g M :=
  Algebra.adjoin_le (Set.range_subset_iff.2 (coordinate_map_in_ring N))
    (by rw [Algebra.adjoin_range_eq_range_aeval]; exact AlgHom.mem_range_self _ p)

private theorem eval₂_mem {M : ℕ} (N : integral_frame_structure g M) (P : Polynomial (MvPolynomial (extended_domain_as_option g) ℂ))
    {F : localized_ring_gaussian_theta_transformations g} (hF : F ∈ adjoin_theta_series_subalgebra g M) :
    P.eval₂ (MvPolynomial.aeval N.four_point_cayley_matrix).toRingHom F ∈ adjoin_theta_series_subalgebra g M := by
  rw [Polynomial.eval₂_eq_sum, Polynomial.sum_def]
  exact Subalgebra.sum_mem _ fun n _ => Subalgebra.mul_mem _ (mv_poly_aeval_in_ring N _) (Subalgebra.pow_mem _ hF n)

private theorem aeval_pointwise_eval {M : ℕ} (N : integral_frame_structure g M) (p : MvPolynomial (extended_domain_as_option g) ℂ)
    (x : invertible_matrix_opens g) : (MvPolynomial.aeval N.four_point_cayley_matrix p).1 x = MvPolynomial.eval (fun i => (N.four_point_cayley_matrix i).1 x) p := by
  change smooth_function_subalgebra_ring_localization_derivation.tensor_table_evaluate x (MvPolynomial.aeval N.four_point_cayley_matrix p) = _
  rw [← AlgHom.comp_apply, MvPolynomial.comp_aeval]
  rfl

private theorem eval2_pointwise_map_eval {M : ℕ} (N : integral_frame_structure g M) (P : Polynomial (MvPolynomial (extended_domain_as_option g) ℂ))
    (F : localized_ring_gaussian_theta_transformations g) (x : invertible_matrix_opens g) :
    (P.eval₂ (MvPolynomial.aeval N.four_point_cayley_matrix).toRingHom F).1 x =
      (P.map (MvPolynomial.eval fun i => (N.four_point_cayley_matrix i).1 x)).eval (F.1 x) := by
  have h : (smooth_function_subalgebra_ring_localization_derivation.tensor_table_evaluate x).toRingHom.comp (MvPolynomial.aeval N.four_point_cayley_matrix).toRingHom =
      MvPolynomial.eval fun i => (N.four_point_cayley_matrix i).1 x := RingHom.ext fun p => aeval_pointwise_eval N p x
  change (smooth_function_subalgebra_ring_localization_derivation.tensor_table_evaluate x).toRingHom _ = _
  rw [Polynomial.hom_eval₂, h, Polynomial.eval_map]
  rfl

private theorem exists_eval₂_eq_zero {M : ℕ} (N : integral_frame_structure g M) {F : localized_ring_gaussian_theta_transformations g}
    (hF : IsAlgebraic (Algebra.adjoin ℂ (Set.range N.four_point_cayley_matrix)) F) :
    ∃ P : Polynomial (MvPolynomial (extended_domain_as_option g) ℂ), P ≠ 0 ∧ P.eval₂ (MvPolynomial.aeval N.four_point_cayley_matrix).toRingHom F = 0 := by
  obtain ⟨p, hp, uniformizer_prop⟩ := hF
  have hind : AlgebraicIndependent ℂ N.four_point_cayley_matrix := N.pi_z_algebraically_independent
  let e := hind.aevalEquiv
  refine ⟨p.map e.symm.toAlgHom.toRingHom, fun h => hp (Polynomial.map_injective _ e.symm.injective
    (h.trans (Polynomial.map_zero _).symm)), ?_⟩
  have he : (MvPolynomial.aeval N.four_point_cayley_matrix).toRingHom.comp e.symm.toAlgHom.toRingHom =
      algebraMap (Algebra.adjoin ℂ (Set.range N.four_point_cayley_matrix)) (localized_ring_gaussian_theta_transformations g) := by
    refine RingHom.ext fun a => ?_
    have := hind.algebraMap_aevalEquiv (e.symm a)
    rw [AlgEquiv.apply_symm_apply] at this
    exact this.symm
  rw [Polynomial.eval₂_map, he, ← Polynomial.aeval_def, uniformizer_prop]

private theorem nonvanishing_multivariate_poly {M : ℕ} (N : integral_frame_structure g M) {F : localized_ring_gaussian_theta_transformations g}
    (hF : IsAlgebraic (Algebra.adjoin ℂ (Set.range N.four_point_cayley_matrix)) F) (hF0 : F ≠ 0) :
    ∃ q : MvPolynomial (extended_domain_as_option g) ℂ, q ≠ 0 ∧
      ∀ x : invertible_matrix_opens g, MvPolynomial.eval (fun i => (N.four_point_cayley_matrix i).1 x) q ≠ 0 → F.1 x ≠ 0 := by
  obtain ⟨P, hP, h_intro_var_61⟩ := exists_eval₂_eq_zero N hF
  obtain ⟨Q, hPQ, hQ⟩ := P.exists_eq_pow_rootMultiplicity_mul_and_not_dvd hP 0
  rw [map_zero, sub_zero] at hPQ hQ
  have hQF : Q.eval₂ (MvPolynomial.aeval N.four_point_cayley_matrix).toRingHom F = 0 := by
    rw [hPQ, Polynomial.eval₂_mul, Polynomial.eval₂_X_pow] at h_intro_var_61
    exact (mul_eq_zero.1 h_intro_var_61).resolve_left (pow_ne_zero _ hF0)
  refine ⟨Q.coeff 0, fun h => hQ (Polynomial.X_dvd_iff.2 h), fun x hx h_nonzero_9 => hx ?_⟩
  have h := eval2_pointwise_map_eval N Q F x
  rw [hQF, h_nonzero_9, ← Polynomial.coeff_zero_eq_eval_zero, Polynomial.coeff_map] at h
  exact h.symm

private theorem separable_algebraic_relation {M : ℕ} (N : integral_frame_structure g M) {F : localized_ring_gaussian_theta_transformations g}
    (hF : IsAlgebraic (Algebra.adjoin ℂ (Set.range N.four_point_cayley_matrix)) F) :
    ∃ P : Polynomial (MvPolynomial (extended_domain_as_option g) ℂ), P ≠ 0 ∧ P.eval₂ (MvPolynomial.aeval N.four_point_cayley_matrix).toRingHom F = 0 ∧
      P.derivative.eval₂ (MvPolynomial.aeval N.four_point_cayley_matrix).toRingHom F ≠ 0 := by
  classical
  have hex : ∃ n, ∃ P : Polynomial (MvPolynomial (extended_domain_as_option g) ℂ), P ≠ 0 ∧
      P.eval₂ (MvPolynomial.aeval N.four_point_cayley_matrix).toRingHom F = 0 ∧ P.natDegree = n := by
    obtain ⟨P, hP, h_intro_var_61⟩ := exists_eval₂_eq_zero N hF
    exact ⟨_, P, hP, h_intro_var_61, rfl⟩
  obtain ⟨P, hP, h_intro_var_61, h_find_spec_3⟩ := Nat.find_spec hex
  refine ⟨P, hP, h_intro_var_61, fun hD => ?_⟩
  by_cases hd : P.natDegree = 0
  · have hinj : Function.Injective (MvPolynomial.aeval N.four_point_cayley_matrix) := N.pi_z_algebraically_independent
    rw [Polynomial.eq_C_of_natDegree_eq_zero hd, Polynomial.eval₂_C] at h_intro_var_61
    have h0 : P.coeff 0 = 0 := hinj (h_intro_var_61.trans (map_zero _).symm)
    exact hP (by rw [Polynomial.eq_C_of_natDegree_eq_zero hd, h0, map_zero])
  · have h1 := Nat.find_min' hex ⟨P.derivative, Polynomial.derivative_ne_zero.2 hd, hD, rfl⟩
    have h2 := Polynomial.natDegree_derivative_lt hd
    omega

private theorem derivation_chain_rule_gaussian_theta_transformations (D : Derivation ℂ (localized_ring_gaussian_theta_transformations g) (localized_ring_gaussian_theta_transformations g)) (f : extended_domain_as_option g → localized_ring_gaussian_theta_transformations g)
    (P : MvPolynomial (extended_domain_as_option g) ℂ) :
    D (MvPolynomial.aeval f P) = ∑ s, MvPolynomial.aeval f (MvPolynomial.pderiv s P) * D (f s) := by
  induction P using MvPolynomial.induction_on with
  | C c => simp
  | add p q hp hq => simp only [map_add, hp, hq, add_mul, Finset.sum_add_distrib]
  | mul_X p i hp =>
    have h2 : ∑ s, MvPolynomial.aeval f (p * MvPolynomial.pderiv s (MvPolynomial.X i)) * D (f s) =
        MvPolynomial.aeval f p * D (f i) := by
      rw [Finset.sum_eq_single i (fun s _ hs => by rw [MvPolynomial.pderiv_X_of_ne (Ne.symm hs)]; simp)
        (by simp)]
      simp
    simp only [MvPolynomial.pderiv_mul, map_add, add_mul, Finset.sum_add_distrib, h2]
    rw [map_mul, MvPolynomial.aeval_X, Derivation.leibniz, hp, smul_eq_mul, smul_eq_mul, Finset.mul_sum,
      add_comm]
    simp only [map_mul, MvPolynomial.aeval_X]
    congr 1
    exact Finset.sum_congr rfl fun s _ => by ring

private theorem derivation_eval2_formula_gaussian_theta_transformations {M : ℕ} (N : integral_frame_structure g M) (D : Derivation ℂ (localized_ring_gaussian_theta_transformations g) (localized_ring_gaussian_theta_transformations g))
    (P : Polynomial (MvPolynomial (extended_domain_as_option g) ℂ)) (z : localized_ring_gaussian_theta_transformations g) :
    D (P.eval₂ (MvPolynomial.aeval N.four_point_cayley_matrix).toRingHom z) =
      P.derivative.eval₂ (MvPolynomial.aeval N.four_point_cayley_matrix).toRingHom z * D z +
        ∑ i, (P.sum fun n a => z ^ n * MvPolynomial.aeval N.four_point_cayley_matrix (MvPolynomial.pderiv i a)) * D (N.four_point_cayley_matrix i) := by
  have homogeneous_poly_deriv_at_zero : P.derivative.eval₂ (MvPolynomial.aeval N.four_point_cayley_matrix).toRingHom z =
      P.sum fun n a => MvPolynomial.aeval N.four_point_cayley_matrix a * n * z ^ (n - 1) := by
    rw [Polynomial.derivative_apply, Polynomial.eval₂_sum]
    simp [Polynomial.eval₂_mul, Polynomial.eval₂_X_pow]
  rw [homogeneous_poly_deriv_at_zero, Polynomial.eval₂_eq_sum]
  simp only [Polynomial.sum_def, map_sum, AlgHom.toRingHom_eq_coe, RingHom.coe_coe, Derivation.leibniz,
    Derivation.leibniz_pow, derivation_chain_rule_gaussian_theta_transformations, smul_eq_mul, nsmul_eq_mul, Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_add_distrib, Finset.sum_comm (s := Finset.univ)]
  congr 1
  · exact Finset.sum_congr rfl fun _ _ => by ring
  · exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring

private theorem frame_nonvanishing_poly {M : ℕ} (N : integral_frame_structure g M)
    (halg : ∀ F ∈ adjoin_theta_series_subalgebra g M, IsAlgebraic (Algebra.adjoin ℂ (Set.range N.four_point_cayley_matrix)) F) (f : Frame g M)
    (hf : frame_polynomial_gaussian_theta_transformations M f ≠ 0) : ∃ q : MvPolynomial (extended_domain_as_option g) ℂ, q ≠ 0 ∧
      ∀ x : invertible_matrix_opens g, MvPolynomial.eval (fun i => (N.four_point_cayley_matrix i).1 x) q ≠ 0 → (smooth_function_subalgebra_ring_localization_derivation.det_ratio_def N.four_point_cayley_matrix).1 x ≠ 0 := by
  have hθ : ∀ s, scaled_matrix_function M (f s) ∈ adjoin_theta_series_subalgebra g M := fun s => Algebra.subset_adjoin (eisenstein_series_in_lattice M _)
  choose P _ hPz h_divides_2 using fun s => separable_algebraic_relation N (halg _ (hθ s))
  choose q zero_character_bounded_denominator hq using fun s => nonvanishing_multivariate_poly N (halg _ (eval₂_mem N (P s).derivative (hθ s))) (h_divides_2 s)
  obtain ⟨q₀, h_q0, hq₀⟩ := nonvanishing_multivariate_poly N (halg _ (Algebra.subset_adjoin (frame_product_in_lattice M f))) hf
  refine ⟨q₀ * ∏ s, q s, mul_ne_zero h_q0 (Finset.prod_ne_zero_iff.2 fun s _ => zero_character_bounded_denominator s), fun x hx left_kernel_of_one_minus_eps => ?_⟩
  rw [map_mul, map_prod, mul_ne_zero_iff, Finset.prod_ne_zero_iff] at hx
  let e : extended_domain_as_option g → localized_ring_gaussian_theta_transformations g := fun s => (P s).derivative.eval₂ (MvPolynomial.aeval N.four_point_cayley_matrix).toRingHom (scaled_matrix_function M (f s))
  let c : Matrix (extended_domain_as_option g) (extended_domain_as_option g) (localized_ring_gaussian_theta_transformations g) := Matrix.of fun s i =>
    -((P s).sum fun n a => scaled_matrix_function M (f s) ^ n * MvPolynomial.aeval N.four_point_cayley_matrix (MvPolynomial.pderiv i a))
  have h_matrix_def : Matrix.diagonal e * Matrix.of (fun s t => smooth_function_subalgebra_ring_localization_derivation.derivation (invertible_matrix_opens g) (Pi.single t 1) (scaled_matrix_function M (f s))) =
      c * Matrix.of (fun i t => smooth_function_subalgebra_ring_localization_derivation.derivation (invertible_matrix_opens g) (Pi.single t 1) (N.four_point_cayley_matrix i)) := by
    refine Matrix.ext fun s t => ?_
    have h := derivation_eval2_formula_gaussian_theta_transformations N (smooth_function_subalgebra_ring_localization_derivation.derivation (invertible_matrix_opens g) (Pi.single t 1)) (P s) (scaled_matrix_function M (f s))
    rw [hPz s, map_zero] at h
    rw [Matrix.diagonal_mul, Matrix.mul_apply]
    simp only [Matrix.of_apply, c, neg_mul, Finset.sum_neg_distrib]
    exact eq_neg_of_add_eq_zero_left h.symm
  have boolean_component_weight := congrArg (smooth_function_subalgebra_ring_localization_derivation.tensor_table_evaluate x) (congrArg Matrix.det h_matrix_def)
  rw [Matrix.det_mul, Matrix.det_mul, Matrix.det_diagonal, map_mul, map_mul, map_prod] at boolean_component_weight
  change _ * (smooth_function_subalgebra_ring_localization_derivation.det_ratio_def fun s => scaled_matrix_function M (f s)).1 x = _ * (smooth_function_subalgebra_ring_localization_derivation.det_ratio_def N.four_point_cayley_matrix).1 x at boolean_component_weight
  rw [left_kernel_of_one_minus_eps, mul_zero, mul_eq_zero, Finset.prod_eq_zero_iff] at boolean_component_weight
  rcases boolean_component_weight with ⟨s, -, hs⟩ | h_val_ge_one_2
  · exact hq s x (hx.2 s (Finset.mem_univ s)) hs
  · apply hq₀ x hx.1
    change smooth_function_subalgebra_ring_localization_derivation.tensor_table_evaluate x (residue_integral_transform fun s => scaled_matrix_function M (f s)) = 0
    rw [residue_integral_transform, map_smul, map_mul]
    change _ • (_ * (smooth_function_subalgebra_ring_localization_derivation.det_ratio_def fun s => scaled_matrix_function M (f s)).1 x) = 0
    rw [h_val_ge_one_2, mul_zero, smul_zero]

private theorem exists_nonzero_frame {M : ℕ} {c : ℝ} (hL : good_pair_condition_gaussian_theta_transformations_3 g c M) :
    ∃ f : Frame g M, frame_polynomial_gaussian_theta_transformations M f ≠ 0 := by
  obtain ⟨K, -, hK⟩ := theta_lower_bound_all_m g hL.good_pair_c_positive
  obtain ⟨C, hC, h_nonneg_prod_2⟩ := hK M hL.to_nat_primrec hL.prop_gives_prop_M
  obtain ⟨t, ht⟩ := positive_definite_set_nonempty (g := g)
  obtain ⟨Γ, hΓ⟩ := hL.good_pair_subproperty le_rfl (matrix_from_symmetric_function t) ht
  have hpos := lt_of_lt_of_le (mul_pos hC (Real.exp_pos _)) (h_nonneg_prod_2 _ hΓ)
  obtain ⟨f, hf⟩ : ∃ f, extended_frame_determinant M (Γ.act (matrix_from_symmetric_function t)) f ≠ 0 := by
    by_contra! H
    rw [show extended_frame_determinant M (Γ.act (matrix_from_symmetric_function t)) = 0 from funext H, norm_zero] at hpos
    exact lt_irrefl _ hpos
  obtain ⟨x, hx, hκ⟩ := extend_invertible_matrix hΓ.1 1
  refine ⟨f, fun h0 => hf ?_⟩
  have h1 := eval_of_frame_construction M f x
  rw [h0, hκ, hx, one_pow, one_mul] at h1
  exact h1.symm

private theorem exists_nonzero_frame_large_M (h : global_uniform_bound_gaussian_theta_transformations) (g : ℕ) : ∃ M₀ : ℕ, ∀ M : ℕ, M₀ ≤ M → 0 < M →
    4 ∣ M → ∃ f : Frame g M, frame_polynomial_gaussian_theta_transformations M f ≠ 0 := by
  obtain ⟨c, M₀, hL⟩ := prop_holds_for_divisible_M h g
  exact ⟨M₀, fun M hM omega1_relation h4 => exists_nonzero_frame (hL M hM omega1_relation h4)⟩

theorem integral_frame_structure.fiber_card_and_growth_bound {M : ℕ} {c : ℝ} (hL : good_pair_condition_gaussian_theta_transformations_3 g c M) :
    ∀ (N : integral_frame_structure g M) (y : localized_ring_gaussian_theta_transformations g), y ∈ adjoin_theta_series_subalgebra g M →
      ∃ (δ : MvPolynomial (extended_domain_as_option g) ℂ) (K : ℕ), δ ≠ 0 ∧
        (∀ w₀, MvPolynomial.eval w₀ δ ≠ 0 → ∃ hf : (N.fiber_of_map_gaussian_theta_transformations y w₀).Finite, hf.toFinset.card = K) ∧
        (∀ j, DifferentiableOn ℂ (N.fiber_elementary_symmetric y j) {w₀ | MvPolynomial.eval w₀ δ ≠ 0}) ∧
        ∀ j, ∃ (C : ℝ) (D : ℕ), ∀ w₀, MvPolynomial.eval w₀ δ ≠ 0 →
          ‖N.fiber_elementary_symmetric y j w₀‖ ≤ C * (1 + ‖w₀‖) ^ D := by
  intro N y hy
  have halg : ∀ F ∈ adjoin_theta_series_subalgebra g M, IsAlgebraic (Algebra.adjoin ℂ (Set.range N.four_point_cayley_matrix)) F :=
    fun F hF => integral_frame_structure.algebraic_over_adjoin_gaussian_theta_transformations hL N F hF
  obtain ⟨δ₀, hδ₀, log_height_div⟩ := integral_frame_structure.nonzero_poly_implies_subsequence_convergence hL N
  obtain ⟨C, D, hCD⟩ := integral_frame_structure.polynomial_growth_bound_gaussian_theta_transformations_3 hL N y hy
  obtain ⟨f, hf⟩ := exists_nonzero_frame hL
  obtain ⟨symplectic_form_base_change, h_nonvanishing_5, h_extra_44⟩ := frame_nonvanishing_poly N halg f hf
  obtain ⟨P, hP0, h_deriv_approx, h_divides_2⟩ := separable_algebraic_relation N (halg y hy)
  obtain ⟨weighted_matrix_sum, hqd0, h_fourth_component⟩ := nonvanishing_multivariate_poly N (halg _ (eval₂_mem N P.derivative hy)) h_divides_2
  have hδ : δ₀ * P.leadingCoeff * weighted_matrix_sum * symplectic_form_base_change ≠ 0 :=
    mul_ne_zero (mul_ne_zero (mul_ne_zero hδ₀ (Polynomial.leadingCoeff_ne_zero.2 hP0)) hqd0) h_nonvanishing_5
  have hUf : ∀ w₀ : extended_domain_as_option g → ℂ, MvPolynomial.eval w₀ (δ₀ * P.leadingCoeff * weighted_matrix_sum * symplectic_form_base_change) ≠ 0 →
      MvPolynomial.eval w₀ δ₀ ≠ 0 ∧ MvPolynomial.eval w₀ P.leadingCoeff ≠ 0 ∧
        MvPolynomial.eval w₀ weighted_matrix_sum ≠ 0 ∧ MvPolynomial.eval w₀ symplectic_form_base_change ≠ 0 := by
    intro w₀ hw₀
    simp only [map_mul, mul_ne_zero_iff] at hw₀
    exact ⟨hw₀.1.1.1, hw₀.1.1.2, hw₀.1.2, hw₀.2⟩
  have h_moment_condition : ∀ w₀, N.fiber_of_map_gaussian_theta_transformations y w₀ = fiber_set_at_point (fun x i => (N.four_point_cayley_matrix i).1 x) y.1 w₀ := fun w₀ =>
    Set.ext fun v => by simp only [integral_frame_structure.fiber_of_map_gaussian_theta_transformations, fiber_set_at_point, Set.mem_ofPred_eq, funext_iff]
  have hU := nonvanishing_set_is_connected hδ
  obtain ⟨K, hK, hdiff⟩ := uniform_fiber_card_and_symm_differentiability (fun x i => (N.four_point_cayley_matrix i).1 x) y.1
    (isOpen_ne_fun (MvPolynomial.continuous_eval _) continuous_const) hU.isPreconnected hU.nonempty P
    (fun x => by rw [← eval2_pointwise_map_eval N P y x, h_deriv_approx]; rfl)
    (fun w₀ hw₀ h0 => (hUf w₀ hw₀).2.1 (by simpa [Polynomial.coeff_map] using congrArg (·.coeff P.natDegree) h0))
    (fun x hx => by rw [Polynomial.derivative_map, ← eval2_pointwise_map_eval N P.derivative y x]; exact h_fourth_component x (hUf _ hx).2.2.1)
    (fun x hx => by
      obtain ⟨r, ψ, hr, h_diff_on_ball, psi_zero_eq, hψ⟩ := smooth_function_subalgebra_ring_localization_derivation.local_section_for_open_cover N.four_point_cayley_matrix x (h_extra_44 x (hUf _ hx).2.2.2)
      refine ⟨r, hr, fun v => smooth_function_subalgebra_ring_localization_derivation.extend_2 y (ψ v), fun v boolean_component_weight =>
        (smooth_function_subalgebra_ring_localization_derivation.extend_differentiable y (hψ v boolean_component_weight).1).comp_differentiableWithinAt v (h_diff_on_ball v boolean_component_weight), ?_, ?_⟩
      · change smooth_function_subalgebra_ring_localization_derivation.extend_2 y (ψ fun i => (N.four_point_cayley_matrix i).1 x) = y.1 x
        rw [psi_zero_eq]
        exact smooth_function_subalgebra_ring_localization_derivation.extend_coe_x y x
      · intro u hu
        obtain ⟨hu', h_period_pair_eq_2⟩ := hψ u hu
        exact ⟨⟨ψ u, hu'⟩, funext h_period_pair_eq_2, (smooth_function_subalgebra_ring_localization_derivation.extend_coe_x y ⟨ψ u, hu'⟩).symm⟩)
    (fun w₀ hw₀ s hs => by
      obtain ⟨x₀, φ, hφ, hF⟩ := log_height_div w₀ (hUf w₀ hw₀).1 s hs
      exact ⟨x₀, funext fun i => tendsto_nhds_unique (hF _ (coordinate_map_in_ring N i))
        ((tendsto_pi_nhds.1 hs i).comp hφ.tendsto_atTop), φ, hφ, hF y hy⟩)
  have hfin : ∀ w₀, (fiber_set_at_point (fun x i => (N.four_point_cayley_matrix i).1 x) y.1 w₀).Finite → (N.fiber_of_map_gaussian_theta_transformations y w₀).Finite :=
    fun w₀ hf => by rw [h_moment_condition]; exact hf
  have htf : ∀ w₀ (h1 : (N.fiber_of_map_gaussian_theta_transformations y w₀).Finite) (hf : (fiber_set_at_point (fun x i => (N.four_point_cayley_matrix i).1 x) y.1 w₀).Finite),
      h1.toFinset = hf.toFinset := fun w₀ h1 hf => Finset.ext fun v => by
    rw [Set.Finite.mem_toFinset, Set.Finite.mem_toFinset, h_moment_condition]
  refine ⟨_, K, hδ, fun w₀ hw₀ => ?_, fun j => hdiff j _ fun w₁ _ hf => ?_, fun j => ?_⟩
  · obtain ⟨hf, hc⟩ := hK w₀ hw₀
    exact ⟨hfin w₀ hf, by rw [htf _ _ hf, hc]⟩
  · rw [integral_frame_structure.fiber_elementary_symmetric, dite_eq_left (hfin w₁ hf), htf _ _ hf]
  · refine ⟨K.choose j * max C 0 ^ j, D * j, fun w₀ hw₀ => ?_⟩
    obtain ⟨hf, hc⟩ := hK w₀ hw₀
    rw [integral_frame_structure.fiber_elementary_symmetric, dite_eq_left (hfin w₀ hf), htf _ _ hf]
    have hb : ∀ v ∈ hf.toFinset, ‖v‖ ≤ max C 0 * (1 + ‖w₀‖) ^ D := by
      intro v boolean_component_weight
      rw [Set.Finite.mem_toFinset] at boolean_component_weight
      obtain ⟨x, hx, rfl⟩ := boolean_component_weight
      calc ‖y.1 x‖ ≤ C * (1 + ‖fun i => (N.four_point_cayley_matrix i).1 x‖) ^ D := hCD x
        _ ≤ max C 0 * (1 + ‖w₀‖) ^ D := by
          rw [show (fun i => (N.four_point_cayley_matrix i).1 x) = w₀ from hx]
          exact mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity)
    calc _ ≤ (hf.toFinset.card.choose j : ℝ) * (max C 0 * (1 + ‖w₀‖) ^ D) ^ j := esymm_norm_bound_gaussian_theta_transformations_3 _ j hb
      _ = _ := by rw [hc, mul_pow, ← pow_mul, mul_assoc]

theorem integral_frame_structure.fiber_card_and_growth_bound_uniform (h : global_uniform_bound_gaussian_theta_transformations) (g : ℕ) : ∃ M₀ : ℕ, ∀ M : ℕ, M₀ ≤ M → 0 < M →
    4 ∣ M → ∀ (N : integral_frame_structure g M) (y : localized_ring_gaussian_theta_transformations g), y ∈ adjoin_theta_series_subalgebra g M →
      ∃ (δ : MvPolynomial (extended_domain_as_option g) ℂ) (K : ℕ), δ ≠ 0 ∧
        (∀ w₀, MvPolynomial.eval w₀ δ ≠ 0 → ∃ hf : (N.fiber_of_map_gaussian_theta_transformations y w₀).Finite, hf.toFinset.card = K) ∧
        (∀ j, DifferentiableOn ℂ (N.fiber_elementary_symmetric y j) {w₀ | MvPolynomial.eval w₀ δ ≠ 0}) ∧
        ∀ j, ∃ (C : ℝ) (D : ℕ), ∀ w₀, MvPolynomial.eval w₀ δ ≠ 0 →
          ‖N.fiber_elementary_symmetric y j w₀‖ ≤ C * (1 + ‖w₀‖) ^ D := by
  obtain ⟨c, M₀, hL⟩ := prop_holds_for_divisible_M h g
  exact ⟨M₀, fun M hM omega1_relation h4 => integral_frame_structure.fiber_card_and_growth_bound (hL M hM omega1_relation h4)⟩

end bounded_height_framework.gaussian_theta_transformations
