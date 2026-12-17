import Proofs.dot_product_admissibility
import Proofs.adic_valuation_splitting
import Proofs.poly_coefficient_growth_bound
import Proofs.iterate_factorial_bound

set_option autoImplicit false
noncomputable section
namespace fast_growing_bounds_algebraic.algebraic_group_decomposition
open Matrix almost_complex_lattice_automorphic almost_complex_lattice_automorphic.L almost_complex_lattice_automorphic.algebraic_group_decomposition tower_exp_and_integral_bounds MvPolynomial
open frobenius_lift_framework (graded_structure)
variable {n l R : ℕ} {H : graded_structure n l} (σ : Std H) (s : Sc R H.L)
include σ
theorem finset_card_bound_n_pow_n : (σ.finite_set_of_standard_forms (Λ := ⊤)).toFinset.card ≤ n ^ n := by
  classical
  refine (Finset.card_le_card_of_injOn (t := Fintype.piFinset fun _ : Fin n => Finset.univ.image H.wt) (fun ω b => ω (H.wt b))
    (fun ω u => by simpa using fun b => (σ.submonoid_element_properties (σ.finite_set_of_standard_forms.mem_toFinset.1 u)).1 _ ⟨b, rfl⟩) fun _ _ _ _ e => (Pi.basisFun ℤ _).ext fun k => by
      obtain ⟨b, f⟩ := σ.base.1 k; rw [Pi.basisFun_apply, ← f]; exact congrFun e b).trans ?_
  simpa using Nat.pow_le_pow_left ((Finset.card_image_le (f := H.wt)).trans_eq (Finset.card_fin n)) n
include s
theorem eigenvalue_norm_le_one {y : vec_2 n ℂ} {t ρ} (h : structure_lt_m H y t) (r : ∀ i, ‖y i‖ = ρ) (a) : ‖dot_product_eval (H.wt a) t‖ ≤ R ^ 3 * ρ := by
  have γ := (pade_approximation_main.valuation_embedding_lifting.H_satisfies_conditions σ).1.tohypothesis_structure_nonzero_weights
  obtain ⟨g, g1, p, -, p2, two_pow_le_ack_three⟩ := h
  obtain ⟨g', -, g2, -⟩ := γ.G_has_inverses g1
  have h1 := ad_vanishing_in_weight_support p2
  rw [ad_subtractive_simultaneous_diagonalization_lie, two_pow_le_ack_three] at h1
  have h2 := congrArg (fun M => (g * M * g') a a) (aeval_self_charpoly (ad H.L ℂ y))
  simp only [Polynomial.aeval_eq_sum_range, Finset.mul_sum, Finset.sum_mul, mul_smul_comm, smul_mul_assoc,
    fun i => (SemiconjBy.pow_right ((γ.group_G_le_weight_submonoid g1).1 y) i).eq, mul_assoc _ g, g2, mul_one, Matrix.sum_apply, Matrix.smul_apply,
    fun i => sub_eq_zero.1 (power_preserves_nilpotent_set h1 i a a (by simp [positive_dot_set])), diagonal_pow, diagonal_apply_eq, mul_zero, zero_mul] at h2
  obtain ⟨k, e⟩ := eigenvalue_mem_ball (A := ad H.L ℂ y) (μ := dot_product_eval (H.wt a) t) ((Module.End.hasEigenvalue_iff_isRoot_charpoly _ _).2 (by
    rw [charpoly_toLin', Polynomial.IsRoot, Polynomial.eval_eq_sum_range]; exact h2))
  have height_zero_real : 0 ≤ ρ := r a ▸ norm_nonneg _
  have nR : (n : ℝ) ≤ R := Nat.cast_le.2 s.1
  have submatrix_2 : ∀ (f : Fin n → ℝ) (B : ℝ), 0 ≤ B → (∀ i, f i ≤ B) → ∑ i, f i ≤ R * B := fun f B b c =>
    (Finset.sum_le_card_nsmul _ _ _ fun i _ => c i).trans (by simpa using mul_le_mul_of_nonneg_right nR b)
  refine (norm_le_of_mem_closedBall e).trans ((Finset.add_sum_erase _ (‖ad H.L ℂ y k ·‖) (Finset.mem_univ k)).le.trans
    ((submatrix_2 _ (R * (ρ * R)) (by positivity) fun j => ?_).trans_eq (by ring)))
  rw [ad, Matrix.sum_apply]
  refine (norm_sum_le _ _).trans (submatrix_2 _ _ (by positivity) fun i => ?_)
  rw [Matrix.smul_apply, norm_smul, r, map_apply, Complex.norm_intCast]
  exact mul_le_mul_of_nonneg_left (by exact_mod_cast s.2 i k j) height_zero_real
theorem coeff_degree_and_magnitude_bounds (b : growth_param_conditions R) {Ψ : MvPolynomial (Option (Fin l)) (MvPolynomial (Fin n) ℤ)} (ex : ∀ y : vec_2 n ℂ, ∃ t, structure_lt_m H y t)
    (key : ∀ (y : vec_2 n ℂ) t, structure_lt_m H y t → MvPolynomial.map (eval₂Hom (Int.castRingHom ℂ) y) Ψ = approximation_by_integer_combinations_orthogonal_idempotent_eigen_decomposition (σ.finite_set_of_standard_forms (Λ := ⊤)).toFinset t) :
    ∀ Q ∈ Ψ.coeffs, Q.totalDegree ≤ product_dimension_structure R 3 ∧ ∀ m, |Q.coeff m| ≤ product_dimension_structure R 3 := fun Q u => by
  obtain ⟨m, -, rfl⟩ := mem_coeffs_iff.1 u
  have h := R_at_least_99 b
  have c := ((finset_card_bound_n_pow_n σ).trans (constant_coeff_preserves_vanishing_pair b s).2.2.2.2.1).trans (tower_k_le_tower_two h)
  have w := fun ω (u : ω ∈ (σ.finite_set_of_standard_forms (Λ := ⊤)).toFinset) k => (σ.submonoid_element_properties (σ.finite_set_of_standard_forms.mem_toFinset.1 u)).1 _ (σ.base.1 k)
  generalize (σ.finite_set_of_standard_forms (Λ := ⊤)).toFinset = S at *
  have bad_reduction_condition : (99 : ℝ) ≤ R := by exact_mod_cast h
  have lR : (l : ℝ) ≤ R := Nat.cast_le.2 ((l_le_N σ).trans s.1)
  obtain ⟨p, q⟩ := grow_function (Q := MvPolynomial.map (Int.castRingHom ℂ) (Ψ.coeff m)) (C := (R ^ 5) ^ S.card) (d := S.card) fun ρ r y e => by
    obtain ⟨t, f⟩ := ex y
    rw [eval_map, ← coe_eval₂Hom, ← coeff_map, key y t f, ← mul_pow]
    by_cases z : m ∈ (approximation_by_integer_combinations_orthogonal_idempotent_eigen_decomposition S t).support
    swap
    · rw [notMem_support_iff.1 z, norm_zero]; positivity
    refine le_trans (by simp) (coeff_le_eval_one_nonneg zero_le_one (fun x a => ?_) z)
    rw [approximation_by_integer_combinations_orthogonal_idempotent_eigen_decomposition, map_prod, norm_prod, ← Finset.prod_const]
    refine Finset.prod_le_prod₀ (fun _ _ => norm_nonneg _) fun ω u => ?_
    rw [map_sub, map_sum, eval_X]
    refine (norm_sub_le _ _).trans ((add_le_add (a _).le ((norm_sum_le _ _).trans (Finset.sum_le_card_nsmul _ _ (R ^ 3 * ρ) fun k _ => ?_))).trans ?_)
    · obtain ⟨i, v⟩ := w ω u k
      simpa [a, ← v] using eigenvalue_norm_le_one σ s f e i
    have : (1 : ℝ) ≤ R ^ 3 * ρ := one_le_mul_of_one_le_of_one_le (one_le_pow₀ (by linarith)) r
    rw [Finset.card_fin, nsmul_eq_mul, show (R : ℝ) ^ 5 * ρ = R * R * (R ^ 3 * ρ) by ring]
    nlinarith [mul_le_mul_of_nonneg_right (show (l : ℝ) + 1 ≤ R * R by nlinarith) (zero_le_one.trans this)]
  rw [totalDegree, support_map_of_injective _ Int.cast_injective] at p
  rw [support_map_of_injective _ Int.cast_injective] at q
  refine ⟨p.trans (c.trans (subring_monotonicity (by omega) R)), fun k => (em (k ∈ (Ψ.coeff m).support)).elim (fun z => ?_) fun z => by simp [notMem_support_iff.1 z]⟩
  have := q k z
  rw [coeff_map, eq_intCast, Complex.norm_intCast] at this
  exact le_trans (b := (((R ^ 5) ^ S.card : ℕ) : ℤ)) (by exact_mod_cast this) (Nat.cast_le.2 ((two_pow_q_leq_C (((two_pow_q_leq_C (a := R) (b := 5) le_self_add (by omega)).trans (infl_bound_via 1)).trans
    le_self_add) (c.trans le_self_add)).trans (teichmuller_s_invariant 2).le))
theorem lie_group_approximation_decomposition (h : 99 ≤ R) : ∃ S : Finset (sq_matrix n ℚ), (∀ δ ∈ S, ∀ i j, vanishing_ideal_cone_geometry (product_dimension_structure R 6) (δ i j)) ∧
    ∀ g, Lie.is_good_transform H.L g → ∃ δ ∈ S, ∃ k ∈ G H ⊤ ⊤, g = k * matrix_degree_bounded.le_pow_base_bound δ := by
  classical
  choose D δ a1 a2 a3 using den σ s s h
  have r : 2 ≤ product_dimension_structure R 2 := le_trans (by omega) (R_le_iterated_F 2 R)
  have k : ∀ {z}, compatible_homomorphism_data R (R ^ 5) z → vanishing_ideal_cone_geometry (product_dimension_structure R 2) (z : ℚ) := fun a =>
    alpha_k_is_integer (by rw [Int.abs_eq_natAbs]; exact Nat.cast_le.2 (le_trans a (tower_k_le_tower_two h (k := 5)))) (one_le_two.trans r)
  refine ⟨Finset.univ.image fun r => of fun i j => (D r : ℚ)⁻¹ * δ r i j, fun _ u i j => ?_, fun g u => ?_⟩
  · obtain ⟨t, -, rfl⟩ := Finset.mem_image.1 u
    exact iterate_add_factorial_bound_arithmetic_structure 4 2 ▸ set_closed_under_mul_representation_galois_scaled_hom (K.dependence_transfer.property_preserved_under_inverse (k (a1 t))) (k (a2 t i j)) r
  obtain ⟨γ, γ', μ⟩ := factorial_sufficient_conditions σ s h le_rfl ℂ (Nat.cast_ne_zero.2 (Nat.factorial_ne_zero _)).isUnit
  obtain ⟨g', e⟩ := u.1.exists_right_inv
  obtain ⟨w, d, t, t', q, m⟩ := γ.unit_action_on_F γ' μ (L.parabolic_automorphism_structure.action_preserves_membership u.2 e) (mul_eq_one_comm.1 e)
  choose r hr using d.1
  obtain ⟨c1, c2⟩ := a3 r ℂ t' (weight_preserving_map_implies_copositive_pair σ (fun v => by rw [← d.2.2, w.apply_symm_apply]) (symm_relation_implies_opaque_property σ d.2.2 q) γ' fun a => by
    rw [hr, w.symm_apply_apply])
  obtain ⟨x, x1, c0_prime_bound⟩ := differential_order.G_has_inverses γ.tohypothesis_structure_nonzero_weights m
  refine ⟨_, Finset.mem_image_of_mem _ (Finset.mem_univ r), x, x1, ?_⟩
  rw [show matrix_degree_bounded.le_pow_base_bound (of fun i j => (D r : ℚ)⁻¹ * δ r i j) = t' from Matrix.ext fun i j => by
    simp [matrix_degree_bounded.le_pow_base_bound, show (δ r i j : ℂ) = D r * t' i j from congrFun₂ c2 i j, c1], ← mul_one (x * t'), ← mul_eq_one_comm.1 e, ← mul_assoc,
    mul_assoc x, mul_eq_one_comm.1 c0_prime_bound, one_mul]

end fast_growing_bounds_algebraic.algebraic_group_decomposition
