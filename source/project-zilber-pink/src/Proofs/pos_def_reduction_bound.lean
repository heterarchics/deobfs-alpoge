import Proofs.bounded_geometry_decomposition
import Proofs.psd_matrix_determinant_bounds_2
import Proofs.adjoin_span_bound_existence
import Proofs.reduced_triangular_bound

set_option autoImplicit false
noncomputable section
namespace fast_growing_bounds_algebraic.W
open Matrix
open matrix_quadratic_form_bounds.N (truncated_composition_in_kernel)

def structure_special_element_closure_congruence (c : ℝ) (n : ℕ) : Prop := 0 < c ∧ ∀ Q : Matrix (Fin n) (Fin n) ℝ, Q.PosDef →
  ∃ (P : GL (Fin n) ℤ) (χ : Fin n → ℝ), matrix_quadratic_form_bounds.p_adic_condition c ((matrix_quadratic_form_bounds.int_matrix_to_real_matrix_quadratic_form_bounds P.1)ᵀ * Q * matrix_quadratic_form_bounds.int_matrix_to_real_matrix_quadratic_form_bounds P.1) χ
open matrix_quadratic_form_bounds almost_complex_lattice_automorphic.R in
theorem pos_def_reduction_from_condition (choice_q_H_pi_bound : symplectic_action_axiom) {n : ℕ} {c : ℝ} (hc : 0 < c) (H : ∀ τ ∈ symm_implies n, ∃ γ : multiplicative_submultiplicative n, hermite_reduction_conditions c (multiplicative_action_instance γ.1 τ)) : structure_special_element_closure_congruence c n := by
  refine ⟨hc, fun Q hQ => ?_⟩
  obtain ⟨l, hl, L⟩ := torus_fourier_theta_series.posdef_matrix_lower_bound_torus_fourier_theta_series hQ
  obtain ⟨t, ht, e⟩ : ∃ t : ℝ, 0 < t ∧ c ^ 2 * (t * l) = 2 := ⟨2 / (c ^ 2 * l), by positivity, by field_simp⟩
  have prime_ideal := hQ.smul ht
  have im : (Complex.I • (t • Q).map Complex.ofReal).map Complex.im = t • Q := by ext; simp
  have re : (Complex.I • (t • Q).map Complex.ofReal).map Complex.re = 0 := by ext; simp
  have hτ : Complex.I • (t • Q).map Complex.ofReal ∈ symm_implies n :=
    ⟨((show (t • Q).IsSymm from prime_ideal.1).map _).smul _, im.symm ▸ prime_ideal⟩
  obtain ⟨γ, ⟨witt_trunc_lift, indexed_family_pullback_along_sigma⟩, r1, r2, minimum_exponential_sum_implies_zero_derivative, -⟩ := H _ hτ
  have x := (torus_fourier_theta_series.integral_conj_preserves_set_and_commutation choice_q_H_pi_bound γ hτ).2
  have sp := SymplecticGroup.mem_iff.1 γ.2
  have sY : ((multiplicative_action_instance γ.1 (Complex.I • (t • Q).map Complex.ofReal)).map Complex.im).IsSymm := indexed_family_pullback_along_sigma.1
  generalize multiplicative_action_instance γ.1 _ = τ at *
  rw [← fromBlocks_toBlocks γ.1] at x sp
  generalize γ.1.toBlocks₁₁ = A, γ.1.toBlocks₁₂ = B, γ.1.toBlocks₂₁ = C, γ.1.toBlocks₂₂ = D at x sp
  rw [show torus_fourier_theta_series.over_morphism_component_properties (fromBlocks A B C D) = fromBlocks (int_matrix_to_real_matrix_quadratic_form_bounds A) (int_matrix_to_real_matrix_quadratic_form_bounds B) (int_matrix_to_real_matrix_quadratic_form_bounds C) (int_matrix_to_real_matrix_quadratic_form_bounds D) from fromBlocks_map _ _ _ _ _,
    cast_to_complex, cast_to_complex, im, re] at x
  simp only [J, fromBlocks_transpose, fromBlocks_multiply, fromBlocks_inj, Matrix.mul_zero, Matrix.zero_mul, Matrix.mul_one,
    Matrix.mul_neg, Matrix.neg_mul, zero_add, add_zero, neg_zero] at x sp
  change ∀ i, c ≤ (τ.map Complex.im) i i at r1
  change ∀ i j, c * |(τ.map Complex.im) i j| ≤ (τ.map Complex.im) i i at r2
  change ∀ m : Fin n → ℝ, c * ∑ i, (τ.map Complex.im) i i * m i ^ 2 ≤ _ at minimum_exponential_sum_implies_zero_derivative
  generalize τ.map Complex.im = Y, τ.map Complex.re = X at *
  have h_indep_8 := indexed_family_pullback_along_sigma.det_pos.ne'.isUnit
  have s1 : int_matrix_to_real_matrix_quadratic_form_bounds B * (int_matrix_to_real_matrix_quadratic_form_bounds C)ᵀ + -(int_matrix_to_real_matrix_quadratic_form_bounds A * (int_matrix_to_real_matrix_quadratic_form_bounds D)ᵀ) = -1 := by
    have := congrArg torus_fourier_theta_series.over_morphism_component_properties sp.2.1
    simp only [map_add, map_neg, map_mul, map_one] at this; exact this
  have s2 : int_matrix_to_real_matrix_quadratic_form_bounds D * (int_matrix_to_real_matrix_quadratic_form_bounds C)ᵀ + -(int_matrix_to_real_matrix_quadratic_form_bounds C * (int_matrix_to_real_matrix_quadratic_form_bounds D)ᵀ) = 0 := by
    have := congrArg torus_fourier_theta_series.over_morphism_component_properties sp.2.2.2
    simp only [map_add, map_neg, map_mul, map_zero] at this; exact this
  have S : int_matrix_to_real_matrix_quadratic_form_bounds D * (t • Q)⁻¹ * (int_matrix_to_real_matrix_quadratic_form_bounds D)ᵀ + int_matrix_to_real_matrix_quadratic_form_bounds C * (t • Q) * (int_matrix_to_real_matrix_quadratic_form_bounds C)ᵀ = Y⁻¹ := by
    linear_combination (norm := noncomm_ring) x.2.2.1 * (int_matrix_to_real_matrix_quadratic_form_bounds D)ᵀ - x.2.2.2 * (int_matrix_to_real_matrix_quadratic_form_bounds C)ᵀ - Y⁻¹ * s1 + Y⁻¹ * X * s2
  obtain rfl : C = 0 := by
    ext i j
    by_contra h0
    have a1 : (1 : ℝ) ≤ int_matrix_to_real_matrix_quadratic_form_bounds C i j ^ 2 := by
      simpa [int_matrix_to_real_matrix_quadratic_form_bounds] using (Int.cast_le (R := ℝ)).2 (Int.one_le_abs h0)
    have a2 := (mul_le_mul_of_nonneg_left (a1.trans (Finset.single_le_sum (f := fun j => int_matrix_to_real_matrix_quadratic_form_bounds C i j ^ 2)
      (fun _ _ => sq_nonneg _) (Finset.mem_univ j))) hl.le).trans (L (int_matrix_to_real_matrix_quadratic_form_bounds C i))
    have a3 : 0 ≤ (int_matrix_to_real_matrix_quadratic_form_bounds D * (t • Q)⁻¹ * (int_matrix_to_real_matrix_quadratic_form_bounds D)ᵀ) i i := (prime_ideal.inv.posSemidef.mul_mul_conjTranspose_same _).diag_nonneg
    have a_le_t_minus_invR_times_J_with_Q : (int_matrix_to_real_matrix_quadratic_form_bounds C * (t • Q) * (int_matrix_to_real_matrix_quadratic_form_bounds C)ᵀ) i i = t * (int_matrix_to_real_matrix_quadratic_form_bounds C i ⬝ᵥ Q *ᵥ int_matrix_to_real_matrix_quadratic_form_bounds C i) := by
      rw [Matrix.mul_smul, Matrix.smul_mul, mul_assoc]; rfl
    have ackermann_bound_by_A := congrFun (congrFun S i) i
    have iterate_ack_four_le_ack_six := minimum_exponential_sum_implies_zero_derivative (Y⁻¹ *ᵥ Pi.single i 1)
    rw [mulVec_mulVec, mul_nonsing_inv _ h_indep_8, one_mulVec, dotProduct_single, mul_one, mulVec_single_one] at iterate_ack_four_le_ack_six
    have a7 := (mul_le_mul_of_nonneg_left (Finset.single_le_sum (f := fun k => Y k k * Y⁻¹.col i k ^ 2)
      (fun k _ => mul_nonneg (hc.le.trans (r1 k)) (sq_nonneg _)) (Finset.mem_univ i)) hc.le).trans iterate_ack_four_le_ack_six
    rw [Matrix.add_apply, a_le_t_minus_invR_times_J_with_Q] at ackermann_bound_by_A
    have iterated_ackermann_bound_galois_descent_iterated_bounds : t * l ≤ Y⁻¹ i i := by nlinarith
    have a_9_le_g_r := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (r1 i) (sq_nonneg (Y⁻¹ i i))) hc.le
    change c * (Y i i * Y⁻¹ i i ^ 2) ≤ Y⁻¹ i i at a7
    have := mul_pos ht hl
    nlinarith [mul_le_mul_of_nonneg_left iterated_ackermann_bound_galois_descent_iterated_bounds (mul_nonneg (sq_nonneg c) (this.le.trans iterated_ackermann_bound_galois_descent_iterated_bounds))]
  have z : int_matrix_to_real_matrix_quadratic_form_bounds (0 : Matrix (Fin n) (Fin n) ℤ) = 0 := Matrix.map_zero _ Int.cast_zero
  have i_two_ge_one : D * Aᵀ = 1 := by simpa using sp.2.2.1
  have inv_gamma_mul_eq_one : int_matrix_to_real_matrix_quadratic_form_bounds D * (int_matrix_to_real_matrix_quadratic_form_bounds A)ᵀ = 1 := (map_preserves_matrix_multiplication D Aᵀ).symm.trans (i_two_ge_one ▸ map_one torus_fourier_theta_series.over_morphism_component_properties)
  have y : int_matrix_to_real_matrix_quadratic_form_bounds A * Q * (int_matrix_to_real_matrix_quadratic_form_bounds A)ᵀ = t⁻¹ • Y := by
    have := x.2.2.1
    rw [z, Matrix.mul_zero, neg_zero, add_zero] at this
    rw [eq_inv_smul_iff₀ ht.ne', ← Matrix.smul_mul, ← Matrix.mul_smul]
    nth_rewrite 1 [← mul_nonsing_inv_cancel_left _ (int_matrix_to_real_matrix_quadratic_form_bounds A) h_indep_8]
    rw [← this, mul_assoc Y, nonsing_inv_mul_cancel_right _ _ prime_ideal.det_pos.ne'.isUnit, mul_assoc, inv_gamma_mul_eq_one, mul_one]
  have sc_inv_lam_pow_c := inv_pos.2 ht
  refine ⟨⟨Aᵀ, D, mul_eq_one_comm.1 i_two_ge_one, i_two_ge_one⟩, fun i => t⁻¹ * Y i i, (show _ = _ from y).symm ▸
    ⟨sY.smul _, fun i => mul_pos sc_inv_lam_pow_c (hc.trans_le (r1 i)), fun i j => ?_, fun m => ?_⟩⟩
  · rw [Matrix.smul_apply, smul_eq_mul, abs_mul, abs_of_pos sc_inv_lam_pow_c, mul_left_comm]; exact mul_le_mul_of_nonneg_left (r2 i j) sc_inv_lam_pow_c.le
  · simp only [mul_assoc, ← Finset.mul_sum, smul_mulVec, dotProduct_smul, smul_eq_mul]
    rw [mul_left_comm]; exact mul_le_mul_of_nonneg_left (minimum_exponential_sum_implies_zero_derivative m) sc_inv_lam_pow_c.le
theorem level3_element_fixes_z (gamma_existence_2 : matrix_quadratic_form_bounds.N.reduction_main_conjunction) (choice_q_H_pi_bound : matrix_quadratic_form_bounds.symplectic_action_axiom) (n : ℕ) : structure_special_element_closure_congruence (1 / truncated_composition_in_kernel n) n := pos_def_reduction_from_condition choice_q_H_pi_bound
  (one_div_pos.2 (Nat.cast_pos.2 (by unfold truncated_composition_in_kernel; positivity))) fun τ m => ((gamma_existence_2 n).1 τ m).imp fun _ => (gamma_existence_2 n).2 _
open almost_complex_lattice_automorphic almost_complex_lattice_automorphic.matrix_determinant_diophantine_approximation in
theorem reduction_implies_bound {n : ℕ} {c₀ : ℝ} (h : structure_special_element_closure_congruence c₀ n) : growth_bounds_and_global_properties.has_real_valuation_class (((n + 1) * (c₀⁻¹ + 1)) ^ (2 * n + 1)) n := by
  obtain ⟨hc₀, hW⟩ := h
  have quadratic_form_real_part_nonnegativity : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  set a : ℝ := ((n : ℝ) + 1) * (c₀⁻¹ + 1) with ha
  have c0_inv_pos : 0 < c₀⁻¹ := inv_pos.2 hc₀
  have imaginary_part_inequality : 1 ≤ a := by rw [ha]; nlinarith
  have hac : c₀⁻¹ ≤ a := by rw [ha]; nlinarith
  have main_implication_one_holds_number_theoretic_transfer : ∀ j ≤ n, (j : ℝ) / c₀ ≤ a := fun j hj => by
    have h1 : (j : ℝ) ≤ n := by exact_mod_cast hj
    rw [div_eq_mul_inv, ha]
    nlinarith
  have analytic_equiv_property_implication : ∀ j ≤ n, (j : ℝ) / c₀ * c₀⁻¹ ≤ a ^ 2 := fun j hj => by
    calc (j : ℝ) / c₀ * c₀⁻¹ ≤ a * a := mul_le_mul (main_implication_one_holds_number_theoretic_transfer j hj) hac (by positivity) (by linarith)
      _ = a ^ 2 := by ring
  set c : ℝ := a ^ (2 * n + 1) with hc
  have h_tj_pow_mem : ∀ k, k ≤ 2 * n + 1 → a ^ k ≤ c := fun k hk => pow_le_pow_right₀ imaginary_part_inequality hk
  have hc1 : 1 ≤ c := one_le_pow₀ imaginary_part_inequality
  have H1 : ∀ j ≤ n, c₀⁻¹ ^ j ≤ c := fun j hj =>
    (pow_le_pow_left₀ c0_inv_pos.le hac j).trans (h_tj_pow_mem j (by omega))
  have H2 : ∀ j ≤ n, ((j : ℝ) / c₀) ^ j ≤ c := fun j hj =>
    (pow_le_pow_left₀ (by positivity) (main_implication_one_holds_number_theoretic_transfer j hj) j).trans (h_tj_pow_mem j (by omega))
  have ideal_generation_bounds : ∀ j ≤ n, ((j : ℝ) / c₀) ^ j ≤ c₀ ^ j * c := fun j hj => by
    have h1 : ((j : ℝ) / c₀) ^ j = c₀ ^ j * ((j : ℝ) / c₀ * c₀⁻¹) ^ j := by
      rw [mul_pow, ← mul_assoc, mul_comm (c₀ ^ j), mul_assoc, ← mul_pow c₀ c₀⁻¹, mul_inv_cancel₀ hc₀.ne',
        one_pow, mul_one]
    rw [h1]
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    calc ((j : ℝ) / c₀ * c₀⁻¹) ^ j ≤ (a ^ 2) ^ j := pow_le_pow_left₀ (by positivity) (analytic_equiv_property_implication j hj) j
      _ = a ^ (2 * j) := by rw [← pow_mul]
      _ ≤ c := h_tj_pow_mem _ (by omega)
  have hci : c⁻¹ ≤ c₀ := by
    rw [inv_le_comm₀ (by linarith) hc₀]
    exact hac.trans (by simpa using h_tj_pow_mem 1 (by omega))
  refine ⟨hc1, fun Q hQ => ?_⟩
  obtain ⟨P0, chi_zero_eq_y, h_w_nonneg⟩ := hW Q hQ
  obtain ⟨P, χ, hmono, h_tendsto_4⟩ := monotone_eigenvalue_rearrangement Q P0 chi_zero_eq_y h_w_nonneg
  exact ⟨P, χ, hmono, eigenvalue_bound_decrease (inv_nonneg.2 (by linarith)) hci h_tendsto_4,
    min_det_bounds_and_equality hc₀ hc1 H1 H2 ideal_generation_bounds Q hQ P χ hmono h_tendsto_4⟩
def countable_mv_polynomial (n : ℕ) : ℕ := ((n + 1) * (truncated_composition_in_kernel n + 1)) ^ (2 * n + 1)
theorem entropy_bound_m (h_mu_property : matrix_quadratic_form_bounds.N.reduction_main_conjunction) (choice_q_H_pi_bound : matrix_quadratic_form_bounds.symplectic_action_axiom) (n : ℕ) : growth_bounds_and_global_properties.has_real_valuation_class (countable_mv_polynomial n) n := by
  have := reduction_implies_bound (level3_element_fixes_z h_mu_property choice_q_H_pi_bound n)
  rw [one_div, inv_inv] at this
  exact_mod_cast this
end fast_growing_bounds_algebraic.W
namespace almost_complex_lattice_automorphic.zmod_two
open Matrix Module NumberField almost_complex_lattice_automorphic.L almost_complex_lattice_automorphic.E.centralizer_idempotent_matrix_embedding
open W (irreducibility_and_nonzero commutant_of_lie_element)
theorem _root_.fast_growing_bounds_algebraic.W.alpha_x_zero_iff_orthogonal (n : ℕ) (D : data_bundle_almost_complex_lattice_automorphic) (X : ℕ) (hn : D.n ≤ n) (s : irreducibility_and_nonzero D) (hX : |(transpose_relation D.L ℤ).det| ≤ X) :
    fast_growing_bounds_algebraic.growth_bounds_and_global_properties.main_hypothesis_structure_hypothesis_chains_and_bounded_existence ((1 + (2 * (n * n) + 2) * (n * n)) * 2) D X := by
  have : Nonempty (Fin D.n) := (Function.ne_iff.1 s.1).nonempty
  have f : IsField (compose_single D.L ℚ) := ⟨exists_pair_ne _, fun x y => Subtype.ext (centralizer_elements_commute_under_action D.mem x.2 y.2), fun {a} h =>
    let ⟨b, m, e⟩ := commuting_operator_eigenvalue s a.2 fun z => h (Subtype.ext z)
    ⟨⟨b, m⟩, Subtype.ext e⟩⟩
  have e : commutant_of_lie_element D = compose_single D.L ℚ := Set.ext fun _ => mem_centralizer_iff_commute_eigenspace_valuation_conjugation.symm
  refine ⟨by rwa [e, Algebra.adjoin_eq], ?_⟩
  obtain ⟨K, _, ρ, h⟩ : ∃ (K : Type) (_ : Field K) (ρ : K →+* sq_matrix D.n ℚ), ∀ ω, ω ∈ compose_single D.L ℚ ↔ ∃ x, ρ x = ω :=
    ⟨compose_single D.L ℚ, f.toField, (compose_single D.L ℚ).val.toRingHom, fun ω => ⟨fun h => ⟨⟨ω, h⟩, rfl⟩, by rintro ⟨x, rfl⟩; exact x.2⟩⟩
  have : CharZero K := ρ.charZero
  have : FiniteDimensional ℚ K := Module.Finite.of_injective ρ.toRatAlgHom.toLinearMap ρ.injective
  have : NumberField K := {}
  have m : ∀ x, ρ x ∈ compose_single D.L ℚ := fun x => (h _).2 ⟨x, rfl⟩
  have rk : finrank ℚ K ≤ n * n := (LinearMap.finrank_le_finrank_of_injective (f := ρ.toRatAlgHom.toLinearMap) ρ.injective).trans
    (by rw [finrank_matrix]; simpa using Nat.mul_le_mul hn hn)
  let z : sq_matrix D.n ℤ →+* sq_matrix D.n ℚ := (Int.castRingHom ℚ).mapMatrix
  have gamma_in_level3_implies : ∀ A, IsIntegral ℤ (z A) := fun A => (Matrix.isIntegral A).map z.toIntAlgHom
  have val_D_L : z (transpose_relation D.L ℤ) = transpose_relation D.L ℚ := Matrix.ext fun _ _ => rfl
  have d0 : (transpose_relation D.L ℤ).det ≠ 0 := fun q => M_nonsingular (R := ℚ) D.mem (by rw [← val_D_L, ← RingHom.map_det, q, map_zero])
  have k : ∀ ξ : K, (∀ t, IsIntegral ℤ t → ∃ z : ℤ, Algebra.trace ℚ K (ξ * t) = z) → ∃ A, z A = ρ ((transpose_relation D.L ℤ).det • ξ) := fun ξ a => by
    have : ∀ i j, ∃ u : ℤ, (transpose_relation D.L ℚ * ρ ξ) i j = u := fun i j => by
      have c : ∀ i, ad D.L ℚ (Pi.single i 1) = z (D.L.c i) := fun i => by simp [ad, Pi.single_apply, z]
      obtain ⟨t, t1, t2⟩ := integral_matrix_trace_factorization ρ (gamma_in_level3_implies (D.L.c i * D.L.c j)) fun x => by
        rw [map_mul, ← c, ← c, ← mul_assoc, mem_centralizer_iff_commute_eigenspace_valuation_conjugation.1 (m x), mul_assoc, mem_centralizer_iff_commute_eigenspace_valuation_conjugation.1 (m x), mul_assoc]
      refine (a t t1).imp fun u hu => Eq.trans ?_ ((t2 ξ).trans hu)
      rw [map_mul, ← c, ← c, ← mul_assoc, mem_centralizer_iff_commute_eigenspace_valuation_conjugation.1 (m ξ), mul_assoc, ← ad_embed_eq_mapMatrix (m ξ), ← ad_trace_bilinear_form, mulVec_mulVec]
      simp
    choose u hu using this
    refine ⟨(transpose_relation D.L ℤ).adjugate * of u, ?_⟩
    rw [map_mul, show z (of u) = z (transpose_relation D.L ℤ) * ρ ξ from Matrix.ext fun i j => (hu i j).symm, ← mul_assoc, ← map_mul, adjugate_mul,
      map_zsmul, map_one, map_zsmul, smul_mul_assoc, one_mul]
  have dvd_map := Int.natAbs_le_of_dvd_ne_zero (discr_divides_power_if_integral_criterion _ fun ξ a => (k ξ a).elim fun A q =>
    (isIntegral_algHom_iff ρ.toIntAlgHom ρ.injective).1 (q ▸ gamma_in_level3_implies A :)) (pow_ne_zero _ d0)
  rw [Int.natAbs_pow] at dvd_map
  obtain ⟨b, hb⟩ := weight_decomposition_proximity.contraction_like_map.small K
  choose A hA using fun i => k (b i) fun t a => (IsIntegrallyClosed.isIntegral_iff.1
    (Algebra.isIntegral_trace ((hb i).1.mul a))).imp fun _ => Eq.symm
  refine ⟨Set.range A, e ▸ Set.Subset.antisymm ((Submodule.span_le (p := (compose_single D.L ℚ).toSubmodule)).2 ?_) fun ω q => ?_, ?_⟩
  · rintro _ ⟨_, ⟨i, rfl⟩, rfl⟩
    exact (congrArg (· ∈ compose_single D.L ℚ) (hA i)).mpr (m _)
  · obtain ⟨x, rfl⟩ := (h ω).1 q
    rw [← b.sum_repr x, map_sum]
    refine sum_mem (S := Submodule.span ℚ (frobenius_lift_framework.map_int_to_rat '' Set.range A)) fun i _ => ?_
    rw [map_rat_smul]
    refine Submodule.smul_mem _ _ ((Submodule.smul_mem_iff _ ((Int.cast_ne_zero (α := ℚ)).2 d0)).1 ?_)
    rw [Int.cast_smul_eq_zsmul, ← map_zsmul, ← hA]
    exact Submodule.subset_span ⟨_, ⟨i, rfl⟩, rfl⟩
  rintro _ ⟨i, rfl⟩ y hy v
  have r : (A i).map (Int.cast : ℤ → ℝ) = (ρ ((transpose_relation D.L ℤ).det • b i)).map (algebraMap ℚ ℝ) := by rw [← hA]; ext; simp [z]
  have c : (A i).map (Int.cast : ℤ → ℝ) ∈ compose_single D.L ℝ := r ▸ rational_centralizer_maps_to_R (m _)
  obtain ⟨P, P', d, u, q, w⟩ := q_selfadjoint_factorization (Q := D.real_quadratic_operator y) (T := (A i).map Int.cast) (connectedComponentIn_subset _ _ hy).2 (by
    generalize (A i).map (Int.cast : ℤ → ℝ) = T at c
    have k : Tᵀ * transpose_relation D.L ℝ = transpose_relation D.L ℝ * T := matrix_bilinear_form_injective fun u v => by
      rw [← mulVec_mulVec, ← mulVec_mulVec, dotProduct_mulVec, vecMul_transpose, centralizer_bilinear_form_symmetry c]
    have c' := (Commute.one_right T).add_right ((Commute.pow_right (mem_centralizer_iff_commute_eigenspace_valuation_conjugation.1 c y) 2).smul_right (2 : ℝ))
    rw [data_bundle_almost_complex_lattice_automorphic.real_quadratic_operator, mul_neg, neg_mul, ← mul_assoc, k, mul_assoc, mul_assoc, c'.eq])
  rw [matrix_determinant_diophantine_approximation.evaluation_norm_bound, matrix_determinant_diophantine_approximation.evaluation_norm_bound, q, w, pow_mul]
  refine Q_leq_hom_subgroup u (fun j => ?_) v
  obtain ⟨φ, hφ⟩ := eigenvalue_embedding_into_complex ρ _ u (by rw [← r, w, mul_assoc, mul_eq_one_comm.1 u, mul_one]) j
  rw [← Real.norm_eq_abs, ← Complex.norm_real, ← hφ, map_zsmul, zsmul_eq_mul, norm_mul, Complex.norm_intCast, ← Int.cast_abs,
    ← Nat.cast_natAbs]
  exact (mul_le_mul_of_nonneg_left ((hb i).2 φ) (Nat.cast_nonneg _)).trans (by
    exact_mod_cast constant_99_pow4_le_E1 rk (by rw [Int.abs_eq_natAbs] at hX; exact_mod_cast hX) dvd_map)
end almost_complex_lattice_automorphic.zmod_two
