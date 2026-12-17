import Mathlib
import Proofs.galois_elliptic_invariants
import Proofs.sl2_matrix_divisibility
import Proofs.weierstrass_j_invariant_lattice
import Proofs.period_pair_lattice_2
import Proofs.eisenstein_series_lattice
import Proofs.period_pair_lattice_structure
import Proofs.weierstrass_p_sigma_lattice

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace abc_analytic_foundation.G.formally_etale_derivation_extension

open Polynomial WeierstrassCurve.Affine

noncomputable section

theorem c4_cubed_over_delta_formula (l : ℂ) : (elliptic_torsion_conjecture.augmented_label l).c₄ ^ 3 / (elliptic_torsion_conjecture.augmented_label l).Δ =
    256 * (l ^ 2 - l + 1) ^ 3 / (l ^ 2 * (l - 1) ^ 2) := by
  have h4 : (elliptic_torsion_conjecture.augmented_label l).c₄ = 16 * (l ^ 2 - l + 1) := by
    simp only [WeierstrassCurve.c₄, WeierstrassCurve.b₂, WeierstrassCurve.b₄, elliptic_torsion_conjecture.augmented_label, elliptic_torsion_conjecture.a_le_t_minus_invR_times_J_t_eq_one]
    ring
  have hD : (elliptic_torsion_conjecture.augmented_label l).Δ = 16 * (l ^ 2 * (l - 1) ^ 2) := by
    simp only [WeierstrassCurve.Δ, WeierstrassCurve.b₂, WeierstrassCurve.b₄, WeierstrassCurve.b₆,
      WeierstrassCurve.b₈, elliptic_torsion_conjecture.augmented_label, elliptic_torsion_conjecture.a_le_t_minus_invR_times_J_t_eq_one]
    ring
  rw [h4, hD, mul_pow, show (16 : ℂ) ^ 3 = 16 * 256 by norm_num, mul_assoc,
    mul_div_mul_left _ _ (by norm_num : (16 : ℂ) ≠ 0)]

theorem c4_cubed_over_delta_surjective (x : ℂ) : ∃ l : ℂ, l ≠ 0 ∧ l ≠ 1 ∧ (elliptic_torsion_conjecture.augmented_label l).c₄ ^ 3 / (elliptic_torsion_conjecture.augmented_label l).Δ = x := by
  have total_coeff_degree : (256 * (X ^ 2 - X + 1) ^ 3 - C x * X ^ 2 * (X - 1) ^ 2 : ℂ[X]).degree = 6 := by
    compute_degree!
  obtain ⟨l, hl⟩ := IsAlgClosed.exists_root
    (256 * (X ^ 2 - X + 1) ^ 3 - C x * X ^ 2 * (X - 1) ^ 2 : ℂ[X]) (by rw [total_coeff_degree]; decide)
  have he : 256 * (l ^ 2 - l + 1) ^ 3 = x * (l ^ 2 * (l - 1) ^ 2) := by
    have := hl.eq_zero
    simp at this
    linear_combination this
  have h_last_bound_2 : l ≠ 0 := by
    rintro rfl
    norm_num at he
  have l_ne_one : l ≠ 1 := by
    rintro rfl
    norm_num at he
  refine ⟨l, h_last_bound_2, l_ne_one, ?_⟩
  rw [c4_cubed_over_delta_formula, he, mul_div_assoc, div_self (mul_ne_zero (pow_ne_zero _ h_last_bound_2)
    (pow_ne_zero _ (sub_ne_zero.mpr l_ne_one))), mul_one]

theorem j_invariant_cubed_over_disc_galois (σ : ℂ →+* ℂ) (l : ℂ) :
    (elliptic_torsion_conjecture.augmented_label (σ l)).c₄ ^ 3 / (elliptic_torsion_conjecture.augmented_label (σ l)).Δ = σ ((elliptic_torsion_conjecture.augmented_label l).c₄ ^ 3 / (elliptic_torsion_conjecture.augmented_label l).Δ) := by
  rw [c4_cubed_over_delta_formula, c4_cubed_over_delta_formula]
  simp [map_div₀, map_mul, map_pow, map_sub, map_add, map_one, map_ofNat]

theorem j_invariant_respects_galois_on_invariants (σ : ℂ →+* ℂ) (L' L'' : PeriodPair) (h2 : L''.g₂ = σ L'.g₂)
    (h3 : L''.g₃ = σ L'.g₃) : abc_analytic_foundation.P.j_invariant_from_period_pair L'' = σ (abc_analytic_foundation.P.j_invariant_from_period_pair L') := by
  unfold abc_analytic_foundation.P.j_invariant_from_period_pair
  rw [h2, h3]
  simp [map_div₀, map_mul, map_pow, map_sub, map_ofNat]

theorem j_invariant_depends_only_on_lattice (L L' : PeriodPair) (h : L.lattice = L'.lattice) : abc_analytic_foundation.P.j_invariant_from_period_pair L = abc_analytic_foundation.P.j_invariant_from_period_pair L' := by
  obtain ⟨a, b⟩ := abc_analytic_foundation.J.weierstrass_p_lattice_equality.g_eq_of_range_eq L L' h
  unfold abc_analytic_foundation.P.j_invariant_from_period_pair
  rw [a, b]

theorem j_invariant_of_standard_lattice (a b : ℂ) (h : 0 < (b / a).im) :
    abc_analytic_foundation.P.j_invariant_from_period_pair (elliptic_torsion_conjecture.weierstrass_period_bounds.eisenstein_series_modular_parametrization.mk_period_pair_of_upper_half_plane a b h) = upper_half_part (b / a) :=
  abc_analytic_foundation.J.j_invariant_lattice_correspondence_alt.1 _ h

theorem map_nat_scalar_mul (l : ℂ) (L : PeriodPair) (hc : elliptic_torsion_conjecture.weierstrass_period_bounds.shifted_weierstrass_polynomial L (elliptic_torsion_conjecture.a_le_t_minus_invR_times_J_t_eq_one l) = elliptic_torsion_conjecture.f l) (z : ℂ)
    (k : ℕ) : (k : ℂ) * z ∈ L.lattice ↔ k • period_pair_point L l z = 0 := by
  obtain ⟨height_sum_bound_root_of_unity_height, existence_of_differentiable_determinant_function, -⟩ := elliptic_torsion_conjecture.weierstrass_period_bounds.period_pair_lattice_structure.weierstrass_sigma_additive_surjective l L hc
  have e : period_pair_point L l ((k : ℂ) * z) = k • period_pair_point L l z := by
    have := map_nsmul (elliptic_torsion_conjecture.weierstrass_period_bounds.period_pair_lattice_structure.wp_add_monoid_hom l L height_sum_bound_root_of_unity_height) k z
    rw [nsmul_eq_mul] at this
    exact this
  rw [← e]
  exact (existence_of_differentiable_determinant_function _).symm

theorem frame_nonzero (L : PeriodPair) (h : 0 < (L.ω₂ / L.ω₁).im) : L.ω₁ ≠ 0 := by
  intro h0
  rw [h0, div_zero, Complex.zero_im] at h
  exact lt_irrefl _ h

theorem minimal_lattice_point_j_invariant_hecke_relation (l : ℂ) (primrec_family_exists L'' : PeriodPair) (hc : elliptic_torsion_conjecture.weierstrass_period_bounds.shifted_weierstrass_polynomial primrec_family_exists (elliptic_torsion_conjecture.a_le_t_minus_invR_times_J_t_eq_one l) = elliptic_torsion_conjecture.f l)
    (h_main_bound_3 : elliptic_torsion_conjecture.weierstrass_period_bounds.hermite_reduction_conditions primrec_family_exists) (w : ℂ) (hA : lattice_congruence_mod primrec_family_exists L'' w) (N : ℕ) (hN : 0 < N)
    (h_beta_nat_multiple : (N : ℂ) * w ∈ primrec_family_exists.lattice) (exists_orthogonal_nilpotent_element : ∀ k : ℕ, 0 < k → (k : ℂ) * w ∈ primrec_family_exists.lattice → N ≤ k) :
    j_related_by_hecke N (abc_analytic_foundation.P.j_invariant_from_period_pair primrec_family_exists) (abc_analytic_foundation.P.j_invariant_from_period_pair L'') := by
  obtain ⟨P, hP, h_period_bound⟩ := elliptic_torsion_conjecture.weierstrass_period_bounds.normalized_lattice_existence_theorem L''
  have hsub : primrec_family_exists.lattice ≤ P.lattice := by
    rw [hP]
    intro z hz
    exact (hA z).2 ⟨0, by simpa using hz⟩
  obtain ⟨m0, n0, e0⟩ := PeriodPair.mem_lattice.mp (hsub (PeriodPair.mem_lattice.mpr ⟨1, 0, by simp⟩ : primrec_family_exists.ω₁ ∈ primrec_family_exists.lattice))
  obtain ⟨m1, n1, e1⟩ := PeriodPair.mem_lattice.mp (hsub (PeriodPair.mem_lattice.mpr ⟨0, 1, by simp⟩ : primrec_family_exists.ω₂ ∈ primrec_family_exists.lattice))
  set M : Matrix (Fin 2) (Fin 2) ℤ := !![m0, n0; m1, n1] with matrix_def_proof
  have h0 : primrec_family_exists.ω₁ = (M 0 0 : ℂ) * P.ω₁ + (M 0 1 : ℂ) * P.ω₂ := by simpa [M] using e0.symm
  have h1 : primrec_family_exists.ω₂ = (M 1 0 : ℂ) * P.ω₁ + (M 1 1 : ℂ) * P.ω₂ := by simpa [M] using e1.symm
  have add_order_eq_n_2 := elliptic_torsion_conjecture.weierstrass_period_bounds.universe_satisfies_determinant_period_ratio l primrec_family_exists P M hc h0 h1
  have h_zero_locus_prop : elliptic_torsion_conjecture.weierstrass_period_bounds.U.point_subgroup_from_lattice primrec_family_exists P (elliptic_torsion_conjecture.a_le_t_minus_invR_times_J_t_eq_one l) (elliptic_torsion_conjecture.augmented_label l) = elliptic_torsion_conjecture.weierstrass_period_bounds.U.point_subgroup_from_lattice primrec_family_exists L'' (elliptic_torsion_conjecture.a_le_t_minus_invR_times_J_t_eq_one l) (elliptic_torsion_conjecture.augmented_label l) := by
    simp only [elliptic_torsion_conjecture.weierstrass_period_bounds.U.point_subgroup_from_lattice, hP]
  rw [h_zero_locus_prop, kernel_is_zmultiples l primrec_family_exists L'' hc w hA, elliptic_torsion_conjecture.to_fin_conversion, Nat.card_zmultiples] at add_order_eq_n_2
  have hao : addOrderOf (period_pair_point primrec_family_exists l w) = N := by
    refine (addOrderOf_eq_iff hN).2 ⟨(map_nat_scalar_mul l primrec_family_exists hc w N).1 h_beta_nat_multiple, fun m hm hm0 h => ?_⟩
    exact absurd (exists_orthogonal_nilpotent_element m hm0 ((map_nat_scalar_mul l primrec_family_exists hc w m).2 h)) (not_le.2 hm)
  rw [hao] at add_order_eq_n_2
  have hwP : w ∈ P.lattice := by
    rw [hP]
    exact (hA w).2 ⟨1, by simp⟩
  have hprim := elliptic_torsion_conjecture.weierstrass_period_bounds.primitive_period_matrix_property primrec_family_exists P M h0 h1 ⟨w, hwP, fun k hk h_nk_plus_k_bound => add_order_eq_n_2 ▸ exists_orthogonal_nilpotent_element k hk h_nk_plus_k_bound⟩
  have hP1 := frame_nonzero P h_period_bound.1
  have complexification_tensor_lift_2 := frame_nonzero primrec_family_exists h_main_bound_3.1
  set z := primrec_family_exists.ω₂ / primrec_family_exists.ω₁ with z_def
  set z' := P.ω₂ / P.ω₁ with hz_def
  have hz : z * primrec_family_exists.ω₁ = primrec_family_exists.ω₂ := div_mul_cancel₀ _ complexification_tensor_lift_2
  have hz' : z' * P.ω₁ = P.ω₂ := div_mul_cancel₀ _ hP1
  have key : z * ((m0 : ℂ) + n0 * z') = m1 + n1 * z' := by
    apply mul_left_cancel₀ hP1
    linear_combination hz + z * e0 - e1 + (z * n0 - n1) * hz'
  have hasFDeriv_re_of_hasDerivAt := congrArg Complex.re key
  have hasFDeriv_im_of_hasDerivAt := congrArg Complex.im key
  simp only [Complex.mul_re, Complex.mul_im, Complex.add_re, Complex.add_im, Complex.intCast_re,
    Complex.intCast_im] at hasFDeriv_re_of_hasDerivAt hasFDeriv_im_of_hasDerivAt
  have det_diag_product : M.det = m0 * n1 - n0 * m1 := by simp [M, Matrix.det_fin_two_of]
  have hS : ((m0 * n1 - n0 * m1 : ℤ) : ℝ) * z'.im =
      z.im * (((m0 : ℝ) + n0 * z'.re) ^ 2 + (n0 * z'.im) ^ 2) := by
    push_cast
    linear_combination (-((m0 : ℝ) + n0 * z'.re)) * hasFDeriv_im_of_hasDerivAt + ((n0 : ℝ) * z'.im) * hasFDeriv_re_of_hasDerivAt
  have hpos : 0 < M.det := by
    have kernel_nonzero : M.det ≠ 0 := by
      intro h
      rw [h] at add_order_eq_n_2
      simp at add_order_eq_n_2
      omega
    have ratio_le_sum_cross : 0 < z'.im := h_period_bound.1
    have hb : 0 < z.im := h_main_bound_3.1
    have hnn : (0 : ℝ) ≤ ((m0 * n1 - n0 * m1 : ℤ) : ℝ) := by
      by_contra hlt
      push Not at hlt
      have : ((m0 * n1 - n0 * m1 : ℤ) : ℝ) * z'.im < 0 := mul_neg_of_neg_of_pos hlt ratio_le_sum_cross
      rw [hS] at this
      have : 0 ≤ z.im * (((m0 : ℝ) + n0 * z'.re) ^ 2 + (n0 * z'.im) ^ 2) := by positivity
      linarith
    rw [det_diag_product] at kernel_nonzero ⊢
    have : (0 : ℤ) ≤ m0 * n1 - n0 * m1 := by exact_mod_cast hnn
    omega
  set g : Matrix (Fin 2) (Fin 2) ℤ := !![n1, m1; n0, m0] with g_def_2
  have h_det_eq_7 : g.det = M.det := by
    rw [det_diag_product]
    simp [g, Matrix.det_fin_two_of]
    ring
  have h_integral : mobius_fixed_point g z' z := by
    refine ⟨h_det_eq_7 ▸ hpos, ?_⟩
    exact (by linear_combination (-1 : ℂ) * key :
      ((n1 : ℤ) : ℂ) * z' + ((m1 : ℤ) : ℂ) = z * (((n0 : ℤ) : ℂ) * z' + ((m0 : ℤ) : ℂ)))
  have hR := abc_analytic_foundation.J.smith_normal_form_main_result_b g z' z h_period_bound.1 h_integral
  have hcont : abc_analytic_foundation.J.matrix_content g = 1 := by
    apply hprim
    have dA : ((abc_analytic_foundation.J.matrix_content g : ℕ) : ℤ) ∣ (((g 0 0).gcd (g 0 1) : ℕ) : ℤ) := Int.gcd_dvd_left _ _
    have d_a_param : ((abc_analytic_foundation.J.matrix_content g : ℕ) : ℤ) ∣ (((g 1 0).gcd (g 1 1) : ℕ) : ℤ) := Int.gcd_dvd_right _ _
    have h_gcd_dvd := dA.trans (Int.gcd_dvd_left (g 0 0) (g 0 1))
    have h_gcd_dvd_2 := dA.trans (Int.gcd_dvd_right (g 0 0) (g 0 1))
    have h_ackermann_bound_2 := d_a_param.trans (Int.gcd_dvd_left (g 1 0) (g 1 1))
    have a_pow_le_a_pow := d_a_param.trans (Int.gcd_dvd_right (g 1 0) (g 1 1))
    intro i j
    fin_cases i <;> fin_cases j
    · exact a_pow_le_a_pow
    · exact h_ackermann_bound_2
    · exact h_gcd_dvd_2
    · exact h_gcd_dvd
  have hN' : (g.det / ((abc_analytic_foundation.J.matrix_content g : ℕ) : ℤ) ^ 2).toNat = N := by
    rw [hcont, h_det_eq_7]
    simp only [Nat.cast_one, one_pow, Int.ediv_one]
    omega
  rw [hN'] at hR
  rw [abc_analytic_foundation.J.j_invariant_lattice_correspondence_alt.1 primrec_family_exists h_main_bound_3.1, ← j_invariant_depends_only_on_lattice P L'' hP, abc_analytic_foundation.J.j_invariant_lattice_correspondence_alt.1 P h_period_bound.1]
  exact abc_analytic_foundation.J.smith_normal_form_main_result_e _ _ _ hR

theorem theorem_a_implies_bounded_separating_polynomial (hTR : abc_analytic_foundation.G.galois_equivariance_g2_g3) : abc_analytic_foundation.G.refinement_with_imaginary_split := by
  rintro σ N x y ⟨τ, τ', hτ', rfl, rfl⟩
  have hN : 0 < N := by
    rcases Nat.eq_zero_or_pos N with h | h
    · exfalso
      have h1 := τ'.im_pos
      rw [← UpperHalfPlane.coe_im, hτ', h] at h1
      simp at h1
    · exact h
  have h_n_ne_zero : (N : ℂ) ≠ 0 := by exact_mod_cast hN.ne'
  obtain ⟨l, h_last_bound_2, l_ne_one, hlj⟩ := c4_cubed_over_delta_surjective (j_invariant_abc_analytic_foundation τ)
  obtain ⟨L, -, hc⟩ := elliptic_torsion_conjecture.weierstrass_period_bounds.u_modular_parametrization_property_theorem l h_last_bound_2 l_ne_one
  have hτ : 0 < ((τ : ℂ) / 1).im := by simpa using τ.im_pos
  have hj0 : abc_analytic_foundation.P.j_invariant_from_period_pair (elliptic_torsion_conjecture.weierstrass_period_bounds.eisenstein_series_modular_parametrization.mk_period_pair_of_upper_half_plane 1 τ hτ) = j_invariant_abc_analytic_foundation τ := by
    rw [j_invariant_of_standard_lattice, div_one, abc_analytic_foundation.j_invariant_coeq]
  have h_s_lt_j_plus_l : abc_analytic_foundation.P.j_invariant_from_period_pair L = j_invariant_abc_analytic_foundation τ := (abc_analytic_foundation.J.j_invariant_lattice_correspondence_alt.2.1 L l hc).trans hlj
  obtain ⟨s, hs, h_decomposition_2⟩ := abc_analytic_foundation.J.j_invariant_lattice_correspondence_alt.2.2 _ L (hj0.trans h_s_lt_j_plus_l.symm)
  have vec_mem_adjoin_range : ∀ z : ℂ, z ∈ L.lattice ↔ ∃ m n : ℤ, s * ((m : ℂ) + n * τ) = z := by
    intro z
    have e : z ∈ (L.lattice : Set ℂ) ↔
        z ∈ (fun u => s * u) '' ((elliptic_torsion_conjecture.weierstrass_period_bounds.eisenstein_series_modular_parametrization.mk_period_pair_of_upper_half_plane 1 τ hτ).lattice : Set ℂ) := by
      rw [h_decomposition_2]
    rw [SetLike.mem_coe] at e
    rw [e]
    constructor
    · rintro ⟨u, hu, rfl⟩
      obtain ⟨m, n, rfl⟩ := PeriodPair.mem_lattice.mp hu
      exact ⟨m, n, by change s * ((m : ℂ) + n * τ) = s * ((m : ℂ) * 1 + n * τ); ring⟩
    · rintro ⟨m, n, rfl⟩
      exact ⟨_, PeriodPair.mem_lattice.mpr ⟨m, n, rfl⟩,
        by change s * ((m : ℂ) * 1 + n * τ) = s * ((m : ℂ) + n * τ); ring⟩
  have hsN : (N : ℂ) * (s / N) = s := mul_div_cancel₀ s h_n_ne_zero
  have h_beta_nat_multiple : (N : ℂ) * (s / N) ∈ L.lattice := (vec_mem_adjoin_range _).2 ⟨1, 0, by rw [hsN]; simp⟩
  have exists_orthogonal_nilpotent_element : ∀ k : ℕ, 0 < k → (k : ℂ) * (s / N) ∈ L.lattice → N ≤ k := by
    intro k hk h_nk_plus_k_bound
    obtain ⟨m, n, e⟩ := (vec_mem_adjoin_range _).1 h_nk_plus_k_bound
    have e1 : s * ((N : ℂ) * ((m : ℂ) + n * τ) - k) = 0 := by
      linear_combination (N : ℂ) * e + (k : ℂ) * hsN
    have e2 : (N : ℂ) * ((m : ℂ) + n * τ) - k = 0 := (mul_eq_zero.mp e1).resolve_left hs
    have phi_preserves_sum_condition : (((N : ℤ) * n : ℤ) : ℂ) * (τ : ℂ) + (((N : ℤ) * m - k : ℤ) : ℂ) = 0 := by
      push_cast
      linear_combination e2
    obtain ⟨-, h2⟩ := abc_analytic_foundation.J.weierstrass_p_lattice_equality.period_pair_integer_independence τ phi_preserves_sum_condition
    have hk' : (k : ℤ) = N * m := by linarith
    have theta_nonvanishing : (0 : ℤ) < N := by exact_mod_cast hN
    have h_k_lt_z : (0 : ℤ) < k := by exact_mod_cast hk
    have hm : 1 ≤ m := by
      by_contra hm
      push Not at hm
      nlinarith
    have : (N : ℤ) ≤ k := by nlinarith
    exact_mod_cast this
  obtain ⟨L', hL'⟩ := elliptic_torsion_conjecture.weierstrass_period_bounds.division_algebra_existence_2.lattice_extension_by_element L (s / N) N hN h_beta_nat_multiple
  have hq : s * (τ : ℂ) / (s / N) = (τ' : ℂ) := by
    rw [hτ']
    field_simp
  have hQ : 0 < (s * (τ : ℂ) / (s / N)).im := by
    rw [hq]
    exact τ'.im_pos
  have lattice_eq_2 : (elliptic_torsion_conjecture.weierstrass_period_bounds.eisenstein_series_modular_parametrization.mk_period_pair_of_upper_half_plane (s / N) (s * τ) hQ).lattice = L'.lattice := by
    ext z
    rw [PeriodPair.mem_lattice, hL']
    constructor
    · rintro ⟨a, b, rfl⟩
      refine ⟨a, (vec_mem_adjoin_range _).2 ⟨0, b, ?_⟩⟩
      change s * (((0 : ℤ) : ℂ) + b * τ) = (a : ℂ) * (s / N) + b * (s * τ) - a * (s / N)
      push_cast
      ring
    · rintro ⟨k, hk⟩
      obtain ⟨m, n, e⟩ := (vec_mem_adjoin_range _).1 hk
      refine ⟨k + N * m, n, ?_⟩
      change ((k + N * m : ℤ) : ℂ) * (s / N) + n * (s * τ) = z
      push_cast
      linear_combination e + (m : ℂ) * hsN
  have h_j_invariant_eq_2 : abc_analytic_foundation.P.j_invariant_from_period_pair L' = j_invariant_abc_analytic_foundation τ' := by
    rw [← j_invariant_depends_only_on_lattice _ _ lattice_eq_2, j_invariant_of_standard_lattice, hq, abc_analytic_foundation.j_invariant_coeq]
  have h_sigma_exists_2 : σ l ≠ 0 := (map_ne_zero σ).mpr h_last_bound_2
  have hσ1 : σ l ≠ 1 := fun h => l_ne_one (σ.injective (h.trans σ.map_one.symm))
  obtain ⟨primrec_family_exists, term_pifnlt, hcs⟩ := elliptic_torsion_conjecture.weierstrass_period_bounds.u_modular_parametrization_property_theorem (σ l) h_sigma_exists_2 hσ1
  obtain ⟨-, -, hsurj⟩ := elliptic_torsion_conjecture.weierstrass_period_bounds.period_pair_lattice_structure.weierstrass_sigma_additive_surjective (σ l) primrec_family_exists hcs
  obtain ⟨w'', hw''⟩ := hsurj (eval_map_C_id σ l (period_pair_point L l (s / N)))
  have key : ∀ k : ℕ, (k : ℂ) * w'' ∈ primrec_family_exists.lattice ↔ (k : ℂ) * (s / N) ∈ L.lattice := by
    intro k
    rw [map_nat_scalar_mul (σ l) primrec_family_exists hcs, map_nat_scalar_mul l L hc]
    change k • elliptic_torsion_conjecture.weierstrass_period_bounds.U.weierstrass_parametrization_point primrec_family_exists (elliptic_torsion_conjecture.a_le_t_minus_invR_times_J_t_eq_one (σ l)) (elliptic_torsion_conjecture.augmented_label (σ l)) w'' = 0 ↔ _
    rw [hw'', ← map_nsmul, map_eq_zero_iff _ (ring_hom_point_map_injective σ l)]
  obtain ⟨L'', h_lattice_ext⟩ := elliptic_torsion_conjecture.weierstrass_period_bounds.division_algebra_existence_2.lattice_extension_by_element primrec_family_exists w'' N hN ((key N).2 h_beta_nat_multiple)
  obtain ⟨h2, h3⟩ := hTR σ l L primrec_family_exists hc hcs (s / N) N hN h_beta_nat_multiple L' hL' w'' hw'' L'' h_lattice_ext
  have hR := minimal_lattice_point_j_invariant_hecke_relation (σ l) primrec_family_exists L'' hcs term_pifnlt w'' h_lattice_ext N hN ((key N).2 h_beta_nat_multiple)
    (fun k hk h_nk_plus_k_bound => exists_orthogonal_nilpotent_element k hk ((key k).1 h_nk_plus_k_bound))
  rwa [j_invariant_respects_galois_on_invariants σ L' L'' h2 h3, h_j_invariant_eq_2, abc_analytic_foundation.J.j_invariant_lattice_correspondence_alt.2.1 primrec_family_exists (σ l) hcs, j_invariant_cubed_over_disc_galois, hlj] at hR

end

end abc_analytic_foundation.G.formally_etale_derivation_extension

namespace abc_analytic_foundation.G

theorem bounded_separating_polynomial_bound : refinement_with_imaginary_split := formally_etale_derivation_extension.theorem_a_implies_bounded_separating_polynomial divisor_count_is_subpolynomial

end abc_analytic_foundation.G
