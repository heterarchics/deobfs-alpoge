import Mathlib
import Proofs.cm_elliptic_torsion
import Proofs.weierstrass_j_invariant_lattice

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace abc_analytic_foundation.G.iterated_derivation_exponential

noncomputable section

open elliptic_torsion_conjecture.weierstrass_period_bounds.U in
theorem lattice_closed_under_int_mul (L : PeriodPair) (k : ℤ) {z : ℂ} (hz : z ∈ L.lattice) :
    (k : ℂ) * z ∈ L.lattice := by
  have := L.lattice.smul_mem k hz
  rwa [zsmul_eq_mul] at this

theorem basis_coord_zero (L : PeriodPair) (m n : ℤ) (h : (m : ℂ) * L.ω₁ + (n : ℂ) * L.ω₂ = 0) :
    m = 0 ∧ n = 0 := by
  have hi := LinearIndependent.pair_iff.mp L.indep (m : ℝ) (n : ℝ) (by
    simp only [Complex.real_smul, Complex.ofReal_intCast]; exact h)
  exact ⟨by exact_mod_cast hi.1, by exact_mod_cast hi.2⟩

theorem lattice_div_implies_divisibility (L : PeriodPair) (p : ℕ) (hp : 0 < p) (x y : ℤ)
    (h : ((x : ℂ) * L.ω₁ + (y : ℂ) * L.ω₂) / p ∈ L.lattice) : (p : ℤ) ∣ x ∧ (p : ℤ) ∣ y := by
  obtain ⟨c, e, he⟩ := PeriodPair.mem_lattice.mp h
  have hp0 : (p : ℂ) ≠ 0 := by exact_mod_cast hp.ne'
  have h2 : ((x - p * c : ℤ) : ℂ) * L.ω₁ + ((y - p * e : ℤ) : ℂ) * L.ω₂ = 0 := by
    rw [eq_div_iff hp0] at he
    push_cast
    linear_combination -he
  obtain ⟨h3, h4⟩ := basis_coord_zero L _ _ h2
  exact ⟨⟨c, by linarith⟩, ⟨e, by linarith⟩⟩

theorem no_prime_lattice_containment (L M : PeriodPair) (v : ℂ) (hM : abc_analytic_foundation.G.lattice_congruence_mod L M v) (p : ℕ) (hp : p.Prime)
    (hsub : ∀ z ∈ L.lattice, z / p ∈ M.lattice) : False := by
  have hp0 := hp.pos
  obtain ⟨a, ha⟩ := (hM _).1 (hsub _ L.ω₁_mem_lattice)
  obtain ⟨b, hb⟩ := (hM _).1 (hsub _ L.ω₂_mem_lattice)
  have hp1 : ¬ (p : ℤ) ∣ 1 := by
    intro h; have := Int.eq_one_of_dvd_one (by positivity) h; norm_cast at this; exact hp.one_lt.ne' this
  by_cases hab : a = 0 ∧ b = 0
  · obtain ⟨rfl, rfl⟩ := hab
    have : (((1 : ℤ) : ℂ) * L.ω₁ + ((0 : ℤ) : ℂ) * L.ω₂) / p ∈ L.lattice := by
      simpa using ha
    exact hp1 (lattice_div_implies_divisibility L p hp0 1 0 this).1
  have hg : 0 < Int.gcd a b := Int.gcd_pos_iff.mpr (by tauto)
  set g : ℤ := (Int.gcd a b : ℤ) with g_def_2
  have hga : a = g * (a / g) := (Int.mul_ediv_cancel' (Int.gcd_dvd_left a b)).symm
  have hgb : b = g * (b / g) := (Int.mul_ediv_cancel' (Int.gcd_dvd_right a b)).symm
  have hcop : Int.gcd (a / g) (b / g) = 1 := Int.gcd_div_gcd_div_gcd hg
  set a0 := a / g
  set index_three := b / g
  have hz := L.lattice.sub_mem (lattice_closed_under_int_mul L index_three ha) (lattice_closed_under_int_mul L a0 hb)
  have hz' : ((index_three : ℂ) * L.ω₁ + ((-a0 : ℤ) : ℂ) * L.ω₂) / p ∈ L.lattice := by
    have e : (index_three : ℂ) * (L.ω₁ / p - (a : ℂ) * v) - (a0 : ℂ) * (L.ω₂ / p - (b : ℂ) * v) =
        ((index_three : ℂ) * L.ω₁ + ((-a0 : ℤ) : ℂ) * L.ω₂) / p := by
      rw [hga, hgb]; push_cast; ring
    rw [← e]; exact hz
  obtain ⟨h1, h2⟩ := lattice_div_implies_divisibility L p hp0 _ _ hz'
  have h3 := Int.dvd_gcd (dvd_neg.mp h2) h1
  rw [hcop] at h3
  exact hp1 (by exact_mod_cast h3)

theorem map_congr_point_eq (L : PeriodPair) (m l : ℂ) (h : m = l) (z : ℂ) :
    cast (congrArg (fun m : ℂ => (elliptic_torsion_conjecture.augmented_label m).toAffine.Point) h) (abc_analytic_foundation.G.period_pair_point L m z) =
      abc_analytic_foundation.G.period_pair_point L l z := by
  subst h; rfl

theorem map_int_scalar_mul (l : ℂ) (L : PeriodPair) (shifted_poly_eq : elliptic_torsion_conjecture.weierstrass_period_bounds.shifted_weierstrass_polynomial L (elliptic_torsion_conjecture.a_le_t_minus_invR_times_J_t_eq_one l) = elliptic_torsion_conjecture.f l) (k : ℤ)
    (z : ℂ) : abc_analytic_foundation.G.period_pair_point L l ((k : ℂ) * z) = k • abc_analytic_foundation.G.period_pair_point L l z := by
  obtain ⟨height_sum_bound_root_of_unity_height, -, -⟩ := elliptic_torsion_conjecture.weierstrass_period_bounds.period_pair_lattice_structure.weierstrass_sigma_additive_surjective l L shifted_poly_eq
  have := map_zsmul (elliptic_torsion_conjecture.weierstrass_period_bounds.period_pair_lattice_structure.wp_add_monoid_hom l L height_sum_bound_root_of_unity_height) k z
  rw [zsmul_eq_mul] at this
  exact this

theorem lattice_containment_implies_unit (L M : PeriodPair) (v : ℂ) (hM : abc_analytic_foundation.G.lattice_congruence_mod L M v) (c : ℤ) (hc : c ≠ 0)
    (hsub : ∀ z ∈ L.lattice, z / c ∈ M.lattice) : c.natAbs = 1 := by
  by_contra kernel_nonzero
  set p := c.natAbs.minFac
  have hp : p.Prime := Nat.minFac_prime kernel_nonzero
  obtain ⟨q, hq⟩ := Nat.minFac_dvd c.natAbs
  refine no_prime_lattice_containment L M v hM p hp fun z hz => ?_
  obtain ⟨k, hk⟩ : ∃ k : ℤ, (c : ℂ) = (k : ℂ) * p := by
    rcases Int.natAbs_eq c with h | h
    · exact ⟨q, by rw [h, hq]; push_cast; ring⟩
    · exact ⟨-q, by rw [h, hq]; push_cast; ring⟩
  have hc' : (c : ℂ) ≠ 0 := by exact_mod_cast hc
  have transition_matrix_existence : (k : ℂ) ≠ 0 := by rintro h; rw [h, zero_mul] at hk; exact hc' hk
  have hp0 : (p : ℂ) ≠ 0 := by exact_mod_cast hp.pos.ne'
  have e2 : z / p = (k : ℂ) * (z / c) := by
    rw [hk]; field_simp
  rw [e2]
  exact lattice_closed_under_int_mul M _ (hsub z hz)

theorem galois_torsion_lattice_from_divisor_count (h_intro_5 : abc_analytic_foundation.G.galois_equivariance_g2_g3) : abc_analytic_foundation.G.galois_torsion_lattice_condition := by
  intro F l hl L shifted_poly_eq h_lattice_mult_int w N hN h_beta_nat_multiple L' hL' h_remaining_7 σ hF
  have hs : σ l = l := hF l hl
  have h_shifted_eq : elliptic_torsion_conjecture.weierstrass_period_bounds.shifted_weierstrass_polynomial L (elliptic_torsion_conjecture.a_le_t_minus_invR_times_J_t_eq_one (σ l)) = elliptic_torsion_conjecture.f (σ l) := by rw [hs]; exact shifted_poly_eq
  obtain ⟨-, existence_of_differentiable_determinant_function, -⟩ := elliptic_torsion_conjecture.weierstrass_period_bounds.period_pair_lattice_structure.weierstrass_sigma_additive_surjective l L shifted_poly_eq
  obtain ⟨-, h_sigma_additive, h_sigma_surj⟩ := elliptic_torsion_conjecture.weierstrass_period_bounds.period_pair_lattice_structure.weierstrass_sigma_additive_surjective (σ l) L h_shifted_eq
  set P := abc_analytic_foundation.G.period_pair_point L l w with h_p_def_4
  obtain ⟨w'', hw''⟩ : ∃ w'', abc_analytic_foundation.G.period_pair_point L (σ l) w'' = abc_analytic_foundation.G.eval_map_C_id σ l P := h_sigma_surj _
  have scalar_point_eq_zero : (N : ℤ) • P = 0 := by
    rw [h_p_def_4, ← map_int_scalar_mul l L shifted_poly_eq]
    exact (existence_of_differentiable_determinant_function _).2 (by exact_mod_cast h_beta_nat_multiple)
  have h_lattice_mem : (N : ℂ) * w'' ∈ L.lattice := by
    have e := map_int_scalar_mul (σ l) L h_shifted_eq N w''
    rw [hw'', ← map_zsmul, scalar_point_eq_zero, map_zero] at e
    exact_mod_cast (h_sigma_additive _).1 e
  obtain ⟨L'', h_lattice_ext⟩ := elliptic_torsion_conjecture.weierstrass_period_bounds.division_algebra_existence_2.lattice_extension_by_element L w'' N hN h_lattice_mem
  obtain ⟨hg2, hg3⟩ := h_intro_5 σ l L L shifted_poly_eq h_shifted_eq w N hN h_beta_nat_multiple L' hL' w'' hw'' L'' h_lattice_ext
  have hj : abc_analytic_foundation.P.j_invariant_from_period_pair L'' = abc_analytic_foundation.P.j_invariant_from_period_pair L' := by
    have : abc_analytic_foundation.P.j_invariant_from_period_pair L'' = σ (abc_analytic_foundation.P.j_invariant_from_period_pair L') := by
      unfold abc_analytic_foundation.P.j_invariant_from_period_pair; rw [hg2, hg3]; simp [map_div₀, map_sub, map_mul, map_pow, map_ofNat]
    rw [this, hF _ h_remaining_7]
  obtain ⟨s, hs0, hsL⟩ := abc_analytic_foundation.J.j_invariant_lattice_correspondence_alt.2.2 L' L'' hj.symm
  have hmem : ∀ z, z ∈ L''.lattice ↔ ∃ z' ∈ L'.lattice, s * z' = z := by
    intro z
    have := congrArg (fun S : Set ℂ => z ∈ S) hsL
    simpa using this
  have existence_n_tau : ∀ z ∈ L.lattice, z ∈ L'.lattice := fun z hz => (hL' z).2 ⟨0, by simpa using hz⟩
  have h_lattice_subset : ∀ z ∈ L.lattice, z ∈ L''.lattice := fun z hz => (h_lattice_ext z).2 ⟨0, by simpa using hz⟩
  have h_lattice_closed : ∀ z ∈ L''.lattice, (N : ℂ) * z ∈ L.lattice := by
    intro z hz
    obtain ⟨k, hk⟩ := (h_lattice_ext z).1 hz
    have e : (N : ℂ) * z = ((N : ℤ) : ℂ) * (z - k * w'') + (k : ℂ) * ((N : ℂ) * w'') := by
      push_cast; ring
    rw [e]
    exact L.lattice.add_mem (lattice_closed_under_int_mul L _ hk) (lattice_closed_under_int_mul L _ h_lattice_mem)
  obtain ⟨n, hn⟩ := h_lattice_mult_int ((N : ℂ) * s) (fun z hz => by
    rw [mul_assoc]
    exact h_lattice_closed _ ((hmem _).2 ⟨z, existence_n_tau z hz, rfl⟩))
  have valuation_bound_submodule : (N : ℂ) ≠ 0 := by exact_mod_cast hN.ne'
  have quadratic_form_real_part_nonnegativity : n ≠ 0 := by
    rintro rfl; rw [Int.cast_zero] at hn; exact hs0 ((mul_eq_zero.mp hn).resolve_left valuation_bound_submodule)
  have hg : 0 < Int.gcd n N := Int.gcd_pos_iff.mpr (Or.inl quadratic_form_real_part_nonnegativity)
  set g : ℤ := (Int.gcd n N : ℤ)
  have hga : n = g * (n / g) := (Int.mul_ediv_cancel' (Int.gcd_dvd_left n N)).symm
  have hgb : (N : ℤ) = g * ((N : ℤ) / g) := (Int.mul_ediv_cancel' (Int.gcd_dvd_right n N)).symm
  have hcop : Int.gcd (n / g) ((N : ℤ) / g) = 1 := Int.gcd_div_gcd_div_gcd hg
  set a := n / g
  set b := (N : ℤ) / g
  obtain ⟨u, v, huv⟩ := Int.isCoprime_iff_gcd_eq_one.mpr hcop
  have h_cond : g ≠ 0 := Int.natCast_ne_zero.mpr hg.ne'
  have hg0 : (g : ℂ) ≠ 0 := by exact_mod_cast h_cond
  have ha0 : a ≠ 0 := by rintro h; rw [h, mul_zero] at hga; exact quadratic_form_real_part_nonnegativity hga
  have corollary_Q : b ≠ 0 := by rintro h; rw [h, mul_zero] at hgb; exact hN.ne' (by exact_mod_cast hgb)
  have a_ne_zero_2 : (a : ℂ) ≠ 0 := by exact_mod_cast ha0
  have b_zero_eq : (b : ℂ) ≠ 0 := by exact_mod_cast corollary_Q
  have hsab : s = (a : ℂ) / b := by
    have e1 : (N : ℂ) * s = (g : ℂ) * a := by rw [hn]; exact_mod_cast hga
    have e2 : (N : ℂ) = (g : ℂ) * b := by exact_mod_cast hgb
    rw [e2, mul_assoc] at e1
    have phi_preserves_sum_condition := mul_left_cancel₀ hg0 e1
    rw [eq_div_iff b_zero_eq]
    linear_combination phi_preserves_sum_condition
  have huv' : (u : ℂ) * a + (v : ℂ) * b = 1 := by exact_mod_cast huv
  have hA : (a.natAbs) = 1 := by
    refine lattice_containment_implies_unit L L' w hL' a ha0 fun z hz => ?_
    obtain ⟨z', hz', z_decomposition⟩ := (hmem z).1 (h_lattice_subset z hz)
    have hz2 : z = (a : ℂ) * z' / b := by rw [← z_decomposition, hsab]; ring
    have h1 : (a : ℂ) * z' / b / a = z' / b := by field_simp
    have e : z / a = (u : ℂ) * z + (v : ℂ) * z' := by
      calc z / a = z' / b := by rw [hz2, h1]
        _ = z' / b * ((u : ℂ) * a + (v : ℂ) * b) := by rw [huv', mul_one]
        _ = (u : ℂ) * ((a : ℂ) * z' / b) + (v : ℂ) * z' := by
          rw [mul_add]; congr 1
          · ring
          · field_simp
        _ = (u : ℂ) * z + (v : ℂ) * z' := by rw [← hz2]
    rw [e]
    exact L'.lattice.add_mem (lattice_closed_under_int_mul L' u (existence_n_tau z hz)) (lattice_closed_under_int_mul L' v hz')
  have hB : (b.natAbs) = 1 := by
    refine lattice_containment_implies_unit L L'' w'' h_lattice_ext b corollary_Q fun z hz => ?_
    have log_height_upper_bound_height_bounds_and_monotonicity : s * z ∈ L''.lattice := (hmem _).2 ⟨z, existence_n_tau z hz, rfl⟩
    have e : z / b = (v : ℂ) * z + (u : ℂ) * (s * z) := by
      calc z / b = z / b * ((u : ℂ) * a + (v : ℂ) * b) := by rw [huv', mul_one]
        _ = (v : ℂ) * z + (u : ℂ) * (s * z) := by
          rw [hsab, mul_add, add_comm]; congr 1
          · field_simp
          · ring
    rw [e]
    exact L''.lattice.add_mem (lattice_closed_under_int_mul L'' v (h_lattice_subset z hz)) (lattice_closed_under_int_mul L'' u log_height_upper_bound_height_bounds_and_monotonicity)
  have h_mem_lattice : w'' ∈ L''.lattice := (h_lattice_ext w'').2 ⟨1, by simp⟩
  obtain ⟨z', hz', z_decomposition⟩ := (hmem _).1 h_mem_lattice
  have h_mem_lattice_3 : w'' ∈ L'.lattice := by
    have hs1 : s = 1 ∨ s = -1 := by
      rw [hsab]
      rcases Int.natAbs_eq_iff.mp hA with h1 | h1 <;> rcases Int.natAbs_eq_iff.mp hB with h2 | h2 <;>
        simp [h1, h2]
    rcases hs1 with h | h
    · rw [← z_decomposition, h, one_mul]; exact hz'
    · rw [← z_decomposition, h, neg_one_mul]; exact L'.lattice.neg_mem hz'
  obtain ⟨k, hk⟩ := (hL' w'').1 h_mem_lattice_3
  have hfix : abc_analytic_foundation.G.ring_hom_fixed_point_map σ l hs P = abc_analytic_foundation.G.period_pair_point L l w'' := by
    show cast _ (abc_analytic_foundation.G.eval_map_C_id σ l P) = _
    rw [← hw'']
    exact map_congr_point_eq L (σ l) l hs w''
  rw [hfix]
  refine AddSubgroup.mem_zmultiples_iff.mpr ⟨k, ?_⟩
  obtain ⟨height_sum_bound_root_of_unity_height, -, -⟩ := elliptic_torsion_conjecture.weierstrass_period_bounds.period_pair_lattice_structure.weierstrass_sigma_additive_surjective l L shifted_poly_eq
  have e : w'' = (k : ℂ) * w + (w'' - k * w) := by ring
  rw [e]
  show _ = elliptic_torsion_conjecture.weierstrass_period_bounds.U.weierstrass_parametrization_point L (elliptic_torsion_conjecture.a_le_t_minus_invR_times_J_t_eq_one l) (elliptic_torsion_conjecture.augmented_label l) ((k : ℂ) * w + (w'' - k * w))
  rw [height_sum_bound_root_of_unity_height, (existence_of_differentiable_determinant_function _).2 hk, add_zero]
  exact (map_int_scalar_mul l L shifted_poly_eq k w).symm

end

end abc_analytic_foundation.G.iterated_derivation_exponential

namespace abc_analytic_foundation.G

theorem galois_torsion_lattice_from_special_submonoid (h : ideal_dimension_formula) : galois_torsion_lattice_condition := iterated_derivation_exponential.galois_torsion_lattice_from_divisor_count h.1

end abc_analytic_foundation.G
