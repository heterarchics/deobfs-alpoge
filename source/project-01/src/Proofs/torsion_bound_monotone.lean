import Mathlib
import Proofs.cm_elliptic_torsion
import Proofs.elliptic_curve_j_invariant
import Proofs.weierstrass_curve_injectivity
import Proofs.elliptic_curve_lattice
import Proofs.period_lattice_divisibility
import Proofs.j_invariant_elliptic_curve
import Proofs.elliptic_curve_torsion_bound

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace abc_analytic_foundation.G.iterated_derivation_exponential

noncomputable section

theorem monotone_sin_product_in_upper_index {A : ℝ} (hA : 0 ≤ A) (B : ℕ) {m n : ℕ} (h : m ≤ n) :
    (elliptic_torsion_conjecture.power_bound_property A B m : ℝ) ≤ (elliptic_torsion_conjecture.power_bound_property A B n : ℝ) := by
  unfold elliptic_torsion_conjecture.power_bound_property
  have hmn : (6 * (m : ℝ)) ≤ 6 * (n : ℝ) := by
    have : (m : ℝ) ≤ n := by exact_mod_cast h
    linarith
  have h1 : (6 * (m : ℝ)) ^ (B + 4) ≤ (6 * (n : ℝ)) ^ (B + 4) :=
    pow_le_pow_left₀ (by positivity) hmn _
  exact_mod_cast Nat.ceil_mono (mul_le_mul_of_nonneg_left h1 (by positivity))

theorem main_torsion_bound_restated : abc_analytic_foundation.G.field_torsion_bound := by
  intro A B hA hU F hF x y N hx hy h_not_j_invariant_2 hR
  obtain ⟨τ, τ', hτ', rfl, rfl⟩ := hR
  have hN : 0 < N := by
    rcases Nat.eq_zero_or_pos N with h | h
    · exfalso
      have h1 := τ'.im_pos
      rw [← UpperHalfPlane.coe_im, hτ', h] at h1
      simp at h1
    · exact h
  have h_n_ne_zero : (N : ℂ) ≠ 0 := by exact_mod_cast hN.ne'
  obtain ⟨l, h_last_bound_2, l_ne_one, hlj, F', h_witness_67, obtain_remainder, h_field_ext, h_degree_lt⟩ := abc_analytic_foundation.G.j_invariant_field_extension_global F hF (j_invariant_abc_analytic_foundation τ) hx
  obtain ⟨L, -, hc⟩ := elliptic_torsion_conjecture.weierstrass_period_bounds.u_modular_parametrization_property_theorem l h_last_bound_2 l_ne_one
  have hτ : 0 < ((τ : ℂ) / 1).im := by simpa using τ.im_pos
  have hj0 : abc_analytic_foundation.P.j_invariant_from_period_pair (elliptic_torsion_conjecture.weierstrass_period_bounds.eisenstein_series_modular_parametrization.mk_period_pair_of_upper_half_plane 1 τ hτ) = j_invariant_abc_analytic_foundation τ := by
    rw [abc_analytic_foundation.G.formally_etale_derivation_extension.j_invariant_of_standard_lattice, div_one, abc_analytic_foundation.j_invariant_coeq]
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
    rw [← abc_analytic_foundation.G.formally_etale_derivation_extension.j_invariant_depends_only_on_lattice _ _ lattice_eq_2, abc_analytic_foundation.G.formally_etale_derivation_extension.j_invariant_of_standard_lattice, hq, abc_analytic_foundation.j_invariant_coeq]
  have h_lattice_mult_int : ∀ β : ℂ, (∀ z ∈ L.lattice, β * z ∈ L.lattice) → ∃ n : ℤ, β = n := by
    intro β hβ
    by_contra kernel_nonzero
    have hβ' : β ∉ Set.range (Int.cast : ℤ → ℂ) := by
      rintro ⟨n, rfl⟩; exact kernel_nonzero ⟨n, rfl⟩
    exact h_not_j_invariant_2 (h_s_lt_j_plus_l ▸ (abc_analytic_foundation.J.period_pair_scaling_characterization _).2 ⟨L, rfl, β, hβ', hβ⟩)
  have hstab := abc_analytic_foundation.G.iterated_derivation_exponential.galois_torsion_lattice_from_divisor_count abc_analytic_foundation.G.divisor_count_is_subpolynomial F' l obtain_remainder L hc h_lattice_mult_int (s / N) N hN h_beta_nat_multiple L' hL'
    (by rw [h_j_invariant_eq_2]; exact h_witness_67 hy)
  have hao : addOrderOf (period_pair_point L l (s / N)) = N := by
    refine (addOrderOf_eq_iff hN).2 ⟨(abc_analytic_foundation.G.formally_etale_derivation_extension.map_nat_scalar_mul l L hc _ N).1 h_beta_nat_multiple,
      fun m hm hm0 h => ?_⟩
    exact absurd (exists_orthogonal_nilpotent_element m hm0 ((abc_analytic_foundation.G.formally_etale_derivation_extension.map_nat_scalar_mul l L hc _ m).2 h)) (not_le.2 hm)
  set lF : F' := ⟨l, obtain_remainder⟩
  have hst : elliptic_torsion_conjecture.has_galois_stable_order (elliptic_torsion_conjecture.augmented_label lF) N :=
    abc_analytic_foundation.G.deriv_ideal_of_power_series_namespace_K F' h_field_ext lF h_last_bound_2 l_ne_one (period_pair_point L l (s / N)) N hN hao (fun σ hσ => hstab σ hσ)
  have j_eq_x : (elliptic_torsion_conjecture.augmented_label (lF : ℂ)).c₄ ^ 3 / (elliptic_torsion_conjecture.augmented_label (lF : ℂ)).Δ = j_invariant_abc_analytic_foundation τ := hlj
  have hno : cm_lattice_endomorphism_integer (elliptic_torsion_conjecture.augmented_label lF) := abc_analytic_foundation.G.non_cm_implies_integer_lattice F' h_field_ext lF (by rw [j_eq_x]; exact h_not_j_invariant_2)
  have : NumberField F' := {}
  have hΔ : (elliptic_torsion_conjecture.augmented_label lF).Δ ≠ 0 := by
    intro h
    have e := congrArg (algebraMap F' ℂ) h
    rw [map_zero, ← WeierstrassCurve.map_Δ, abc_analytic_foundation.G.iterated_derivation_exponential.map_lattice_compat, (j_invariant_c4_delta_formula _).2] at e
    have : l - 1 ≠ 0 := sub_ne_zero.2 l_ne_one
    exact mul_ne_zero (mul_ne_zero (by norm_num) (pow_ne_zero _ h_last_bound_2)) (pow_ne_zero _ this) e
  have : (elliptic_torsion_conjecture.augmented_label lF).IsElliptic := ⟨isUnit_iff_ne_zero.mpr hΔ⟩
  have htop := abc_analytic_foundation.G.restated_torsion_explicit_bound A B hA hU F' (elliptic_torsion_conjecture.augmented_label lF) N hno hst
  refine htop.trans ?_
  unfold torsion_bound_explicit
  have hk := monotone_sin_product_in_upper_index (by linarith : (0 : ℝ) ≤ A) B h_degree_lt
  have h0 : (0 : ℝ) ≤ (elliptic_torsion_conjecture.power_bound_property A B (Module.finrank ℚ F') : ℝ) := Nat.cast_nonneg _
  have h_nonneg_180 : (0 : ℝ) ≤ elliptic_torsion_conjecture.one_hundred_eighty := by unfold elliptic_torsion_conjecture.one_hundred_eighty; norm_num
  have h1 := pow_le_pow_left₀ h0 hk (elliptic_torsion_conjecture.nat_index_eq + 2)
  have h2 : 2 * elliptic_torsion_conjecture.one_hundred_eighty * (elliptic_torsion_conjecture.power_bound_property A B (Module.finrank ℚ F') : ℝ) ^ (elliptic_torsion_conjecture.nat_index_eq + 2) ≤
      2 * elliptic_torsion_conjecture.one_hundred_eighty * (elliptic_torsion_conjecture.power_bound_property A B (6 * Module.finrank ℚ F) : ℝ) ^ (elliptic_torsion_conjecture.nat_index_eq + 2) :=
    mul_le_mul_of_nonneg_left h1 (by linarith)
  have h3 := Real.rpow_le_rpow (mul_nonneg (by linarith) (pow_nonneg h0 _)) h2
    (by linarith : (0 : ℝ) ≤ 2 * elliptic_torsion_conjecture.one_hundred_eighty)
  exact mul_le_mul_of_nonneg_left h3 (mul_nonneg (by norm_num) (sq_nonneg _))

end

end abc_analytic_foundation.G.iterated_derivation_exponential

namespace abc_analytic_foundation.G

theorem main_result_unqualified : field_torsion_bound := iterated_derivation_exponential.main_torsion_bound_restated

end abc_analytic_foundation.G
