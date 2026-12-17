module
public import Proofs.weierstrass_period_lattice_2

@[expose] public section

namespace valuation_height_bounds_4

open diophantine_approximation_height_bounds IsDedekindDomain NumberField Real Module UpperHalfPlane Matrix CongruenceSubgroup
open scoped MatrixGroups ModularForm Classical

private lemma period_pair_linear_independent (τ : ℍ) (μ : ℂ) (hμ : μ ≠ 0) :
    LinearIndependent ℝ ![2 * π / μ * (τ : ℂ), 2 * π / μ] := by
  rw [LinearIndependent.pair_iff]
  intro s t hst
  have is_homogeneous_2 : (2 * π / μ : ℂ) ≠ 0 := div_ne_zero (mul_ne_zero two_ne_zero
    (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero)) hμ
  have h1 : (2 * π / μ : ℂ) * ((s : ℂ) * τ + t) = 0 := by
    rw [← hst]; simp only [Complex.real_smul]; ring
  have h2 : (s : ℂ) * τ + t = 0 := (mul_eq_zero.mp h1).resolve_left is_homogeneous_2
  have hasFDeriv_im_of_hasDerivAt := congrArg Complex.im h2
  simp only [Complex.add_im, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, zero_mul,
    add_zero, Complex.zero_im] at hasFDeriv_im_of_hasDerivAt
  have hs : s = 0 := by
    rcases mul_eq_zero.mp hasFDeriv_im_of_hasDerivAt with h | h
    · exact h
    · exact absurd h τ.im_pos.ne'
  refine ⟨hs, ?_⟩
  have hasFDeriv_re_of_hasDerivAt := congrArg Complex.re h2
  simpa [hs] using hasFDeriv_re_of_hasDerivAt

private noncomputable def period_pair_from_tau_mu_valuation_height_bounds_5 (τ : ℍ) (μ : ℂ) (hμ : μ ≠ 0) : PeriodPair :=
  ⟨2 * π / μ * τ, 2 * π / μ, period_pair_linear_independent τ μ hμ⟩

private lemma x_coordinate_commutes_with_ring_map {R S : Type} [CommRing R] [CommRing S] (φ : R →+* S)
    (W : WeierstrassCurve R) (x : R) : φ (weierstrass_cubic_polynomial W x) = weierstrass_cubic_polynomial (W.map φ) (φ x) := by
  simp [weierstrass_cubic_polynomial, WeierstrassCurve.map_b₂, WeierstrassCurve.map_b₄, WeierstrassCurve.map_b₆,
    map_ofNat]

private lemma scalar_mult_nonzero_mod_p_valuation_height_bounds_5_2 {p : ℕ} [Fact p.Prime] (a : Fin 2 → ZMod p) (ha : a ≠ 0) (k : ℕ)
    (hk : k ∈ Finset.Ico 1 p) : k • a ≠ 0 := by
  intro h
  apply ha
  have transition_matrix_existence : (k : ZMod p) ≠ 0 := by
    rw [Ne, ZMod.natCast_eq_zero_iff]
    rintro ⟨c, rfl⟩
    simp only [Finset.mem_Ico] at hk
    rcases c with _ | c
    · omega
    · nlinarith
  funext i
  have := congrFun h i
  simp only [Pi.smul_apply, nsmul_eq_mul, Pi.zero_apply, mul_eq_zero] at this
  exact this.resolve_left transition_matrix_existence

theorem torsion_galois_implies_main_modular_construction : implication_to_valuation_height_bounds_5_5 := by
  intro hA hR F _ _ W p n s k _ κ ρ ι τ μ hΔ hp hT hS hW hM
  obtain ⟨e, f, ζ, he, hf, hζ, hσ, hx⟩ := hA F W p n s k κ ρ ι τ μ hΔ hp hT hS hW hM
  refine ⟨e, f, ζ, he, hf, hζ, hσ, fun a ha => ?_⟩
  set L := period_pair_from_tau_mu_valuation_height_bounds_5 τ μ hM.1 with hL
  set lexicographic_value_group := (W.baseChange (AlgebraicClosure F)).map ι with h_lex_group_def
  have h_one_le_mul : is_scaled_eisenstein_pair lexicographic_value_group.c₄ lexicographic_value_group.c₆ τ μ := by
    simpa [h_lex_group_def, WeierstrassCurve.baseChange, WeierstrassCurve.map_c₄, WeierstrassCurve.map_c₆] using hM
  have hp3 : 3 ≤ p := by omega
  have key := hR lexicographic_value_group p τ μ L a (fun k => ι ((k • e a).xRep 0)) hp3 h_one_le_mul rfl rfl ha (by
    intro k hk
    have hka := scalar_mult_nonzero_mod_p_valuation_height_bounds_5_2 a ha k hk
    have h := hx L rfl rfl (k • a) hka
    rw [map_nsmul] at h
    simpa [h_lex_group_def, WeierstrassCurve.baseChange, WeierstrassCurve.map_b₂] using h)
  rw [← key]
  simp only [division_polynomial_product, map_div₀, map_pow, map_prod, x_coordinate_commutes_with_ring_map, h_lex_group_def, WeierstrassCurve.map_Δ]

theorem torsion_galois_implies_weierstrass_points_galois_action : implication_to_valuation_height_bounds_5_6 := by
  intro hA F _ _ W p n s k _ κ ρ ι τ μ hΔ hp hT hS hW hM
  obtain ⟨e, f, ζ, he, hf, hζ, hσ, -⟩ := hA F W p n s k κ ρ ι τ μ hΔ hp hT hS hW hM
  exact ⟨e, f, ζ, he, hf, hζ, hσ⟩

theorem intermediate_results_implies_main_theorem_a : implication_to_valuation_height_bounds_5_7 := by
  intro hA h_covering_condition hML hRA hC hT alt_path_symplectic g_norm_bound h_equivariant_perm hD
  exact hRA (hA hC hT alt_path_symplectic g_norm_bound h_equivariant_perm) (h_covering_condition hD hML)

end valuation_height_bounds_4
