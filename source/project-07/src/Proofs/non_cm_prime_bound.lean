module
public import Proofs.sl2z_valuation_lifting
public import Proofs.diophantine_approximation_dichotomy
public import Proofs.height_shift_bound
public import Proofs.galois_height_valuation
public import Proofs.galois_height_one_primes
public import Proofs.galois_rep_surjectivity
public import Proofs.empty_module_15
public import Proofs.lattice_equiv_j_invariant
public import Proofs.complex_mult_integer
public import Proofs.elliptic_period_lattice
public import Proofs.galois_torsion_action
public import Proofs.height_extension_invariance

@[expose] public section

namespace valuation_height_bounds_4

open diophantine_approximation_height_bounds IsDedekindDomain NumberField Real Module UpperHalfPlane Matrix
open scoped MatrixGroups

private lemma height_one_spectrum_lifting {K L : Type} [Field K] [NumberField K] [Field L]
    [NumberField L] [Algebra K L] (q : HeightOneSpectrum (𝓞 K)) :
    ∃ w : HeightOneSpectrum (𝓞 L), w.asIdeal.comap (algebraMap (𝓞 K) (𝓞 L)) = q.asIdeal := by
  have hinj : Function.Injective (algebraMap (𝓞 K) (𝓞 L)) :=
    FaithfulSMul.algebraMap_injective (𝓞 K) (𝓞 L)
  have := q.isMaximal
  obtain ⟨Q, hQ, hQq⟩ := Ideal.exists_ideal_over_maximal_of_isIntegral (S := 𝓞 L) q.asIdeal
    (by rw [(RingHom.injective_iff_ker_eq_bot _).mp hinj]; exact bot_le)
  refine ⟨⟨Q, hQ.isPrime, fun h => q.ne_bot ?_⟩, hQq⟩
  rw [← hQq, h, Ideal.under, Ideal.comap_bot_of_injective _ hinj]

private lemma j_invariant_not_zero_or_1728_valuation_height_bounds_5 (hT : axiom_bundle_for_modular_invariant_program) {F : Type} [Field F]
    {W : WeierstrassCurve F} (hΔ : W.Δ ≠ 0) (σ : F →+* ℂ) (Λ : PeriodPair)
    (hΛ : period_pair_matches_invariants (W.map σ) Λ) (τ : ℍ) (lattice_bound : (τ : ℂ) = Λ.ω₁ / Λ.ω₂)
    (h_lattice_scalar_is_int : ∀ α : ℂ, (∀ ω ∈ (period_pair_from_tau τ).lattice, α * ω ∈ (period_pair_from_tau τ).lattice) → ∃ n : ℤ, α = n) :
    j_invariant_variant W ≠ 0 ∧ j_invariant_variant W ≠ 1728 := by
  have delta_ne_zero_4 : (W.map σ).Δ ≠ 0 := by
    rw [WeierstrassCurve.map_Δ]
    exact (map_ne_zero σ).2 hΔ
  have left_kernel_of_one_minus_eps := j_invariant_equality_for_weierstrass_curve hT.j_invariant_ratio _ delta_ne_zero_4 Λ hΛ τ lattice_bound
  have is_unit_preserved_under_ring_map : j_invariant_variant (W.map σ) = σ (j_invariant_variant W) := by
    simp only [j_invariant_variant, WeierstrassCurve.map_c₄, WeierstrassCurve.map_Δ, map_div₀, map_pow]
  by_contra hcon
  have height_zero_one_bound : modular_j_invariant_ratio τ = 0 ∨ modular_j_invariant_ratio τ = 1728 := by
    rw [left_kernel_of_one_minus_eps, is_unit_preserved_under_ring_map]
    rcases not_and_or.1 hcon with h | h
    · exact Or.inl (by rw [not_not.1 h, map_zero])
    · exact Or.inr (by rw [not_not.1 h]; exact map_ofNat σ 1728)
  obtain ⟨α, hα, alpha_n_bound⟩ := complex_multiplication_from_special_j hT.fiber_cardinality_bound_weierstrass_curve_lattice_embedding hT.j_invariant_ratio τ height_zero_one_bound
  obtain ⟨n, hn⟩ := h_lattice_scalar_is_int α hα
  exact alpha_n_bound n hn

theorem non_cm_prime_bound_main_valuation_height_bounds_5_3 (hT : axiom_bundle_for_modular_invariant_program) (h_bound_32 : threshold_weight_reduction_data) (h_intro_var_27 : global_height_bound_statement)
    (all_evals_vanish : prime_splitting_existence) (hD : dichotomy_gl2_subgroup) (h_equivariant_perm : p_torsion_product_number_field_valuation_height_bounds_5_3)
    (hL : kohnen_existence) : non_cm_prime_bound := by
  intro F _ _ W σ p hΔ h_span_insert hp h_det_norm_lower_bound
  have : Fact p.Prime := ⟨hp⟩
  have hh : 0 ≤ ht (j_invariant_variant W) := height_nonneg_height_reduction_main_theorem _
  have hd : 1 ≤ finrank ℚ F := Module.finrank_pos
  have hD1 : 1 ≤ (discr F).natAbs := Int.natAbs_pos.2 (discr_ne_zero F)
  have h_one_le_abs_discr : |(discr F : ℝ)| = (((discr F).natAbs : ℕ) : ℝ) := by
    rw [Nat.cast_natAbs, Int.cast_abs]
  rw [h_one_le_abs_discr]
  rcases lt_or_ge p 1000 with hp1 | hp1
  · exact fourth_root_bound_small_p _ _ _ _ hd hD1 hh hp.two_le hp1
  obtain ⟨L, _, _, _, _, _, ι, -, W', e, τ, h_w_nonneg, implies_sum_bounds, -, comp_algebra_map, h_c_prime, he, hτ, -, hlift⟩ :=
    h_bound_32 F W W σ p hΔ hΔ hp1
  obtain ⟨witness_pair, h_x_nonzero⟩ := h_c_prime rfl
  subst comp_algebra_map
  have hW' : ∀ i, W' i = W := by
    intro i
    fin_cases i
    exacts [h_w_nonneg, implies_sum_bounds]
  have algebra_map_delta_ne_zero : ∀ i, (W' i).Δ ≠ 0 := fun i => by rw [hW' i]; exact hΔ
  obtain ⟨Λ, hΛ, lattice_bound, -⟩ := hτ 0
  rw [h_w_nonneg] at hΛ
  have h_lattice_scalar_is_int : ∀ α : ℂ, (∀ ω ∈ (period_pair_from_tau (τ 0)).lattice, α * ω ∈ (period_pair_from_tau (τ 0)).lattice) →
      ∃ n : ℤ, α = n :=
    fun α hα => complex_multiplication_integer h_span_insert Λ hΛ (τ 0) lattice_bound α hα
  have hj := j_invariant_not_zero_or_1728_valuation_height_bounds_5 hT hΔ _ Λ hΛ (τ 0) lattice_bound h_lattice_scalar_is_int
  have hx : ∀ k, (![j_invariant_variant W, j_invariant_variant W - 1728, j_invariant_variant W, j_invariant_variant W - 1728] : Fin 4 → F) k ≠ 0 := by
    intro k
    fin_cases k <;> simp [hj.1, sub_ne_zero.2 hj.2]
  have hsum : ∑ k, ht ((![j_invariant_variant W, j_invariant_variant W - 1728, j_invariant_variant W, j_invariant_variant W - 1728] : Fin 4 → F) k) ≤
      4 * ht (j_invariant_variant W) + 4 * Real.log 3456 := by
    have h1 := height_bound_shift_by_1728 (j_invariant_variant W)
    have h2 : 0 ≤ Real.log 3456 := Real.log_nonneg (by norm_num)
    simp only [Fin.sum_univ_four]
    simp
    linarith
  rcases diophantine_approximation_dichotomy_2 all_evals_vanish _ hx (ht (j_invariant_variant W)) hh hsum p hp with
    hfin | ⟨-, l, q, hl, h_norm_bound_5, ring_equiv_mul_div_identity, valuation_bound_7, h_witness_21, hq, zero_character_bounded_denominator⟩
  · rwa [h_one_le_abs_discr] at hfin
  rw [h_one_le_abs_discr] at valuation_bound_7
  have q_pow_ne_zero : valuation_log_at q (j_invariant_variant W) = 0 := by simpa using zero_character_bounded_denominator 0
  have h_qj_ne_zero : valuation_log_at q (j_invariant_variant W - 1728) = 0 := by simpa using zero_character_bounded_denominator 1
  have pow_j_le_w : ∀ i, (j_invariant_variant (W' i) = 0 ∧ l % 3 = 1) ∨ (j_invariant_variant (W' i) = 1728 ∧ l % 4 = 1) ∨
      (j_invariant_variant (W' i) ≠ 0 ∧ j_invariant_variant (W' i) ≠ 1728 ∧ valuation_log_at q (j_invariant_variant (W' i)) = 0 ∧
        valuation_log_at q (j_invariant_variant (W' i) - 1728) = 0) := fun i => by
    rw [hW' i]
    exact Or.inr (Or.inr ⟨hj.1, hj.2, q_pow_ne_zero, h_qj_ne_zero⟩)
  choose poly_ring term_yproqc using fun i => galois_action_on_torsion_points (W' i) p (e i) (he i)
  obtain ⟨w₀, hw₀⟩ := height_one_spectrum_lifting (L := L) q
  obtain ⟨σ₀, h_convolution⟩ := galois_prime_ideal_splitting q l hl hq w₀ hw₀
  have hr₀ := galois_action_matrix_not_scalar hT ι p hp1 (W' 0) (algebra_map_delta_ne_zero 0) (e 0) (he 0) (τ 0) (hτ 0) l hl
    h_norm_bound_5 ring_equiv_mul_div_identity h_witness_21 q hq (by rw [hW' 0]; exact ⟨hj.1, hj.2, q_pow_ne_zero, h_qj_ne_zero⟩) w₀ hw₀ σ₀ h_convolution _ (term_yproqc 0 σ₀)
  have hG := galois_rep_not_surjective_contraposition h_equivariant_perm (W' 0) (algebra_map_delta_ne_zero 0) p (by omega) (e 0) (he 0)
    (poly_ring 0) (term_yproqc 0) (by rw [hW' 0]; exact h_det_norm_lower_bound)
  obtain ⟨a, J, H, j_squared_eq_neg_one, h_witness_46, ha, det_bound_divisibility, -, h_det_bound_2, hH⟩ :=
    subgroup_index_bound_with_conjugation hD (by omega) (poly_ring 0).range hG (poly_ring 0 σ₀) ⟨σ₀, rfl⟩ hr₀
  obtain ⟨N, A, r, b, β, n, m, R, hR⟩ := hL p _ hp1 det_bound_divisibility
  obtain ⟨ρ, rho_lift_property, hbase, hconj⟩ := hlift _ N A r b β n m R hR (a • 1 + J) rfl
  have ha0 : a ≠ 0 := by
    have h2 : (2 : ZMod p) ≠ 0 := by
      intro h
      have h2p : p ∣ 2 := (ZMod.natCast_eq_zero_iff 2 p).1 (by exact_mod_cast h)
      have := Nat.le_of_dvd two_pos h2p
      omega
    rcases ha with rfl | rfl
    · exact one_ne_zero
    · exact h2
  have h_delta_bound_3 : ρ ≠ 0 := by
    intro h0
    apply pseudodifferential_structure.modular_form_nonvanishing_valuation_height_bounds_5_2 hR (by omega) ha0 h_witness_46 j_squared_eq_neg_one rfl h_lattice_scalar_is_int
    have h := rho_lift_property
    rw [← witness_pair, h0, map_zero] at h
    exact h.symm
  have hidx : (H.comap (poly_ring 0)).index ≤ 60 := by
    rw [Subgroup.index_comap]
    exact h_det_bound_2
  let P : (L ≃ₐ[F] L) → Prop := fun σ' => ∃ c : ZMod p,
    ((poly_ring 0 σ' : GL (Fin 2) (ZMod p)) : Matrix (Fin 2) (Fin 2) (ZMod p)) * J =
      c • (J * ((poly_ring 0 σ' : GL (Fin 2) (ZMod p)) : Matrix (Fin 2) (Fin 2) (ZMod p)))
  have hP : ∀ τ' ∈ H.comap (poly_ring 0), P (τ' * σ₀ * τ'⁻¹) := by
    intro τ' hτ'
    obtain ⟨c, hc⟩ := hH _ hτ'
    refine ⟨c, ?_⟩
    rw [map_mul, map_mul, map_inv]
    exact hc
  have h_inv_weight_sq := ramification_inertia_degree_bound q l hl hq w₀ hw₀ σ₀ h_convolution (H.comap (poly_ring 0)) 60 hidx P hP
  have cl_plus_aj_bound : ∀ w ∈ {w : HeightOneSpectrum (𝓞 L) |
      w.asIdeal.comap (algebraMap (𝓞 F) (𝓞 L)) = q.asIdeal ∧ ∃ σ', fixed_point_mod_prime_ideal l w σ' ∧ P σ'},
      height_one_spectrum_bound_condition_valuation_height_bounds_5 p A N ρ (algebraMap F L (j_invariant_variant W)) (algebraMap F L (j_invariant_variant W)) w
        ((⌊(p : ℝ) ^ (1 / 4 : ℝ) / (3 * l)⌋₊ / 6 : ℝ) * w.asIdeal.ramificationIdx (𝓞 F)) := by
    rintro w ⟨hw, σ', hσ', c, hc⟩
    have key := galois_weierstrass_torsion_point hT ι p hp1 W' algebra_map_delta_ne_zero e he τ hτ hR (a • 1 + J) rfl det_bound_divisibility ρ rho_lift_property
      h_delta_bound_3 l hl h_norm_bound_5 ring_equiv_mul_div_identity h_witness_21 q hq pow_j_le_w w hw σ' hσ'
      (fun i => ((poly_ring i σ' : GL (Fin 2) (ZMod p)) : Matrix (Fin 2) (Fin 2) (ZMod p)))
      (fun i v => term_yproqc i σ' v)
      (Or.inr ⟨h_w_nonneg.trans implies_sum_bounds.symm, witness_pair, h_x_nonzero, a, c, J, rfl, h_witness_46, j_squared_eq_neg_one, hc⟩)
    rw [h_w_nonneg, implies_sum_bounds] at key
    convert key using 1
    ring
  have hsize : ∀ σ' : L →+* ℂ, log ‖σ' ρ‖ ≤ 10 ^ 30 * N * (log⁺ ‖σ' (algebraMap F L (j_invariant_variant W))‖ +
      log⁺ ‖σ' (algebraMap F L (j_invariant_variant W))‖ + log p ^ 3) := by
    intro σ'
    obtain ⟨ψ', τ₁, τ₂, hψ', hj₁, hj₂, sigma_lt_rho⟩ := hconj σ'
    have key := hR.size ψ' τ₁ τ₂ hψ'
    rwa [hj₁, hj₂, ← sigma_lt_rho] at key
  have log_bound := galois_height_bound_valuation_height_bounds_5 h_intro_var_27 ρ _ _ p N A hp hR.pos.1 hR.pole h_delta_bound_3 hbase hsize q _
    (fun w hw => hw.1) _ (by positivity) cl_plus_aj_bound 60 h_inv_weight_sq
  rw [height_invariant_under_extension, hq] at log_bound
  refine fourth_root_bound_via_l _ _ _ p l hd hD1 hh hp.two_le h_norm_bound_5 valuation_bound_7 ?_
  have pade_approx_main : 0 ≤ log (p : ℝ) ^ 3 := pow_nonneg (Real.log_nonneg (by exact_mod_cast hp.one_le)) 3
  have h_is_unit_diff : 0 ≤ (finrank ℚ F : ℝ) * ht (j_invariant_variant W) := mul_nonneg (Nat.cast_nonneg _) hh
  have tower_degree_lower_bound : 0 ≤ (finrank ℚ F : ℝ) * log (p : ℝ) ^ 3 := mul_nonneg (Nat.cast_nonneg _) pade_approx_main
  generalize (⌊(p : ℝ) ^ (1 / 4 : ℝ) / (3 * l)⌋₊ : ℝ) = X at log_bound ⊢
  push_cast at log_bound
  nlinarith

end valuation_height_bounds_4
