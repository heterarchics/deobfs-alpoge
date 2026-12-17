module
public import Proofs.sl2z_valuation_lifting
public import Proofs.height_spectrum_dichotomy
public import Proofs.height_shift_bound
public import Proofs.galois_height_valuation
public import Proofs.galois_height_one_primes
public import Proofs.galois_weierstrass_equivariance
public import Proofs.period_pair_independence
public import Proofs.lattice_equiv_j_invariant
public import Proofs.galois_torsion_action
public import Proofs.height_extension_invariance

@[expose] public section

namespace valuation_height_bounds_4

open diophantine_approximation_height_bounds IsDedekindDomain NumberField Real Module UpperHalfPlane Matrix
open scoped MatrixGroups



private lemma height_one_spectrum_lifting {K L : Type} [Field K] [NumberField K] [Field L]
    [NumberField L] [Algebra K L] (q : HeightOneSpectrum (𝓞 K)) :
    ∃ w : HeightOneSpectrum (𝓞 L), w.asIdeal.comap (algebraMap (𝓞 K) (𝓞 L)) = q.asIdeal := by
  have := q.isMaximal
  obtain ⟨Q, hQ, hQq⟩ := Ideal.exists_maximal_ideal_liesOver_of_isIntegral (S := 𝓞 L) q.asIdeal
  exact ⟨⟨Q, hQ.isPrime, Ideal.ne_bot_of_liesOver_of_ne_bot q.ne_bot Q⟩, hQq.over.symm⟩

private lemma auxiliary_u_u_prime_bound {K : Type} [Field K] [NumberField K] (j : K) :
    ∃ u u' : K, u ≠ 0 ∧ u' ≠ 0 ∧ ht u + ht u' ≤ 2 * ht j + Real.log 3456 ∧
      ∀ q : HeightOneSpectrum (𝓞 K), valuation_log_at q u = 0 → valuation_log_at q u' = 0 →
        j = 0 ∨ j = 1728 ∨ (valuation_log_at q j = 0 ∧ valuation_log_at q (j - 1728) = 0) := by
  by_cases hj : j = 0 ∨ j = 1728
  · refine ⟨1, 1, one_ne_zero, one_ne_zero, ?_, fun _ _ _ => hj.elim Or.inl (fun h => Or.inr (Or.inl h))⟩
    have h₁ := height_nonneg_height_reduction_main_theorem j
    have h₂ : 0 ≤ Real.log 3456 := Real.log_nonneg (by norm_num)
    rw [ht_one_valuation_height_bounds_5, add_zero]
    linarith
  · push Not at hj
    refine ⟨j, j - 1728, hj.1, sub_ne_zero.mpr hj.2, ?_, fun q h₁ h₂ => Or.inr (Or.inr ⟨h₁, h₂⟩)⟩
    linarith [height_bound_shift_by_1728 j]

theorem isogeny_pair_prime_bound_from_axioms (hT : axiom_bundle_for_modular_invariant_program) (h_bound_32 : threshold_weight_reduction_data) (h_intro_var_27 : global_height_bound_statement)
    (all_evals_vanish : prime_splitting_existence) (hL : kohnen_existence) : isogeny_pair_prime_bound := by
  classical
  intro F _ _ W₁ W₂ p h hΔ₁ delta_ne_zero is_open_n hp hc hh
  have : Fact p.Prime := ⟨hp⟩
  have hd : 1 ≤ finrank ℚ F := Module.finrank_pos
  have hD : 1 ≤ (discr F).natAbs := Int.natAbs_pos.mpr (discr_ne_zero F)
  have h_one_le_abs_discr : |(discr F : ℝ)| = ((discr F).natAbs : ℝ) := by rw [Nat.cast_natAbs, Int.cast_abs]
  have height_bound_with_discriminant_height_and_lattice_definitions : 0 ≤ h := hh ▸ add_nonneg (height_nonneg_height_reduction_main_theorem _) (height_nonneg_height_reduction_main_theorem _)
  have nonvanishing_log_representation : 0 ≤ Real.log 3456 := Real.log_nonneg (by norm_num)
  obtain ⟨u₁, u₁', hu₁, u_one_exists, h_surjective_3, h_u_prime_bound⟩ := auxiliary_u_u_prime_bound (j_invariant_variant W₁)
  obtain ⟨sum_problem_instance_parameters, u₂', hu₂, not_in_span, alg_geom_surjective, aux_bound_snd⟩ := auxiliary_u_u_prime_bound (j_invariant_variant W₂)
  have hx : ∀ k, (![u₁, u₁', sum_problem_instance_parameters, u₂'] : Fin 4 → F) k ≠ 0 := by
    intro k; fin_cases k <;> assumption
  have hsum : ∑ k, ht ((![u₁, u₁', sum_problem_instance_parameters, u₂'] : Fin 4 → F) k) ≤ 4 * h + 4 * Real.log 3456 := by
    rw [Fin.sum_univ_four]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val_three,
      Matrix.head_cons, Matrix.tail_cons]
    linarith
  rcases height_spectrum_dichotomy all_evals_vanish _ hx h height_bound_with_discriminant_height_and_lattice_definitions hsum p hp with h_exact |
    ⟨h_p_lt_1000, l, q, hl, h_norm_bound_5, ring_equiv_mul_div_identity, log_12_le_12, valuation_bound_7, h_witness_21, hq, add_order_eq_n⟩
  · exact h_exact
  obtain ⟨σ₀⟩ : Nonempty (F →+* ℂ) := inferInstance
  obtain ⟨L, _, _, _, _, _, ι, ζ, W, e, τ, h_w_nonneg, implies_sum_bounds, -, -, -, he, hτ, -, hlift⟩ :=
    h_bound_32 F W₁ W₂ σ₀ p hΔ₁ delta_ne_zero h_p_lt_1000
  subst h_w_nonneg implies_sum_bounds
  have hΔ : ∀ i, (W i).Δ ≠ 0 := by
    intro i; fin_cases i; exacts [hΔ₁, delta_ne_zero]
  have log_three_nonneg : l % 3 = 1 := by omega
  have log_4_le_3 : l % 4 = 1 := by omega
  have hj : ∀ i, (j_invariant_variant (W i) = 0 ∧ l % 3 = 1) ∨ (j_invariant_variant (W i) = 1728 ∧ l % 4 = 1) ∨
      (j_invariant_variant (W i) ≠ 0 ∧ j_invariant_variant (W i) ≠ 1728 ∧ valuation_log_at q (j_invariant_variant (W i)) = 0 ∧
        valuation_log_at q (j_invariant_variant (W i) - 1728) = 0) := by
    intro i
    have key : j_invariant_variant (W i) = 0 ∨ j_invariant_variant (W i) = 1728 ∨
        (valuation_log_at q (j_invariant_variant (W i)) = 0 ∧ valuation_log_at q (j_invariant_variant (W i) - 1728) = 0) := by
      fin_cases i
      exacts [h_u_prime_bound q (add_order_eq_n 0) (add_order_eq_n 1), aux_bound_snd q (add_order_eq_n 2) (add_order_eq_n 3)]
    by_cases h0 : j_invariant_variant (W i) = 0
    · exact Or.inl ⟨h0, log_three_nonneg⟩
    by_cases h1 : j_invariant_variant (W i) = 1728
    · exact Or.inr (Or.inl ⟨h1, log_4_le_3⟩)
    rcases key with k_nonneg | h_coeff_eq_5 | hu
    exacts [absurd k_nonneg h0, absurd h_coeff_eq_5 h1, Or.inr (Or.inr ⟨h0, h1, hu⟩)]
  obtain ⟨ρ₀, h_q_pow_le_rho⟩ := galois_action_on_torsion_points (L := L) (W 0) p (e 0) (he 0)
  obtain ⟨ρ₁, h_psi_prop_5⟩ := galois_action_on_torsion_points (L := L) (W 1) p (e 1) (he 1)
  obtain ⟨ψ, h_galois_equivariance, hψ⟩ := galois_equivariance_of_weierstrass_curves (W 0) (W 1) hΔ₁ delta_ne_zero p (e 0) (e 1)
    (he 0) (he 1) ρ₀ ρ₁ h_q_pow_le_rho h_psi_prop_5 hc
  obtain ⟨N, A, r, b, β, n, m, R, hR⟩ := hL p ψ.det h_p_lt_1000 h_galois_equivariance
  obtain ⟨ρ, rho_lift_property, hbase, hconj⟩ := hlift ψ.det N A r b β n m R hR ψ rfl
  obtain ⟨Λ₀, le_max_left_2, h_tau0_nonneg, -⟩ := hτ 0
  obtain ⟨Λ₁, h_lambda1, hτ₁, -⟩ := hτ 1
  have r_nonneg : R ψ (τ 0) (τ 1) ≠ 0 := hR.ne_zero ψ (τ 0) (τ 1) rfl fun X hX _ =>
    absurd hX (no_rational_relation_between_periods (is_open_n (ι.comp (algebraMap F L))) Λ₀ Λ₁ le_max_left_2 h_lambda1 (τ 0) (τ 1) h_tau0_nonneg hτ₁ X)
  have h_delta_bound_3 : ρ ≠ 0 := by
    rintro rfl
    exact r_nonneg (by rw [← rho_lift_property, map_zero])
  obtain ⟨w₀, hw₀⟩ := height_one_spectrum_lifting (L := L) q
  obtain ⟨h_choose_4, sigma_2⟩ := galois_prime_ideal_splitting q l hl hq w₀ hw₀
  have h_inv_weight_sq := ramification_inertia_degree_bound q l hl hq w₀ hw₀ h_choose_4 sigma_2 ⊤ 1
    (by rw [Subgroup.index_top]) (fun _ => True) (fun _ _ => trivial)
  have cl_plus_aj_bound : ∀ w ∈ {w : HeightOneSpectrum (𝓞 L) |
      w.asIdeal.comap (algebraMap (𝓞 F) (𝓞 L)) = q.asIdeal ∧ ∃ σ : L ≃ₐ[F] L, fixed_point_mod_prime_ideal l w σ ∧ True},
      height_one_spectrum_bound_condition_valuation_height_bounds_5 p A N ρ (algebraMap F L (j_invariant_variant (W 0))) (algebraMap F L (j_invariant_variant (W 1))) w
        ((⌊(p : ℝ) ^ (1 / 4 : ℝ) / (3 * l)⌋₊ / 6 : ℝ) * w.asIdeal.ramificationIdx (𝓞 F)) := by
    rintro w ⟨hw, σ, hσ, -⟩
    have hM : ∀ i (v : Fin 2 → ZMod p), WeierstrassCurve.Affine.Point.map (W' := W i) (σ : L →ₐ[F] L)
        (e i v) = e i (((![(ρ₀ σ : Matrix (Fin 2) (Fin 2) (ZMod p)), (ρ₁ σ : Matrix (Fin 2) (Fin 2) (ZMod p))] :
          Fin 2 → Matrix (Fin 2) (Fin 2) (ZMod p)) i).mulVec v) := by
      intro i v; fin_cases i; exacts [h_q_pow_le_rho σ v, h_psi_prop_5 σ v]
    convert galois_weierstrass_torsion_point hT ι p h_p_lt_1000 W hΔ e he τ hτ hR ψ rfl h_galois_equivariance ρ rho_lift_property h_delta_bound_3 l hl h_norm_bound_5 ring_equiv_mul_div_identity
      h_witness_21 q hq hj w hw σ hσ _ hM (Or.inl (hψ σ)) using 1
    ring
  have log_bound := galois_height_bound_valuation_height_bounds_5 h_intro_var_27 ρ (algebraMap F L (j_invariant_variant (W 0))) (algebraMap F L (j_invariant_variant (W 1))) p N A hp
    hR.pos.1 hR.pole h_delta_bound_3 hbase ?_ q _ (fun w hw => hw.1) _
    (div_nonneg (Nat.cast_nonneg _) (by norm_num)) cl_plus_aj_bound 1 h_inv_weight_sq
  · rw [height_invariant_under_extension, height_invariant_under_extension, ← hh, hq] at log_bound
    rw [h_one_le_abs_discr] at valuation_bound_7 ⊢
    refine fourth_root_bound_via_l _ _ h p l hd hD height_bound_with_discriminant_height_and_lattice_definitions hp.two_le h_norm_bound_5 valuation_bound_7 ?_
    have hX : 0 ≤ h + Real.log p ^ 3 := add_nonneg height_bound_with_discriminant_height_and_lattice_definitions (pow_nonneg (Real.log_natCast_nonneg p) 3)
    have h_diff_at_zero : 0 ≤ (finrank ℚ F : ℝ) * (h + Real.log p ^ 3) := mul_nonneg (Nat.cast_nonneg _) hX
    push_cast at log_bound
    nlinarith
  · intro σ
    obtain ⟨ψ', τ₁, τ₂, hψ', hj₁, hj₂, sigma_lt_rho⟩ := hconj σ
    rw [sigma_lt_rho, ← hj₁, ← hj₂]
    exact hR.size ψ' τ₁ τ₂ hψ'

end valuation_height_bounds_4
