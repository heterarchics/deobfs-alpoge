module

public import Proofs.artin_l_function_series
public import Proofs.galois_level_set_finiteness
public import Proofs.frobenius_inertia_counting
public import Proofs.residue_field_power_equality

@[expose] public section

namespace spectral_character_approximation.galois_l_function

open NumberField IsDedekindDomain galois_level_set_finiteness

variable {M : Type} [Field M] [NumberField M] [IsGalois ℚ M]

theorem height_spectrum_decomposition_galois_l_function {K : Type} [Field K] [NumberField K] [Algebra K M] [IsGalois K M]
    (φ : Gal(M/K) → ℂ) (p : HeightOneSpectrum (𝓞 ℚ)) (n : ℕ) (hn : 1 ≤ n) :
    averaged_galois_character_sum (K := ℚ) (induced_function (decomposition_subgroup K M) (phi_eval_on_decomposition φ)) p n / n =
      ∑ᶠ (vj : HeightOneSpectrum (𝓞 K) × ℕ)
        (_ : vj.1.asIdeal.comap (algebraMap (𝓞 ℚ) (𝓞 K)) = p.asIdeal ∧ 1 ≤ vj.2 ∧
          Ideal.absNorm vj.1.asIdeal ^ vj.2 = Ideal.absNorm p.asIdeal ^ n),
        averaged_galois_character_sum φ vj.1 vj.2 / vj.2 := by
  classical
  set X := prime_ideal_frobenius_condition_set (K := ℚ) (L := M) p n with h_ratio_quantity_eq
  have h_last_mul_zero : X.Finite := galois_finite_level_set p n
  set H := decomposition_subgroup K M
  let g : Gal(M/ℚ) → ℂ := fun σ => if h : σ ∈ H then phi_eval_on_decomposition φ ⟨σ, h⟩ else 0
  set S := {vj : HeightOneSpectrum (𝓞 K) × ℕ |
    vj.1.asIdeal.comap (algebraMap (𝓞 ℚ) (𝓞 K)) = p.asIdeal ∧ 1 ≤ vj.2 ∧
      Ideal.absNorm vj.1.asIdeal ^ vj.2 = Ideal.absNorm p.asIdeal ^ n} with h_s_def_2
  have h_finite_4 : S.Finite := by
    refine ((finite_fibers_under_comap K p).prod (Set.finite_Iic (Ideal.absNorm p.asIdeal ^ n))).subset ?_
    rintro ⟨v, j⟩ ⟨boolean_component_weight, -, hN⟩
    refine ⟨boolean_component_weight, ?_⟩
    change j ≤ Ideal.absNorm p.asIdeal ^ n
    rw [← hN]
    exact (Nat.lt_two_pow_self).le.trans (Nat.pow_le_pow_left (height_one_norm_bound v) j)
  have hA : ∑ᶠ x ∈ X, induced_function H (phi_eval_on_decomposition φ) x.2 =
      (Nat.card H : ℂ)⁻¹ * (Fintype.card Gal(M/ℚ)) * ∑ᶠ x ∈ X, g x.2 := by
    rw [finsum_mem_eq_finite_toFinset_sum _ h_last_mul_zero, finsum_mem_eq_finite_toFinset_sum _ h_last_mul_zero]
    have key : ∀ τ : Gal(M/ℚ), ∑ x ∈ h_last_mul_zero.toFinset, g (τ⁻¹ * x.2 * τ) =
        ∑ x ∈ h_last_mul_zero.toFinset, g x.2 := by
      intro τ
      refine Finset.sum_nbij'
        (fun x => (x.1.comap (MulSemiringAction.toRingHom Gal(M/ℚ) (𝓞 M) τ), τ⁻¹ * x.2 * τ))
        (fun x => (x.1.comap (MulSemiringAction.toRingHom Gal(M/ℚ) (𝓞 M) τ⁻¹), τ * x.2 * τ⁻¹))
        ?_ ?_ ?_ ?_ ?_
      · intro x hx
        rw [Set.Finite.mem_toFinset] at hx ⊢
        simpa using galois_action_preserves_level_set hx τ⁻¹
      · intro x hx
        rw [Set.Finite.mem_toFinset] at hx ⊢
        exact galois_action_preserves_level_set hx τ
      · intro x _
        refine Prod.ext ?_ ?_
        · ext y
          simp [Ideal.mem_comap]
        · simp [mul_assoc]
      · intro x _
        refine Prod.ext ?_ ?_
        · ext y
          simp [Ideal.mem_comap]
        · simp [mul_assoc]
      · intro x _
        rfl
    calc ∑ x ∈ h_last_mul_zero.toFinset, induced_function H (phi_eval_on_decomposition φ) x.2
        = ∑ x ∈ h_last_mul_zero.toFinset, (Nat.card H : ℂ)⁻¹ * ∑ τ : Gal(M/ℚ), g (τ⁻¹ * x.2 * τ) := rfl
      _ = (Nat.card H : ℂ)⁻¹ * ∑ τ : Gal(M/ℚ), ∑ x ∈ h_last_mul_zero.toFinset, g (τ⁻¹ * x.2 * τ) := by
        rw [← Finset.mul_sum, Finset.sum_comm]
      _ = (Nat.card H : ℂ)⁻¹ * ∑ alg_hom : Gal(M/ℚ), ∑ x ∈ h_last_mul_zero.toFinset, g x.2 := by
        simp_rw [key]
      _ = _ := by
        rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
        ring
  have hC : ∀ vj ∈ S, ((prime_ideal_frobenius_condition_set (L := M) vj.1 vj.2).ncard : ℂ)⁻¹ * (vj.2 : ℂ)⁻¹ =
      (Nat.card H : ℂ)⁻¹ * (Fintype.card Gal(M/ℚ)) * (X.ncard : ℂ)⁻¹ * (n : ℂ)⁻¹ := by
    rintro ⟨v, j⟩ ⟨boolean_component_weight, hj, hN⟩
    dsimp only at boolean_component_weight hj hN ⊢
    haveI := v.isPrime
    obtain ⟨Q, -, hQ, eval_vanishes⟩ := Ideal.exists_ideal_over_prime_of_isIntegral (S := 𝓞 M) v.asIdeal ⊥
      (Ideal.comap_bot_le_of_injective _ (RingOfIntegers.algebraMap.injective (K := K) (L := M)))
    have h_q_exists_5 : Q.comap (algebraMap (𝓞 K) (𝓞 M)) = v.asIdeal := eval_vanishes
    have hQp : Q.comap (algebraMap (𝓞 ℚ) (𝓞 M)) = p.asIdeal := by
      rw [← algebra_map_composition_transitivity (K := K) (M := M), ← Ideal.comap_comap, h_q_exists_5, boolean_component_weight]
    have h1 := residue_field_power_identity (K := K) (L := M) v j Q hQ h_q_exists_5
    have h2 := residue_field_power_identity (K := ℚ) (L := M) p n Q hQ hQp
    rw [card_quotient_eq_abs_norm] at h1 h2
    rw [← h_ratio_quantity_eq] at h2
    set a := Ideal.absNorm p.asIdeal
    set b := Ideal.absNorm v.asIdeal
    set c := Nat.card (𝓞 M ⧸ Q)
    set A := (prime_ideal_frobenius_condition_set (L := M) v j).ncard
    set x := X.ncard
    set iterated_shift_composition := Module.finrank K M
    set d := Module.finrank ℚ M
    have ha : 2 ≤ a := height_one_norm_bound p
    have hd : 0 < d := Module.finrank_pos
    have hx : x ≠ 0 := by
      intro h0
      rw [h0, pow_zero] at h2
      have : 2 ^ d ≤ a ^ d := Nat.pow_le_pow_left ha d
      have : 2 ≤ 2 ^ d := by
        calc 2 = 2 ^ 1 := rfl
          _ ≤ 2 ^ d := Nat.pow_le_pow_right (by norm_num) hd
      omega
    have key : n * x * iterated_shift_composition = d * A * j := by
      apply Nat.pow_right_injective ha
      dsimp only
      calc a ^ (n * x * iterated_shift_composition) = (a ^ n) ^ (x * iterated_shift_composition) := by rw [← pow_mul, mul_assoc]
        _ = (b ^ iterated_shift_composition) ^ (j * x) := by rw [← hN, ← pow_mul,    ← pow_mul]; ring_nf
        _ = (c ^ x) ^ (A * j) := by rw [h1, ← pow_mul, ←          pow_mul]; ring_nf
        _ = a ^ (d * A * j) := by rw [← h2, ← pow_mul, mul_assoc]
    have h_log_le_linear : 0 < iterated_shift_composition := Module.finrank_pos
    have h_poly_coeff_nonneg : A ≠ 0 := by
      intro h0; rw [h0] at key; simp at key; omega
    have hj0 : j ≠ 0 := by omega
    rw [galois_group_cardinality_equals_degree, Fintype.card_eq_nat_card, IsGalois.card_aut_eq_finrank]
    have graded_ring_data : (n : ℂ) * x * iterated_shift_composition = d * A * j := by exact_mod_cast key
    have h1 : (n : ℂ) ≠ 0 := by exact_mod_cast (show n ≠ 0 by omega)
    have h2 : (x : ℂ) ≠ 0 := by exact_mod_cast hx
    have h3 : (iterated_shift_composition : ℂ) ≠ 0 := by exact_mod_cast h_log_le_linear.ne'
    have h4 : (A : ℂ) ≠ 0 := by exact_mod_cast h_poly_coeff_nonneg
    have h5 : (j : ℂ) ≠ 0 := by exact_mod_cast hj0
    rw [← mul_inv, eq_comm, mul_inv_eq_iff_eq_mul₀ h1, mul_inv_eq_iff_eq_mul₀ h2, inv_mul_eq_iff_eq_mul₀ h3]
    rw [eq_comm, ← sub_eq_zero]
    have reduction_coordinate_height_dichotomy : (A : ℂ) * j ≠ 0 := mul_ne_zero h4 h5
    field_simp
    linear_combination graded_ring_data
  have hD : ∑ᶠ x ∈ X, g x.2 = ∑ᶠ vj ∈ S, ∑ᶠ y ∈ prime_ideal_frobenius_condition_set (L := M) vj.1 vj.2, φ y.2 := by
    have h_good_sequence : ∀ vj : HeightOneSpectrum (𝓞 K) × ℕ,
        (prime_ideal_frobenius_condition_set (L := M) vj.1 vj.2).Finite := fun vj => galois_finite_level_set _ _
    rw [finsum_mem_eq_finite_toFinset_sum _ h_last_mul_zero, finsum_mem_eq_finite_toFinset_sum _ h_finite_4]
    rw [Finset.sum_congr rfl fun vj _ => finsum_mem_eq_finite_toFinset_sum _ (h_good_sequence vj)]
    rw [Finset.sum_sigma', ← Finset.sum_filter_of_ne (p := fun x => x.2 ∈ H)
      (fun x _ hx => by by_contra h; exact hx (dif_neg h))]
    symm
    refine Finset.sum_bij (fun z _ => (z.2.1, restrict_galois_to_rationals z.2.2)) ?_ ?_ ?_ ?_
    · rintro ⟨⟨v, j⟩, ⟨Q, h⟩⟩ hz
      rw [Finset.mem_sigma, Set.Finite.mem_toFinset, Set.Finite.mem_toFinset] at hz
      obtain ⟨⟨boolean_component_weight, -, hN⟩, hQ, h_q_exists_5, hf⟩ := hz
      rw [Finset.mem_filter, Set.Finite.mem_toFinset]
      refine ⟨⟨hQ, ?_, fun y => ?_⟩, restrict_galois_to_rationals_witness h⟩
      · change Q.comap (algebraMap (𝓞 ℚ) (𝓞 M)) = p.asIdeal
        rw [← algebra_map_composition_transitivity (K := K) (M := M), ← Ideal.comap_comap, h_q_exists_5, boolean_component_weight]
      · rw [restrict_galois_action_agrees, card_quotient_eq_abs_norm, ← hN, ← card_quotient_eq_abs_norm]
        exact hf y
    · rintro ⟨⟨v, j⟩, ⟨Q, h⟩⟩ hz ⟨⟨v', j'⟩, ⟨Q', h'⟩⟩ hz' he
      rw [Finset.mem_sigma, Set.Finite.mem_toFinset, Set.Finite.mem_toFinset] at hz hz'
      obtain ⟨⟨-, -, hN⟩, -, h_q_exists_5, -⟩ := hz
      obtain ⟨⟨-, -, hN'⟩, -, eval_vanishes, -⟩ := hz'
      simp only [Prod.mk.injEq] at he
      obtain ⟨rfl, he⟩ := he
      have hh : h = h' := AlgEquiv.ext fun y => congrArg (fun σ : Gal(M/ℚ) => σ y) he
      have h_mul_self_sqrt : v = v' := HeightOneSpectrum.ext (h_q_exists_5.symm.trans eval_vanishes)
      subst hh h_mul_self_sqrt
      have j_eq_j_prime : j = j' := Nat.pow_right_injective (height_one_norm_bound v) (hN.trans hN'.symm)
      subst j_eq_j_prime
      rfl
    · rintro ⟨Q, σ⟩ hx
      rw [Finset.mem_filter, Set.Finite.mem_toFinset] at hx
      obtain ⟨⟨hQ, hQp, hf⟩, hσ⟩ := hx
      have kernel_nonzero_2 : Q.comap (algebraMap (𝓞 K) (𝓞 M)) ≠ ⊥ := by
        intro hbot
        apply p.ne_bot
        change Q.comap (algebraMap (𝓞 ℚ) (𝓞 M)) = p.asIdeal at hQp
        rw [← hQp, ← algebra_map_composition_transitivity (K := K) (M := M), ← Ideal.comap_comap, hbot]
        exact Ideal.comap_bot_of_injective _ (RingOfIntegers.algebraMap.injective ℚ K)
      let v : HeightOneSpectrum (𝓞 K) := ⟨Q.comap (algebraMap (𝓞 K) (𝓞 M)), Ideal.IsPrime.comap _, kernel_nonzero_2⟩
      have hvp : v.asIdeal.comap (algebraMap (𝓞 ℚ) (𝓞 K)) = p.asIdeal := by
        change (Q.comap _).comap _ = _
        rw [Ideal.comap_comap, algebra_map_composition_transitivity (K := K) (M := M)]
        exact hQp
      have hfix : ∀ z : 𝓞 K, z ^ (Nat.card (𝓞 ℚ ⧸ p.asIdeal) ^ n) - z ∈ v.asIdeal := by
        intro z
        change algebraMap (𝓞 K) (𝓞 M) _ ∈ Q
        have h1 := hf (algebraMap (𝓞 K) (𝓞 M) z)
        have h2 : σ • algebraMap (𝓞 K) (𝓞 M) z = algebraMap (𝓞 K) (𝓞 M) z :=
          RingOfIntegers.ext (hσ (z : K))
        rw [h2] at h1
        rw [map_sub, map_pow, ← neg_sub]
        exact Q.neg_mem_iff.mpr h1
      obtain ⟨j, hj⟩ := residue_field_power_equality v p hvp n hfix
      have hj1 : 1 ≤ j := by
        rcases Nat.eq_zero_or_pos j with h0 | h0
        · subst h0
          rw [pow_zero, card_quotient_eq_abs_norm] at hj
          have h2 : 2 ≤ Ideal.absNorm p.asIdeal ^ n :=
            (height_one_norm_bound p).trans (Nat.le_self_pow (by omega) _)
          omega
        · exact h0
      refine ⟨⟨(v, j), (Q, elem_of_decomposition_subgroup ⟨σ, hσ⟩)⟩, ?_, ?_⟩
      · rw [Finset.mem_sigma, Set.Finite.mem_toFinset, Set.Finite.mem_toFinset]
        refine ⟨⟨hvp, hj1, ?_⟩, hQ, rfl, fun y => ?_⟩
        · rw [← card_quotient_eq_abs_norm, ← card_quotient_eq_abs_norm]
          exact hj
        · rw [forget_galois_action_agrees, hj]
          exact hf y
      · exact Prod.ext rfl (forget_then_restrict_is_identity ⟨σ, hσ⟩)
    · rintro ⟨⟨v, j⟩, ⟨Q, h⟩⟩ -
      change φ h = (if h' : restrict_galois_to_rationals h ∈ H then phi_eval_on_decomposition φ ⟨restrict_galois_to_rationals h, h'⟩ else 0)
      rw [dif_pos (restrict_galois_to_rationals_witness h)]
      exact (congrArg φ (restrict_then_forget_is_identity h)).symm
  change averaged_galois_character_sum (K := ℚ) (induced_function H (phi_eval_on_decomposition φ)) p n / n = ∑ᶠ vj ∈ S, averaged_galois_character_sum φ vj.1 vj.2 / vj.2
  have hR : ∑ᶠ vj ∈ S, averaged_galois_character_sum φ vj.1 vj.2 / vj.2 = ∑ᶠ vj ∈ S,
      (Nat.card H : ℂ)⁻¹ * (Fintype.card Gal(M/ℚ)) * (X.ncard : ℂ)⁻¹ * (n : ℂ)⁻¹ *
        ∑ᶠ y ∈ prime_ideal_frobenius_condition_set (L := M) vj.1 vj.2, φ y.2 := by
    refine finsum_mem_congr rfl fun vj h_j_bound => ?_
    rw [← hC vj h_j_bound, averaged_galois_character_sum]
    ring
  rw [hR, ← mul_finsum_mem, ← hD, averaged_galois_character_sum, hA]
  ring

end spectral_character_approximation.galois_l_function
