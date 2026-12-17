module

public import Proofs.artin_l_function_series

@[expose] public section

namespace spectral_character_approximation.galois_l_function

open NumberField IsDedekindDomain

variable {K L : Type} [Field K] [NumberField K] [Field L] [NumberField L] [Algebra K L]

namespace frobenius_inertia_membership

variable [IsGalois K L]

theorem frobenius_power_congruence_galois_l_function {Q : Ideal (𝓞 L)} {σ : Gal(L/K)} (hσ : IsArithFrobAt (𝓞 K) σ Q)
    (j : ℕ) (y : 𝓞 L) :
    σ ^ j • y - y ^ (Nat.card (𝓞 K ⧸ Q.under (𝓞 K)) ^ j) ∈ Q := by
  rw [← Ideal.Quotient.eq]
  induction j with
  | zero => simp
  | succ j ih =>
    have h1 : Ideal.Quotient.mk Q (σ • (σ ^ j • y)) =
        Ideal.Quotient.mk Q ((σ ^ j • y) ^ Nat.card (𝓞 K ⧸ Q.under (𝓞 K))) :=
      Ideal.Quotient.eq.mpr (by simpa using hσ (σ ^ j • y))
    rw [pow_succ', mul_smul, h1, map_pow, ih, ← map_pow, ← pow_mul, ← pow_succ]

theorem frobenius_pair_membership {v : HeightOneSpectrum (𝓞 K)} {Q : Ideal (𝓞 L)} [hQ : Q.IsPrime]
    (boolean_component_weight : Q.comap (algebraMap (𝓞 K) (𝓞 L)) = v.asIdeal) {σ : Gal(L/K)}
    (hσ : IsArithFrobAt (𝓞 K) σ Q) (j : ℕ) : (Q, σ ^ j) ∈ prime_ideal_frobenius_condition_set (L := L) v j := by
  refine ⟨hQ, boolean_component_weight, fun y => ?_⟩
  have h := frobenius_power_congruence_galois_l_function hσ j y
  rwa [show Q.under (𝓞 K) = v.asIdeal from boolean_component_weight] at h

theorem frobenius_ratio_in_inertia {v : HeightOneSpectrum (𝓞 K)} {j : ℕ} {Q : Ideal (𝓞 L)}
    {g τ : Gal(L/K)} (hg : (Q, g) ∈ prime_ideal_frobenius_condition_set (L := L) v j)
    (hτ : (Q, τ) ∈ prime_ideal_frobenius_condition_set (L := L) v j) : g * τ⁻¹ ∈ Q.inertia Gal(L/K) := by
  intro x
  simpa [mul_smul] using sub_mem (hg.2.2 (τ⁻¹ • x)) (hτ.2.2 (τ⁻¹ • x))

theorem inertia_gal_action_preserves_membership {v : HeightOneSpectrum (𝓞 K)} {j : ℕ} {x : Ideal (𝓞 L) × Gal(L/K)}
    (hx : x ∈ prime_ideal_frobenius_condition_set (L := L) v j) {h : Gal(L/K)} (hh : h ∈ x.1.inertia Gal(L/K)) :
    (x.1, h * x.2) ∈ prime_ideal_frobenius_condition_set (L := L) v j := by
  refine ⟨hx.1, hx.2.1, fun y => ?_⟩
  have h2 := add_mem (hh (x.2 • y)) (hx.2.2 y)
  rwa [sub_add_sub_cancel, ← mul_smul] at h2

end frobenius_inertia_membership

theorem frobenius_sum_equals_character_power [IsGalois K L] (ψ : Gal(L/K) →* ℂˣ) (c : HeckeCharacter K)
    (hc : is_arith_frob_condition ψ c) (v : HeightOneSpectrum (𝓞 K)) (j : ℕ) (hj : 1 ≤ j) :
    averaged_galois_character_sum (fun g => (ψ g : ℂ)) v j = c.toFun v.asIdeal ^ j := by
  classical
  simp only [averaged_galois_character_sum]
  set S := prime_ideal_frobenius_condition_set (L := L) v j with h_s_def_2
  have h_finite_5 : S.Finite := by
    refine ((IsDedekindDomain.primesOver_finite v.asIdeal (𝓞 L)).prod
      (Set.finite_univ (α := Gal(L/K)))).subset ?_
    rintro ⟨Q, g⟩ ⟨hQ, boolean_component_weight, -⟩
    exact ⟨⟨hQ, ⟨boolean_component_weight.symm⟩⟩, Set.mem_univ _⟩
  have h_value_group := v.isMaximal
  obtain ⟨Q₀, lies_over_maximal, h_maximal_ideal_4⟩ := Ideal.exists_maximal_ideal_liesOver_of_isIntegral (S := 𝓞 L) v.asIdeal
  obtain ⟨σ₀, h_convolution⟩ := IsArithFrobAt.exists_of_isInvariant (𝓞 K) Gal(L/K) Q₀
  have h_nilpotent_2 : (Q₀, σ₀ ^ j) ∈ S := frobenius_inertia_membership.frobenius_pair_membership h_maximal_ideal_4.over.symm h_convolution j
  have hcard : (S.ncard : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Set.ncard_ne_zero_of_mem h_nilpotent_2 h_finite_5)
  set F := h_finite_5.toFinset with h_theta_zero_linear
  have hmaps : ∀ x ∈ F, Prod.fst x ∈ F.image Prod.fst := fun x hx => Finset.mem_image_of_mem _ hx
  have key : ∀ Q ∈ F.image Prod.fst, ∑ x ∈ F with x.1 = Q, (ψ x.2 : ℂ) =
      ∑ x ∈ F with x.1 = Q, c.toFun v.asIdeal ^ j := by
    intro Q hQ
    obtain ⟨x₀, h_mem_image_3, rfl⟩ := Finset.mem_image.mp hQ
    have hx₀ : x₀ ∈ S := h_finite_5.mem_toFinset.mp h_mem_image_3
    haveI : x₀.1.IsPrime := hx₀.1
    have under_eq_p'' : x₀.1.under (𝓞 K) = v.asIdeal := hx₀.2.1
    haveI : x₀.1.IsMaximal :=
      Ideal.isMaximal_of_isIntegral_of_isMaximal_under x₀.1 (by rw [under_eq_p'']; exact h_value_group)
    obtain ⟨σ, hσ⟩ := IsArithFrobAt.exists_of_isInvariant (𝓞 K) Gal(L/K) x₀.1
    have hrec := hc x₀.1 σ hσ
    rw [under_eq_p''] at hrec
    have hτ : (x₀.1, σ ^ j) ∈ S := frobenius_inertia_membership.frobenius_pair_membership hx₀.2.1 hσ j
    by_cases posDef_trivial_identity : ∀ g ∈ x₀.1.inertia Gal(L/K), ψ g = 1
    · rw [if_pos posDef_trivial_identity] at hrec
      refine Finset.sum_congr rfl fun x hx => ?_
      obtain ⟨hxF, hxQ⟩ := Finset.mem_filter.mp hx
      have hxS : (x₀.1, x.2) ∈ S := by rw [← hxQ]; exact h_finite_5.mem_toFinset.mp hxF
      have h1 := posDef_trivial_identity _ (frobenius_inertia_membership.frobenius_ratio_in_inertia hxS hτ)
      rw [map_mul, map_inv, mul_inv_eq_one, map_pow] at h1
      rw [hrec, h1, Units.val_pow_eq_pow_val]
    · rw [if_neg posDef_trivial_identity] at hrec
      rw [hrec, zero_pow (by omega), Finset.sum_const_zero]
      push_neg at posDef_trivial_identity
      obtain ⟨h₀, hh₀, hψ⟩ := posDef_trivial_identity
      have h_approx_cond_14 : ∑ x ∈ F with x.1 = x₀.1, (ψ x.2 : ℂ) =
          ∑ x ∈ F with x.1 = x₀.1, (ψ h₀ : ℂ) * (ψ x.2 : ℂ) := by
        refine Finset.sum_nbij' (fun x => (x.1, h₀⁻¹ * x.2)) (fun x => (x.1, h₀ * x.2))
          ?_ ?_ ?_ ?_ ?_
        · intro x hx
          obtain ⟨hxF, hxQ⟩ := Finset.mem_filter.mp hx
          refine Finset.mem_filter.mpr ⟨h_finite_5.mem_toFinset.mpr ?_, hxQ⟩
          exact frobenius_inertia_membership.inertia_gal_action_preserves_membership (h_finite_5.mem_toFinset.mp hxF) (hxQ ▸ inv_mem hh₀)
        · intro x hx
          obtain ⟨hxF, hxQ⟩ := Finset.mem_filter.mp hx
          refine Finset.mem_filter.mpr ⟨h_finite_5.mem_toFinset.mpr ?_, hxQ⟩
          exact frobenius_inertia_membership.inertia_gal_action_preserves_membership (h_finite_5.mem_toFinset.mp hxF) (hxQ ▸ hh₀)
        · intro x _
          simp
        · intro x _
          simp
        · intro x _
          simp
      have ha : (ψ h₀ : ℂ) ≠ 1 := fun h => hψ (Units.val_eq_one.mp h)
      rw [← Finset.mul_sum] at h_approx_cond_14
      have h2 : ((ψ h₀ : ℂ) - 1) * ∑ x ∈ F with x.1 = x₀.1, (ψ x.2 : ℂ) = 0 := by
        rw [sub_mul, one_mul, ← h_approx_cond_14, sub_self]
      exact (mul_eq_zero.mp h2).resolve_left (sub_ne_zero.mpr ha)
  have hsum : ∑ᶠ x ∈ S, (ψ x.2 : ℂ) = S.ncard * c.toFun v.asIdeal ^ j := by
    rw [finsum_mem_eq_finite_toFinset_sum _ h_finite_5, Set.ncard_eq_toFinset_card S h_finite_5, ← h_theta_zero_linear,
      ← Finset.sum_fiberwise_of_maps_to hmaps, Finset.sum_congr rfl key,
      Finset.sum_fiberwise_of_maps_to hmaps, Finset.sum_const, nsmul_eq_mul]
  rw [hsum, mul_div_cancel_left₀ _ hcard]

end spectral_character_approximation.galois_l_function
