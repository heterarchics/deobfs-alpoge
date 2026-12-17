import Mathlib
import Proofs.hecke_character_lseries
import Proofs.hecke_frobenius_ideals
import Proofs.artin_l_function
import Proofs.arithmetic_frobenius_restriction
import Proofs.unramified_frobenius_abelian
import Proofs.frobenius_uniqueness

namespace invariant_function_structure

namespace artin_l_frobenius

open NumberField NumberField.InfinitePlace

noncomputable section

private theorem hecke_character_ideal_power {K L : Type} [Field K] [NumberField K] [Field L]
    [NumberField L] [Algebra K L] [IsGalois K L] (ψ : Gal(L/K) →* ℂˣ) {p : Ideal (𝓞 K)}
    (hp : p.IsMaximal) (hp0 : p ≠ ⊥) (n : ℕ) :
    L_function_partial_product K L ψ (p ^ n) = (ψ (main_conclusion_under_induction K L p) : ℂ) ^ n := by
  induction n with
  | zero => rw [pow_zero, pow_zero, Ideal.one_eq_top, artin_l_trivial_ideal]
  | succ n ih =>
    have hpn : p ^ n ≠ ⊥ := pow_ne_zero n hp0
    rw [pow_succ, artin_l_multiplicative ψ hpn hp0, ih, frobenius_artin_reciprolog_compatibility ψ hp hp0, pow_succ]

private theorem relative_norm_equals_under_ideal_pow_inertia {K E : Type} [Field K] [NumberField K] [Field E]
    [NumberField E] [Algebra K E] (P : Ideal (𝓞 E)) [P.IsMaximal] :
    Ideal.relNorm (𝓞 K) P = (P.under (𝓞 K)) ^ P.inertiaDeg (𝓞 K) := by
  have : PerfectField (FractionRing (𝓞 K)) := inferInstance
  exact Ideal.relNorm_eq_pow_of_isMaximal P (P.under (𝓞 K))

private theorem hecke_character_rel_norm_root_of_unity {K E L L' : Type} [Field K] [NumberField K]
    [Field E] [NumberField E] [Field L] [NumberField L] [Field L'] [NumberField L'] [Algebra K E]
    [Algebra E L'] [Algebra K L'] [Algebra K L] [Algebra L L'] [IsScalarTower K E L']
    [IsScalarTower K L L'] [IsGalois K L] [IsGalois K L'] [IsGalois E L']
    (hab : ∀ a b : Gal(L'/K), a * b = b * a) (ψ : Gal(L/K) →* ℂˣ) {Q : ℕ} {ζ : 𝓞 L'}
    (hζ : ζ ^ Q = 1) (P : Ideal (𝓞 E)) (p_eq_maximal_ideal : P.IsMaximal) (hPQ : ((Q : ℕ) : 𝓞 E) ∉ P)
    (h_diff_det_hyp : ¬ has_ramification_above K L' (P.under (𝓞 K))) :
    ∃ g : Gal(L'/E), L_function_partial_product K L ψ (Ideal.relNorm (𝓞 K) P) =
      ψ ((g.restrictScalars K).restrictNormal L) ∧ g • ζ = ζ ^ Ideal.absNorm P := by
  set p := P.under (𝓞 K) with poly_map_exists
  have pm_intertwining : p.IsMaximal := Ideal.IsMaximal.under (𝓞 K) P
  have hp0 : p ≠ ⊥ := Ring.ne_bot_of_isMaximal_of_not_isField pm_intertwining (RingOfIntegers.not_isField K)
  obtain ⟨P', h_preserved_data, h_maximal_lies_over⟩ : ∃ P' : Ideal (𝓞 L'), P'.IsMaximal ∧ P'.LiesOver P :=
    Ideal.exists_maximal_ideal_liesOver_of_isIntegral P
  have h_under_eq_2 : P'.under (𝓞 E) = P := (Ideal.LiesOver.over (P := P') (p := P)).symm
  have h_under_eq_p : P'.under (𝓞 K) = p := by rw [poly_map_exists, ← h_under_eq_2, Ideal.under_under]
  have h_inertia_trivial_2 : P'.inertia Gal(L'/K) = ⊥ := inertia_trivial_unramified_artin_l_frobenius h_diff_det_hyp P' h_under_eq_p
  have h_d_prime_eq : ¬ has_ramification_above E L' P := by
    rintro ⟨Q_nonneg_diagonal, h_lies_over, h_eq_poly, h_log_height_nonneg_2⟩
    apply h_log_height_nonneg_2
    have := h_lies_over
    have hK : Q_nonneg_diagonal.inertia Gal(L'/K) = ⊥ :=
      inertia_trivial_unramified_artin_l_frobenius h_diff_det_hyp Q_nonneg_diagonal (by rw [poly_map_exists, ← h_eq_poly, Ideal.under_under])
    rw [eq_bot_iff]
    intro σ hσ
    have h1 : σ.restrictScalars K ∈ Q_nonneg_diagonal.inertia Gal(L'/K) := by
      rw [Ideal.mem_inertia] at hσ ⊢
      exact hσ
    rw [hK, Subgroup.mem_bot] at h1
    rw [Subgroup.mem_bot]
    exact AlgEquiv.restrictScalars_injective K (h1.trans rfl)
  have h_galois_comm : ∀ a b : Gal(L'/E), a * b = b * a := fun a b =>
    AlgEquiv.restrictScalars_injective K (hab (a.restrictScalars K) (b.restrictScalars K))
  set g := main_conclusion_under_induction E L' P with g_def
  have hg : IsArithFrobAt (𝓞 E) g P' := unramified_frobenius_is_arith_frob h_galois_comm p_eq_maximal_ideal h_d_prime_eq P' h_under_eq_2
  set F := main_conclusion_under_induction K L' p with h_theta_zero_linear
  have hF : IsArithFrobAt (𝓞 K) F P' := unramified_frobenius_is_arith_frob hab pm_intertwining h_diff_det_hyp P' h_under_eq_p
  have squared_polynomial_bound : g.restrictScalars K = F ^ P.inertiaDeg (𝓞 K) := by
    have h := frob_restriction_inertia_decomp (K := K) P' g hg F hF
    rw [h_inertia_trivial_2, Subgroup.mem_bot, h_under_eq_2, mul_inv_eq_one] at h
    exact h
  set P'' := P'.under (𝓞 L) with h_p_under_o
  have h_under_eq_p_3 : P''.under (𝓞 K) = p := by rw [Ideal.under_under, h_under_eq_p]
  have h_norm_bound_7 : IsArithFrobAt (𝓞 K) (F.restrictNormal L) P'' :=
    frob_restricts_to_frob P' F hF
  have h_sum_squares_eq_p : ∀ a b : Gal(L/K), a * b = b * a := by
    intro a b
    obtain ⟨a', rfl⟩ := AlgEquiv.restrictNormalHom_surjective (F := K) (K₁ := L) L' a
    obtain ⟨b', rfl⟩ := AlgEquiv.restrictNormalHom_surjective (F := K) (K₁ := L) L' b
    rw [← map_mul, ← map_mul, hab]
  have h_inertia_trivial : P''.inertia Gal(L/K) = ⊥ := by
    rw [artin_l_function_frobenius.trivial_inertia_iff_unramified]
    have h1 : P'.ramificationIdx (𝓞 K) = 1 := artin_l_function_frobenius.trivial_inertia_iff_unramified.mp h_inertia_trivial_2
    have h2 := Ideal.ramificationIdx_tower (R := 𝓞 K) (q := P'') (r := P')
    rw [h1] at h2
    exact Nat.eq_one_of_mul_eq_one_right h2.symm
  have h_martingale_eq : main_conclusion_under_induction K L p = F.restrictNormal L := by
    rw [← h_under_eq_p_3]
    exact arith_frob_eq_frobenius h_sum_squares_eq_p P'' h_inertia_trivial _ h_norm_bound_7
  refine ⟨g, ?_, ?_⟩
  · rw [relative_norm_equals_under_ideal_pow_inertia P, hecke_character_ideal_power ψ pm_intertwining hp0, h_martingale_eq, squared_polynomial_bound]
    have h3 : (F ^ P.inertiaDeg (𝓞 K)).restrictNormal L =
        (F.restrictNormal L) ^ P.inertiaDeg (𝓞 K) :=
      map_pow (AlgEquiv.restrictNormalHom (F := K) (K₁ := L') L) F _
    rw [h3, map_pow, Units.val_pow_eq_pow_val]
  · have h_prime_le : ((Q : ℕ) : 𝓞 L') ∉ P' := by
      intro h
      apply hPQ
      rw [← h_under_eq_2, Ideal.under, Ideal.mem_comap, map_natCast]
      exact h
    rw [arith_frob_root_of_unity g P' hg hζ h_prime_le, h_under_eq_2]

theorem hecke_character_general_ideal_root_of_unity {K E L L' : Type} [Field K] [NumberField K] [Field E]
    [NumberField E] [Field L] [NumberField L] [Field L'] [NumberField L'] [Algebra K E]
    [Algebra E L'] [Algebra K L'] [Algebra K L] [Algebra L L'] [IsScalarTower K E L']
    [IsScalarTower K L L'] [IsGalois K L] [IsGalois K L'] [IsGalois E L']
    (hab : ∀ a b : Gal(L'/K), a * b = b * a) (ψ : Gal(L/K) →* ℂˣ) {Q : ℕ} {ζ : 𝓞 L'}
    (hζ : ζ ^ Q = 1) {J : Ideal (𝓞 E)} (left_kernel_of_one_minus_eps : J ≠ ⊥)
    (hbound_3 : IsCoprime J (Ideal.span {(Q : 𝓞 E)}))
    (h_maximal_ideal : ∀ P : Ideal (𝓞 E), P.IsMaximal → J ≤ P → ¬ has_ramification_above K L' (P.under (𝓞 K))) :
    ∃ g : Gal(L'/E), L_function_partial_product K L ψ (Ideal.relNorm (𝓞 K) J) =
      ψ ((g.restrictScalars K).restrictNormal L) ∧ g • ζ = ζ ^ Ideal.absNorm J := by
  revert left_kernel_of_one_minus_eps hbound_3 h_maximal_ideal
  refine UniqueFactorizationMonoid.induction_on_prime J ?_ ?_ ?_
  · intro left_kernel_of_one_minus_eps
    exact absurd Ideal.zero_eq_bot left_kernel_of_one_minus_eps
  · intro x hx _ _ _
    rw [Ideal.isUnit_iff.mp hx]
    refine ⟨1, ?_, ?_⟩
    · rw [Ideal.relNorm_top, artin_l_trivial_ideal]
      have h1 : ((1 : Gal(L'/E)).restrictScalars K).restrictNormal L = 1 :=
        map_one ((AlgEquiv.restrictNormalHom (F := K) (K₁ := L') L).comp
          (AlgEquiv.restrictScalarsHom (S := E) (A := L') K))
      rw [h1, map_one, Units.val_one]
    · rw [← Ideal.one_eq_top, map_one, pow_one, one_smul]
  · intro B P hB hP ih left_kernel_of_one_minus_eps hbound_3 h_maximal_ideal
    have hP0 : P ≠ ⊥ := hP.ne_zero
    have p_eq_maximal_ideal : P.IsMaximal := ((Ideal.prime_iff_isPrime hP0).mp hP).isMaximal hP0
    have hB0 : B ≠ ⊥ := hB
    have hPQ' : IsCoprime P (Ideal.span {(Q : 𝓞 E)}) := hbound_3.of_mul_left_left
    have h_common_denom_2 : IsCoprime B (Ideal.span {(Q : 𝓞 E)}) := hbound_3.of_mul_left_right
    have hPQ : ((Q : ℕ) : 𝓞 E) ∉ P := by
      intro h
      have h3 : P ⊔ Ideal.span {(Q : 𝓞 E)} = ⊤ := Ideal.isCoprime_iff_sup_eq.mp hPQ'
      exact p_eq_maximal_ideal.ne_top (top_le_iff.mp
        (h3 ▸ sup_le le_rfl ((Ideal.span_singleton_le_iff_mem P).mpr h)))
    have h_no_ramification_4 : ¬ has_ramification_above K L' (P.under (𝓞 K)) := h_maximal_ideal P p_eq_maximal_ideal Ideal.mul_le_left
    have h_maximal_ideal_3 : ∀ R : Ideal (𝓞 E), R.IsMaximal → B ≤ R →
        ¬ has_ramification_above K L' (R.under (𝓞 K)) :=
      fun R hR h_b_le_c_n => h_maximal_ideal R hR (le_trans Ideal.mul_le_right h_b_le_c_n)
    obtain ⟨g1, h1, h_coeff_eq_15⟩ := hecke_character_rel_norm_root_of_unity hab ψ hζ P p_eq_maximal_ideal hPQ h_no_ramification_4
    obtain ⟨g2, h2, h2'⟩ := ih hB0 h_common_denom_2 h_maximal_ideal_3
    refine ⟨g1 * g2, ?_, ?_⟩
    · have h_remaining_assumption : Ideal.relNorm (𝓞 K) P ≠ ⊥ := fun h => hP0 (Ideal.relNorm_eq_bot_iff.mp h)
      have hnB : Ideal.relNorm (𝓞 K) B ≠ ⊥ := fun h => hB0 (Ideal.relNorm_eq_bot_iff.mp h)
      rw [map_mul, artin_l_multiplicative ψ h_remaining_assumption hnB, h1, h2]
      have h4 : ((g1 * g2).restrictScalars K).restrictNormal L =
          (g1.restrictScalars K).restrictNormal L * (g2.restrictScalars K).restrictNormal L :=
        map_mul ((AlgEquiv.restrictNormalHom (F := K) (K₁ := L') L).comp
          (AlgEquiv.restrictScalarsHom (S := E) (A := L') K)) g1 g2
      rw [h4, map_mul, Units.val_mul]
    · rw [mul_smul, h2', smul_pow', h_coeff_eq_15, map_mul, pow_mul]

end

end artin_l_frobenius

end invariant_function_structure
