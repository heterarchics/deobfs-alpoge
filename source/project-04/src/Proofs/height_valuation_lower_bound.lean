module
public import Proofs.torsion_bound_weierstrass
public import Proofs.height_valuation_bounds_2
public import Proofs.sl2z_modular_action
public import Proofs.sl2z_mod_p_reduction
public import Proofs.height_one_ramification

@[expose] public section

namespace valuation_height_bounds_4.entropy_structure

open diophantine_approximation_height_bounds IsDedekindDomain NumberField Real Module Polynomial UpperHalfPlane Filter
open scoped MatrixGroups NNReal Classical

private lemma valuation_lt_one_of_positive {F : Type} [Field F] [NumberField F]
    {v : HeightOneSpectrum (𝓞 F)} {x : F} (h : 0 < valuation_log_at v x) : v.valuation F x < 1 := by
  have h0 : v.valuation F x ≠ 0 := by
    intro h0
    simp [valuation_log_at, h0] at h
  unfold valuation_log_at at h
  rw [← WithZero.log_lt_log h0 one_ne_zero, WithZero.log_one]
  omega

private lemma positive_of_valuation_lt_one {F : Type} [Field F] [NumberField F]
    {v : HeightOneSpectrum (𝓞 F)} {x : F} (hx : x ≠ 0) (h : v.valuation F x < 1) :
    0 < valuation_log_at v x := by
  have h0 : v.valuation F x ≠ 0 := (Valuation.ne_zero_iff _).2 hx
  have hl := (WithZero.log_lt_log h0 one_ne_zero).2 h
  rw [WithZero.log_one] at hl
  unfold valuation_log_at
  omega

private lemma neg_j_invariant_torsion {F : Type} [Field F] [NumberField F] (v : HeightOneSpectrum (𝓞 F))
    (x : F) : valuation_log_at v (-x) = valuation_log_at v x := by
  simp [valuation_log_at, Valuation.map_neg]

private lemma valuation_of_naturals_bounded {K : Type} [Field K] (v : Valuation K ℝ≥0) (n : ℕ) :
    v (n : K) ≤ 1 := by
  induction n with
  | zero => simp
  | succ n ih =>
    push_cast
    exact v.map_add_le ih (by simp)

theorem main_height_lower_bound_j_invariant_torsion {L M M' : Type} [Field L] [NumberField L] [Field M] [NumberField M]
    [Algebra L M] [FiniteDimensional L M] [IsGalois L M] [Field M'] [NumberField M']
    [Algebra M M'] (ι : L →+* ℂ) {p : ℕ} [Fact p.Prime] (hp : 10 ^ 40 ≤ p) (τ : Fin 2 → ℍ) (j : Fin 2 → L) (ξ : Fin 2 → Fin 3 → (Fin 2 → ZMod p) → L)
    (hτ : ∀ i, ι (j i) = modular_j_invariant_ratio (τ i) ∧ j i ≠ 0 ∧ j i ≠ 1728 ∧ ∀ k v, ι (ξ i k v) = scaled_weierstrass_triple k p v (τ i))
    {κ : M →+* ℂ} {ζ : M} (hζ : IsPrimitiveRoot ζ p)
    (h_card_le_2 : κ.comp (algebraMap L M) = ι) {W : WeierstrassCurve L} (hΔ : W.Δ ≠ 0)
    (P : Weierstrass_cyclotomic_data L M W p κ ζ) (pow_j_le_w : j_invariant_variant W = j 0) (γ₀ : SL(2, ℤ)) (h_tau0_nonneg : P.τ = γ₀ • τ 0)
    (κ' : M' →+* ℂ) (hκ' : κ'.comp (algebraMap M M') = κ)
    (h_apply : ∀ c : ℕ, c = 0 ∨ c = 1728 → modular_values_in_subfield κ'.fieldRange p c)
    {t : ZMod p} {N A r : ℕ}
    {b : Fin r → ℍ → ℂ} {β : Fin r → ℕ → cyclotomic_subring p} {n : ℕ}
    {m : Matrix (Fin 2) (Fin 2) (ZMod p) → Fin r → Fin r → cyclotomic_subring p}
    {R : Matrix (Fin 2) (Fin 2) (ZMod p) → ℍ → ℍ → ℂ} (hR : kohnen_structure t N A r b β n m R)
    (ψ : Matrix (Fin 2) (Fin 2) (ZMod p)) (hψ : ψ.det = t) (e : ℕ) (hle : ∀ ψ' : Matrix (Fin 2) (Fin 2) (ZMod p), ψ'.det = t →
      AnalyticAt ℂ (fun z => R ψ' (τ 0) (ofComplex z)) (τ 1) ∧
        (e : ℕ∞) ≤ analyticOrderAt (fun z => R ψ' (τ 0) (ofComplex z)) (τ 1))
    (H : ℂ → ℂ) (hH : AnalyticAt ℂ H (τ 1))
    (h_poly_identity : ∀ᶠ z in nhds ((τ 1 : ℍ) : ℂ),
      R ψ (τ 0) (ofComplex z) = (modular_j_invariant_ratio (ofComplex z) - modular_j_invariant_ratio (τ 1)) ^ e * H z)
    (ρ : M') (hρ : κ' ρ = H (τ 1)) (h_delta_bound_4 : ρ ≠ 0) (w : HeightOneSpectrum (𝓞 L)) (w'' : HeightOneSpectrum (𝓞 M))
    (w' : HeightOneSpectrum (𝓞 M')) (h₁ : lies_over_height_one w' w'') (h₂ : lies_over_height_one w'' w) (g : ℝ)
    (hw : valuation_log_at w (6 * p : L) = 0 ∧ 0 ≤ valuation_log_at w (j 0) ∧ 0 < g ∧ g ≤ valuation_log_at w (j 0 - j 1) ∧
      (∀ c : L, c = 0 ∨ c = 1728 → 0 < valuation_log_at w (j 0 - c) → g ≤ valuation_log_at w (j 0 - c)) ∧
      ∃ S : Matrix (Fin 2) (Fin 2) (ZMod p), S.det = 1 ∧ (S.adjugate * ψ).trace = 0 ∧
        ∀ k v, v ≠ 0 → w.valuation L (ξ 1 k (S.mulVec v) - ξ 0 k v) < 1) :
    ((ramification_index_of_height_one (F := M) w' * ramification_index_of_height_one (F := L) w'' : ℕ) : ℝ) * ⌈g⌉₊ *
      ((N * ⌊(p : ℝ) ^ (1 / 4 : ℝ)⌋₊ : ℝ) / 3 - e) ≤ valuation_log_at w' ρ := by
  obtain ⟨h_j_pow_eq_w_pow, h_alg_elem_condition, hg, h_gj_eq_zero, alg_elem_in_bot_over_alg_closed, S, hS, pred_trace, h_xi_in_s⟩ := hw
  subst hκ'
  subst h_card_le_2
  set K := κ'.fieldRange with h_k_def_2
  obtain ⟨v', group_morphism_eq_of_hom_eq, hv'⟩ := valuation_from_height_embedding κ' w'' w' h₁
  let f : L →+* K := κ'.rangeRestrictField.comp ((algebraMap M M').comp (algebraMap L M))
  have hfe : ∀ (x : L) (y : ℂ) (hy : y ∈ K), (κ'.comp (algebraMap M M')).comp (algebraMap L M) x = y →
      (⟨y, hy⟩ : K) = f x := fun x y hy h => Subtype.ext h.symm
  have h_all_roots : ∀ y : ℂ, ∀ x : L, (κ'.comp (algebraMap M M')).comp (algebraMap L M) x = y → y ∈ K :=
    fun y x h => h ▸ ⟨algebraMap M M' (algebraMap L M x), rfl⟩
  set e₂ := ramification_index_of_height_one (F := L) w'' with h_e2_def
  set e₁ := ramification_index_of_height_one (F := M) w' with ram_index_def
  have he₂ : 0 < e₂ := w''.asIdeal.ramificationIdx_pos (𝓞 L)
  have he₁ : 0 < e₁ := w'.asIdeal.ramificationIdx_pos (𝓞 M)
  have hvf : ∀ x : L, x ≠ 0 → v' (f x) = (2 : ℝ≥0) ^ (-((e₂ : ℝ) * valuation_log_at w x)) := by
    intro x hx
    have h := group_morphism_eq_of_hom_eq (algebraMap L M x) ((_root_.map_ne_zero _).2 hx)
    rw [valuation_compatibility_algebra_map h₂] at h
    refine h.trans ?_
    rw [← NNReal.rpow_intCast]
    push_cast
    rfl
  have deficiency_bound : ∀ (x : L) (n : ℕ), (n : ℤ) ≤ valuation_log_at w x →
      v' (f x) ≤ (2 : ℝ≥0) ^ (-((e₂ : ℝ) * n)) := by
    intro x n hn
    by_cases hx : x = 0
    · simp [hx]
    rw [hvf x hx]
    apply NNReal.rpow_le_rpow_of_exponent_le one_le_two
    have : (n : ℝ) ≤ valuation_log_at w x := by exact_mod_cast hn
    exact neg_le_neg (mul_le_mul_of_nonneg_left this (Nat.cast_nonneg _))
  have valuation_lt_one_6 : ∀ x : L, w.valuation L x < 1 → v' (f x) < 1 := by
    intro x hx1
    by_cases hx : x = 0
    · simp [hx]
    rw [hvf x hx]
    apply NNReal.rpow_lt_one_of_one_lt_of_neg one_lt_two
    have h1 : (0 : ℝ) < valuation_log_at w x := by exact_mod_cast positive_of_valuation_lt_one hx hx1
    have h2 : (0 : ℝ) < e₂ := by exact_mod_cast he₂
    exact neg_neg_of_pos (mul_pos h2 h1)
  have hceil : ∀ o : ℤ, g ≤ o → ((⌈g⌉₊ : ℕ) : ℤ) ≤ o := by
    intro o ho
    have h1 := Nat.ceil_lt_add_one hg.le
    have h2 : (((⌈g⌉₊ : ℕ) : ℤ) : ℝ) < ((o + 1 : ℤ) : ℝ) := by push_cast; linarith
    exact Int.lt_add_one_iff.1 (by exact_mod_cast h2)
  set ε : ℝ≥0 := (2 : ℝ≥0) ^ (-((e₂ : ℝ) * ⌈g⌉₊)) with set_eps
  have hε : 0 < ε := NNReal.rpow_pos two_pos
  have epsilon_minus_one_mem : ε ≤ 1 := by
    rw [set_eps, ← NNReal.rpow_zero 2]
    apply NNReal.rpow_le_rpow_of_exponent_le one_le_two
    have : (0 : ℝ) ≤ (e₂ : ℝ) * ⌈g⌉₊ := by positivity
    linarith
  have sieve_bound : modular_j_invariant_ratio (τ 0) ∈ K := h_all_roots _ _ (hτ 0).1
  have hj₁ : modular_j_invariant_ratio (τ 1) ∈ K := h_all_roots _ _ (hτ 1).1
  have h_aeval_eq_4 : ∀ k a, scaled_weierstrass_triple k p a (τ 0) ∈ K := fun k a => h_all_roots _ _ ((hτ 0).2.2.2 k a)
  have h_sober_point_2 : ∀ k a, scaled_weierstrass_triple k p a (τ 1) ∈ K := fun k a => h_all_roots _ _ ((hτ 1).2.2.2 k a)
  have hHK : H (τ 1) ∈ K := hρ ▸ ⟨ρ, rfl⟩
  have hinj := ((κ'.comp (algebraMap M M')).comp (algebraMap L M)).injective
  have h0 : modular_j_invariant_ratio (τ 1) ≠ 0 := by
    rw [← (hτ 1).1]
    exact (_root_.map_ne_zero _).2 (hτ 1).2.1
  have h_1728_ne_zero : modular_j_invariant_ratio (τ 1) ≠ 1728 := by
    rw [← (hτ 1).1]
    intro h
    apply (hτ 1).2.2.1
    apply hinj
    rw [h, map_ofNat]
  have h_indexed_bound_4 : ∀ k a, a ≠ 0 → v' (⟨_, h_sober_point_2 k (S.mulVec a)⟩ - ⟨_, h_aeval_eq_4 k a⟩) < 1 := by
    intro k a ha
    rw [hfe _ _ _ ((hτ 1).2.2.2 k _), hfe _ _ _ ((hτ 0).2.2.2 k a), ← map_sub]
    exact valuation_lt_one_6 _ (h_xi_in_s k a ha)
  have h_approx_bound_7 : v' (⟨_, hj₁⟩ - ⟨_, sieve_bound⟩) ≤ ε := by
    rw [hfe _ _ _ (hτ 1).1, hfe _ _ _ (hτ 0).1, ← map_sub]
    apply deficiency_bound
    rw [← neg_sub, neg_j_invariant_torsion]
    exact hceil _ h_gj_eq_zero
  have hbound : v' ⟨H (τ 1), hHK⟩ ≤ ε ^ ((N * ⌊(p : ℝ) ^ (1 / 4 : ℝ)⌋₊ : ℝ) / 3 - e) := by
    have hell : ∀ c : ℕ, (c = 0 ∨ c = 1728) → 0 < valuation_log_at w (j 0 - c) →
        v' ⟨H (τ 1), hHK⟩ ≤ ε ^ ((N * ⌊(p : ℝ) ^ (1 / 4 : ℝ)⌋₊ : ℝ) / 3 - e) := by
      intro c hc hpos
      have supported_by_k : (c : L) = 0 ∨ (c : L) = 1728 := by
        rcases hc with rfl | rfl
        · simp
        · right; norm_num
      have hjc : w.valuation L (j_invariant_variant W - c) < 1 := by
        rw [pow_j_le_w]
        exact valuation_lt_one_of_positive hpos
      have h_v_le_eps : v' (⟨_, sieve_bound⟩ - (c : K)) ≤ ε := by
        rw [hfe _ _ _ (hτ 0).1, ← map_natCast f c, ← map_sub]
        exact deficiency_bound _ _ (hceil _ (alg_elem_in_bot_over_alg_closed _ supported_by_k hpos))
      have v_prime_bound : v' (⟨_, hj₁⟩ - (c : K)) ≤ ε := by
        have : (⟨_, hj₁⟩ - (c : K) : K) = (⟨_, hj₁⟩ - ⟨_, sieve_bound⟩) + (⟨_, sieve_bound⟩ - (c : K)) := by ring
        rw [this]
        exact v'.map_add_le h_approx_bound_7 h_v_le_eps
      exact pocklington_valuation_bound hp hζ hΔ P h₂ h_j_pow_eq_w_pow hc hjc K
        (fun x => ⟨algebraMap M M' x, rfl⟩) v' group_morphism_eq_of_hom_eq (h_apply c hc) hR ψ S hψ hS pred_trace (τ 0) (τ 1) γ₀
        h_tau0_nonneg sieve_bound hj₁ h0 h_1728_ne_zero h_aeval_eq_4 h_sober_point_2 h_indexed_bound_4 ε hε epsilon_minus_one_mem h_v_le_eps v_prime_bound e hle H hH.continuousAt h_poly_identity hHK
    by_cases hc0 : 0 < valuation_log_at w (j 0 - ((0 : ℕ) : L))
    · exact hell 0 (Or.inl rfl) hc0
    by_cases hc1 : 0 < valuation_log_at w (j 0 - ((1728 : ℕ) : L))
    · exact hell 1728 (Or.inr rfl) hc1
    simp only [Nat.cast_zero, sub_zero, not_lt] at hc0
    have order_ne_top : valuation_log_at w (j 0) = 0 := le_antisymm hc0 h_alg_elem_condition
    have hu : v' ⟨_, sieve_bound⟩ = 1 := by
      rw [hfe _ _ _ (hτ 0).1, hvf _ (hτ 0).2.1, order_ne_top]
      simp
    have hu' : v' (⟨_, sieve_bound⟩ - 1728) = 1 := by
      have kernel_nonzero : j 0 - 1728 ≠ 0 := sub_ne_zero.2 (hτ 0).2.2.1
      have hf : (⟨_, sieve_bound⟩ - 1728 : K) = f (j 0 - 1728) := by
        rw [hfe _ _ _ (hτ 0).1, map_sub, map_ofNat]
      apply le_antisymm
      · rw [sub_eq_add_neg]
        apply v'.map_add_le (le_of_eq hu)
        rw [Valuation.map_neg]
        exact_mod_cast valuation_of_naturals_bounded v' 1728
      · rw [hf, hvf _ kernel_nonzero, ← NNReal.rpow_zero 2]
        apply NNReal.rpow_le_rpow_of_exponent_le one_le_two
        have : (valuation_log_at w (j 0 - 1728) : ℝ) ≤ 0 := by exact_mod_cast (not_lt.1 (by exact_mod_cast hc1))
        have : (0 : ℝ) ≤ e₂ := Nat.cast_nonneg _
        nlinarith
    have h_not_in_ideal_3 : v' ((6 * p : ℕ) : K) = 1 := by
      have reduction_coordinate_height_dichotomy : (6 * p : L) ≠ 0 := by
        have : ((6 * p : ℕ) : L) ≠ 0 := Nat.cast_ne_zero.2 (by have := (Fact.out : p.Prime).pos; omega)
        exact_mod_cast this
      have : ((6 * p : ℕ) : K) = f (6 * p : L) := by rw [← map_natCast f]; push_cast; rfl
      rw [this, hvf _ reduction_coordinate_height_dichotomy, h_j_pow_eq_w_pow]
      simp
    have hcyc : ∀ x ∈ cyclotomic_subring p, x ∈ K := by
      have hle : cyclotomic_subring p ≤ K.toSubring := by
        rw [cyclotomic_subring, Subring.closure_le, Set.singleton_subset_iff]
        have hprim : IsPrimitiveRoot ((κ'.comp (algebraMap M M')) ζ) p :=
          hζ.map_of_injective (κ'.comp (algebraMap M M')).injective
        have house_pow_le_pow_house : ((ZMod.stdAddChar (1 : ZMod p) : ℂ)) ^ p = 1 := by
          rw [← AddChar.map_nsmul_eq_pow]
          simp
        obtain ⟨i, -, hi⟩ := hprim.eq_pow_of_pow_eq_one house_pow_le_pow_house
        rw [← hi]
        exact pow_mem (⟨algebraMap M M' ζ, rfl⟩ : (κ'.comp (algebraMap M M')) ζ ∈ K) i
      exact fun x hx => hle hx
    have hgen := valuation_bound_on_analytic_factor hp K v' hcyc h_not_in_ideal_3 hR ψ S hψ hS pred_trace (τ 0) (τ 1)
      sieve_bound hj₁ h0 h_1728_ne_zero hu hu' h_aeval_eq_4 h_sober_point_2 (h_indexed_bound_4 0) ε hε epsilon_minus_one_mem h_approx_bound_7 e hle H hH.continuousAt h_poly_identity hHK
    refine hgen.trans (NNReal.rpow_le_rpow_of_exponent_ge hε epsilon_minus_one_mem ?_)
    have : (0 : ℝ) ≤ (N * ⌊(p : ℝ) ^ (1 / 4 : ℝ)⌋₊ : ℝ) := by positivity
    linarith
  have h_power_eq_2 : (⟨H (τ 1), hHK⟩ : K) = ⟨κ' ρ, ρ, rfl⟩ := Subtype.ext hρ.symm
  rw [h_power_eq_2, hv' ρ h_delta_bound_4, set_eps, ← NNReal.rpow_mul] at hbound
  set x : ℝ := (N * ⌊(p : ℝ) ^ (1 / 4 : ℝ)⌋₊ : ℝ) / 3 - e
  have e1_pos : (0 : ℝ) < e₁ := by exact_mod_cast he₁
  have exp_nilpotent_intertiner : -(valuation_log_at w' ρ : ℝ) / e₁ ≤ -((e₂ : ℝ) * ⌈g⌉₊) * x := by
    by_contra hlt
    push Not at hlt
    exact absurd hbound (not_le.2 (NNReal.rpow_lt_rpow_of_exponent_lt one_lt_two hlt))
  rw [div_le_iff₀ e1_pos] at exp_nilpotent_intertiner
  push_cast
  nlinarith

end valuation_height_bounds_4.entropy_structure
