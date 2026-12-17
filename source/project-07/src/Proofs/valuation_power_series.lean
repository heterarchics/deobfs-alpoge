module
public import Proofs.valuation_approximation_mono
public import Proofs.elliptic_invariants_lattice
import Proofs.lattice_equiv_j_invariant
import Proofs.qexpansion_algebra
import Proofs.power_series_multidiff

@[expose] public section

namespace valuation_height_bounds_4

open diophantine_approximation_height_bounds IsDedekindDomain NumberField Real Module UpperHalfPlane Matrix
open scoped MatrixGroups Classical

private lemma sl2_mulVec_nonzero {p : ℕ} (g : SL(2, ℤ)) {b : Fin 2 → ZMod p} (hb : b ≠ 0) :
    (g.1.map ((↑) : ℤ → ZMod p)).mulVec b ≠ 0 := by
  intro h
  have det_bound_divisibility : (g.1.map ((↑) : ℤ → ZMod p)).det = 1 := by
    have h1 := (Int.castRingHom (ZMod p)).map_det g.1
    rw [g.2, map_one] at h1
    exact h1.symm
  apply hb
  have := congrArg (Matrix.mulVec (g.1.map ((↑) : ℤ → ZMod p)).adjugate) h
  rwa [Matrix.mulVec_mulVec, Matrix.adjugate_mul, det_bound_divisibility, one_smul, Matrix.one_mulVec,
    Matrix.mulVec_zero] at this

private lemma valuation_of_root_of_unity_nonneg {Ω : Type} [Field Ω] (ν : AddValuation Ω (WithTop ℝ))
    {p : ℕ} (hp : 0 < p) {ω : Ω} (hω : ω ^ p = 1) : 0 ≤ ν ω := by
  have h := congrArg ν hω
  rw [AddValuation.map_pow, AddValuation.map_one] at h
  induction hc : ν ω using WithTop.recTopCoe with
  | top => exact le_top
  | coe c =>
    rw [hc, ← WithTop.coe_nsmul, nsmul_eq_mul, WithTop.coe_eq_zero] at h
    rw [(mul_eq_zero.1 h).resolve_left (by exact_mod_cast hp.ne'), WithTop.coe_zero]

private lemma valuation_of_cyclotomic_element_nonneg {Ω : Type} [Field Ω]
    (ν : AddValuation Ω (WithTop ℝ)) {p : ℕ} [Fact p.Prime] (κ : cyclotomic_subring p →+* Ω)
    (z : cyclotomic_subring p) : 0 ≤ ν (κ z) := by
  obtain ⟨z, hz⟩ := z
  induction hz using Subring.closure_induction with
  | mem x hx =>
    rw [Set.mem_singleton_iff] at hx
    subst hx
    refine valuation_of_root_of_unity_nonneg ν (Fact.out : p.Prime).pos ?_
    rw [← map_pow, ← map_one κ]
    refine congrArg κ (Subtype.ext ?_)
    change ((ZMod.stdAddChar (1 : ZMod p) : ℂ)) ^ p = 1
    rw [← AddChar.map_nsmul_eq_pow]
    simp
  | zero =>
    change 0 ≤ ν (κ 0)
    rw [map_zero, AddValuation.map_zero]
    exact le_top
  | one =>
    change 0 ≤ ν (κ 1)
    rw [map_one, AddValuation.map_one]
  | add x y hx hy ihx ihy =>
    change 0 ≤ ν (κ (⟨x, hx⟩ + ⟨y, hy⟩))
    rw [map_add]
    exact AddValuation.map_le_add ν ihx ihy
  | neg x hx ih =>
    change 0 ≤ ν (κ (-⟨x, hx⟩))
    rwa [map_neg, AddValuation.map_neg]
  | mul x y hx hy ihx ihy =>
    change 0 ≤ ν (κ (⟨x, hx⟩ * ⟨y, hy⟩))
    rw [map_mul, AddValuation.map_mul]
    exact add_nonneg ihx ihy

private lemma valuation_of_polynomial_eval_nonneg {Ω A : Type} [Field Ω] [CommRing A]
    (ν : AddValuation Ω (WithTop ℝ)) (κ : A →+* Ω) (hκ : ∀ z, 0 ≤ ν (κ z)) {x : Ω} (hx : 0 ≤ ν x)
    (Q : Polynomial A) : 0 ≤ ν (Q.eval₂ κ x) := by
  rw [Polynomial.eval₂_eq_sum_range]
  refine AddValuation.map_le_sum ν fun i _ => ?_
  rw [AddValuation.map_mul, AddValuation.map_pow]
  exact add_nonneg (hκ _) (nsmul_nonneg hx i)

private lemma power_series_truncation_divisibility_valuation_height_bounds_5 {A : Type} [CommRing A] {S₀ S₁ J : PowerSeries A}
    (h : S₀ * S₀ = J * S₁) {n : ℕ} {a₀ a₁ b : Polynomial A}
    (h₀ : ∀ d < n, a₀.coeff d = PowerSeries.coeff d S₀)
    (h₁ : ∀ d < n, a₁.coeff d = PowerSeries.coeff d S₁)
    (hb : ∀ d < n, b.coeff d = PowerSeries.coeff d J) :
    Polynomial.X ^ n ∣ a₀ * a₀ - b * a₁ := by
  refine Polynomial.X_pow_dvd_iff.2 fun d hd => ?_
  have key : ∀ (u v : Polynomial A) (U V : PowerSeries A),
      (∀ d < n, u.coeff d = PowerSeries.coeff d U) → (∀ d < n, v.coeff d = PowerSeries.coeff d V) →
      (u * v).coeff d = PowerSeries.coeff d (U * V) := by
    intro u v U V hu boolean_component_weight
    rw [Polynomial.coeff_mul, PowerSeries.coeff_mul]
    refine Finset.sum_congr rfl fun k hk => ?_
    have hk' := Finset.HasAntidiagonal.mem_antidiagonal.1 hk
    rw [hu _ (by omega), boolean_component_weight _ (by omega)]
  rw [Polynomial.coeff_sub, key _ _ _ _ h₀ h₀, key _ _ _ _ hb h₁, h, sub_self]

private lemma power_series_divisibility_substitution {p : ℕ} (hp : 0 < p) {c : ℕ → ℤ}
    (hc : qparam_expansion_property 1 1 modular_j_invariant_ratio fun i => (c i : ℂ)) :
    has_sum_qparam_condition p p modular_j_invariant_ratio (PowerSeries.mk fun r => if p ∣ r then ((c (r / p) : ℤ) : ℂ) else 0) := by
  intro τ
  have hq : Function.Periodic.qParam p (τ : ℂ) ^ p =
      Function.Periodic.qParam ((1 : ℕ) : ℝ) (τ : ℂ) := by
    have hp' : (p : ℂ) ≠ 0 := Nat.cast_ne_zero.2 hp.ne'
    rw [Function.Periodic.qParam, Function.Periodic.qParam, ← Complex.exp_nat_mul]
    congr 1
    push_cast
    field_simp
  have hinj : Function.Injective fun i : ℕ => p * i := mul_right_injective₀ hp.ne'
  refine (hinj.hasSum_iff ?_).1 ?_
  · intro r hr
    have hr' : ¬ p ∣ r := fun ⟨i, hi⟩ => hr ⟨i, hi.symm⟩
    simp [hr']
  · have h := hc.2 τ
    rw [pow_one, ← hq] at h
    convert h using 1
    funext i
    simp [Nat.mul_div_cancel_left _ hp, pow_mul]

private lemma power_series_product_identity_mod_p (noetherian_implies_local_constancy : theta_cubic_identities) {p : ℕ} [Fact p.Prime] {c : ℕ → ℤ}
    (hc : qparam_expansion_property 1 1 modular_j_invariant_ratio fun i => (c i : ℂ)) (b : Fin 2 → ZMod p)
    {β₀ β₁ : ℕ → cyclotomic_subring p}
    (h₀ : qparam_expansion_property p p (fun τ => power_of_twelve_p 0 p * scaled_weierstrass_triple 0 p b τ) fun i => β₀ i)
    (h₁ : qparam_expansion_property p p (fun τ => power_of_twelve_p 1 p * scaled_weierstrass_triple 1 p b τ) fun i => β₁ i) :
    PowerSeries.mk β₀ * PowerSeries.mk β₀ =
      ((PowerSeries.mk fun r => if p ∣ r then ((c (r / p) : ℤ) : cyclotomic_subring p) else 0) -
        1728 * PowerSeries.X ^ p) * PowerSeries.mk β₁ := by
  have hp : 0 < p := (Fact.out : p.Prime).pos
  have q₀ : has_sum_qparam_condition p p (fun τ => power_of_twelve_p 0 p * scaled_weierstrass_triple 0 p b τ)
      (PowerSeries.mk fun i => (β₀ i : ℂ)) := fun τ => by simpa using h₀.2 τ
  have q₁ : has_sum_qparam_condition p p (fun τ => power_of_twelve_p 1 p * scaled_weierstrass_triple 1 p b τ)
      (PowerSeries.mk fun i => (β₁ i : ℂ)) := fun τ => by simpa using h₁.2 τ
  have qparam_has_sum : has_sum_qparam_condition p p (fun _ => 1) (PowerSeries.X ^ p) := by
    intro τ
    convert hasSum_single (f := fun n => PowerSeries.coeff n (PowerSeries.X ^ p : PowerSeries ℂ) *
      Function.Periodic.qParam p (τ : ℂ) ^ n) p ?_ using 1
    · simp
    · intro n hn
      simp [PowerSeries.coeff_X_pow, hn]
  have rat_matrix_to_real_matrix := ((power_series_divisibility_substitution hp hc).sub_2 (qparam_has_sum.qexpansion_smul 1728)).mul hp q₁
  have rational_to_complex_matrix_embedding := q₀.mul hp q₀
  have h_sum_elim_eq : (fun τ => (power_of_twelve_p 0 p * scaled_weierstrass_triple 0 p b τ) *
      (power_of_twelve_p 0 p * scaled_weierstrass_triple 0 p b τ)) =
      fun τ => (modular_j_invariant_ratio τ - 1728 * 1) * (power_of_twelve_p 1 p * scaled_weierstrass_triple 1 p b τ) := by
    funext τ
    have hm : (power_of_twelve_p 1 p : ℂ) = (power_of_twelve_p 0 p : ℂ) ^ 2 := by
      simp [power_of_twelve_p]
    rw [hm]
    linear_combination (power_of_twelve_p 0 p : ℂ) ^ 2 * (noetherian_implies_local_constancy p b τ).1
  rw [h_sum_elim_eq] at rational_to_complex_matrix_embedding
  have h_admissible_representability := has_sum_qparam_condition.unique_2 hp rational_to_complex_matrix_embedding rat_matrix_to_real_matrix
  apply PowerSeries.map_injective (cyclotomic_subring p).subtype Subtype.val_injective
  have e : ∀ β : ℕ → cyclotomic_subring p, (PowerSeries.mk β).map (cyclotomic_subring p).subtype =
      PowerSeries.mk fun i => (β i : ℂ) := fun β => by
    ext i
    simp
  rw [map_mul, map_mul, map_sub, map_mul, map_pow, PowerSeries.map_X, map_ofNat, e, e, e, h_admissible_representability,
    map_ofNat]
  congr 3
  funext r
  split_ifs <;> simp

private lemma valuation_bound_on_j_minus_s_times_y1 {Ω : Type} [Field Ω] (ν : AddValuation Ω (WithTop ℝ))
    {y₀ y₁ J t₀ t₁ s : Ω} {Λ : WithTop ℝ} (hΛ : 0 ≤ Λ) (hy : y₀ * y₀ = J * y₁) (ht₀ : 0 ≤ ν t₀)
    (hs : 0 ≤ ν s) (h₀ : Λ ≤ ν (y₀ - t₀)) (h₁ : Λ ≤ ν (y₁ - t₁)) (h : Λ ≤ ν (t₀ * t₀ - s * t₁)) :
    Λ ≤ ν ((J - s) * y₁) := by
  have e : (J - s) * y₁ =
      (y₀ - t₀) * ((y₀ - t₀) + t₀ + t₀) + (t₀ * t₀ - s * t₁) - s * (y₁ - t₁) := by
    linear_combination -hy
  rw [e]
  refine AddValuation.map_le_sub ν (AddValuation.map_le_add ν ?_ h) ?_
  · rw [AddValuation.map_mul]
    exact le_add_of_le_of_nonneg h₀
      (AddValuation.map_le_add ν (AddValuation.map_le_add ν (hΛ.trans h₀) ht₀) ht₀)
  · rw [AddValuation.map_mul]
    exact le_add_of_nonneg_of_le hs h₁

private lemma exists_nonzero_vector_nonvanishing (h_tau : distinct_vectors_ratio_approximation) (left_kernel_of_one_minus_eps : j_equals_analytic_j_valuation_height_bounds_5) (p : ℕ)
    [Fact p.Prime] {τ : ℍ} (hτ : modular_j_invariant_ratio τ ≠ 0) :
    ∃ a : Fin 2 → ZMod p, a ≠ 0 ∧ scaled_weierstrass_triple 1 p a τ ≠ 0 := by
  rw [← left_kernel_of_one_minus_eps τ, j_invariant_ratio, div_ne_zero_iff] at hτ
  have hc : eisenstein_g2_scaled τ ≠ 0 := fun h => hτ.1 (by rw [h]; norm_num)
  have ha : (![1, 0] : Fin 2 → ZMod p) ≠ 0 := fun h => by simpa using congrFun h 0
  have hb : (![0, 1] : Fin 2 → ZMod p) ≠ 0 := fun h => by simpa using congrFun h 1
  have kernel_nonzero := (h_tau p ![1, 0] ![0, 1] ha hb (fun h => by simpa using congrFun h 0)
    (fun h => by simpa using congrFun h 0)).1 τ
  have key : ∀ a : Fin 2 → ZMod p, weierstrass_p_at_lattice_point p a τ ≠ 0 → scaled_weierstrass_triple 1 p a τ ≠ 0 := fun a h =>
    div_ne_zero (mul_ne_zero (pow_ne_zero _ hc) (pow_ne_zero _ h)) hτ.2
  by_cases h : weierstrass_p_at_lattice_point p ![1, 0] τ = 0
  · exact ⟨_, hb, key _ fun h' => kernel_nonzero (h.trans h'.symm)⟩
  · exact ⟨_, ha, key _ h⟩

variable {F L : Type} [Field F] [NumberField F] [Field L] [NumberField L] [Algebra F L]

theorem weierstrass_valuation_bound (h_w_le_lift : existence_of_beta_sequence_valuation_height_bounds_5) (noetherian_implies_local_constancy : theta_cubic_identities)
    (h_tau : distinct_vectors_ratio_approximation) (left_kernel_of_one_minus_eps : j_equals_analytic_j_valuation_height_bounds_5) {W : WeierstrassCurve F} (hΔ : W.Δ ≠ 0) {p : ℕ}
    [Fact p.Prime] (hp : 1000 ≤ p) {ι : L →+* ℂ} {ζ : L} (P : Weierstrass_cyclotomic_data F L W p ι ζ)
    {w : HeightOneSpectrum (𝓞 L)} {v : HeightOneSpectrum (𝓞 F)} (hwv : lies_over_height_one w v)
    (le_self_pow_six : valuation_log_at v (6 * p : F) = 0) (boolean_component_weight : 0 < -valuation_log_at v (j_invariant_variant W) ∧ -valuation_log_at v (j_invariant_variant W) < p)
    {Ω : Type} [Field Ω] [Algebra L Ω] (ν : AddValuation Ω (WithTop ℝ))
    (hν : ∀ y : L, y ≠ 0 → ν (algebraMap L Ω y) = ((valuation_log_at w y : ℝ) : WithTop ℝ))
    (κ : cyclotomic_subring p →+* L) {c : ℕ → ℤ} (hc : qparam_expansion_property 1 1 modular_j_invariant_ratio fun i => (c i : ℂ))
    (Λ : ℝ) :
    ∃ Λ' : ℝ, ∀ (x : Ω) (g : SL(2, ℤ)),
      ν x = (((ramification_index_of_height_one (F := F) w : ℝ) * (-valuation_log_at v (j_invariant_variant W) : ℤ) / p : ℝ) : WithTop ℝ) →
      valuation_approximation_condition_valuation_height_bounds_5_3 P.e ν κ x g Λ' →
      ∃ D₀ : ℕ, ∀ D, D₀ ≤ D → ((Λ : ℝ) : WithTop ℝ) ≤
        ν (algebraMap L Ω (algebraMap F L (j_invariant_variant W)) * x ^ p -
          ∑ i ∈ Finset.range (D + 1), (c i : Ω) * x ^ (p * i)) := by
  have hp0 : 0 < p := (Fact.out : p.Prime).pos
  have j_ratio_eq : modular_j_invariant_ratio P.τ = ι (algebraMap F L (j_invariant_variant W)) := by
    obtain ⟨Λ₀, le_max_left_2, hτ, -⟩ := P.lattice
    have delta_ne_zero_4 : (W.map (ι.comp (algebraMap F L))).Δ ≠ 0 := by
      rw [WeierstrassCurve.map_Δ]
      exact (map_ne_zero _).2 hΔ
    rw [j_invariant_equality_for_weierstrass_curve left_kernel_of_one_minus_eps _ delta_ne_zero_4 Λ₀ le_max_left_2 P.τ hτ]
    simp [j_invariant_variant, WeierstrassCurve.map_c₄, WeierstrassCurve.map_Δ]
  have hj0 : j_invariant_variant W ≠ 0 := by
    intro h
    have h1 := boolean_component_weight.1
    simp [h, valuation_log_at] at h1
  obtain ⟨a, ha, main_result_instance_witt_vector_weight_filtration⟩ := exists_nonzero_vector_nonvanishing h_tau left_kernel_of_one_minus_eps p (τ := P.τ)
    (by rw [j_ratio_eq]; exact (map_ne_zero _).2 ((map_ne_zero _).2 hj0))
  set V₀ : L := (power_of_twelve_p 0 p : L) * hasse_invariant_component P.e 0 a with v_bound
  set V₁ : L := (power_of_twelve_p 1 p : L) * hasse_invariant_component P.e 1 a with hV₁
  have h_v1_ne_zero : V₁ ≠ 0 := by
    refine mul_ne_zero (by simp [power_of_twelve_p, hp0.ne']) fun h => main_result_instance_witt_vector_weight_filtration ?_
    rw [← hasse_invariant_matches_eisenstein hΔ P 1 ha, h, map_zero]
  have hrel : V₀ * V₀ = (algebraMap F L (j_invariant_variant W) - 1728) * V₁ := by
    apply ι.injective
    have hm : (power_of_twelve_p 1 p : ℂ) = (power_of_twelve_p 0 p : ℂ) ^ 2 := by
      simp [power_of_twelve_p]
    simp only [v_bound, hV₁, map_mul, map_sub, map_natCast, map_ofNat, hasse_invariant_matches_eisenstein hΔ P _ ha,
      ← j_ratio_eq, hm]
    linear_combination (power_of_twelve_p 0 p : ℂ) ^ 2 * (noetherian_implies_local_constancy p a P.τ).1
  set ℓ : ℝ := (ramification_index_of_height_one (F := F) w : ℝ) * (-valuation_log_at v (j_invariant_variant W) : ℤ) / p with hℓ
  have nonneg_l : 0 < ℓ := by
    have h1 : (0 : ℝ) < ((-valuation_log_at v (j_invariant_variant W) : ℤ) : ℝ) := by exact_mod_cast boolean_component_weight.1
    have h2 : (0 : ℝ) < (ramification_index_of_height_one (F := F) w : ℝ) := by
      exact_mod_cast Ideal.ramificationIdx_pos _ _
    have h3 : (0 : ℝ) < p := by exact_mod_cast hp0
    positivity
  set Λ' : ℝ := max 0 (Λ + (valuation_log_at w V₁ + p * ℓ)) with h_lambda_nonneg_3
  refine ⟨Λ', fun x g hx hm => ?_⟩
  have hb := sl2_mulVec_nonzero g ha
  obtain ⟨β₀, hβ₀, h_disjoint_surj_2⟩ := h_w_le_lift 0 p _ hb
  obtain ⟨β₁, hβ₁, h_approx_condition⟩ := h_w_le_lift 1 p _ hb
  lift β₀ to ℕ → cyclotomic_subring p using hβ₀
  lift β₁ to ℕ → cyclotomic_subring p using hβ₁
  have h_admissible_representability := power_series_product_identity_mod_p noetherian_implies_local_constancy hc _ h_disjoint_surj_2 h_approx_condition
  obtain ⟨D₀, h_eventually_2⟩ := hm 0 a β₀ ha h_disjoint_surj_2
  obtain ⟨D₁, obtain_extra⟩ := hm 1 a β₁ ha h_approx_condition
  refine ⟨max (max D₀ D₁) ⌈Λ' / ℓ⌉₊, fun D hD => ?_⟩
  have h₀ := h_eventually_2 D (by omega)
  have h₁ := obtain_extra D (by omega)
  have htail : Λ' ≤ ((D + 1 : ℕ) : ℝ) * ℓ := by
    have h1 : Λ' / ℓ ≤ (D : ℝ) :=
      le_trans (Nat.le_ceil _) (by exact_mod_cast le_trans (le_max_right _ _) hD)
    rw [div_le_iff₀ nonneg_l] at h1
    push_cast
    nlinarith
  set κ' : cyclotomic_subring p →+* Ω := (algebraMap L Ω).comp κ with hκ'
  have hκν := valuation_of_cyclotomic_element_nonneg ν κ'
  have hx0 : 0 ≤ ν x := by
    rw [hx]
    exact_mod_cast nonneg_l.le
  have h_diag_approx : ∀ β : ℕ → cyclotomic_subring p,
      ∑ i ∈ Finset.range (D + 1), algebraMap L Ω (κ (β i)) * x ^ i =
        (PowerSeries.trunc (D + 1) (PowerSeries.mk β)).eval₂ κ' x := fun β => by
    rw [PowerSeries.eval₂_trunc_eq_sum_range]
    simp [hκ']
  rw [h_diag_approx] at h₀ h₁
  set B : Polynomial (cyclotomic_subring p) :=
    ∑ i ∈ Finset.range (D + 1), Polynomial.monomial (p * i) (c i : cyclotomic_subring p) -
      1728 * Polynomial.X ^ p with hB
  have hb_ne_zero : B.eval₂ κ' x =
      ∑ i ∈ Finset.range (D + 1), (c i : Ω) * x ^ (p * i) - 1728 * x ^ p := by
    simp [hB, Polynomial.eval₂_finsetSum, Polynomial.eval₂_monomial]
  obtain ⟨Q, hQ⟩ := power_series_truncation_divisibility_valuation_height_bounds_5 h_admissible_representability (n := D + 1)
    (a₀ := PowerSeries.trunc (D + 1) (PowerSeries.mk β₀))
    (a₁ := PowerSeries.trunc (D + 1) (PowerSeries.mk β₁)) (b := B)
    (fun d hd => by rw [PowerSeries.coeff_trunc, ite_eq_left hd])
    (fun d hd => by rw [PowerSeries.coeff_trunc, ite_eq_left hd]) (fun d hd => by
      rw [hB, Polynomial.coeff_sub, map_sub, Polynomial.finsetSum_coeff, PowerSeries.coeff_mk]
      congr 1
      · simp only [Polynomial.coeff_monomial]
        split_ifs with hpd
        · obtain ⟨i, rfl⟩ := hpd
          have hi : i < D + 1 := lt_of_le_of_lt (Nat.le_mul_of_pos_left i hp0) hd
          rw [Finset.sum_eq_single_of_mem i (Finset.mem_range.2 hi), ite_eq_left rfl,
            Nat.mul_div_cancel_left _ hp0]
          intro k _ hk
          exact ite_eq_right fun h => hk (Nat.eq_of_mul_eq_mul_left hp0 h)
        · exact Finset.sum_eq_zero fun k _ => ite_eq_right fun h => hpd ⟨k, h.symm⟩
      · rw [← Polynomial.coeff_coe, ← map_ofNat Polynomial.C, ← map_ofNat PowerSeries.C,
          Polynomial.coe_mul, Polynomial.coe_C, Polynomial.coe_pow, Polynomial.coe_X])
  have hQx := congrArg (Polynomial.eval₂ κ' x) hQ
  rw [Polynomial.eval₂_sub, Polynomial.eval₂_mul, Polynomial.eval₂_mul, Polynomial.eval₂_mul,
    Polynomial.eval₂_X_pow] at hQx
  have log_bound := valuation_bound_on_j_minus_s_times_y1 ν
    (J := (algebraMap L Ω (algebraMap F L (j_invariant_variant W)) - 1728) * x ^ p) (s := B.eval₂ κ' x)
    (WithTop.coe_nonneg.2 (le_max_left _ _)) (by
      have h := congrArg (algebraMap L Ω) hrel
      rw [map_mul _ V₀, map_mul _ _ V₁, map_sub, map_ofNat, v_bound, hV₁] at h
      linear_combination (x ^ p) ^ 2 * h)
    (valuation_of_polynomial_eval_nonneg ν κ' hκν hx0 _) (valuation_of_polynomial_eval_nonneg ν κ' hκν hx0 _) h₀ h₁ (by
      rw [hQx, AddValuation.map_mul, AddValuation.map_pow, hx, ← WithTop.coe_nsmul, nsmul_eq_mul]
      exact le_add_of_le_of_nonneg (WithTop.coe_le_coe.2 htail)
        (valuation_of_polynomial_eval_nonneg ν κ' hκν hx0 _))
  have e : (algebraMap L Ω (algebraMap F L (j_invariant_variant W)) - 1728) * x ^ p - B.eval₂ κ' x =
      algebraMap L Ω (algebraMap F L (j_invariant_variant W)) * x ^ p -
        ∑ i ∈ Finset.range (D + 1), (c i : Ω) * x ^ (p * i) := by
    rw [hb_ne_zero]
    ring
  rw [e, AddValuation.map_mul, AddValuation.map_mul, AddValuation.map_pow, hν _ h_v1_ne_zero, hx,
    ← WithTop.coe_nsmul, nsmul_eq_mul, ← WithTop.coe_add] at log_bound
  refine (WithTop.add_le_add_iff_right (WithTop.coe_ne_top
    (a := (valuation_log_at w V₁ : ℝ) + p * ℓ))).1 (le_trans ?_ log_bound)
  rw [← WithTop.coe_add]
  exact WithTop.coe_le_coe.2 (le_max_right _ _)

end valuation_height_bounds_4
