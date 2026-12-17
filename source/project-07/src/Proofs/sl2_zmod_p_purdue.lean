module
public import Proofs.valuation_approximation_mono
public import Proofs.elliptic_invariants_lattice
public import Proofs.q_expansion_conjecture_2
import Proofs.valuation_height_bounds_6
import Proofs.valuation_polynomial_approx
import Proofs.valuation_height_bounds_3
import Proofs.perm_polynomial_product
import Proofs.valuation_ramification_sum
import Proofs.lattice_equiv_j_invariant
import Proofs.integrality_condition
import Proofs.power_series_multidiff

@[expose] public section

namespace valuation_height_bounds_4

open diophantine_approximation_height_bounds IsDedekindDomain NumberField Real Module UpperHalfPlane Matrix
open scoped MatrixGroups Classical

@[instance_reducible]
private noncomputable def sl2_zmod_p_action (p : ℕ) : MulAction SL(2, ℤ) (Fin 3 × (Fin 2 → ZMod p)) where
  smul g i := (i.1, (g.1.map ((↑) : ℤ → ZMod p)).mulVec i.2)
  one_smul i := by
    change (i.1, ((1 : SL(2, ℤ)).1.map ((↑) : ℤ → ZMod p)).mulVec i.2) = i
    simp
  mul_smul g h i := by
    change (i.1, ((g * h).1.map ((↑) : ℤ → ZMod p)).mulVec i.2) =
      (i.1, (g.1.map ((↑) : ℤ → ZMod p)).mulVec ((h.1.map ((↑) : ℤ → ZMod p)).mulVec i.2))
    rw [Matrix.mulVec_mulVec, Matrix.SpecialLinearGroup.coe_mul]
    exact congrArg (fun M => (i.1, M *ᵥ i.2)) (Matrix.map_mul (f := Int.castRingHom (ZMod p)))

private lemma sl2zmodp_mulVec_nonzero {p : ℕ} (g : SL(2, ℤ)) {b : Fin 2 → ZMod p} (hb : b ≠ 0) :
    (g.1.map ((↑) : ℤ → ZMod p)).mulVec b ≠ 0 := by
  intro h
  have det_bound_divisibility : (g.1.map ((↑) : ℤ → ZMod p)).det = 1 := by
    rw [show g.1.map ((↑) : ℤ → ZMod p) = (Int.castRingHom (ZMod p)).mapMatrix g.1 from rfl,
      ← RingHom.map_det, Matrix.SpecialLinearGroup.det_coe, map_one]
  apply hb
  have := congrArg (Matrix.mulVec (g.1.map ((↑) : ℤ → ZMod p)).adjugate) h
  rwa [Matrix.mulVec_mulVec, Matrix.adjugate_mul, det_bound_divisibility, one_smul, Matrix.one_mulVec,
    Matrix.mulVec_zero] at this

private lemma mv_polynomial_map_commutes {ι R S : Type} [Fintype ι] [CommRing R] [CommRing S] (f : R →+* S)
    (E : Finset (Equiv.Perm ι)) (y : ι → R) :
    MvPolynomial.map f (perm_polynomial_product_valuation_height_bounds_5_3 E y) = perm_polynomial_product_valuation_height_bounds_5_3 E (f ∘ y) := by
  simp [perm_polynomial_product_valuation_height_bounds_5_3, map_prod, map_sub, map_sum, map_mul]

private lemma add_valuation_root_of_unity_is_zero {Ω : Type} [Field Ω] (ν : AddValuation Ω (WithTop ℝ))
    {p : ℕ} (hp : 0 < p) {ω : Ω} (hω : ω ^ p = 1) : ν ω = 0 := by
  have h_orthogonal_nilpotent : ω ≠ 0 := by
    rintro rfl
    rw [zero_pow hp.ne'] at hω
    exact zero_ne_one hω
  obtain ⟨c, hc⟩ := WithTop.ne_top_iff_exists.1 ((AddValuation.ne_top_iff ν).2 h_orthogonal_nilpotent)
  have h := congrArg ν hω
  rw [AddValuation.map_pow, AddValuation.map_one, ← hc, ← WithTop.coe_nsmul] at h
  have h' : (p : ℝ) * c = 0 := by
    rw [← nsmul_eq_mul]
    exact_mod_cast h
  rw [← hc, (mul_eq_zero.1 h').resolve_left (by exact_mod_cast hp.ne'), WithTop.coe_zero]

private lemma add_valuation_nonneg_on_cyclotomic {Ω : Type} [Field Ω] (ν : AddValuation Ω (WithTop ℝ))
    {p : ℕ} [Fact p.Prime] (κ : cyclotomic_subring p →+* Ω) (z : cyclotomic_subring p) : 0 ≤ ν (κ z) := by
  have hp0 : 0 < p := (Fact.out : p.Prime).pos
  obtain ⟨z, hz⟩ := z
  induction hz using Subring.closure_induction with
  | mem x hx =>
    rw [Set.mem_singleton_iff] at hx
    subst hx
    refine le_of_eq (add_valuation_root_of_unity_is_zero ν hp0 ?_).symm
    rw [← map_pow]
    have h1 : (⟨(ZMod.stdAddChar (1 : ZMod p) : ℂ), Subring.subset_closure rfl⟩ : cyclotomic_subring p) ^ p
        = 1 := Subtype.ext (by
      change ((ZMod.stdAddChar (1 : ZMod p) : ℂ)) ^ p = 1
      rw [← AddChar.map_nsmul_eq_pow]
      simp)
    rw [h1, map_one]
  | zero =>
    have h : (⟨0, Subring.zero_mem _⟩ : cyclotomic_subring p) = 0 := rfl
    rw [h, map_zero, AddValuation.map_zero]
    exact le_top
  | one =>
    have h : (⟨1, Subring.one_mem _⟩ : cyclotomic_subring p) = 1 := rfl
    rw [h, map_one, AddValuation.map_one]
  | add x y hx hy ihx ihy =>
    have h : (⟨x + y, Subring.add_mem _ hx hy⟩ : cyclotomic_subring p) = ⟨x, hx⟩ + ⟨y, hy⟩ := rfl
    rw [h, map_add]
    exact le_trans (le_min ihx ihy) (AddValuation.map_add _ _ _)
  | neg x hx ih =>
    have h : (⟨-x, Subring.neg_mem _ hx⟩ : cyclotomic_subring p) = -⟨x, hx⟩ := rfl
    rw [h, map_neg, AddValuation.map_neg]
    exact ih
  | mul x y hx hy ihx ihy =>
    have h : (⟨x * y, Subring.mul_mem _ hx hy⟩ : cyclotomic_subring p) = ⟨x, hx⟩ * ⟨y, hy⟩ := rfl
    rw [h, map_mul, AddValuation.map_mul]
    exact add_nonneg ihx ihy

variable {F L : Type} [Field F] [NumberField F] [Field L] [NumberField L] [Algebra F L]
  [FiniteDimensional F L] [IsGalois F L]

theorem purdue_main_existence
    (det_bound : theta_modular_covariance) (h_w_le_lift : existence_of_beta_sequence_valuation_height_bounds_5) (power_ineq_hy1 : galois_compatibility_of_beta_valuation_height_bounds_5) (noetherian_implies_local_constancy : theta_cubic_identities)
    (h_tau : distinct_vectors_ratio_approximation) (h_intro_var_14 : sl2_action_polynomial_identity) (h_jacobian_comp : matrix_factorization_finite_set) (h_gen_membership : j_invariant_surjective_equiv)
    (h_all_in_o : j_invariant_ramification_order_valuation_height_bounds_5_2) (left_kernel_of_one_minus_eps : j_equals_analytic_j_valuation_height_bounds_5) (h_vars_subset : valuation_root_bound_valuation_height_bounds_5) (h_q_plus_one_bound : single_function_q_expansion_conjecture_valuation_height_bounds_5_3)
    (h_q_lt_two_pow : vector_q_expansion_conjecture_valuation_height_bounds_5_3) (card_lower_bound_2 : two_variable_q_expansion_conjecture_valuation_height_bounds_5_3)
    {W : WeierstrassCurve F} (hΔ : W.Δ ≠ 0) {p : ℕ} [Fact p.Prime] (hp : 1000 ≤ p) {ι : L →+* ℂ}
    {ζ : L} (hζ : IsPrimitiveRoot ζ p) (P : Weierstrass_cyclotomic_data F L W p ι ζ)
    {w : HeightOneSpectrum (𝓞 L)} {v : HeightOneSpectrum (𝓞 F)} (hwv : lies_over_height_one w v)
    (le_self_pow_six : valuation_log_at v (6 * p : F) = 0) (boolean_component_weight : 0 < -valuation_log_at v (j_invariant_variant W) ∧ -valuation_log_at v (j_invariant_variant W) < p)
    {Ω : Type} [Field Ω] [IsAlgClosed Ω] [Algebra L Ω] (ν : AddValuation Ω (WithTop ℝ))
    (hν : ∀ y : L, y ≠ 0 → ν (algebraMap L Ω y) = ((valuation_log_at w y : ℝ) : WithTop ℝ))
    (κ : cyclotomic_subring p →+* L) (hκ : ∀ z, ι (κ z) = z) (Λ : ℝ) :
    ∃ (q : F) (x : Ω) (g : SL(2, ℤ)), valuation_log_at v q = -valuation_log_at v (j_invariant_variant W) ∧
      x ^ p = algebraMap L Ω (algebraMap F L q) ∧
      ν x = (((ramification_index_of_height_one (F := F) w : ℝ) * (-valuation_log_at v (j_invariant_variant W) : ℤ) / p : ℝ) :
        WithTop ℝ) ∧
      valuation_approximation_condition_valuation_height_bounds_5_3 P.e ν κ x g Λ := by
  have hpP : p.Prime := Fact.out
  have hp0 : 0 < p := hpP.pos
  let := sl2_zmod_p_action p
  let Ξ : Fin 3 × (Fin 2 → ZMod p) → ℍ → ℂ := fun i τ =>
    if i.2 = 0 then 0 else (power_of_twelve_p i.1 p : ℂ) * scaled_weierstrass_triple i.1 p i.2 τ
  have exp_nilpotent_intertiner : ∀ i, ∃ β : ℕ → ℂ, (∀ n, β n ∈ cyclotomic_subring p) ∧ qparam_expansion_property p p (Ξ i) β := by
    intro i
    by_cases hb : i.2 = 0
    · have h0 : Ξ i = fun _ => 0 := funext fun τ => by simp [Ξ, hb]
      refine ⟨0, fun _ => zero_mem _, ?_⟩
      rw [h0]
      exact ⟨mdifferentiable_const, fun τ => by simp [hasSum_zero]⟩
    · obtain ⟨β, hβ, hE⟩ := h_w_le_lift i.1 p i.2 hb
      have h1 : Ξ i = fun τ => (power_of_twelve_p i.1 p : ℂ) * scaled_weierstrass_triple i.1 p i.2 τ :=
        funext fun τ => by simp [Ξ, hb]
      exact ⟨β, hβ, h1 ▸ hE⟩
  have hinv : ∀ (g : SL(2, ℤ)) i τ, Ξ (g • i) (g • τ) = Ξ i τ := by
    intro g i τ
    change Ξ (i.1, (g.1.map ((↑) : ℤ → ZMod p)).mulVec i.2) (g • τ) = Ξ i τ
    by_cases hb : i.2 = 0
    · simp [Ξ, hb]
    · simp only [Ξ, hb, sl2zmodp_mulVec_nonzero g hb, ↓reduceIte]
      rw [det_bound i.1 p g i.2 τ]
  obtain ⟨H, hH⟩ := h_intro_var_14 (cyclotomic_subring p) (Fin 3 × (Fin 2 → ZMod p)) p p Ξ hp0 exp_nilpotent_intertiner hinv
  obtain ⟨E, h_eval_factorization, fourier_parity, h_apply_8⟩ : ∃ E : Finset (Equiv.Perm (Fin 3 × (Fin 2 → ZMod p))),
      (∀ e ∈ E, ∃ g : SL(2, ℤ), ∀ b, g • b = e b) ∧ 1 ∈ E ∧ ∀ τ : ℍ,
        perm_polynomial_product_valuation_height_bounds_5_3 E (fun i => Ξ i τ) =
          MvPolynomial.map (Polynomial.eval₂RingHom (cyclotomic_subring p).subtype (modular_j_invariant_ratio τ)) H := by
    refine ⟨_, ?_, ?_, hH⟩
    · intro e he
      exact (Finset.mem_filter.1 he).2
    · exact Finset.mem_filter.2 ⟨by convert Finset.mem_univ _, 1, fun b => one_smul _ b⟩
  choose β beta_le_a h_beta_prop using exp_nilpotent_intertiner
  let S : Fin 3 × (Fin 2 → ZMod p) → PowerSeries (cyclotomic_subring p) :=
    fun i => PowerSeries.mk fun r => ⟨β i r, beta_le_a i r⟩
  have hS : ∀ i, has_sum_qparam_condition p p (Ξ i) ((S i).map (cyclotomic_subring p).subtype) := by
    intro i τ
    simpa [S, PowerSeries.coeff_map] using (h_beta_prop i).2 τ
  obtain ⟨c, hc0, hc⟩ := integrality_condition_holds
  have group_convolution_form := coeff_degree_bound_and_expansion hp0 E Ξ S hS H h_apply_8 c hc0 hc
  let half_deriv_weierstrass_p_weierstrass_curve_parametrization : Fin 3 × (Fin 2 → ZMod p) → L := fun i =>
    if i.2 = 0 then 0 else (power_of_twelve_p i.1 p : L) * hasse_invariant_component P.e i.1 i.2
  have j_ratio_eq : modular_j_invariant_ratio P.τ = ι (algebraMap F L (j_invariant_variant W)) := by
    obtain ⟨Λ₀, le_max_left_2, hτ, -⟩ := P.lattice
    have delta_ne_zero_4 : (W.map (ι.comp (algebraMap F L))).Δ ≠ 0 := by
      rw [WeierstrassCurve.map_Δ]
      exact (map_ne_zero _).2 hΔ
    rw [j_invariant_equality_for_weierstrass_curve left_kernel_of_one_minus_eps _ delta_ne_zero_4 Λ₀ le_max_left_2 P.τ hτ]
    simp [j_invariant_variant, WeierstrassCurve.map_c₄, WeierstrassCurve.map_Δ]
  have comp_algebra_map_2 : ι.comp κ = (cyclotomic_subring p).subtype := RingHom.ext hκ
  have hyL : perm_polynomial_product_valuation_height_bounds_5_3 E half_deriv_weierstrass_p_weierstrass_curve_parametrization =
      MvPolynomial.map (Polynomial.eval₂RingHom κ (algebraMap F L (j_invariant_variant W))) H := by
    apply MvPolynomial.map_injective ι ι.injective
    rw [mv_polynomial_map_commutes, MvPolynomial.map_map]
    have e1 : ι.comp (Polynomial.eval₂RingHom κ (algebraMap F L (j_invariant_variant W))) =
        Polynomial.eval₂RingHom (cyclotomic_subring p).subtype (modular_j_invariant_ratio P.τ) :=
      Polynomial.ringHom_ext (fun a => by simp [← comp_algebra_map_2]) (by simp [j_ratio_eq])
    have e2 : ⇑ι ∘ half_deriv_weierstrass_p_weierstrass_curve_parametrization = fun i => Ξ i P.τ := by
      funext i
      by_cases hb : i.2 = 0
      · simp [half_deriv_weierstrass_p_weierstrass_curve_parametrization, Ξ, hb]
      · simp [half_deriv_weierstrass_p_weierstrass_curve_parametrization, Ξ, hb, hasse_invariant_matches_eisenstein hΔ P i.1 hb]
    rw [e1, e2, h_apply_8]
  let comp_2 : cyclotomic_subring p →+* Ω := (algebraMap L Ω).comp κ
  let J₀ : Ω := algebraMap L Ω (algebraMap F L (j_invariant_variant W))
  let y : Fin 3 × (Fin 2 → ZMod p) → Ω := fun i => algebraMap L Ω (half_deriv_weierstrass_p_weierstrass_curve_parametrization i)
  have hy : perm_polynomial_product_valuation_height_bounds_5_3 E y = MvPolynomial.map (Polynomial.eval₂RingHom comp_2 J₀) H := by
    have h := congrArg (MvPolynomial.map (algebraMap L Ω)) hyL
    rw [mv_polynomial_map_commutes, MvPolynomial.map_map] at h
    have eval_rename_sum_inr_eq_aeval_map : (algebraMap L Ω).comp (Polynomial.eval₂RingHom κ (algebraMap F L (j_invariant_variant W))) =
        Polynomial.eval₂RingHom comp_2 J₀ :=
      Polynomial.ringHom_ext (fun a => by
        simp only [RingHom.comp_apply, Polynomial.coe_eval₂RingHom, Polynomial.eval₂_C]
        rfl) (by
        simp only [RingHom.comp_apply, Polynomial.coe_eval₂RingHom, Polynomial.eval₂_X]
        rfl)
    rw [show y = (algebraMap L Ω) ∘ half_deriv_weierstrass_p_weierstrass_curve_parametrization from rfl, h, eval_rename_sum_inr_eq_aeval_map]
  have hκν : ∀ z, 0 ≤ ν (comp_2 z) := add_valuation_nonneg_on_cyclotomic ν comp_2
  have he : 0 < ramification_index_of_height_one (F := F) w := by
    unfold ramification_index_of_height_one
    exact Ideal.ramificationIdx_pos _ _
  have h_fourth_obtained : ∀ z : F, z ≠ 0 → ν (algebraMap L Ω (algebraMap F L z)) =
      (((ramification_index_of_height_one (F := F) w * valuation_log_at v z : ℤ) : ℝ) : WithTop ℝ) := by
    intro z hz
    rw [hν _ ((map_ne_zero _).2 hz), valuation_compatibility_algebra_map hwv]
  set Λ₀ : ℝ := max Λ 0 with le_max_left_2
  have h_lambda_nonneg : 0 ≤ Λ₀ := le_max_right _ _
  have h_special_derivation : (0 : ℝ) < E.card := by exact_mod_cast Finset.card_pos.2 ⟨1, fourier_parity⟩
  set Λ₁ : ℝ := E.card * Λ₀ with h_lambda1
  have lambda_nonneg : 0 ≤ Λ₁ := mul_nonneg h_special_derivation.le h_lambda_nonneg
  obtain ⟨q, hq, obtain_result_2, hq_remaining⟩ := approximation_by_polynomial v boolean_component_weight.1 c hc0 (⌈Λ₁⌉₊ : ℤ)
  have zero_character_bounded_denominator : q ≠ 0 := by
    rintro rfl
    have h0 : valuation_log_at v (0 : F) = 0 := by simp [valuation_log_at]
    have := boolean_component_weight.1
    rw [h0] at hq
    omega
  have v_le_bound_expr : ∀ d : F, d ≠ 0 → ((⌈Λ₁⌉₊ : ℕ) : ℤ) ≤ valuation_log_at v d →
      ((Λ₁ : ℝ) : WithTop ℝ) ≤ ν (algebraMap L Ω (algebraMap F L d)) := by
    intro d hd h
    rw [h_fourth_obtained d hd, WithTop.coe_le_coe]
    push_cast
    have add_order_eq_n : (⌈Λ₁⌉₊ : ℝ) ≤ (valuation_log_at v d : ℝ) := by exact_mod_cast h
    have he1 : (1 : ℝ) ≤ (ramification_index_of_height_one (F := F) w : ℝ) := by exact_mod_cast he
    have hnn : 0 ≤ (valuation_log_at v d : ℝ) := le_trans (Nat.cast_nonneg _) add_order_eq_n
    nlinarith [Nat.le_ceil Λ₁]
  have h_mem_omega : algebraMap L Ω (algebraMap F L q) ≠ 0 :=
    (map_ne_zero _).2 ((map_ne_zero _).2 zero_character_bounded_denominator)
  obtain ⟨x, hx⟩ := IsAlgClosed.exists_pow_nat_eq (algebraMap L Ω (algebraMap F L q)) hp0
  have hx0 : x ≠ 0 := by
    rintro rfl
    rw [zero_pow hp0.ne'] at hx
    exact h_mem_omega hx.symm
  set ℓ : ℝ := (ramification_index_of_height_one (F := F) w : ℝ) * (-valuation_log_at v (j_invariant_variant W) : ℤ) / p with hℓ
  have nonneg_l : 0 < ℓ := by
    rw [hℓ]
    have h1 : (0 : ℝ) < ((-valuation_log_at v (j_invariant_variant W) : ℤ) : ℝ) := by exact_mod_cast boolean_component_weight.1
    have h2 : (0 : ℝ) < (ramification_index_of_height_one (F := F) w : ℝ) := by exact_mod_cast he
    have h3 : (0 : ℝ) < p := by exact_mod_cast hp0
    positivity
  have h_pow_le_one : ν x = ((ℓ : ℝ) : WithTop ℝ) := by
    have h1 := congrArg ν hx
    rw [AddValuation.map_pow, h_fourth_obtained q zero_character_bounded_denominator, hq] at h1
    obtain ⟨t, ht⟩ := WithTop.ne_top_iff_exists.1 ((AddValuation.ne_top_iff ν).2 hx0)
    rw [← ht] at h1 ⊢
    rw [← WithTop.coe_nsmul, WithTop.coe_eq_coe, nsmul_eq_mul] at h1
    rw [WithTop.coe_eq_coe, hℓ, eq_div_iff (by exact_mod_cast hp0.ne')]
    push_cast at h1 ⊢
    linarith
  have hxpos : 0 < ν x := by
    rw [h_pow_le_one]
    exact_mod_cast nonneg_l
  have left_kernel_of_one_minus_eps : ∃ D₀ : ℕ, ∀ D, D₀ ≤ D → ((Λ₁ : ℝ) : WithTop ℝ) ≤
      ν (x ^ p * J₀ - ∑ i ∈ Finset.range (D + 1), (c i : Ω) * x ^ (p * i)) := by
    refine ⟨obtain_result_2, fun D hD => ?_⟩
    have e1 : x ^ p * J₀ - ∑ i ∈ Finset.range (D + 1), (c i : Ω) * x ^ (p * i) =
        algebraMap L Ω (algebraMap F L
          (q * j_invariant_variant W - ∑ i ∈ Finset.range (D + 1), (c i : F) * q ^ i)) := by
      simp only [map_sub, map_mul, map_sum, map_pow, map_intCast, pow_mul, hx, J₀]
    rw [e1]
    by_cases h0 : q * j_invariant_variant W - ∑ i ∈ Finset.range (D + 1), (c i : F) * q ^ i = 0
    · rw [h0, map_zero, map_zero, AddValuation.map_zero]
      exact le_top
    · exact v_le_bound_expr _ h0 ((hq_remaining D hD).resolve_left h0)
  obtain ⟨D₀, h_eventually_2⟩ := main_approximation_coefficient_bound ν comp_2 hκν E H S hp0 c group_convolution_form hxpos hy lambda_nonneg left_kernel_of_one_minus_eps
  set D₁ : ℕ := max D₀ ⌈Λ₀ / ℓ⌉₊ with obtain_extra
  have htail : Λ₀ ≤ ((D₁ + 1 : ℕ) : ℝ) * ℓ := by
    have h1 : Λ₀ / ℓ ≤ (D₁ : ℝ) := le_trans (Nat.le_ceil _) (by exact_mod_cast le_max_right _ _)
    rw [div_le_iff₀ nonneg_l] at h1
    push_cast
    nlinarith
  have log_height_bound_2 : ∀ (a : cyclotomic_subring p) (r : ℕ), (((r * ℓ : ℝ)) : WithTop ℝ) ≤ ν (comp_2 a * x ^ r) := by
    intro a r
    rw [AddValuation.map_mul, AddValuation.map_pow, h_pow_le_one, ← WithTop.coe_nsmul, nsmul_eq_mul]
    exact le_add_of_nonneg_left (hκν a)
  let z : Fin 3 × (Fin 2 → ZMod p) → Ω := fun i =>
    ∑ r ∈ Finset.range (D₁ + 1), comp_2 (PowerSeries.coeff r (S i)) * x ^ r
  have hz : ∀ i, 0 ≤ ν (z i) := fun i => AddValuation.map_le_sum ν fun r _ =>
    le_trans (WithTop.coe_nonneg.2 (mul_nonneg (Nat.cast_nonneg r) nonneg_l.le)) (log_height_bound_2 _ r)
  obtain ⟨e, heE, h_indexed_bound⟩ := perm_valuation_coeff_bound ν fourier_parity (y := fun i => x ^ p * y i)
    (z := z) hz lambda_nonneg (h_eventually_2 D₁ (le_max_left _ _))
  have h_card_ratio_eq : Λ₁ / E.card = Λ₀ := by
    rw [h_lambda1]
    field_simp
  obtain ⟨g, hg⟩ := h_eval_factorization e heE
  refine ⟨q, x, g, hq, hx, h_pow_le_one, ?_⟩
  intro k a β' ha hβ'
  refine ⟨D₁, fun D hD => ?_⟩
  refine le_trans (WithTop.coe_le_coe.2 (le_max_left Λ 0)) ?_
  set b := (g.1.map ((↑) : ℤ → ZMod p)).mulVec a with hb
  have corollary_Q : b ≠ 0 := sl2zmodp_mulVec_nonzero g ha
  have explicit_5x5_matrix : e (k, a) = (k, b) := (hg (k, a)).symm
  have h_deg : ∀ r, PowerSeries.coeff r (S (k, b)) = β' r := by
    have h1 : has_sum_qparam_condition p p (Ξ (k, b)) (PowerSeries.mk fun r => (β' r : ℂ)) := by
      have e1 : Ξ (k, b) = fun τ => (power_of_twelve_p k p : ℂ) * scaled_weierstrass_triple k p b τ :=
        funext fun τ => by simp [Ξ, corollary_Q]
      intro τ
      rw [e1]
      simpa using hβ'.2 τ
    have h2 := has_sum_qparam_condition.unique_2 hp0 (hS (k, b)) h1
    intro r
    apply Subtype.ext
    have h3 := congrArg (PowerSeries.coeff r) h2
    simpa [PowerSeries.coeff_map] using h3
  have hm := h_indexed_bound (k, a)
  rw [h_card_ratio_eq, explicit_5x5_matrix] at hm
  have y_eq_algebra_map : y (k, a) = algebraMap L Ω ((power_of_twelve_p k p : L) * hasse_invariant_component P.e k a) := by
    simp [y, half_deriv_weierstrass_p_weierstrass_curve_parametrization, ha]
  have hz' : z (k, b) = ∑ r ∈ Finset.range (D₁ + 1), comp_2 (β' r) * x ^ r := by
    simp [z, h_deg]
  have hsplit : algebraMap L Ω ((power_of_twelve_p k p : L) * hasse_invariant_component P.e k a) * x ^ p -
      ∑ i ∈ Finset.range (D + 1), algebraMap L Ω (κ (β' i)) * x ^ i =
      (x ^ p * y (k, a) - z (k, b)) - ∑ i ∈ Finset.Ico (D₁ + 1) (D + 1), comp_2 (β' i) * x ^ i := by
    rw [y_eq_algebra_map, hz', ← Finset.sum_range_add_sum_Ico _ (Nat.succ_le_succ hD)]
    simp only [comp_2, RingHom.comp_apply]
    ring
  rw [hsplit]
  refine le_trans (le_min hm ?_) (AddValuation.map_sub _ _ _)
  refine AddValuation.map_le_sum ν fun i hi => le_trans ?_ (log_height_bound_2 _ i)
  have hi' : D₁ + 1 ≤ i := (Finset.mem_Ico.1 hi).1
  have h4 : ((D₁ + 1 : ℕ) : ℝ) * ℓ ≤ (i : ℝ) * ℓ :=
    mul_le_mul_of_nonneg_right (by exact_mod_cast hi') nonneg_l.le
  exact WithTop.coe_le_coe.2 (le_trans htail h4)


end valuation_height_bounds_4
