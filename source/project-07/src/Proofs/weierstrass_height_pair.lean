module
public import Proofs.valuation_approximation_mono
public import Proofs.bivariate_valuation_bounds
public import Proofs.elliptic_invariants_lattice
public import Proofs.q_expansion_conjecture_2
import Proofs.lattice_equiv_j_invariant
import Proofs.q_expansion_algebra
import Proofs.shimura_valuation_bound

@[expose] public section

namespace valuation_height_bounds_4

open diophantine_approximation_height_bounds IsDedekindDomain NumberField Real Module UpperHalfPlane Matrix
open scoped MatrixGroups Classical

private lemma has_sum_mul_prod {f g : ℕ → ℂ} {a b : ℂ} (hf : HasSum f a) (hg : HasSum g b) :
    HasSum (fun q : ℕ × ℕ => f q.1 * g q.2) (a * b) := by
  have h1 : Summable fun k => ‖f k‖ := summable_norm_iff.2 hf.summable
  have h2 : Summable fun k => ‖g k‖ := summable_norm_iff.2 hg.summable
  have h3 : Summable fun q : ℕ × ℕ => f q.1 * g q.2 := summable_mul_of_summable_norm h1 h2
  exact hf.mul hg h3

private lemma pseudodifferential_structure.modular_congruence_has_sum_identity {p : ℕ} [Fact p.Prime] {t : ZMod p} {N A r : ℕ}
    {b : Fin r → ℍ → ℂ} {β : Fin r → ℕ → cyclotomic_subring p} {n : ℕ}
    {m : Matrix (Fin 2) (Fin 2) (ZMod p) → Fin r → Fin r → cyclotomic_subring p}
    {R : Matrix (Fin 2) (Fin 2) (ZMod p) → ℍ → ℍ → ℂ} (hR : pseudodifferential_structure t N A r b β n m R)
    {ψ : Matrix (Fin 2) (Fin 2) (ZMod p)} (hψ : ψ.det = t) (τ σ : ℍ) :
    HasSum (fun q : ℕ × ℕ => ((∑ i, ∑ i', m ψ i i' * β i q.1 * β i' q.2 : cyclotomic_subring p) : ℂ) *
      Function.Periodic.qParam p τ ^ q.1 * Function.Periodic.qParam p σ ^ q.2)
      (Function.Periodic.qParam p τ ^ A * Function.Periodic.qParam p σ ^ A * (n * R ψ τ σ)) := by
  set T : ℂ := Function.Periodic.qParam p τ
  set U : ℂ := Function.Periodic.qParam p σ
  have h_place_height : ∀ i i', HasSum
      (fun q : ℕ × ℕ => ((β i q.1 : ℂ) * T ^ q.1) * ((β i' q.2 : ℂ) * U ^ q.2))
      ((T ^ A * b i τ) * (U ^ A * b i' σ)) := by
    intro i i'
    have hF : HasSum (fun k => (β i k : ℂ) * T ^ k) (T ^ A * b i τ) := (hR.expansion i).2 τ
    have hG : HasSum (fun k => (β i' k : ℂ) * U ^ k) (U ^ A * b i' σ) := (hR.expansion i').2 σ
    have h := has_sum_mul_prod hF hG
    simpa only using h
  convert hasSum_sum (s := Finset.univ) fun i _ => hasSum_sum (s := Finset.univ) fun i' _ =>
    (h_place_height i i').mul_left (m ψ i i' : ℂ) using 1
  · funext q
    push_cast
    simp only [Finset.sum_mul]
    exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun i' _ => by ring
  · simp only [hR.tensor ψ τ σ hψ, Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun i' _ => by ring

variable {F L : Type} [Field F] [NumberField F] [Field L] [NumberField L] [Algebra F L]

open shimura_valuation_approximation in
theorem weierstrass_height_pair_bound (det_bound : theta_modular_covariance) (h_w_le_lift : existence_of_beta_sequence_valuation_height_bounds_5) (left_kernel_of_one_minus_eps : j_equals_analytic_j_valuation_height_bounds_5)
    (card_lower_bound_2 : two_variable_q_expansion_conjecture_valuation_height_bounds_5_3) {W₁ W₂ : WeierstrassCurve F} (hΔ₁ : W₁.Δ ≠ 0) (delta_ne_zero : W₂.Δ ≠ 0)
    {p : ℕ} [Fact p.Prime] (hp : 1000 ≤ p) {ι : L →+* ℂ} {ζ : L} (P₁ : Weierstrass_cyclotomic_data F L W₁ p ι ζ)
    (P₂ : Weierstrass_cyclotomic_data F L W₂ p ι ζ) {t : ZMod p} {N A r : ℕ} {b : Fin r → ℍ → ℂ}
    {β : Fin r → ℕ → cyclotomic_subring p} {n : ℕ}
    {m : Matrix (Fin 2) (Fin 2) (ZMod p) → Fin r → Fin r → cyclotomic_subring p}
    {R : Matrix (Fin 2) (Fin 2) (ZMod p) → ℍ → ℍ → ℂ} (hR : pseudodifferential_structure t N A r b β n m R)
    (ψ : Matrix (Fin 2) (Fin 2) (ZMod p)) (hψ : ψ.det = t) (ρ : L) (hρ : ι ρ = R ψ P₁.τ P₂.τ)
    {w : HeightOneSpectrum (𝓞 L)} {v : HeightOneSpectrum (𝓞 F)} (hwv : lies_over_height_one w v)
    (le_self_pow_six : valuation_log_at v (6 * p : F) = 0)
    (h₁ : 0 < -valuation_log_at v (j_invariant_variant W₁) ∧ -valuation_log_at v (j_invariant_variant W₁) < p)
    (h₂ : 0 < -valuation_log_at v (j_invariant_variant W₂) ∧ -valuation_log_at v (j_invariant_variant W₂) < p)
    {Ω : Type} [Field Ω] [Algebra L Ω] (ν : AddValuation Ω (WithTop ℝ))
    (hν : ∀ y : L, y ≠ 0 → ν (algebraMap L Ω y) = ((valuation_log_at w y : ℝ) : WithTop ℝ))
    (κ : cyclotomic_subring p →+* L) (hκ : ∀ z, ι (κ z) = z) {c : ℕ → ℤ}
    (hc : qparam_expansion_property 1 1 modular_j_invariant_ratio fun i => (c i : ℂ)) (Λ : ℝ) :
    ∃ Λ' : ℝ, ∀ x₁ x₂ : Ω,
      ν x₁ = (((ramification_index_of_height_one (F := F) w : ℝ) * (-valuation_log_at v (j_invariant_variant W₁) : ℤ) / p : ℝ) : WithTop ℝ) →
      ν x₂ = (((ramification_index_of_height_one (F := F) w : ℝ) * (-valuation_log_at v (j_invariant_variant W₂) : ℤ) / p : ℝ) : WithTop ℝ) →
      (∃ D₀ : ℕ, ∀ D, D₀ ≤ D → ((Λ' : ℝ) : WithTop ℝ) ≤
        ν (algebraMap L Ω (algebraMap F L (j_invariant_variant W₁)) * x₁ ^ p -
          ∑ i ∈ Finset.range (D + 1), (c i : Ω) * x₁ ^ (p * i))) →
      (∃ D₀ : ℕ, ∀ D, D₀ ≤ D → ((Λ' : ℝ) : WithTop ℝ) ≤
        ν (algebraMap L Ω (algebraMap F L (j_invariant_variant W₂)) * x₂ ^ p -
          ∑ i ∈ Finset.range (D + 1), (c i : Ω) * x₂ ^ (p * i))) →
      ∃ h₁ h₂ : SL(2, ℤ), valuation_approximation_condition_valuation_height_bounds_5_3 P₁.e ν κ x₁ h₁ Λ ∧ valuation_approximation_condition_valuation_height_bounds_5_3 P₂.e ν κ x₂ h₂ Λ ∧
        ∃ D₀ : ℕ, ∀ D, D₀ ≤ D → ((Λ : ℝ) : WithTop ℝ) ≤
          ν (algebraMap L Ω ((n : L) * ρ) * x₁ ^ A * x₂ ^ A -
            truncated_bilinear_form_valuation_height_bounds_5 ((algebraMap L Ω).comp κ) (fun a a' => ∑ i, ∑ i',
              m (h₂.1.map ((↑) : ℤ → ZMod p) * ψ * (h₁.1.map ((↑) : ℤ → ZMod p))⁻¹) i i' *
                β i a * β i' a') x₁ x₂ D) := by
  have hp0 : 0 < p := (Fact.out : p.Prime).pos
  let red : SL(2, ℤ) →* SL(2, ZMod p) := Matrix.SpecialLinearGroup.map (Int.castRingHom (ZMod p))
  have h_main_bound : ∀ γ : SL(2, ℤ), γ.1.map ((↑) : ℤ → ZMod p) = (red γ).1 := fun γ => rfl
  have hmul : ∀ M M' : SL(2, ZMod p), M.1 * M'.1 = (M * M').1 := fun _ _ => rfl
  have hinv : ∀ M : SL(2, ZMod p), M.1⁻¹ = M⁻¹.1 := fun M =>
    Matrix.inv_eq_left_inv (by rw [hmul, inv_mul_cancel]; rfl)
  have det_bound_divisibility : ∀ M M' : SL(2, ZMod p), (M.1 * ψ * M'.1).det = t := fun M M' => by
    rw [Matrix.det_mul, Matrix.det_mul, M.2, M'.2, hψ, one_mul, mul_one]
  have kernel_nonzero : ∀ (M : SL(2, ZMod p)) {a : Fin 2 → ZMod p}, a ≠ 0 → M.1 *ᵥ a ≠ 0 := fun M a ha h => by
    have h' := congrArg (M⁻¹.1 *ᵥ ·) h
    simp only [Matrix.mulVec_mulVec, hmul, inv_mul_cancel, Matrix.mulVec_zero] at h'
    exact ha ((Matrix.one_mulVec a).symm.trans h')
  have hW : ∀ k (γ : SL(2, ℤ)) (M : SL(2, ZMod p)) a τ, scaled_weierstrass_triple k p (M.1 *ᵥ a) (γ • τ) =
      scaled_weierstrass_triple k p (((red γ)⁻¹ * M).1 *ᵥ a) τ := fun k γ M a τ => by
    rw [← det_bound k p γ _ τ, h_main_bound, Matrix.mulVec_mulVec, hmul, mul_inv_cancel_left]
  have h_matrix_eq : ∀ (γ δ : SL(2, ℤ)) (M₁ M₂ : SL(2, ZMod p)) τ σ,
      R (M₂.1 * ψ * M₁⁻¹.1) (γ • τ) (δ • σ) =
        R (((red δ)⁻¹ * M₂).1 * ψ * ((red γ)⁻¹ * M₁)⁻¹.1) τ σ := fun γ δ M₁ M₂ τ σ => by
    rw [(hR.isometry_equivariance_of_bilinear_form _ γ 1 τ _ (det_bound_divisibility _ _)).2, ← (hR.isometry_equivariance_of_bilinear_form _ 1 δ τ σ (det_bound_divisibility _ _)).1, h_main_bound,
      h_main_bound, ← Matrix.mul_assoc, ← Matrix.mul_assoc, hmul, mul_inv_cancel_left, _root_.mul_inv_rev,
      inv_inv, ← hmul, ← Matrix.mul_assoc]
  have hω : ∀ (k : Fin 3) (a : Fin 2 → ZMod p), ∃ ω : ℕ → cyclotomic_subring p, a ≠ 0 →
      qparam_expansion_property p p (fun τ => power_of_twelve_p k p * scaled_weierstrass_triple k p a τ) fun i => ω i := by
    intro k a
    by_cases ha : a = 0
    · exact ⟨0, fun h => absurd ha h⟩
    · obtain ⟨ω, hω, h⟩ := h_w_le_lift k p a ha
      exact ⟨fun i => ⟨ω i, hω i⟩, fun _ => h⟩
  choose ω hω using hω
  have huniq : ∀ k a (β' : ℕ → cyclotomic_subring p), a ≠ 0 →
      qparam_expansion_property p p (fun τ => power_of_twelve_p k p * scaled_weierstrass_triple k p a τ) (fun i => β' i) →
        β' = ω k a := fun k a β' ha h => funext fun i => Subtype.ext <| sub_eq_zero.1 <|
    ModularForm.qparam_hassum_zero_implies_coeff_zero hp0 (d := fun i => (β' i : ℂ) - ω k a i)
      (fun τ => by simpa only [sub_mul, sub_self] using (h.2 τ).sub ((hω k a ha).2 τ)) i
  have hj : ∀ {W : WeierstrassCurve F}, W.Δ ≠ 0 → ∀ P : Weierstrass_cyclotomic_data F L W p ι ζ,
      ι (algebraMap F L (j_invariant_variant W)) = modular_j_invariant_ratio P.τ := fun {W} hΔ P => by
    obtain ⟨Λ₀, le_max_left_2, hτ, -⟩ := P.lattice
    rw [j_invariant_equality_for_weierstrass_curve left_kernel_of_one_minus_eps _ (by
      rw [WeierstrassCurve.map_Δ]
      exact (map_ne_zero _).2 hΔ) Λ₀ le_max_left_2 P.τ hτ]
    simp [j_invariant_variant, WeierstrassCurve.map_c₄, WeierstrassCurve.map_Δ]
  have hℓ : ∀ {j : F}, 0 < -valuation_log_at v j →
      0 < (ramification_index_of_height_one (F := F) w : ℝ) * (-valuation_log_at v j : ℤ) / p := fun hj =>
    div_pos (mul_pos (Nat.cast_pos.2 (Ideal.ramificationIdx_pos _ _)) (Int.cast_pos.2 hj))
      (Nat.cast_pos.2 hp0)
  let V := Fin 3 × {a : Fin 2 → ZMod p // a ≠ 0}
  let Φ : red.range × red.range → Option (V ⊕ V) → ℍ → ℍ → ℂ := fun e a τ σ =>
    match a with
    | none => n * R (e.2.1.1 * ψ * e.1.1⁻¹.1) τ σ
    | some (.inl a) => power_of_twelve_p a.1 p * scaled_weierstrass_triple a.1 p (e.1.1.1 *ᵥ a.2.1) τ
    | some (.inr a) => power_of_twelve_p a.1 p * scaled_weierstrass_triple a.1 p (e.2.1.1 *ᵥ a.2.1) σ
  let s : red.range × red.range → Option (V ⊕ V) → ℕ × ℕ → cyclotomic_subring p := fun e a q =>
    match a with
    | none => ∑ i, ∑ i', m (e.2.1.1 * ψ * e.1.1⁻¹.1) i i' * β i q.1 * β i' q.2
    | some (.inl a) => if q.2 = 0 then ω a.1 (e.1.1.1 *ᵥ a.2.1) q.1 else 0
    | some (.inr a) => if q.1 = 0 then ω a.1 (e.2.1.1 *ᵥ a.2.1) q.2 else 0
  let y : Option (V ⊕ V) → L := fun a =>
    match a with
    | none => n * ρ
    | some (.inl a) => power_of_twelve_p a.1 p * hasse_invariant_component P₁.e a.1 a.2.1
    | some (.inr a) => power_of_twelve_p a.1 p * hasse_invariant_component P₂.e a.1 a.2.1
  obtain ⟨Λ', h_lambda_nonneg_3⟩ := shimura_valuation_main ν card_lower_bound_2 hp0 ι hc (hj hΔ₁ P₁) (hj delta_ne_zero P₂) Φ
    (fun a => a.elim A (Sum.elim (fun _ => p) fun _ => 0))
    (fun a => a.elim A (Sum.elim (fun _ => 0) fun _ => p)) (fun e a q => κ (s e a q))
    (fun e a q => valuation_nonneg_of_ring_hom ν hκ _)
    (fun e a τ σ => by
      simp only [hκ]
      rcases a with _ | a | a
      · exact hR.modular_congruence_has_sum_identity (det_bound_divisibility _ _) τ σ
      · simpa [s, Φ, apply_ite Subtype.val] using
          (has_sum_diagonal_reindexing ((hω a.1 _ (kernel_nonzero e.1.1 a.2.2)).2 τ) _).1
      · simpa [s, Φ, apply_ite Subtype.val] using
          (has_sum_diagonal_reindexing ((hω a.1 _ (kernel_nonzero e.2.1 a.2.2)).2 σ) _).2)
    (fun γ δ => ⟨Equiv.prodCongr (Equiv.mulLeft ⟨red γ, γ, rfl⟩⁻¹)
      (Equiv.mulLeft ⟨red δ, δ, rfl⟩⁻¹), fun e a τ σ => by
        rcases a with _ | a | a
        · exact congrArg (_ * ·) (h_matrix_eq γ δ _ _ τ σ)
        · exact congrArg (_ * ·) (hW _ γ _ _ τ)
        · exact congrArg (_ * ·) (hW _ δ _ _ σ)⟩)
    (e₀ := 1) (y := y) (fun a => by
      rcases a with _ | a | a
      · simp [y, Φ, hρ]
      · simp only [y, Φ, map_mul, map_natCast, hasse_invariant_matches_eisenstein hΔ₁ P₁ a.1 a.2.2]
        exact congrArg (_ * scaled_weierstrass_triple _ p · _) (Matrix.one_mulVec _).symm
      · simp only [y, Φ, map_mul, map_natCast, hasse_invariant_matches_eisenstein delta_ne_zero P₂ a.1 a.2.2]
        exact congrArg (_ * scaled_weierstrass_triple _ p · _) (Matrix.one_mulVec _).symm) (hℓ h₁.1) (hℓ h₂.1) Λ
  refine ⟨Λ', fun x₁ x₂ hx₁ hx₂ hj₁ hj₂ => ?_⟩
  obtain ⟨⟨⟨_, g₁, rfl⟩, ⟨_, g₂, rfl⟩⟩, D₀, hD⟩ := h_lambda_nonneg_3 x₁ x₂ hx₁ hx₂ hj₁ hj₂
  refine ⟨g₁, g₂, fun k a β' ha hβ' => ⟨D₀, fun D h_eventually_2 => ?_⟩,
    fun k a β' ha hβ' => ⟨D₀, fun D h_eventually_2 => ?_⟩, D₀, fun D h_eventually_2 => ?_⟩
  · rw [huniq k _ β' (kernel_nonzero (red g₁) ha) hβ']
    convert hD (some (.inl (k, ⟨a, ha⟩))) D h_eventually_2 using 3
    · simp [y]
    · simp [partial_sum_in_set, grid_range, Finset.sum_product, s, apply_ite κ, apply_ite (algebraMap L Ω)]
  · rw [huniq k _ β' (kernel_nonzero (red g₂) ha) hβ']
    convert hD (some (.inr (k, ⟨a, ha⟩))) D h_eventually_2 using 3
    · simp [y]
    · simp [partial_sum_in_set, grid_range, Finset.sum_product_right, s, apply_ite κ,
        apply_ite (algebraMap L Ω)]
  · have h := hD none D h_eventually_2
    rw [partial_sum_in_set, grid_range, Finset.sum_product] at h
    rw [h_main_bound, h_main_bound, hinv]
    exact h

end valuation_height_bounds_4
