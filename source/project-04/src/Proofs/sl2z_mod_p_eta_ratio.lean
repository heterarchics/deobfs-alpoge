module
public import Proofs.galois_torsion_weierstrass
public import Proofs.weierstrass_eisenstein_invariants
public import Proofs.q_expansion_conjecture_2
import Proofs.modular_approximation
import Proofs.power_series_subring_coeffs
import Proofs.sl2z_modular_forms
import Proofs.eisenstein_series_identities
import Proofs.power_series_multidiff
import Proofs.symmetric_function_factorization
import Proofs.j_invariant_surjectivity

@[expose] public section

namespace valuation_height_bounds_4

open UpperHalfPlane Matrix
open scoped MatrixGroups Manifold

section Helpers

private lemma sl2z_mod_p_mul_map (p : ℕ) (g h : SL(2, ℤ)) :
    (g * h).1.map ((↑) : ℤ → ZMod p) = g.1.map (↑) * h.1.map (↑) := by
  rw [Matrix.SpecialLinearGroup.coe_mul]
  exact Matrix.map_mul (f := Int.castRingHom (ZMod p))

@[instance_reducible]
private noncomputable def sl2_zmod_p_action (p : ℕ) :
    MulAction SL(2, ℤ) ((Fin 2 → ZMod p) × (Fin 2 → ZMod p)) where
  smul g x := ((g.1.map ((↑) : ℤ → ZMod p)) *ᵥ x.1, (g.1.map ((↑) : ℤ → ZMod p)) *ᵥ x.2)
  one_smul x := by
    show (((1 : SL(2, ℤ)).1.map ((↑) : ℤ → ZMod p)) *ᵥ x.1,
      ((1 : SL(2, ℤ)).1.map ((↑) : ℤ → ZMod p)) *ᵥ x.2) = x
    simp
  mul_smul g h x := by
    show (((g * h).1.map ((↑) : ℤ → ZMod p)) *ᵥ x.1, ((g * h).1.map ((↑) : ℤ → ZMod p)) *ᵥ x.2) =
      ((g.1.map ((↑) : ℤ → ZMod p)) *ᵥ ((h.1.map ((↑) : ℤ → ZMod p)) *ᵥ x.1),
        (g.1.map ((↑) : ℤ → ZMod p)) *ᵥ ((h.1.map ((↑) : ℤ → ZMod p)) *ᵥ x.2))
    rw [sl2z_mod_p_mul_map, mulVec_mulVec, mulVec_mulVec]

private lemma sl2_int_mulVec_injective (p : ℕ) (g : SL(2, ℤ)) :
    Function.Injective ((g.1.map ((↑) : ℤ → ZMod p)) *ᵥ ·) := by
  intro u w h
  have h' := congrArg ((g⁻¹).1.map ((↑) : ℤ → ZMod p) *ᵥ ·) h
  simp only at h'
  rwa [mulVec_mulVec, mulVec_mulVec, ← sl2z_mod_p_mul_map, inv_mul_cancel,
    Matrix.SpecialLinearGroup.coe_one, Matrix.map_one _ Int.cast_zero Int.cast_one, one_mulVec,
    one_mulVec] at h'

private lemma eta_quotient_ratio_sl2_invariance_mod_p (p : ℕ) [Fact p.Prime] (g : SL(2, ℤ)) (a b : Fin 2 → ZMod p) (τ : ℍ) :
    eta_quotient_ratio p ((g.1.map ((↑) : ℤ → ZMod p)) *ᵥ a) ((g.1.map ((↑) : ℤ → ZMod p)) *ᵥ b)
      (g • τ) = eta_quotient_ratio p a b τ := by
  have hΔ := (eisenstein_series_transformation g τ).2.2
  have hF : sigma_denominator g τ ≠ 0 := by
    intro h
    have := discriminant_nonzero_valuation_height_bounds_5_3 (g • τ)
    rw [hΔ, h] at this
    simp at this
  have hD := discriminant_nonzero_valuation_height_bounds_5_3 τ
  simp only [eta_quotient_ratio, division_polynomial_transformation, hΔ]
  field_simp

private lemma p24_j_is_integral (hS : symmetric_function_factorization_valuation_height_bounds_5) {p : ℕ} [Fact p.Prime]
    {a b : Fin 2 → ZMod p} (ha : a ≠ 0) (hb : b ≠ 0) (hab : a ≠ b) (hab' : a ≠ -b) {τ : ℍ}
    (hτ : modular_j_invariant_ratio τ ∈ cyclotomic_subring p) :
    IsIntegral (cyclotomic_subring p) ((p : ℂ) ^ 24 * eta_quotient_ratio p a b τ) := by
  classical
  have hp : 0 < p := (Fact.out : p.Prime).pos
  let _ := sl2_zmod_p_action p
  set R := cyclotomic_subring p with hR
  let good : (Fin 2 → ZMod p) × (Fin 2 → ZMod p) → Prop :=
    fun x => x.1 ≠ 0 ∧ x.2 ≠ 0 ∧ x.1 ≠ x.2 ∧ x.1 ≠ -x.2
  let f : (Fin 2 → ZMod p) × (Fin 2 → ZMod p) → ℍ → ℂ :=
    fun x σ => if good x then (p : ℂ) ^ 24 * eta_quotient_ratio p x.1 x.2 σ else 0
  have exp_nilpotent_intertiner : ∀ x, ∃ β : ℕ → ℂ, (∀ n, β n ∈ R) ∧ qexp_weakly_holomorphic p (2 * p) (f x) β := by
    intro x
    by_cases hx : good x
    · obtain ⟨h₁, h₂, h₃, h₄⟩ := hx
      obtain ⟨β, -, -, -, hβ, h_admissible_representability, -⟩ := power_series_pth_power_existence p x.1 x.2 h₁ h₂ h₃ h₄
      have e : f x = fun σ => (p : ℂ) ^ 24 * eta_quotient_ratio p x.1 x.2 σ :=
        funext fun σ => ite_eq_left (⟨h₁, h₂, h₃, h₄⟩)
      rw [e]
      exact ⟨fun n => PowerSeries.coeff n β, hβ, h_admissible_representability.mdiff_from hp, h_admissible_representability⟩
    · have e : f x = fun _ => 0 := funext fun σ => ite_eq_right (hx)
      rw [e]
      exact ⟨0, fun _ => zero_mem _, mdifferentiable_const, fun σ => by simp [hasSum_zero]⟩
  have cone_satisfaction : ∀ (g : SL(2, ℤ)) x, good (g • x) ↔ good x := by
    intro g x
    set G := g.1.map ((↑) : ℤ → ZMod p) with hG
    have hi : Function.Injective (G *ᵥ ·) := sl2_int_mulVec_injective p g
    have h0 : ∀ u, G *ᵥ u = 0 ↔ u = 0 := fun u =>
      ⟨fun h => hi (h.trans (mulVec_zero _).symm), fun h => by rw [h, mulVec_zero]⟩
    have h1 : ∀ u u', G *ᵥ u = G *ᵥ u' ↔ u = u' := fun u u' => hi.eq_iff
    have h2 : ∀ u u', G *ᵥ u = -(G *ᵥ u') ↔ u = -u' := fun u u' => by
      rw [← mulVec_neg]
      exact hi.eq_iff
    change good (G *ᵥ x.1, G *ᵥ x.2) ↔ _
    simp only [good, ne_eq, h0, h1, h2]
  have hinv : ∀ (g : SL(2, ℤ)) x σ, f (g • x) (g • σ) = f x σ := by
    intro g x σ
    by_cases hx : good x
    · simp only [f]
      rw [ite_eq_left (((cone_satisfaction g x).2 hx)), ite_eq_left (hx)]
      change (p : ℂ) ^ 24 * eta_quotient_ratio p ((g.1.map ((↑) : ℤ → ZMod p)) *ᵥ x.1)
        ((g.1.map ((↑) : ℤ → ZMod p)) *ᵥ x.2) (g • σ) = _
      rw [eta_quotient_ratio_sl2_invariance_mod_p]
    · simp only [f]
      rw [ite_eq_right ((mt (cone_satisfaction g x).1 hx)), ite_eq_right (hx)]
  obtain ⟨H, hH⟩ := hS R ((Fin 2 → ZMod p) × (Fin 2 → ZMod p)) p (2 * p) f hp exp_nilpotent_intertiner hinv
  set x₀ : (Fin 2 → ZMod p) × (Fin 2 → ZMod p) := (a, b) with hx₀
  let ψ : Polynomial R →+* R := Polynomial.eval₂RingHom (RingHom.id R) ⟨modular_j_invariant_ratio τ, hτ⟩
  have hψ : R.subtype.comp ψ = Polynomial.eval₂RingHom R.subtype (modular_j_invariant_ratio τ) := by
    refine Polynomial.ringHom_ext (fun c => ?_) ?_ <;> simp [ψ]
  let seq_E6_toM : Option ((Fin 2 → ZMod p) × (Fin 2 → ZMod p)) → Polynomial R :=
    fun o => o.elim Polynomial.X fun y => if y = x₀ then 1 else 0
  let gap_expression : Option ((Fin 2 → ZMod p) × (Fin 2 → ZMod p)) → Polynomial ℂ :=
    fun o => o.elim Polynomial.X fun y => if y = x₀ then 1 else 0
  let Q : Polynomial R := MvPolynomial.eval₂Hom Polynomial.C seq_E6_toM (MvPolynomial.map ψ H)
  have key : ∀ Hc : MvPolynomial (Option ((Fin 2 → ZMod p) × (Fin 2 → ZMod p))) R,
      (MvPolynomial.eval₂Hom Polynomial.C seq_E6_toM Hc).map R.subtype =
        MvPolynomial.eval₂Hom Polynomial.C gap_expression (MvPolynomial.map R.subtype Hc) := by
    intro Hc
    induction Hc using MvPolynomial.induction_on with
    | C c => simp
    | add f g hf hg => simp only [map_add, Polynomial.map_add, hf, hg]
    | mul_X f o hf =>
      simp only [map_mul, Polynomial.map_mul, hf, MvPolynomial.map_X, MvPolynomial.eval₂Hom_X']
      congr 1
      cases o with
      | none => simp [seq_E6_toM, gap_expression]
      | some y => by_cases h : y = x₀ <;> simp [seq_E6_toM, gap_expression, h]
  have hfac : ∀ e : Equiv.Perm ((Fin 2 → ZMod p) × (Fin 2 → ZMod p)),
      MvPolynomial.eval₂Hom Polynomial.C gap_expression (MvPolynomial.X none -
        ∑ y, MvPolynomial.X (some y) * MvPolynomial.C (f (e y) τ)) =
        Polynomial.X - Polynomial.C (f (e x₀) τ) := by
    intro e
    simp only [map_sub, map_sum, map_mul, MvPolynomial.eval₂Hom_X', MvPolynomial.eval₂Hom_C, gap_expression,
      Option.elim, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  have hQ := key (MvPolynomial.map ψ H)
  rw [MvPolynomial.map_map, hψ, ← hH τ, map_prod] at hQ
  simp only [hfac] at hQ
  have h_nat_degree_bound_2 : (Q.map R.subtype).Monic := by
    rw [hQ]
    exact Polynomial.monic_prod_of_monic _ _ fun e _ => Polynomial.monic_X_sub_C _
  have h_witness_exists : Q.Monic := Polynomial.monic_of_injective Subtype.val_injective h_nat_degree_bound_2
  have bounded_integral_power_and_root : (Q.map R.subtype).eval (f x₀ τ) = 0 := by
    rw [hQ, Polynomial.eval_prod]
    refine Finset.prod_eq_zero (i := Equiv.refl _) ?_ (by simp)
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    exact ⟨1, fun y => one_smul _ y⟩
  have hfx : f x₀ τ = (p : ℂ) ^ 24 * eta_quotient_ratio p a b τ :=
    ite_eq_left (⟨ha, hb, hab, hab'⟩)
  refine ⟨Q, h_witness_exists, ?_⟩
  rw [← hfx, ← Polynomial.eval_map]
  exact bounded_integral_power_and_root

end Helpers

theorem inverse_j_is_integral (h_q_plus_one_bound : single_function_q_expansion_conjecture_valuation_height_bounds_5_3) {p : ℕ} [Fact p.Prime]
    {a b : Fin 2 → ZMod p} (ha : a ≠ 0) (hb : b ≠ 0) (hab : a ≠ b) (hab' : a ≠ -b) {τ : ℍ}
    (hτ : modular_j_invariant_ratio τ ∈ cyclotomic_subring p) :
    ∃ m : ℕ, IsIntegral (cyclotomic_subring p) ((p : ℂ) ^ m / eta_quotient_ratio p a b τ) := by
  classical
  have hS := symmetric_function_factorization_from_q_expansion h_q_plus_one_bound
  have hp0 : (p : ℂ) ≠ 0 := Nat.cast_ne_zero.2 (Fact.out : p.Prime).ne_zero
  obtain ⟨s, k, m, c, y, map_4, hk, hs, hc0, hy, h_smul_eq, H_product_rule⟩ :=
    existence_of_modular_approximation hS j_invariant_surjectivity p a b ha hb hab hab'
  set t : (Fin 2 → ZMod p) × (Fin 2 → ZMod p) → ℂ :=
    fun x => (p : ℂ) ^ 24 * eta_quotient_ratio p x.1 x.2 τ with ht
  have hpτ : (∏ x ∈ s, t x) ^ k = c := H_product_rule τ
  have hint : ∀ x ∈ s, IsIntegral (cyclotomic_subring p) (t x) := fun x hx => by
    obtain ⟨h₁, h₂, h₃, h₄⟩ := hs x hx
    exact p24_j_is_integral hS h₁ h₂ h₃ h₄ hτ
  have hsplit : ∏ x ∈ s, t x = t (a, b) * ∏ x ∈ s.erase (a, b), t x :=
    (Finset.mul_prod_erase s t map_4).symm
  have h_log_height_4 : t (a, b) ≠ 0 := by
    intro h0
    apply hc0
    rw [← hpτ, hsplit, h0, zero_mul, zero_pow hk.ne']
  have v_le_bound_expr : (p : ℂ) ^ m / t (a, b) ^ k = y * (∏ x ∈ s.erase (a, b), t x) ^ k := by
    rw [div_eq_iff (pow_ne_zero _ h_log_height_4), ← h_smul_eq, ← hpτ, hsplit, mul_pow]
    ring
  have hyI : IsIntegral (cyclotomic_subring p) y := isIntegral_algebraMap (x := (⟨y, hy⟩ : cyclotomic_subring p))
  have hI1 : IsIntegral (cyclotomic_subring p) ((p : ℂ) ^ m / t (a, b) ^ k) := by
    rw [v_le_bound_expr]
    exact hyI.mul ((IsIntegral.prod _ fun x hx => hint x (Finset.mem_of_mem_erase hx)).pow k)
  have hpI : ∀ n : ℕ, IsIntegral (cyclotomic_subring p) ((p : ℂ) ^ n) := fun n => by
    exact_mod_cast isIntegral_natCast (R := cyclotomic_subring p) (B := ℂ) (p ^ n)
  have house_pow_le_pow_house : ((p : ℂ) ^ m / t (a, b)) ^ k = ((p : ℂ) ^ m) ^ (k - 1) * ((p : ℂ) ^ m / t (a, b) ^ k) := by
    rw [div_pow, mul_div_assoc', ← pow_succ, Nat.sub_add_cancel hk]
  have hz : IsIntegral (cyclotomic_subring p) ((p : ℂ) ^ m / t (a, b)) := by
    refine IsIntegral.of_pow hk ?_
    rw [house_pow_le_pow_house, ← pow_mul]
    exact (hpI _).mul hI1
  have hU : eta_quotient_ratio p a b τ ≠ 0 := fun h => h_log_height_4 (by simp [ht, h])
  refine ⟨m, ?_⟩
  have e : (p : ℂ) ^ m / eta_quotient_ratio p a b τ = (p : ℂ) ^ 24 * ((p : ℂ) ^ m / t (a, b)) := by
    simp only [ht]
    field_simp
  rw [e]
  exact (hpI 24).mul hz

end valuation_height_bounds_4
