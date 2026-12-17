module
public import Proofs.valuation_approximation_mono
public import Proofs.elliptic_invariants_lattice

@[expose] public section

namespace valuation_height_bounds_4

open diophantine_approximation_height_bounds IsDedekindDomain NumberField Real Module UpperHalfPlane Matrix
open scoped MatrixGroups Classical

section Helpers

private lemma sl2z_reduction_det_one {p : ℕ} (g : SL(2, ℤ)) :
    (g.1.map ((↑) : ℤ → ZMod p)).det = 1 := by
  have h := (Int.castRingHom (ZMod p)).map_det g.1
  rw [g.2, map_one] at h
  exact h.symm

private lemma sl2_mulVec_nonzero {p : ℕ} (g : SL(2, ℤ)) {b : Fin 2 → ZMod p} (hb : b ≠ 0) :
    (g.1.map ((↑) : ℤ → ZMod p)).mulVec b ≠ 0 := by
  intro h
  apply hb
  have := congrArg (Matrix.mulVec (g.1.map ((↑) : ℤ → ZMod p)).adjugate) h
  rwa [Matrix.mulVec_mulVec, Matrix.adjugate_mul, sl2z_reduction_det_one, one_smul,
    Matrix.one_mulVec, Matrix.mulVec_zero] at this

private lemma x_rep_one_eq_one {K : Type} [Field K] {W' : WeierstrassCurve.Affine K}
    {P : W'.Point} (hP : P ≠ 0) : P.xRep 1 = 1 := by
  cases P with
  | zero => exact absurd rfl hP
  | some h => simp [WeierstrassCurve.Affine.Point.xRep_some]

private lemma x_rep_zero_eq_implies_neg_or_eq {K : Type} [Field K] {W' : WeierstrassCurve.Affine K}
    {P Q : W'.Point} (hP : P ≠ 0) (hQ : Q ≠ 0) (h : P.xRep 0 = Q.xRep 0) : P = Q ∨ P = -Q := by
  refine WeierstrassCurve.Affine.Point.eq_or_eq_neg_of_xRep_eq_xRep (funext fun i => ?_)
  fin_cases i
  · exact h
  · exact (x_rep_one_eq_one hP).trans (x_rep_one_eq_one hQ).symm

variable {F : Type} [Field F] [NumberField F]

private lemma height_one_spectrum_nonneg_iff_valuation_le_one {v : HeightOneSpectrum (𝓞 F)} (x : F) :
    0 ≤ valuation_log_at v x ↔ v.valuation F x ≤ 1 := by
  unfold valuation_log_at
  by_cases hx : v.valuation F x = 0
  · simp [hx]
  · rw [neg_nonneg, WithZero.log_le_iff_le_exp hx, WithZero.exp_zero]

private lemma c4_c6_nonzero_from_valuation_condition {W : WeierstrassCurve F} (hΔ : W.Δ ≠ 0)
    {v : HeightOneSpectrum (𝓞 F)} (boolean_component_weight : 0 < -valuation_log_at v (j_invariant_variant W)) : W.c₄ ≠ 0 ∧ W.c₆ ≠ 0 := by
  constructor
  · intro h
    simp [j_invariant_variant, h, valuation_log_at] at boolean_component_weight
  · intro h
    have hj : j_invariant_variant W = ((1728 : ℕ) : F) := by
      have hrel := W.c_relation
      rw [h] at hrel
      rw [j_invariant_variant, div_eq_iff hΔ]
      push_cast
      linear_combination -hrel
    have h0 := (height_one_spectrum_nonneg_iff_valuation_le_one (v := v) ((1728 : ℕ) : F)).2
      (by have h1 := v.valuation_le_one (K := F) ((1728 : ℕ) : 𝓞 F); exact_mod_cast h1)
    rw [hj] at boolean_component_weight
    omega

end Helpers

variable {F L : Type} [Field F] [NumberField F] [Field L] [NumberField L] [Algebra F L]

theorem modular_symbol_sign_determination (h_w_le_lift : existence_of_beta_sequence_valuation_height_bounds_5)
    (h_jacobian_comp : matrix_factorization_finite_set) {W : WeierstrassCurve F} (hΔ : W.Δ ≠ 0) {p : ℕ} [Fact p.Prime]
    (hp : 1000 ≤ p) {ι : L →+* ℂ} {ζ : L} (P : Weierstrass_cyclotomic_data F L W p ι ζ)
    {w : HeightOneSpectrum (𝓞 L)} {v : HeightOneSpectrum (𝓞 F)}
    (le_self_pow_six : valuation_log_at v (6 * p : F) = 0) (boolean_component_weight : 0 < -valuation_log_at v (j_invariant_variant W)) {Ω : Type} [Field Ω]
    [Algebra L Ω] (ν : AddValuation Ω (WithTop ℝ))
    (hν : ∀ y : L, y ≠ 0 → ν (algebraMap L Ω y) = ((valuation_log_at w y : ℝ) : WithTop ℝ))
    (κ : cyclotomic_subring p →+* L) (l : ℝ) :
    ∃ Λ : ℝ, ∀ (x : Ω) (g h : SL(2, ℤ)), ν x = ((l : ℝ) : WithTop ℝ) →
      valuation_approximation_condition_valuation_height_bounds_5_3 P.e ν κ x g Λ → valuation_approximation_condition_valuation_height_bounds_5_3 P.e ν κ x h Λ →
      ∃ ε : ZMod p, (ε = 1 ∨ ε = -1) ∧
        h.1.map ((↑) : ℤ → ZMod p) = ε • g.1.map ((↑) : ℤ → ZMod p) := by
  have hp0 : p ≠ 0 := (Fact.out : p.Prime).ne_zero
  have : NeZero p := ⟨hp0⟩
  obtain ⟨d, hd⟩ : ∃ d : (Fin 2 → ZMod p) → (Fin 2 → ZMod p) → L, ∀ a b, d a b =
      (power_of_twelve_p 0 p : L) * hasse_invariant_component P.e 0 a -
        (power_of_twelve_p 0 p : L) * hasse_invariant_component P.e 0 b := ⟨_, fun _ _ => rfl⟩
  refine ⟨p * l + 1 + ∑ index_map_fin2_to_fin7 : (Fin 2 → ZMod p) × (Fin 2 → ZMod p), |(valuation_log_at w (d index_map_fin2_to_fin7.1 index_map_fin2_to_fin7.2) : ℝ)|,
    fun x g h hx entropy_bound_m mul_height_exp_bound_algebraic_dependence_transfer_3 => ?_⟩
  set G := g.1.map ((↑) : ℤ → ZMod p) with hG
  set H := h.1.map ((↑) : ℤ → ZMod p) with hH
  have h_unipotent_radical_subgroup : IsUnit G.det := by rw [hG, sl2z_reduction_det_one]; exact isUnit_one
  have approx_comap_prop : ∀ a, G.mulVec (G⁻¹.mulVec (H.mulVec a)) = H.mulVec a := fun a => by
    rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ h_unipotent_radical_subgroup, Matrix.one_mulVec]
  have corollary_Q : ∀ a, a ≠ 0 → G⁻¹.mulVec (H.mulVec a) ≠ 0 := fun a ha h0 =>
    sl2_mulVec_nonzero h ha (by rw [← approx_comap_prop a, h0, Matrix.mulVec_zero])
  have complex_sign_to_zmod2 : ∀ a, a ≠ 0 →
      hasse_invariant_component P.e 0 a = hasse_invariant_component P.e 0 (G⁻¹.mulVec (H.mulVec a)) := by
    intro a ha
    have h_analytic_on_nhd : H.mulVec a ≠ 0 := sl2_mulVec_nonzero h ha
    obtain ⟨β, h_beta_in_f, hβ⟩ := h_w_le_lift 0 p (H.mulVec a) h_analytic_on_nhd
    obtain ⟨D₁, obtain_extra⟩ := mul_height_exp_bound_algebraic_dependence_transfer_3 0 a (fun n => ⟨β n, h_beta_in_f n⟩) ha hβ
    obtain ⟨D₂, d_bound⟩ := entropy_bound_m 0 (G⁻¹.mulVec (H.mulVec a)) (fun n => ⟨β n, h_beta_in_f n⟩) (corollary_Q a ha)
      (by rw [approx_comap_prop a]; exact hβ)
    have hle := le_trans (le_min (obtain_extra (max D₁ D₂) (le_max_left _ _))
      (d_bound (max D₁ D₂) (le_max_right _ _))) (ν.map_sub _ _)
    rw [sub_sub_sub_cancel_right, ← sub_mul, ← map_sub, ← hd] at hle
    by_contra kernel_nonzero
    have moller_character_formula : d a (G⁻¹.mulVec (H.mulVec a)) ≠ 0 := by
      intro h0
      apply kernel_nonzero
      have hm : (power_of_twelve_p 0 p : L) ≠ 0 :=
        Nat.cast_ne_zero.2 (pow_ne_zero _ (mul_ne_zero (by norm_num) hp0))
      rw [hd] at h0
      exact mul_left_cancel₀ hm (sub_eq_zero.1 h0)
    rw [ν.map_mul, ν.map_pow, hν _ moller_character_formula, hx, ← WithTop.coe_nsmul, ← WithTop.coe_add,
      WithTop.coe_le_coe, nsmul_eq_mul] at hle
    have hs := Finset.single_le_sum
      (f := fun index_map_fin2_to_fin7 : (Fin 2 → ZMod p) × (Fin 2 → ZMod p) => |(valuation_log_at w (d index_map_fin2_to_fin7.1 index_map_fin2_to_fin7.2) : ℝ)|)
      (fun _ _ => abs_nonneg _) (Finset.mem_univ (a, G⁻¹.mulVec (H.mulVec a)))
    have habs := le_abs_self (valuation_log_at w (d a (G⁻¹.mulVec (H.mulVec a))) : ℝ)
    simp only at hs
    linarith
  obtain ⟨hc₄, c6_ne_zero_2⟩ := c4_c6_nonzero_from_valuation_condition hΔ boolean_component_weight
  have bounded_dep_constant : ∀ a, a ≠ 0 →
      G⁻¹.mulVec (H.mulVec a) = a ∨ G⁻¹.mulVec (H.mulVec a) = -a := by
    intro a ha
    have heq := complex_sign_to_zmod2 a ha
    simp only [hasse_invariant_component] at heq
    have h_aeval_equality : algebraMap F L W.Δ ≠ 0 := (map_ne_zero _).2 hΔ
    have hcc : algebraMap F L W.c₄ * algebraMap F L W.c₆ ≠ 0 :=
      mul_ne_zero ((map_ne_zero _).2 hc₄) ((map_ne_zero _).2 c6_ne_zero_2)
    have hx0 := add_right_cancel (mul_left_cancel₀ hcc ((div_left_inj' h_aeval_equality).1 heq))
    have kernel_nonzero : ∀ c, c ≠ 0 → P.e c ≠ 0 := fun c hc h0 =>
      hc (P.e_injective_3 (h0.trans (map_zero P.e).symm))
    rcases x_rep_zero_eq_implies_neg_or_eq (kernel_nonzero a ha) (kernel_nonzero _ (corollary_Q a ha)) hx0 with h1 | h1
    · exact Or.inl (P.e_injective_3 h1).symm
    · rw [← map_neg] at h1
      have h2 := P.e_injective_3 h1
      exact Or.inr (neg_eq_iff_eq_neg.2 h2).symm
  have existence_special_eigenvector : ∀ a, ∃ U ∈ ({1, -1} : Finset (Matrix (Fin 2) (Fin 2) (ZMod p))),
      H.mulVec a = U.mulVec (G.mulVec a) := by
    intro a
    by_cases ha : a = 0
    · exact ⟨1, by simp, by simp [ha]⟩
    rcases bounded_dep_constant a ha with hb | hb
    · exact ⟨1, by simp, (approx_comap_prop a).symm.trans (by rw [hb, Matrix.one_mulVec])⟩
    · exact ⟨-1, by simp, (approx_comap_prop a).symm.trans
        (by rw [hb, Matrix.mulVec_neg, Matrix.neg_mulVec, Matrix.one_mulVec])⟩
  obtain ⟨U, hU, h_sub_map_le_sub⟩ := h_jacobian_comp p _ H G (by omega) (Finset.card_le_two.trans (by norm_num)) existence_special_eigenvector
  rcases Finset.mem_insert.1 hU with rfl | hU
  · exact ⟨1, Or.inl rfl, by rw [h_sub_map_le_sub, one_mul, one_smul]⟩
  · rw [Finset.mem_singleton.1 hU] at h_sub_map_le_sub
    exact ⟨-1, Or.inr rfl, by rw [h_sub_map_le_sub, neg_one_mul, neg_one_smul]⟩

end valuation_height_bounds_4
