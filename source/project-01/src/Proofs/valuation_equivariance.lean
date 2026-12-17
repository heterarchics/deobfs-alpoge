import Proofs.transcendence_basis_transfer_3

set_option autoImplicit false

namespace ideal_saturation_main_theorems.valuation_equivariance
open derivation_approximation_framework reduction_valuation_roth transcendence_bounded_freeness.dual_basis_structure_galois_valuation_descent.J Set
variable {k K L σ σ' : Type} [Field k] [Field K] [Field L] [Algebra k K] [Fintype σ] [DecidableEq σ] [Fintype σ'] [DecidableEq σ']

theorem derivation_invariance_under_equiv {z : σ → K} {D : σ → Derivation k K K} (h : tangent_space_structure z D) (e : σ' ≃ σ) : tangent_space_structure (z ∘ e) (D ∘ e) :=
  ⟨h.fg, (isTranscendenceBasis_equiv e).2 h.tb, fun a b => by simp [h.dual]⟩

theorem valuation_derivation_equiv_transfer {D : σ → Derivation k K K} (e : σ' ≃ σ) {O : ValuationSubring K} {m : ℕ} {g : K} {γ : O.ValueGroup}
    (h : tale_point_data (D ∘ e) O m g γ) : tale_point_data D O m g γ := by
  obtain ⟨u, hu, le⟩ := h
  refine ⟨u ∘ e.symm, fun i => hu _, ?_⟩
  have : wronskian_2x2 D (u ∘ e.symm) = wronskian_2x2 (D ∘ e) u := by
    rw [wronskian_2x2, wronskian_2x2, ← Matrix.det_submatrix_equiv_self e]
    congr 1
    ext a b
    simp
  rwa [this]

theorem algebra_hom_equiv_invariance {Ω R τ κ I I' : Type} [Field Ω] [Field R] [Algebra Ω R] [Algebra Ω K] [Fintype τ] [DecidableEq τ] [Fintype κ]
    [DecidableEq κ] [Fintype I] [DecidableEq I] [Fintype I'] [DecidableEq I'] {t : τ → Ω} {y : κ → R} {ι : I → R →ₐ[Ω] K} (e : I' ≃ I)
    {m c l : ℕ} {b : Fin l → Ω} {g : K} (h : good_basis_data k t y (ι ∘ e) m c b g) : good_basis_data k t y ι m c b g := fun D f O o => by
  let e' : τ ⊕ I' × κ ≃ τ ⊕ I × κ := (Equiv.refl τ).sumCongr (e.prodCongr (Equiv.refl κ))
  have : Z t y ι ∘ e' = Z t y (ι ∘ e) := funext fun a => by cases a <;> rfl
  exact valuation_derivation_equiv_transfer e' (h _ (this ▸ derivation_invariance_under_equiv f e') O o)

theorem move {A C : Type} [Fintype A] [Fintype C] (f : K →+* L) (O : ValuationSubring L) {p : K} {w : A → K} {z : C → K} {l : ℕ}
    (h : (O.comap f).valuation p * ht w (O.comap f) ≤ ht z (O.comap f) ^ l) : O.valuation (f p) * ht (f ∘ w) O ≤ ht (f ∘ z) O ^ l := by
  obtain ⟨β, hβ, -, e⟩ := height_attained z (O.comap f)
  obtain ⟨β', hβ', -, e'⟩ := height_attained (f ∘ w) O
  obtain ⟨a, rfl, ha⟩ : ∃ a, f a = β' ∧ (O.comap f).valuation a ≤ ht w (O.comap f) := by
    rcases hβ' with rfl | ⟨i, rfl⟩
    · exact ⟨1, map_one f, (map_one _).trans_le (height_one_le_derivation_approximation_framework _ _)⟩
    · exact ⟨w i, rfl, valuation_le_height _ _ i⟩
  have hb : O.valuation (f β) ≤ ht (f ∘ z) O := by
    rcases hβ with rfl | ⟨i, rfl⟩
    · rw [map_one, map_one]
      exact height_one_le_derivation_approximation_framework _ _
    · exact valuation_le_height (f ∘ z) O i
  have h1 : (O.comap f).valuation (p * a) ≤ (O.comap f).valuation (β ^ l) := by
    rw [map_mul, map_pow, e]
    exact (mul_le_mul' le_rfl ha).trans h
  obtain ⟨x, hx⟩ := ((O.comap f).valuation_le_iff _ _).1 h1
  have h2 : O.valuation (f (p * a)) ≤ O.valuation (f (β ^ l)) := (O.valuation_le_iff _ _).2 ⟨⟨f x, x.2⟩, by rw [← hx, map_mul]⟩
  rw [map_mul, map_mul, map_pow, map_pow, e'] at h2
  exact h2.trans (pow_le_pow_left' hb l)

theorem last_active_index {Γ : Type} [LinearOrderedCommGroupWithZero Γ] {c l κ m : ℕ} {A H h W J : Γ} {p z : Fin (c * l + κ * (l * m)) → Γ}
    (H0 : 0 < H) (h1 : h ≤ H) (h2 : W ≤ H) (h3 : ∀ ν, p ν * H ≤ z ν ^ l) (h4 : A * ∏ ν, z ν ≤ h ^ c * J ^ m) :
    A ^ l * (∏ ν, p ν) * (W ^ κ) ^ (l * m) ≤ 1 * J ^ (l * m) := by
  refine le_of_mul_le_mul_right ?_ (pow_pos H0 (c * l))
  calc A ^ l * (∏ ν, p ν) * (W ^ κ) ^ (l * m) * H ^ (c * l) ≤ A ^ l * (∏ ν, p ν) * (H ^ κ) ^ (l * m) * H ^ (c * l) := by gcongr
    _ = A ^ l * ∏ ν, p ν * H := by
      rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin, pow_add, ← pow_mul]
      ac_rfl
    _ ≤ A ^ l * ∏ ν, z ν ^ l := mul_le_mul' le_rfl (Finset.prod_le_prod' fun ν _ => h3 ν)
    _ = (A * ∏ ν, z ν) ^ l := by rw [mul_pow, Finset.prod_pow]
    _ ≤ (H ^ c * J ^ m) ^ l := pow_le_pow_left' (h4.trans (by gcongr)) l
    _ = 1 * J ^ (l * m) * H ^ (c * l) := by rw [mul_pow, ← pow_mul, ← pow_mul, one_mul, mul_comm m l, mul_comm]

end ideal_saturation_main_theorems.valuation_equivariance
