module
public import Mathlib
public import Proofs.independent_rename_partition
public import Proofs.independent_family_props
public import Proofs.coordinate_dependence_reindex

@[expose] public section

open MeasureTheory
open scoped BigOperators

noncomputable section

namespace spectral_character_approximation.global_zeta_properties.injective_lift_fiber

open entropy_decomposition_determinant entropy_decomposition_determinant.probabilistic_independence_bounds

open Classical in
private def lift_to_preimage {A B : Type} [Nonempty B] (ψ : B → A) (x : A × B) : B :=
  if x.1 ∈ Set.range ψ then Function.invFun ψ x.1 else x.2

private theorem lift_to_preimage_is_bijection {A B : Type} [Fintype A] [Fintype B] [Nonempty B] (ψ : B → A)
    (hψ : Function.Injective ψ) : uniform_fiber_cardinality (lift_to_preimage ψ) := by
  classical
  intro c
  have last_component_7 : Nat.card {x : A × B // lift_to_preimage ψ x = c} = Fintype.card A := by
    let φ : {x : A × B // lift_to_preimage ψ x = c} → A := fun x =>
      if x.1.1 ∈ Set.range ψ then ψ x.1.2 else x.1.1
    have hφ : Function.Bijective φ := by
      constructor
      · rintro ⟨⟨a, b⟩, hx⟩ ⟨⟨a', b'⟩, hx'⟩ h
        by_cases ha : a ∈ Set.range ψ <;> by_cases ha' : a' ∈ Set.range ψ
        · dsimp only [φ] at h
          simp only [ha, ha', ↓reduceIte] at h
          have hb : ψ b = ψ b' := h
          have hb' : b = b' := hψ hb
          have h1 : Function.invFun ψ a = c := by simpa [lift_to_preimage, ha] using hx
          have h2 : Function.invFun ψ a' = c := by simpa [lift_to_preimage, ha'] using hx'
          have h_coeff_eq_5 : a = ψ c := by rw [← h1]; exact (Function.invFun_eq ha).symm
          have h2' : a' = ψ c := by rw [← h2]; exact (Function.invFun_eq ha').symm
          subst hb' h_coeff_eq_5 h2'
          rfl
        · dsimp only [φ] at h
          simp only [ha, ha', ↓reduceIte] at h
          have h' : ψ b = a' := h
          exact absurd ⟨b, h'⟩ ha'
        · dsimp only [φ] at h
          simp only [ha, ha', ↓reduceIte] at h
          have h' : a = ψ b' := h
          exact absurd ⟨b', h'.symm⟩ ha
        · dsimp only [φ] at h
          simp only [ha, ha', ↓reduceIte] at h
          have h' : a = a' := h
          have hb : b = c := by simpa [lift_to_preimage, ha] using hx
          have hb' : b' = c := by simpa [lift_to_preimage, ha'] using hx'
          subst h' hb hb'
          rfl
      · intro a
        by_cases ha : a ∈ Set.range ψ
        · obtain ⟨b, rfl⟩ := ha
          have hc : lift_to_preimage ψ (ψ c, b) = c := by
            simp only [lift_to_preimage, Set.mem_range_self, ite_true]
            exact Function.leftInverse_invFun hψ c
          refine ⟨⟨(ψ c, b), hc⟩, ?_⟩
          simp [φ]
        · have hc : lift_to_preimage ψ (a, c) = c := by simp only [lift_to_preimage, ha, ↓reduceIte]
          refine ⟨⟨(a, c), hc⟩, ?_⟩
          simp only [φ, ha, ↓reduceIte]
    rw [Nat.card_eq_of_bijective φ hφ, Nat.card_eq_fintype_card]
  rw [last_component_7, Fintype.card_prod]

theorem lift_random_variable_to_B {A B : Type} [Fintype A] [Fintype B] [Nonempty B] (ψ : B → A)
    (hψ : Function.Injective ψ) {G : product_finite_type → A} (hG : uniform_random_variable G) :
    ∃ V : product_finite_type → B, uniform_random_variable V ∧ ∀ ω, G ω ∈ Set.range ψ → ψ (V ω) = G ω := by
  classical
  obtain ⟨F, hF, hFG⟩ := exists_independent_rename B hG.1
  have h_lift_preserves_pair : uniform_random_variable (shifted_pair G F) := indep_pair_iff_probabilistic_independence_bounds_3.2 ⟨hG, hF, hFG.symm⟩
  refine ⟨lift_to_preimage ψ ∘ shifted_pair G F, h_lift_preserves_pair.comp (lift_to_preimage_is_bijection ψ hψ), fun ω hω => ?_⟩
  simp only [Function.comp, lift_to_preimage, hω, ↓reduceIte]
  exact Function.invFun_eq hω

theorem prob_outside_range_formula {A B : Type} [Fintype A] [Fintype B] [Nonempty B] (ψ : B → A)
    (hψ : Function.Injective ψ) {G : product_finite_type → A} (hG : uniform_random_variable G) :
    probability_x (fun ω => G ω ∉ Set.range ψ) = 1 - (Fintype.card B : ℝ) / Fintype.card A := by
  classical
  have hcomp := independent_family_measure.loc_expectation_finite_sum hG.1 (fun a => a ∉ Set.range ψ) (s := Finset.univ)
    (fun ω => Finset.mem_univ _)
  rw [hcomp]
  simp only [hG.2, Finset.sum_const, nsmul_eq_mul]
  have hBA : Fintype.card B ≤ Fintype.card A := Fintype.card_le_of_injective ψ hψ
  have hA : 0 < Fintype.card A := lt_of_lt_of_le Fintype.card_pos hBA
  have hrange : (Finset.univ.filter fun a : A => a ∈ Set.range ψ).card = Fintype.card B := by
    have : (Finset.univ.filter fun a : A => a ∈ Set.range ψ) = Finset.univ.image ψ := by
      ext a
      simp [eq_comm]
    rw [this, Finset.card_image_of_injective _ hψ, Finset.card_univ]
  have hsplit := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset A))
    (fun a => a ∈ Set.range ψ)
  rw [hrange, Finset.card_univ] at hsplit
  have hcard : ((Finset.univ.filter fun a : A => a ∉ Set.range ψ).card : ℝ) =
      (Fintype.card A : ℝ) - Fintype.card B := by
    have h := congrArg (fun n : ℕ => (n : ℝ)) hsplit
    simp only [Nat.cast_add] at h
    linarith
  have hA' : (0 : ℝ) < Fintype.card A := by exact_mod_cast hA
  have hfin : ((Finset.univ.filter fun a : A => a ∉ Set.range ψ).card : ℝ) * (1 / Fintype.card A) =
      1 - (Fintype.card B : ℝ) / Fintype.card A := by
    rw [hcard]
    field_simp
  convert hfin using 4
  ext a
  simp

theorem fiber_decomposition_injection {A Γ : Type} [Fintype A] [DecidableEq Γ] (f : A → Γ) (k : ℕ)
    (hk : ∀ γ, k ≤ Fintype.card {a // f a = γ}) :
    ∃ ψ : Γ × Fin k → A, Function.Injective ψ ∧ ∀ x, f (ψ x) = x.1 := by
  have h_next_component : ∀ γ, Nonempty (Fin k ↪ {a // f a = γ}) := fun γ =>
    Function.Embedding.nonempty_of_card_le (by rw [Fintype.card_fin]; exact hk γ)
  let emb : ∀ γ, Fin k ↪ {a // f a = γ} := fun γ => (h_next_component γ).some
  refine ⟨fun x => (emb x.1 x.2).1, ?_, fun x => (emb x.1 x.2).2⟩
  rintro ⟨γ, i⟩ ⟨γ', i'⟩ h
  have hγ : γ = γ' := by
    have h1 := (emb γ i).2
    have h2 := (emb γ' i').2
    simp only at h
    rw [← h1, ← h2, h]
  subst hγ
  have : emb γ i = emb γ i' := Subtype.ext h
  rw [(emb γ).injective this]

end spectral_character_approximation.global_zeta_properties.injective_lift_fiber
