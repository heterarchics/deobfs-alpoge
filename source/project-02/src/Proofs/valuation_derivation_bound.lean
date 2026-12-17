module
public import Proofs.derivation_height_bounds
public import Proofs.derivation_extension_kernel
public import Proofs.valuation_derivation_transcendence_2
public import Proofs.valuation_derivation_transcendence

@[expose] public section

noncomputable section
namespace valuation_height_bounds_3.derivation_height_main
open Module MvPolynomial
open scoped WithZero

namespace valuation_derivation_transcendence

theorem valuation_aeval_bounded {k K σ : Type} [Field k] [Field K] [Algebra k K] (v : Valuation K ℤᵐ⁰)
    (hk : ∀ c : k, v (algebraMap k K c) ≤ 1) (x : σ → K) (hx : ∀ j, v (x j) ≤ 1) (p : MvPolynomial σ k) :
    v (aeval x p) ≤ 1 := by
  induction p using MvPolynomial.induction_on with
  | C a => simpa using hk a
  | add p q hp hq => rw [map_add]; exact (v.map_add _ _).trans (max_le hp hq)
  | mul_X p j hp => rw [map_mul, map_mul, aeval_X]; exact mul_le_one' hp (hx j)

end valuation_derivation_transcendence

theorem derivation_vanishing_from_frame_span : valuation_derivation_transcendence := by
  intro k _ _ r ι ρ hρ ω E K _ _ _ _ _ _ o ξ ho hξ s μ hs v
  have : CharZero E := charZero_of_injective_algebraMap (algebraMap k E).injective
  by_cases halg : IsAlgebraic E s
  · exact derivation_extension_and_kernel_structure.derivation_vanishes_on_algebraic_derivation_extension_and_polynomial_eval (C := K) v halg
  exfalso
  obtain ⟨E', w, π, D, c, hπ, h_k_exists, hws, hres, hD, hc, hdc_2⟩ :=
    valuation_derivation_transcendence.existence_valuation_derivation_transcendental hξ halg
  have : CharZero E' := charZero_of_injective_algebraMap (algebraMap E E').injective
  obtain ⟨δ, h_open_set_4, h_derivation_8, h_comp_witness⟩ := valuation_derivation_transcendence.existence_of_bounded_derivation w hπ h_k_exists hres hD hc hdc_2
  have monic_power_data : ∀ e : E, w (algebraMap E K e) ≤ 1 := fun e => h_k_exists (algebraMap E E' e)
  have hk : ∀ a : k, w (algebraMap k K a) ≤ 1 := fun a => by
    rw [IsScalarTower.algebraMap_apply k E K]
    exact monic_power_data _
  obtain ⟨b, hb⟩ := Finite.exists_max fun l => w (ξ l)
  have corollary_Q : ξ b ≠ 0 := fun h => by
    have := hb o
    rw [ho.2.1, h, map_one, map_zero] at this
    exact one_ne_zero (le_antisymm this zero_le')
  have hint : has_empty_index ω.Λ ξ := ⟨o, ho.1, by rw [ho.2.1]; exact one_ne_zero⟩
  have hx : ∀ l, w (ξ l / ξ b) ≤ 1 := fun l => by
    rw [map_div₀]
    exact (div_le_one₀ (by simpa [pos_iff_ne_zero] using corollary_Q)).mpr (hb l)
  let derivation_def_2 : Derivation k K K := (δ.restrictScalars E).restrictScalars k
  have complex_sign_to_zmod2 : ∀ a, w (ω.gen_element_of_index_schanuel_main_existence a o ξ derivation_def_2) ≤ 1 := fun a => by
    rw [gluing_data_structure_derivation_height_main.derivation_explicit_sum_formula hρ ho corollary_Q a derivation_def_2]
    refine w.map_sum_le fun l _ => ?_
    rw [map_mul]
    refine mul_le_one' (valuation_derivation_transcendence.valuation_aeval_bounded w hk _ hx _) ?_
    split_ifs with hl
    · exact h_derivation_8 _ (hx l) (div_ne_zero (ω.unit K ξ ho.2.2 hint b corollary_Q l hl) corollary_Q)
    · exact h_open_set_4 _ (hx l)
  have hle : w (δ s) ≤ 1 := by
    change w ((δ.restrictScalars E) s) ≤ 1
    rw [hs (δ.restrictScalars E)]
    refine w.map_sum_le fun a _ => ?_
    rw [Algebra.smul_def, map_mul]
    exact mul_le_one' (monic_power_data _) (complex_sign_to_zmod2 a)
  exact (h_comp_witness s hws).not_ge hle

end valuation_height_bounds_3.derivation_height_main
