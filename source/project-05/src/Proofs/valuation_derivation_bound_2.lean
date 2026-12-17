module
public import Proofs.valuation_derivation_bound

@[expose] public section

noncomputable section
namespace valuation_height_bounds_4.derivation_height_main.derivation_lie_algebra_galois
open MvPolynomial
open scoped WithZero

theorem valuation_bound_on_derivation_coefficient {k : Type} [Field k] {r : ℕ} {ι : Type} {ρ : ι → MvPolynomial (Fin (r + 1)) k}
    (hρ : aeval_scaling_coefficients ρ) (ω : gluing_data_structure_derivation_height_main ρ) {K : Type} [Field K] [Algebra k K] (w : Valuation K ℤᵐ⁰)
    (hk : ∀ c : k, w (algebraMap k K c) ≤ 1) (δ : Derivation k K K) (h_open_set_2 : ∀ x, w x ≤ 1 → w (δ x) ≤ 1)
    (h_derivation_6 : ∀ x, w x ≤ 1 → x ≠ 0 → w (δ x / x) ≤ 1) {o : Fin (r + 1)} {ξ : Fin (r + 1) → K}
    (ho : ω.base_point_condition o ξ) (a : Fin ω.g) : w (ω.gen_element_of_index_schanuel_main_existence a o ξ δ) ≤ 1 := by
  obtain ⟨b, hb⟩ := Finite.exists_max fun l => w (ξ l)
  have corollary_Q : ξ b ≠ 0 := fun h => by
    have := hb o
    rw [ho.2.1, h, map_one, map_zero] at this
    exact one_ne_zero (le_antisymm this zero_le')
  have hint : has_empty_index ω.Λ ξ := ⟨o, ho.1, by rw [ho.2.1]; exact one_ne_zero⟩
  have hx : ∀ l, w (ξ l / ξ b) ≤ 1 := fun l => by
    rw [map_div₀]
    exact (div_le_one₀ (by simpa [pos_iff_ne_zero] using corollary_Q)).mpr (hb l)
  rw [gluing_data_structure_derivation_height_main.derivation_explicit_sum_formula hρ ho corollary_Q a δ]
  refine w.map_sum_le fun l _ => ?_
  rw [map_mul]
  refine mul_le_one' (valuation_derivation_transcendence.aeval_le_one_of_le_one w hk _ hx _) ?_
  split_ifs with hl
  · exact h_derivation_6 _ (hx l) (div_ne_zero (ω.unit K ξ ho.2.2 hint b corollary_Q l hl) corollary_Q)
  · exact h_open_set_2 _ (hx l)

theorem derivation_vanishes_on_span_derivation_lie_algebra_galois {k : Type} [Field k] [CharZero k] {r : ℕ} {ι : Type}
    {ρ : ι → MvPolynomial (Fin (r + 1)) k} (hρ : aeval_scaling_coefficients ρ) (ω : gluing_data_structure_derivation_height_main ρ) {E L : Type} [Field E] [Field L]
    [Algebra k E] [Algebra E L] [Algebra k L] [IsScalarTower k E L] {n : ℕ} (o : Fin n → Fin (r + 1))
    (x : Fin n → Fin (r + 1) → L) (hx : ∀ j, ω.base_point_condition (o j) (x j)) (s : L) (μ : Fin n → Fin ω.g → E)
    (hs : ∀ v : Derivation E L L, v s = ∑ j, ∑ a, μ j a • ω.gen_element_of_index_schanuel_main_existence a (o j) (x j) v) (v : Derivation E L L) :
    v s = 0 := by
  have : CharZero E := charZero_of_injective_algebraMap (algebraMap k E).injective
  by_cases halg : IsAlgebraic E s
  · exact derivation_extension_and_kernel_structure.derivation_vanishes_on_algebraic_derivation_extension_and_kernel_structure (C := L) v halg
  exfalso
  let g : Option (Fin n × Fin (r + 1)) → L := fun t => t.elim s fun p => x p.1 p.2
  let K := IntermediateField.adjoin E (Set.range g)
  haveI : IsScalarTower k K L := IsScalarTower.of_algebraMap_eq fun _ => rfl
  let unit_inverse_in_group : Option (Fin n × Fin (r + 1)) → K := fun t => ⟨g t, IntermediateField.subset_adjoin E _ ⟨t, rfl⟩⟩
  have hgen : IntermediateField.adjoin E (Set.range unit_inverse_in_group) = ⊤ := by
    apply IntermediateField.lift_injective
    rw [IntermediateField.lift_adjoin, IntermediateField.lift_top, ← Set.range_comp]
    rfl
  let extend_scalars_submodule_theta_series_lie_algebra : K := unit_inverse_in_group none
  let img_of_X : Fin n → Fin (r + 1) → K := fun j l => unit_inverse_in_group (some (j, l))
  have hxK : ∀ j, x j = algebraMap K L ∘ img_of_X j := fun j => rfl
  have hsK : Transcendental E extend_scalars_submodule_theta_series_lie_algebra := fun h => halg (h.algebraMap (A := L))
  have h_base_point : ∀ j, ω.base_point_condition (o j) (img_of_X j) := fun j => by
    refine ⟨(hx j).1, (algebraMap K L).injective ?_, fun i => (algebraMap K L).injective ?_⟩
    · rw [map_one]; exact (hx j).2.1
    · rw [map_zero, ← aeval_algebraMap_apply, ← hxK]; exact (hx j).2.2 i
  obtain ⟨E', w, π, D, c, hπ, h_k_exists, hws, hres, hD, hc, hdc_2⟩ :=
    valuation_derivation_transcendence.existence_valuation_derivation_transcendental hgen hsK
  have : CharZero E' := charZero_of_injective_algebraMap (algebraMap E E').injective
  obtain ⟨δ, h_open_set_2, h_derivation_6, h_comp_witness⟩ := valuation_derivation_transcendence.existence_of_bounded_derivation w hπ h_k_exists hres hD hc hdc_2
  let restricted_derivation : Derivation E K K := δ.restrictScalars E
  obtain ⟨schmidt_subspace_conditions, h_analytic_5⟩ := derivation_extension_and_kernel_structure.extend_derivation_C_to_K (K := L) restricted_derivation
  have monic_power_data : ∀ e : E, w (algebraMap E K e) ≤ 1 := fun e => h_k_exists (algebraMap E E' e)
  have hk : ∀ a : k, w (algebraMap k K a) ≤ 1 := fun a => by
    rw [IsScalarTower.algebraMap_apply k E K]
    exact monic_power_data _
  have pred_trace : ∀ j a, ω.gen_element_of_index_schanuel_main_existence a (o j) (x j) schmidt_subspace_conditions = algebraMap K L (ω.gen_element_of_index_schanuel_main_existence a (o j) (img_of_X j) restricted_derivation) := fun j a => by
    simp only [gluing_data_structure_derivation_height_main.gen_element_of_index_schanuel_main_existence, map_sum, map_mul, hxK, Function.comp_apply, h_analytic_5, aeval_algebraMap_apply]
  have hsum : restricted_derivation extend_scalars_submodule_theta_series_lie_algebra = ∑ j, ∑ a, μ j a • ω.gen_element_of_index_schanuel_main_existence a (o j) (img_of_X j) restricted_derivation := by
    apply (algebraMap K L).injective
    have h1 : schmidt_subspace_conditions (algebraMap K L extend_scalars_submodule_theta_series_lie_algebra) = ∑ j, ∑ a, μ j a • ω.gen_element_of_index_schanuel_main_existence a (o j) (x j) schmidt_subspace_conditions := hs schmidt_subspace_conditions
    rw [h_analytic_5] at h1
    rw [h1]
    simp only [pred_trace, map_sum, ← IsScalarTower.coe_toAlgHom' E K L, map_smul]
  let derivation_def : Derivation k K K := restricted_derivation.restrictScalars k
  have complex_sign_to_zmod2 : ∀ j a, w (ω.gen_element_of_index_schanuel_main_existence a (o j) (img_of_X j) restricted_derivation) ≤ 1 := fun j a =>
    valuation_bound_on_derivation_coefficient hρ ω w hk derivation_def h_open_set_2 h_derivation_6 (h_base_point j) a
  have hle : w (restricted_derivation extend_scalars_submodule_theta_series_lie_algebra) ≤ 1 := by
    rw [hsum]
    refine w.map_sum_le fun j _ => w.map_sum_le fun a _ => ?_
    rw [Algebra.smul_def, map_mul]
    exact mul_le_one' (monic_power_data _) (complex_sign_to_zmod2 j a)
  exact (h_comp_witness extend_scalars_submodule_theta_series_lie_algebra hws).not_ge hle

end valuation_height_bounds_4.derivation_height_main.derivation_lie_algebra_galois
