module
public import Proofs.reduction_mod_prime_power

namespace entropy_decomposition_determinant.structure_equiv_lift
end entropy_decomposition_determinant.structure_equiv_lift
open entropy_decomposition_determinant.structure_equiv_lift

@[expose] public section

noncomputable section
open scoped NNReal NumberField
namespace additive_combinatorics_sieve.Field.field_galois_approximation
open entropy_decomposition_determinant entropy_decomposition_determinant.probabilistic_independence_bounds normed_smul_metric_space additive_combinatorics_sieve.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

theorem injective_avoiding_finite_set (k : ℕ) (F : Finset (𝓞 L)) (hF : F.card ≤ 2) :
    ∃ cN : Fin k → ℤ, Function.Injective cN ∧
      ∀ v, -((k : ℤ) + 2) ≤ cN v ∧ cN v ≤ -1 ∧ ((cN v : ℤ) : 𝓞 L) ∉ F := by
  classical
  set I : Finset ℤ := Finset.Icc (-((k : ℤ) + 2)) (-1) with hI
  have hIc : I.card = k + 2 := by
    rw [hI, Int.card_Icc]; omega
  have hinj : Function.Injective (fun x : ℤ => ((x : ℤ) : 𝓞 L)) := by
    intro x y hxy
    have h : (((x : 𝓞 L) : L)) = (((y : 𝓞 L) : L)) := congrArg (fun z : 𝓞 L => (z : L)) hxy
    push_cast at h
    exact_mod_cast h
  have ht_result : (I.filter fun x => ((x : ℤ) : 𝓞 L) ∈ F).card ≤ 2 := by
    refine le_trans (Finset.card_le_card_of_injOn (fun x => ((x : ℤ) : 𝓞 L)) ?_ ?_) hF
    · intro x hx
      exact (Finset.mem_filter.1 hx).2
    · intro x _ y _ hxy
      exact hinj hxy
  have hsplit : (I.filter fun x => ((x : ℤ) : 𝓞 L) ∈ F).card +
      (I.filter fun x => ((x : ℤ) : 𝓞 L) ∉ F).card = I.card := by
    convert Finset.card_filter_add_card_filter_not (s := I) (fun x => ((x : ℤ) : 𝓞 L) ∈ F)
  set S : Finset ℤ := I.filter fun x => ((x : ℤ) : 𝓞 L) ∉ F with hS
  have h_intro_var_68 : k ≤ S.card := by
    omega
  obtain ⟨t, height_one_spectrum_of_maximal, htc⟩ := Finset.exists_subset_card_eq h_intro_var_68
  refine ⟨fun i => t.orderEmbOfFin htc i, (t.orderEmbOfFin htc).injective, fun v => ?_⟩
  have h := height_one_spectrum_of_maximal (Finset.orderEmbOfFin_mem t htc v)
  rw [hS, Finset.mem_filter, hI, Finset.mem_Icc] at h
  exact ⟨h.1.1, h.1.2, h.2⟩

theorem nonvanishing_at_place (w : main_construction_data_additive_combinatorics_sieve L) {ω : prime_weight_structure} (hω : w.monotone_predicate_le ω) {a : 𝓞 L} (ha : a ≠ 0) {T' : ℝ} (hT' : 0 ≤ T')
    (hH : Real.log (1 + NumberField.house (a : L)) ≤ T') :
    ω.weight_exception_sum_bound (2 * (Fintype.card w.D : ℝ) * (T' + 1) / ω.Λ) fun P => w.gamma_existence_2 P 1 a ≠ 0 := by
  have height_bound_with_discriminant_height_and_lattice_definitions : 0 ≤ NumberField.house (a : L) := NumberField.house_nonneg _
  have h1 : (1 : ℝ) ≤ 1 + NumberField.house (a : L) := by linarith
  have hM := w.nonvanishing_bound_field_sieve_construction hω ha (Hn := 1 + NumberField.house (a : L)) (by linarith) h1
  have hd : (0 : ℝ) ≤ (Fintype.card w.D : ℝ) := Nat.cast_nonneg _
  have hε : (Fintype.card w.D : ℝ) * Real.log (1 + NumberField.house (a : L)) / ω.Λ ≤
      2 * (Fintype.card w.D : ℝ) * (T' + 1) / ω.Λ := by
    refine (div_le_div_iff_of_pos_right ω.h_lambda_positive).2 ?_
    have : Real.log (1 + NumberField.house (a : L)) ≤ 2 * (T' + 1) := by linarith
    nlinarith
  refine prime_weight_structure.weight_exception_sum_bound.mono ω hM hε fun P h_weighted_homog_sum hP => ?_
  have hPs : P ∈ w.multiplicative_submultiplicative := hω h_weighted_homog_sum
  intro h0
  exact hP hPs ((w.iota_vanishes_iff_vanishes hPs a).2 h0)

end additive_combinatorics_sieve.Field.field_galois_approximation
