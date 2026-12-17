module

public import Proofs.independent_family_props
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

@[expose] public section

open MeasureTheory
open scoped BigOperators

noncomputable section

namespace spectral_character_approximation.is_rat_approximation_projection_norm_quasirandom_bounds.independence_outer_measure

open entropy_decomposition_determinant.probabilistic_independence_bounds entropy_decomposition_determinant.probabilistic_independence_bounds.independent_family_measure

theorem bijection_preserves_independence {Γ Δ : Type} [Fintype Γ] [Fintype Δ] {E : product_finite_type → Γ} (h : uniform_random_variable E) {f : Γ → Δ}
    (hf : Function.Bijective f) : uniform_random_variable (fun ω => f (E ω)) :=
  indep_equiv_map h (Equiv.ofBijective f hf)

theorem a_measurable {J : Type} [Fintype J] [DecidableEq J] {m : ℕ} [NeZero m] {Y : product_finite_type → J → ZMod m}
    (h : uniform_random_variable Y) (j : J) : uniform_random_variable (fun ω => Y ω j) :=
  ((indep_pi_iff (E := fun α ω => Y ω α)).mp h).1 j

theorem monotone_additive_combinatorics_sieve_4 {A B : product_finite_type → Prop} (h : ∀ ω, A ω → B ω) : probability_x A ≤ probability_x B :=
  measureReal_mono (fun ω hω => h ω hω)

theorem outer_measure_subadditivity_finite_independence_outer_measure {ι : Type} [Fintype ι] (A : ι → product_finite_type → Prop) :
    probability_x (fun o => ∃ i, A i o) ≤ ∑ i, probability_x (A i) := by
  have e : {o | ∃ i, A i o} = ⋃ i ∈ (Finset.univ : Finset ι), {o | A i o} := by ext; simp
  unfold probability_x
  rw [e]
  exact measureReal_biUnion_finset_le _ _

theorem uniform_measure_finite_type {Γ : Type} [Fintype Γ] [DecidableEq Γ] {E : product_finite_type → Γ} (h : uniform_random_variable E) (s : Finset Γ) :
    probability_x (fun ω => E ω ∈ s) = (s.card : ℝ) / Fintype.card Γ := by
  classical
  rw [loc_expectation_finite_sum h.1 (fun c => c ∈ s) (s := Finset.univ) (fun _ => Finset.mem_univ _)]
  simp only [h.2, Finset.sum_const, nsmul_eq_mul, Finset.filter_mem_eq_inter,
    Finset.univ_inter]
  ring

theorem zmod_interval_card_bound (m S : ℕ) [NeZero m] :
    ((Finset.univ : Finset (ZMod m)).filter (fun x => x.val < S ∨ m ≤ x.val + S)).card ≤ 2 * S := by
  classical
  rw [Finset.filter_or]
  refine (Finset.card_union_le _ _).trans ?_
  have h1 : ((Finset.univ : Finset (ZMod m)).filter (fun x => x.val < S)).card ≤ S := by
    calc _ ≤ (Finset.range S).card := by
          refine Finset.card_le_card_of_injOn (fun x => x.val) ?_ ?_
          · intro x hx
            simp only [Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_ofPred_eq] at hx
            simpa using hx
          · intro x _ y _ hxy
            exact ZMod.val_injective m hxy
      _ = S := Finset.card_range S
  have h2 : ((Finset.univ : Finset (ZMod m)).filter (fun x => m ≤ x.val + S)).card ≤ S := by
    calc _ ≤ (Finset.range S).card := by
          refine Finset.card_le_card_of_injOn (fun x => m - 1 - x.val) ?_ ?_
          · intro x hx
            simp only [Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_ofPred_eq] at hx
            have := x.val_lt
            simp only [Finset.coe_range, Set.mem_Iio]
            omega
          · intro x _ y _ hxy
            have := x.val_lt
            have := y.val_lt
            simp only at hxy
            exact ZMod.val_injective m (by omega)
      _ = S := Finset.card_range S
  omega

theorem integer_div_shift_identity {q m A B S : ℤ} (hq : 0 < q) (hm : 0 < m) (hA : |A| ≤ S * q) (h1 : S ≤ B % m)
    (h2 : B % m + S < m) : (A + q * B) / (q * m) = B / m := by
  have hqm : 0 < q * m := mul_pos hq hm
  have hB := Int.mul_ediv_add_emod B m
  have hA1 := abs_le.mp hA
  have ceiling_quotient_formula : q * S ≤ q * (B % m) := mul_le_mul_of_nonneg_left h1 hq.le
  have degree_formula_local_embedding_approximation : q * (B % m + S) < q * m := mul_lt_mul_of_pos_left h2 hq
  have cross_product_proportionality : B / m * (q * m) ≤ A + q * B := by
    have : A + q * B = A + q * (B % m) + q * m * (B / m) := by linear_combination (-q) * hB
    nlinarith
  have graded_eigenvector_fixed : A + q * B < (B / m + 1) * (q * m) := by
    have : A + q * B = A + q * (B % m) + q * m * (B / m) := by linear_combination (-q) * hB
    nlinarith
  have e1 : B / m ≤ (A + q * B) / (q * m) := (Int.le_ediv_iff_mul_le hqm).mpr cross_product_proportionality
  have e2 : (A + q * B) / (q * m) < B / m + 1 := (Int.ediv_lt_iff_lt_mul hqm).mpr graded_eigenvector_fixed
  exact le_antisymm (Int.lt_add_one_iff.mp e2) e1

theorem unit_matrix_mod_m_bijection {J : Type} [Fintype J] [DecidableEq J] (q'' m : ℕ) [NeZero m]
    (g : Matrix J J ℤ) (hg : IsUnit (g.map (Int.cast : ℤ → ZMod (q'' * m)))) :
    Function.Bijective (g.map (Int.cast : ℤ → ZMod m)).mulVec := by
  have hd : m ∣ q'' * m := Dvd.intro_left q'' rfl
  have e : (g.map (Int.cast : ℤ → ZMod (q'' * m))).map (ZMod.castHom hd (ZMod m)) =
      g.map (Int.cast : ℤ → ZMod m) := by
    ext i k
    simp only [Matrix.map_apply, map_intCast]
  have hu : IsUnit (g.map (Int.cast : ℤ → ZMod m)) := by
    have := hg.map (ZMod.castHom hd (ZMod m)).mapMatrix
    rwa [RingHom.mapMatrix_apply, e] at this
  exact Finite.surjective_iff_bijective.mp (Matrix.mulVec_surjective_iff_isUnit.mpr hu)

end spectral_character_approximation.is_rat_approximation_projection_norm_quasirandom_bounds.independence_outer_measure
