module

public import Proofs.binomial_coeff_bounds

@[expose] public section

open scoped BigOperators

noncomputable section

namespace spectral_character_approximation.is_rat_approximation_projection_norm_quasirandom_bounds.crt_approximation_existence.crt_encoding_measure

def min_add_x (q m : ℕ) (p : ZMod q × ZMod m) : ZMod (q * m) := ((p.1.val + q * p.2.val : ℕ) : ZMod (q * m))

theorem zmod_val_sum_lt_product (q m : ℕ) [NeZero q] [NeZero m] (p : ZMod q × ZMod m) : p.1.val + q * p.2.val < q * m := by
  have h1 := ZMod.val_lt p.1
  have h2 := ZMod.val_lt p.2
  have h3 : p.2.val + 1 ≤ m := h2
  nlinarith

theorem crt_lift_val (q m : ℕ) [NeZero q] [NeZero m] (p : ZMod q × ZMod m) :
    (min_add_x q m p).val = p.1.val + q * p.2.val :=
  ZMod.val_natCast_of_lt (zmod_val_sum_lt_product q m p)

theorem crt_encode_bijective (q m : ℕ) [NeZero q] [NeZero m] : Function.Bijective (min_add_x q m) := by
  have hinj : Function.Injective (min_add_x q m) := by
    intro p p' h
    have boolean_component_weight := congrArg ZMod.val h
    rw [crt_lift_val, crt_lift_val] at boolean_component_weight
    have hq : 0 < q := NeZero.pos q
    have h1 : p.1.val = p'.1.val := by
      have := congrArg (· % q) boolean_component_weight
      simpa [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (ZMod.val_lt _)] using this
    have h2 : p.2.val = p'.2.val := by
      have := congrArg (· / q) boolean_component_weight
      rwa [Nat.add_mul_div_left _ _ hq, Nat.add_mul_div_left _ _ hq, Nat.div_eq_of_lt (ZMod.val_lt _),
        Nat.div_eq_of_lt (ZMod.val_lt _), zero_add, zero_add] at this
    exact Prod.ext (ZMod.val_injective _ h1) (ZMod.val_injective _ h2)
  refine (Fintype.bijective_iff_injective_and_card _).2 ⟨hinj, ?_⟩
  simp [ZMod.card]

theorem crt_encode_second_component (q m : ℕ) [NeZero q] [NeZero m] (p : ZMod q × ZMod m) :
    ((((min_add_x q m p).val / q : ℕ)) : ZMod m) = p.2 := by
  rw [crt_lift_val, Nat.add_mul_div_left _ _ (NeZero.pos q), Nat.div_eq_of_lt (ZMod.val_lt _), zero_add,
    ZMod.natCast_zmod_val]

theorem modular_sum_decomposition_crt_encoding_measure {N : ℕ} {k : Type} [Fintype k] (g z e u Q : k → ℤ) (E : k → ZMod N)
    (hE : ∀ l, ((e l : ℤ) : ZMod N) = E l) (hz : ∀ l, z l = e l + N * Q l) (q t : ℤ) :
    ((∑ l, g l * (z l + q * u l) - t : ℤ) : ZMod N) =
      ∑ l, (g l : ZMod N) * E l + ((∑ l, g l * (q * u l) - t : ℤ) : ZMod N) := by
  simp only [hz, ← hE]
  push_cast
  simp only [ZMod.natCast_self, zero_mul, add_zero, mul_add, Finset.sum_add_distrib]
  ring

open MeasureTheory entropy_decomposition_determinant.probabilistic_independence_bounds in
theorem filter_measure_monotone_filter_measure_lattice {A B : product_finite_type → Prop} (h : ∀ o, A o → B o) : probability_x A ≤ probability_x B :=
  measureReal_mono fun o ho => h o ho

open MeasureTheory entropy_decomposition_determinant.probabilistic_independence_bounds in
theorem outer_measure_subadditive_outer_measure_and_shift_bounds (A B : product_finite_type → Prop) : probability_x (fun o => A o ∨ B o) ≤ probability_x A + probability_x B :=
  measureReal_union_le {ω | A ω} {ω | B ω}

open MeasureTheory entropy_decomposition_determinant.probabilistic_independence_bounds in
theorem measure_le_sum_of_measures {ι : Type} [Fintype ι] (A : ι → product_finite_type → Prop) :
    probability_x (fun o => ∃ i, A i o) ≤ ∑ i, probability_x (A i) := by
  have e : {o | ∃ i, A i o} = ⋃ i ∈ (Finset.univ : Finset ι), {o | A i o} := by ext; simp
  unfold probability_x
  rw [e]
  exact measureReal_biUnion_finset_le _ _

end spectral_character_approximation.is_rat_approximation_projection_norm_quasirandom_bounds.crt_approximation_existence.crt_encoding_measure
