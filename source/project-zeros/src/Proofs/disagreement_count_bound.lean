module

public import Proofs.automorphism_energy
public import Proofs.repr_coefficient_house_bound
public import Proofs.measure_lift_carry_bounds

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace spectral_character_approximation.sieve_data_structure_spectral_character_approximation.disagreement_count_bound
open entropy_decomposition_determinant entropy_decomposition_determinant.probabilistic_independence_bounds normed_smul_metric_space additive_combinatorics_sieve additive_combinatorics_sieve.Field additive_combinatorics_sieve.Field.field_galois_approximation

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

theorem box_collision_bound (w : main_construction_data_additive_combinatorics_sieve L) {κ : Type} [Fintype κ] [DecidableEq κ] {q q' q₂ : ℕ} [NeZero q]
    [NeZero q'] [NeZero q₂] (hq₂ : q₂ ≤ q) (X : product_finite_type → vec_mod_q w.D q') (set_mapped_x : κ → product_finite_type → vec_mod_q w.D q)
    (h_approx_bound_26 : κ → product_finite_type → vec_mod_q w.D q₂) (hU' : uniform_random_variable (shifted_pair X fun o k => h_approx_bound_26 k o)) :
    probability_x (fun o => (fun k => w.elementary_row_map 1 (set_mapped_x k) (fun o' => -w.twisted_module_map 1 X o') o) ≠
                   fun k j => (((w.elementary_row_map 1 (h_approx_bound_26 k) (fun o' => -w.twisted_module_map 1 X o') o j).val : ℕ) : ZMod q)) ≤
      probability_x (fun o => ∃ k j, ((h_approx_bound_26 k o j).val : ℕ) ≠ (set_mapped_x k o j).val) +
        Fintype.card κ * Fintype.card w.D * (q' : ℝ) / q₂ := by
  classical
  have hrep : ∀ (t : vec_mod_q w.D q') (j : w.D), (w.basis_poly_term 1).repr (-lift_vec_to_O (w.basis_poly_term 1) t) j = -((t j).val : ℤ) := by
    intro t j
    rw [map_neg, Finsupp.neg_apply, w.repr_coefficient_eq_val]
  refine (modular_update_probability.measure_subadditivity_union (B := fun o => ∃ k j, ((h_approx_bound_26 k o j).val : ℕ) ≠ (set_mapped_x k o j).val)
    (C := fun o => ∃ x ∈ (Finset.univ : Finset (κ × w.D)), (h_approx_bound_26 x.1 o x.2).val < (X o x.2).val) ?_).trans ?_
  · intro o h1 h2 h
    apply h
    funext k j
    have e1 : (h_approx_bound_26 k o j).val = (set_mapped_x k o j).val := by
      by_contra kernel_nonzero_2
      exact h1 ⟨k, j, kernel_nonzero_2⟩
    have e2 : (X o j).val ≤ (h_approx_bound_26 k o j).val := by
      by_contra hlt
      exact h2 ⟨(k, j), Finset.mem_univ _, lt_of_not_ge hlt⟩
    simp only [main_construction_data_additive_combinatorics_sieve.elementary_row_map, main_construction_data_additive_combinatorics_sieve.twisted_module_map, add_basis_repr_to_zmod, basis_repr_to_zmod, Pi.add_apply, hrep]
    have hy : h_approx_bound_26 k o j = (((h_approx_bound_26 k o j).val : ℕ) : ZMod q₂) := (ZMod.natCast_zmod_val _).symm
    have hx : set_mapped_x k o j = (((h_approx_bound_26 k o j).val : ℕ) : ZMod q) := by
      rw [e1, ZMod.natCast_zmod_val]
    have h3 : h_approx_bound_26 k o j + (((-((X o j).val : ℤ)) : ℤ) : ZMod q₂) =
        (((h_approx_bound_26 k o j).val - (X o j).val : ℕ) : ZMod q₂) := by
      rw [Nat.cast_sub e2]
      conv_lhs => rw [hy]
      push_cast
      ring
    rw [h3, ZMod.val_natCast, Nat.mod_eq_of_lt (lt_of_le_of_lt (Nat.sub_le _ _) (ZMod.val_lt _)), hx,
      Nat.cast_sub e2]
    push_cast
    ring
  · gcongr
    refine (measure_basis_lift_bounds.outer_measure_subadditivity_2 _ _).trans ?_
    have hp := indep_pair_iff_probabilistic_independence_bounds_3.1 hU'
    have hypothesis_name_2 : ∀ x : κ × w.D, probability_x (fun o => (h_approx_bound_26 x.1 o x.2).val < (X o x.2).val) ≤ (q' : ℝ) / q₂ := by
      intro x
      have hE : uniform_random_variable fun o => h_approx_bound_26 x.1 o x.2 :=
        measure_basis_lift_bounds.a_measurable (((indep_pi_iff (E := fun k o => h_approx_bound_26 k o)).1 hp.2.1).1 x.1) x.2
      have hI : Indep (fun o => h_approx_bound_26 x.1 o x.2) (fun o => X o x.2) :=
        hp.2.2.symm.mono (fun o o' e => by simp only at e; rw [show h_approx_bound_26 x.1 o = h_approx_bound_26 x.1 o' from congrFun e x.1])
          (fun o o' e => by rw [e])
      have hb := modular_update_probability.filtered_measure_bound (E := fun o => h_approx_bound_26 x.1 o x.2) (Z := fun o => X o x.2) hE hI
        (fun (u : ZMod q') (v : ZMod q₂) => v.val < u.val) (m := q') (fun o => by
          have hsub : (Finset.univ.filter fun v : ZMod q₂ => v.val < (X o x.2).val).card ≤
              (Finset.range (X o x.2).val).card := by
            refine Finset.card_le_card_of_injOn ZMod.val (fun v boolean_component_weight => ?_) (fun v _ v' _ e => ZMod.val_injective _ e)
            simp only [Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_setOf_eq] at boolean_component_weight
            simpa using boolean_component_weight
          rw [Finset.card_range] at hsub
          have h4 : ((Finset.univ.filter fun v : ZMod q₂ => v.val < (X o x.2).val).card : ℝ) ≤ q' := by
            exact_mod_cast hsub.trans (ZMod.val_lt _).le
          convert h4)
      rwa [ZMod.card] at hb
    calc ∑ x ∈ (Finset.univ : Finset (κ × w.D)), probability_x (fun o => (h_approx_bound_26 x.1 o x.2).val < (X o x.2).val)
        ≤ ∑ _x ∈ (Finset.univ : Finset (κ × w.D)), (q' : ℝ) / q₂ := Finset.sum_le_sum fun x _ => hypothesis_name_2 x
      _ = Fintype.card κ * Fintype.card w.D * (q' : ℝ) / q₂ := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_prod, nsmul_eq_mul]
        push_cast
        ring

end spectral_character_approximation.sieve_data_structure_spectral_character_approximation.disagreement_count_bound
