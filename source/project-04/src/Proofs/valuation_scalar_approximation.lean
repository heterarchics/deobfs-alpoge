import Proofs.valuation_pullback_scaling

set_option autoImplicit false
noncomputable section
namespace transcendence_main_conjectures.valuation_scalar_approximation
open E291425
variable {k E ν : Type} [Field k] [Field E] [Algebra k E]

theorem valuation_scalar_uniqueness {v : surjective_valuation_structure k E} {a : E} {x y : k} (h : v.valuation_bound_by_exp (a - algebraMap k E x) 1) (h' : v.valuation_bound_by_exp (a - algebraMap k E y) 1) : x = y := by
  have := h'.sub_2 h
  rw [sub_sub_sub_cancel_left, ← map_sub] at this
  exact sub_eq_zero.1 (v.algebraMap_val_ge_one_iff_eq_zero.1 this)

theorem valuation_val_mul {v : surjective_valuation_structure k E} {a b : E} {x y : k} (h : v.valuation_bound_by_exp (a - algebraMap k E x) 1) (h' : v.valuation_bound_by_exp (b - algebraMap k E y) 1) :
    v.valuation_bound_by_exp (a * b - algebraMap k E (x * y)) 1 := by
  have index_three : v.valuation_bound_by_exp b 0 := by simpa using (h'.mono zero_le_one).add (v.algebraMap_val_nonneg y)
  have := (h.mul index_three).add ((v.algebraMap_val_nonneg x).mul h')
  rw [add_zero] at this
  convert this using 1
  rw [map_mul]; ring

theorem valuation_vector_proportional {v : surjective_valuation_structure k E} {α : ν → E} {e : E} {T t : ν → k} (h : ∀ j, v.valuation_bound_by_exp (α j - algebraMap k E (T j)) 1) (h' : ∀ j, v.valuation_bound_by_exp ((e • α) j - algebraMap k E (t j)) 1)
    (valuation_subring_integral : T ≠ 0) (t0 : t ≠ 0) : ∃ c ≠ (0 : k), t = c • T := by
  obtain ⟨j, hj⟩ := Function.ne_iff.1 valuation_subring_integral
  have q : t = (t j / T j) • T := funext fun l => by
    have a := valuation_val_mul (h j) (h' l)
    rw [show α j * (e • α) l = α l * (e • α) j by simp only [Pi.smul_apply, smul_eq_mul]; ring] at a
    have b := valuation_scalar_uniqueness a (valuation_val_mul (h l) (h' j))
    have hj' : T j ≠ 0 := hj
    rw [Pi.smul_apply, smul_eq_mul]
    field_simp
    linear_combination b
  exact ⟨_, fun z => t0 (by rw [q, z, zero_smul]), q⟩

open MvPolynomial in
theorem mv_polynomial_aeval_composition {τ : Type} (β : ν → MvPolynomial τ E) (c : k) (R : MvPolynomial (Option ν) k) :
    aeval (fun o : Option τ => o.elim (C (algebraMap k E c)) X) (aeval (fun o : Option ν => o.elim (X none) fun l => rename some (β l)) R : MvPolynomial (Option τ) E) =
      aeval β (aeval (fun o : Option ν => o.elim (C c) X) R : MvPolynomial ν k) := by
  have e (f : MvPolynomial τ E) : aeval (fun o : Option τ => o.elim (C (algebraMap k E c)) X) (rename some f) = f := (aeval_rename _ _ _).trans (aeval_X_left_apply f)
  induction R using MvPolynomial.induction_on with
  | C a => simp [MvPolynomial.algebraMap_apply]
  | add P Q p q => simp only [map_add, p, q]
  | mul_X P o p =>
    simp only [map_mul, p, aeval_X]
    cases o
    · simp [MvPolynomial.algebraMap_apply]
    · exact congrArg _ ((e _).trans (aeval_X β _).symm)

variable [IsAlgClosed k] [CharZero k] [transcendental_extension_class_derivation_conductor_valuation k E]

theorem negative_valuation_implies_infinite {v : surjective_valuation_structure k E} {ζ : E} (h : v.to_fin_conversion ζ < 0) : Infinite (surjective_valuation_structure k E) := by
  have z (c : k) : ∃ w : surjective_valuation_structure k E, w.valuation_bound_by_exp (ζ - algebraMap k E c) 1 := by
    by_contra! n
    have o (w : surjective_valuation_structure k E) : w.to_fin_conversion (ζ - algebraMap k E c) ≤ 0 := by
      by_contra! p
      exact n w ((w.at_valuation _).mono p)
    have s := (finsum_neg_val_eq (k := k) (ζ - algebraMap k E c)).trans (finsupp_sum_valuation_equals_degree _).symm
    simp only [fun w => max_eq_right (o w), finsum_zero] at s
    have l := single_le_finsum v (hasFiniteSupport_max_neg_val (ζ - algebraMap k E c)) fun _ => le_max_right _ _
    rw [s] at l
    have g : v.valuation_bound_by_exp (ζ - algebraMap k E c) 0 := (v.at_valuation _).mono (by have := le_max_left (-v.to_fin_conversion (ζ - algebraMap k E c)) 0; omega)
    have g' : v.valuation_bound_by_exp ζ 0 := by simpa using g.add (v.algebraMap_val_nonneg c)
    rcases v.le_valuation_iff_general.1 g' with e | e
    · simp [e] at h
    · omega
  choose w hw using z
  exact .of_injective w fun c c' e => valuation_scalar_uniqueness (hw c) (e ▸ hw c')

theorem alg_hom_eval {g : ℕ} (linear_independent_valuation_bound_implies_differentiable_division : ∀ D D' : surjective_valuation_structure k E →₀ ℕ, g + D'.degree ≤ D.degree → ∃ f ≠ (0 : E), ∀ v : surjective_valuation_structure k E, v.valuation_bound_by_exp f (D' v - D v))
    (P : surjective_valuation_structure k E) (Z : Finset (surjective_valuation_structure k E)) (ne : Z.Nonempty) (hP : P ∉ Z) : ∃ χ : E, Transcendental k χ ∧ max_fiber_cardinality k χ ≤ g + Z.card ∧
      (∀ w : surjective_valuation_structure k E, w.valuation_bound_by_exp (χ - algebraMap k E 0) 1 → w = P) ∧ ∀ w ∈ Z, w.valuation_bound_by_exp (χ - algebraMap k E 1) 1 := by
  classical
  obtain ⟨ψ, combined_map_first_component, h⟩ := linear_independent_valuation_bound_implies_differentiable_division (.single P (g + Z.card)) (∑ w ∈ Z, .single w 1) (by simp [map_sum])
  have morphism_evaluation_at_points (w) (hw : w ∈ Z) : w.val ψ < 1 := by
    have n : P ≠ w := fun e => hP (e ▸ hw)
    refine w.val_lt_one_iff_val_pos.1 ((h w).mono ?_)
    simp [Finsupp.finsetSum_apply, Finsupp.single_apply, hw, n]
  have h0 (w) (n : w ≠ P) : w.valuation_bound_by_exp (1 + ψ) 0 := w.one_val_nonneg.add ((h w).mono (by simp [Finsupp.single_apply, n.symm]; positivity))
  have h1 : P.valuation_bound_by_exp (1 + ψ) (-((g + Z.card : ℕ) : ℤ)) := (P.one_val_nonneg.mono (by omega)).add ((h P).mono (by rw [Finsupp.single_eq_same]; omega))
  have u1 (w) (hw : w ∈ Z) : w.val (1 + ψ) = 1 := w.val.map_one_add_of_lt (morphism_evaluation_at_points w hw)
  obtain ⟨kronecker_delta_index, hw0⟩ := ne
  have u0 : 1 + ψ ≠ 0 := fun e => by simpa [e] using u1 kronecker_delta_index hw0
  have e1 : (1 + ψ)⁻¹ - algebraMap k E 1 = -ψ * (1 + ψ)⁻¹ := by rw [map_one]; field_simp; ring
  have f1 (w) (hw : w ∈ Z) : w.valuation_bound_by_exp ((1 + ψ)⁻¹ - algebraMap k E 1) 1 := by
    rw [e1, w.val_lt_one_iff_val_pos, map_mul, map_inv₀, u1 w hw, Valuation.map_neg]; simpa using morphism_evaluation_at_points w hw
  have pair_zero_eq_encode_decode_state (w : surjective_valuation_structure k E) (hw : w.valuation_bound_by_exp (1 + ψ)⁻¹ 1) : w = P := by
    by_contra n
    have := (h0 w n).mul hw
    rw [mul_inv_cancel₀ u0, zero_add, w.val_lt_one_iff_val_pos] at this
    simp at this
  refine ⟨(1 + ψ)⁻¹, E291425.transcendental_iff_not_in_k.2 fun c e => ?_, ?_, fun w hw => pair_zero_eq_encode_decode_state w (by simpa using hw), f1⟩
  · have c1 : c = 1 := valuation_scalar_uniqueness (v := kronecker_delta_index) (a := (1 + ψ)⁻¹) (by simp [e]) (f1 kronecker_delta_index hw0)
    subst c1
    exact mul_ne_zero (neg_ne_zero.2 combined_map_first_component) (inv_ne_zero u0) (e1.symm.trans (by simp [e]))
  · obtain ⟨T, t1, t2⟩ := valuation_sum_equals_degree_derivation_conductor_valuation (k := k) (1 + ψ)⁻¹
    have := (P.le_valuation_iff_general.1 h1).resolve_left u0
    rcases Finset.subset_singleton_iff.1 (fun w hw => Finset.mem_singleton.2 (pair_zero_eq_encode_decode_state w ((w.at_valuation _).mono ((t1 w).1 hw))) : T ⊆ {P}) with e | e
    · rw [e, Finset.sum_empty] at t2; omega
    · rw [e, Finset.sum_singleton, surjective_valuation_structure.valuation_inv_eq_neg] at t2; omega

theorem non_algebraic_valuations_finite [Finite ν] (α : ν → E) : {w : surjective_valuation_structure k E | ¬ ∃ t : ν → k, ∀ j, w.valuation_bound_by_exp (α j - algebraMap k E (t j)) 1}.Finite := by
  refine (Set.finite_iUnion fun j => nonzero_valuation_set_finite (k := k) (α j)).subset fun w hw => ?_
  by_contra n
  simp only [Set.mem_iUnion, Set.mem_setOf_eq, not_exists, not_not] at n
  choose t ht using fun j => w.valuation_shift_to_positive (n j ▸ w.at_valuation (α j))
  exact hw ⟨t, ht⟩

end transcendence_main_conjectures.valuation_scalar_approximation
