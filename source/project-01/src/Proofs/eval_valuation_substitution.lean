import Proofs.valuation_subring_homogeneous
import Proofs.homogeneous_valuation_bound
set_option autoImplicit false

noncomputable section

open MvPolynomial Matrix

namespace derivation_frame_existence.primcodable_structure

namespace eval_subst_valuation
variable {n d : ℕ} {L : Type} [Field L] (O : ValuationSubring L)

theorem eval_subst_eq_height_degree_bounds_2 (h : Matrix (Fin n) (Fin n) L) (x : Fin n → L) (G : MvPolynomial (Fin n) L) :
    eval x (subst h G) = eval (h *ᵥ x) G := by
  unfold subst
  induction G using MvPolynomial.induction_on with
  | C c => rw [aeval_C, algebraMap_eq, eval_C, eval_C]
  | add p q a b => rw [map_add, map_add, map_add, a, b]
  | mul_X p j a =>
    rw [map_mul, map_mul, map_mul, a, aeval_X, eval_X, map_sum]
    refine congrArg _ (Finset.sum_congr rfl fun i _ => ?_)
    rw [map_mul, eval_C, eval_X]

theorem exists_factor_nonzero_map {F : MvPolynomial (Fin n) L} (g : ramification_condition_ramification_uniformization O F) (x : Fin n → L) (u : ∀ i, x i ∈ O) {i : Fin n} (v : x i = 1) :
    1 ≤ O.valuation (eval x F) ∨ ∃ j, 1 ≤ O.valuation (eval x (pderiv j F)) := by
  obtain ⟨F₀, rfl, sum_is_type_fn⟩ := g
  let y : Fin n → O := fun i => ⟨x i, u i⟩
  have r : ∀ P : MvPolynomial (Fin n) O, O.valuation (eval (O.subtype ∘ y) (map O.subtype P)) < 1 →
      eval₂ (IsLocalRing.residue O) (IsLocalRing.residue O ∘ y) P = 0 := fun P p => by
    rw [eval_map, ← eval₂_comp] at p
    rw [← eval₂_comp, IsLocalRing.residue_eq_zero_iff]
    exact (O.valuation_lt_one_iff _).2 p
  refine by_contra fun c => ?_
  have z := sum_is_type_fn _ _ _ (r F₀ (not_le.1 fun l => c (Or.inl l))) fun j => r _ (not_le.1 fun l => c (Or.inr ⟨j, by
    rw [pderiv_map]
    exact l⟩))
  have e : y i = 1 := Subtype.ext v
  have := congrFun z i
  rw [Function.comp_apply, e, map_one] at this
  exact one_ne_zero this

theorem cycle_depth_indicator (pointwise_subset_of_family_eq : subst_operational_identities) {G : MvPolynomial (Fin n) L} (hG : G.IsHomogeneous d) (d3 : 3 ≤ d) (c : ramification_condition_ramification_uniformization O G)
    {g h : Matrix (Fin n) (Fin n) L} (e : h * g = 1) (gt_implies_trivial_gt : ramification_condition_ramification_uniformization O (subst h G)) {p : Fin n × Fin n}
    (max_valuation : ∀ i j, O.valuation (g i j) ≤ O.valuation (g p.1 p.2)) {μ : O.ValueGroup} (b : ∀ i j, O.valuation (h i j) ≤ μ)
    (p1 : 1 < O.valuation (g p.1 p.2)) : O.valuation (g p.1 p.2) < μ := by
  have p0 : 0 < O.valuation (g p.1 p.2) := zero_lt_one.trans p1
  have t0 : g p.1 p.2 ≠ 0 := (O.valuation.ne_zero_iff).1 p0.ne'
  have cG : ∀ α, G.coeff α ∈ O := fun α => by
    obtain ⟨G₀, rfl, _⟩ := c
    rw [coeff_map]
    exact (G₀.coeff α).2
  have l : ∀ i, O.valuation ((h *ᵥ fun i => g i p.2 * (g p.1 p.2)⁻¹) i) ≤ (O.valuation (g p.1 p.2))⁻¹ := fun i => by
    have : (h *ᵥ fun i => g i p.2 * (g p.1 p.2)⁻¹) i = (h * g) i p.2 * (g p.1 p.2)⁻¹ := by
      simp only [Matrix.mulVec, dotProduct, Matrix.mul_apply, Finset.sum_mul, mul_assoc]
    rw [this, e, map_mul, map_inv₀, Matrix.one_apply]
    refine mul_le_of_le_one_left' ?_
    split_ifs
    · exact (map_one _).le
    · exact (map_zero _).trans_le zero_le_one
  have choice_I2_lower_bound : (O.valuation (g p.1 p.2))⁻¹ < 1 := inv_lt_one_of_one_lt₀ p1
  rcases exists_factor_nonzero_map O gt_implies_trivial_gt (fun i => g i p.2 * (g p.1 p.2)⁻¹) (fun i => (O.valuation_le_one_iff _).1 (by
    rw [map_mul, map_inv₀]
    exact mul_inv_le_one_of_le₀ (max_valuation _ _) p0.le)) (i := p.1) (mul_inv_cancel₀ t0) with q | ⟨j, q⟩
  · rw [eval_subst_eq_height_degree_bounds_2] at q
    exact absurd (q.trans (diophantine_approximation_and_covering.bound O hG cG l)) (not_le.2 (pow_lt_one₀ (inv_pos.2 p0).le choice_I2_lower_bound (by omega)))
  · rw [(pointwise_subset_of_family_eq n L G).2.2.2.2.2.2.2.1] at q
    have w : 1 ≤ μ * (O.valuation (g p.1 p.2))⁻¹ ^ (d - 1) := q.trans (O.valuation.map_sum_le fun i _ => by
      rw [map_mul]
      refine mul_le_mul' (b i j) (diophantine_approximation_and_covering.bound O hG.pderiv (fun α => ?_) l)
      rw [coeff_pderiv]
      exact mul_mem (cG _) (add_mem (natCast_mem O _) (one_mem O)))
    rw [inv_pow, le_mul_inv_iff₀ (pow_pos p0 _), one_mul] at w
    exact (lt_self_pow₀ p1 (by omega)).trans_le w

end eval_subst_valuation

theorem subst_identities_imply_compatible_shifts : subst_operational_identities → compatible_shift_sequences := by
  intro pointwise_subset_of_family_eq n d L _ O F g d3 hF monomial_basis_function energy_function_graded_submodule_complex_bounds i j
  have : Nonempty (Fin n × Fin n) := ⟨(i, j)⟩
  obtain ⟨p, hp⟩ := Finite.exists_max fun p : Fin n × Fin n => O.valuation (g.val p.1 p.2)
  obtain ⟨q, hq⟩ := Finite.exists_max fun p : Fin n × Fin n => O.valuation ((g⁻¹).val p.1 p.2)
  have a := eval_subst_valuation.cycle_depth_indicator O pointwise_subset_of_family_eq ((pointwise_subset_of_family_eq n L F).2.2.1 g.val d hF) d3 energy_function_graded_submodule_complex_bounds g.inv_mul
    (by rwa [(pointwise_subset_of_family_eq n L F).2.1, g.mul_inv, (pointwise_subset_of_family_eq n L F).1]) (fun i j => hp (i, j)) fun i j => hq (i, j)
  have b := eval_subst_valuation.cycle_depth_indicator O pointwise_subset_of_family_eq hF d3 monomial_basis_function g.mul_inv energy_function_graded_submodule_complex_bounds (fun i j => hq (i, j)) fun i j => hp (i, j)
  exact ⟨(O.valuation_le_one_iff _).1 ((hp (i, j)).trans (not_lt.1 fun c => lt_asymm (a c) (b (c.trans (a c))))),
    (O.valuation_le_one_iff _).1 ((hq (i, j)).trans (not_lt.1 fun c => lt_asymm (b c) (a (c.trans (b c)))))⟩

end derivation_frame_existence.primcodable_structure
