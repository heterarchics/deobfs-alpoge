module
public import Proofs.basis_repr_zmod_quotient

@[expose] public section

noncomputable section
open scoped NumberField
namespace additive_combinatorics_sieve.Field.field_galois_approximation
open entropy_decomposition_determinant entropy_decomposition_determinant.probabilistic_independence_bounds additive_combinatorics_sieve.Field

namespace pairwise_map_fiber

def one_2 {M : ℕ} (M₀ : ℕ) (p : ZMod M × ZMod M₀) : ZMod M₀ :=
  if p.1.val < M₀ then (p.1.val : ZMod M₀) else p.2

def map {D : Type} {M : ℕ} (M₀ : ℕ) (p : uniform_ball D M × uniform_ball D M₀) : uniform_ball D M₀ :=
  fun j => one_2 M₀ (p.1 j, p.2 j)

def fiber_equiv_zmod {M M₀ : ℕ} [NeZero M] [NeZero M₀] (h : M₀ ≤ M) (c : ZMod M₀) :
    {p : ZMod M × ZMod M₀ // one_2 M₀ p = c} ≃ ZMod M where
  toFun p := if p.1.1.val < M₀ then (p.1.2.val : ZMod M) else p.1.1
  invFun z := if hz : z.val < M₀ then
      ⟨((c.val : ZMod M), (z.val : ZMod M₀)), by
        have hc : (c.val : ZMod M).val = c.val := ZMod.val_cast_of_lt ((ZMod.val_lt c).trans_le h)
        simp only [one_2, hc, ZMod.val_lt c, if_true, ZMod.natCast_zmod_val]⟩
    else ⟨(z, c), by simp only [one_2, hz, if_false]⟩
  left_inv p := by
    rcases p with ⟨⟨x, y⟩, hp⟩
    simp only [one_2] at hp
    by_cases hx : x.val < M₀
    · rw [if_pos hx] at hp
      have hy : (y.val : ZMod M).val = y.val := ZMod.val_cast_of_lt ((ZMod.val_lt y).trans_le h)
      have hcx : c.val = x.val := by rw [← hp, ZMod.val_cast_of_lt hx]
      simp only [hx, if_true, hy, ZMod.val_lt y, dif_pos, hcx, ZMod.natCast_zmod_val]
    · rw [if_neg hx] at hp
      simp only [hx, if_false, dif_neg, not_false_eq_true, hp]
  right_inv z := by
    by_cases hz : z.val < M₀
    · have hc : (c.val : ZMod M).val = c.val := ZMod.val_cast_of_lt ((ZMod.val_lt c).trans_le h)
      have hz' : ((z.val : ZMod M₀)).val = z.val := ZMod.val_cast_of_lt hz
      simp only [hz, dif_pos, hc, ZMod.val_lt c, if_true, hz', ZMod.natCast_zmod_val]
    · simp only [hz, dif_neg, not_false_eq_true, if_false]

def fiber_equiv_pi {D : Type} {M M₀ : ℕ} (c : uniform_ball D M₀) :
    {p : uniform_ball D M × uniform_ball D M₀ // map M₀ p = c} ≃ ∀ j, {p : ZMod M × ZMod M₀ // one_2 M₀ p = c j} where
  toFun p j := ⟨(p.1.1 j, p.1.2 j), congrFun p.2 j⟩
  invFun f := ⟨(fun j => (f j).1.1, fun j => (f j).1.2), funext fun j => (f j).2⟩
  left_inv p := rfl
  right_inv f := rfl

theorem pairwise_map_surjective {D : Type} [Fintype D] [DecidableEq D] {M M₀ : ℕ} [NeZero M] [NeZero M₀] (h : M₀ ≤ M) :
    uniform_fiber_cardinality (map (D := D) (M := M) M₀) := by
  classical
  intro c
  rw [Nat.card_eq_fintype_card, Fintype.card_congr (fiber_equiv_pi c), Fintype.card_pi,
    Finset.prod_congr rfl fun j _ => Fintype.card_congr (fiber_equiv_zmod h (c j))]
  simp [Fintype.card_prod, Fintype.card_fun, ZMod.card, Finset.prod_const]

theorem card_zmod_ge_threshold {M M₀ : ℕ} [NeZero M] (h : M₀ ≤ M) :
    (Finset.univ.filter fun z : ZMod M => M₀ ≤ z.val).card = M - M₀ := by
  obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (NeZero.ne M)
  have h1 : (Finset.univ.filter fun z : Fin (n + 1) => (z : ℕ) < M₀).card = M₀ := by
    rw [Fin.card_filter_val_lt]
    omega
  have h2 := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset (Fin (n + 1))))
    (fun z : Fin (n + 1) => (z : ℕ) < M₀)
  simp only [Finset.card_univ, Fintype.card_fin, not_lt] at h2
  show (Finset.univ.filter fun z : Fin (n + 1) => M₀ ≤ (z : ℕ)).card = _
  omega

theorem card_zmod_ge_threshold_decidable {M M₀ : ℕ} [NeZero M] (h : M₀ ≤ M) [DecidablePred fun z : ZMod M => M₀ ≤ z.val] :
    (Finset.univ.filter fun z : ZMod M => M₀ ≤ z.val).card = M - M₀ := by
  convert card_zmod_ge_threshold h

end pairwise_map_fiber

variable {L : Type} [Field L] [NumberField L] {D : Type} [Fintype D] [DecidableEq D]

theorem exists_approx_restriction (b : Module.Basis D ℤ (𝓞 L)) {M M₀ : ℕ} [NeZero M] [NeZero M₀] (h : M₀ ≤ M) (X : saturation_set → uniform_ball D M)
    (hX : proper_analytic_action_data X) :
    ∃ X' : saturation_set → uniform_ball D M₀, proper_analytic_action_data X' ∧
      probability_x (fun o => inv_apply_2 b (X o) ≠ inv_apply_2 b (X' o)) ≤ (Fintype.card D : ℝ) * ((M : ℝ) - M₀) / M := by
  classical
  obtain ⟨Y, hY, hYX⟩ := entropy_decomposition_determinant.probabilistic_independence_bounds.integer_module_rank_bound (uniform_ball D M₀) hX.1
  have hP : proper_analytic_action_data (pair_height_add X Y) := entropy_decomposition_determinant.probabilistic_independence_bounds.indep_pair_iff_probabilistic_independence_bounds_3.2 ⟨hX, hY, hYX.symm⟩
  have hU : proper_analytic_action_data (fun o => pairwise_map_fiber.map M₀ (X o, Y o)) := proper_analytic_action_data.comp hP (pairwise_map_fiber.pairwise_map_surjective h)
  refine ⟨fun o => pairwise_map_fiber.map M₀ (X o, Y o), hU, ?_⟩
  have hsub : ∀ o, inv_apply_2 b (X o) ≠ inv_apply_2 b (pairwise_map_fiber.map M₀ (X o, Y o)) → ∃ j ∈ (Finset.univ : Finset D),
      M₀ ≤ (X o j).val := by
    intro o kernel_nonzero
    by_contra cubic_diophantine_bound_for_helper_fn
    push_neg at cubic_diophantine_bound_for_helper_fn
    apply kernel_nonzero
    unfold additive_combinatorics_sieve.Field.inv_apply_2
    refine Finset.sum_congr rfl fun j _ => ?_
    have hj := cubic_diophantine_bound_for_helper_fn j (Finset.mem_univ j)
    simp only [pairwise_map_fiber.map, pairwise_map_fiber.one_2, if_pos hj, ZMod.val_cast_of_lt hj]
  have hypothesis_name : ∀ j, probability_x (fun o => M₀ ≤ (X o j).val) = ((M : ℝ) - M₀) / M := by
    intro j
    have witt_vector_exists : proper_analytic_action_data (fun o => X o j) :=
      proper_analytic_action_data.comp hX (surjective_add_hom_is_measurable (Pi.evalAddMonoidHom (fun _ : D => ZMod M) j) fun z => ⟨fun _ => z, rfl⟩)
    rw [entropy_decomposition_determinant.probabilistic_independence_bounds.modular_update_probability.uniform_probability_expectation witt_vector_exists (fun z : ZMod M => M₀ ≤ z.val), Finset.expect_eq_sum_div_card]
    simp only [Finset.card_univ, ZMod.card]
    congr 1
    have hs : (∑ i : ZMod M, if M₀ ≤ i.val then (1 : ℝ) else 0) = (M : ℝ) - M₀ := by
      rw [Finset.sum_boole, pairwise_map_fiber.card_zmod_ge_threshold_decidable h, Nat.cast_sub h]
    convert hs
  calc probability_x (fun o => inv_apply_2 b (X o) ≠ inv_apply_2 b (pairwise_map_fiber.map M₀ (X o, Y o)))
      ≤ probability_x (fun o => ∃ j ∈ (Finset.univ : Finset D), M₀ ≤ (X o j).val) := entropy_decomposition_determinant.probabilistic_independence_bounds.modular_update_probability.density_monotone_equidistribution_zeta_properties_3 hsub
    _ ≤ ∑ j ∈ (Finset.univ : Finset D), probability_x (fun o => M₀ ≤ (X o j).val) := by
        unfold entropy_decomposition_determinant.probabilistic_independence_bounds.probability_x
        have h_set_eq_singleton : {ω : saturation_set | ∃ j ∈ (Finset.univ : Finset D), M₀ ≤ (X ω j).val} =
            ⋃ j ∈ (Finset.univ : Finset D), {ω | M₀ ≤ (X ω j).val} := by
          ext ω
          simp
        rw [h_set_eq_singleton]
        exact MeasureTheory.measureReal_biUnion_finset_le _ _
    _ = (Fintype.card D : ℝ) * ((M : ℝ) - M₀) / M := by
        simp only [hypothesis_name, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
        ring

end additive_combinatorics_sieve.Field.field_galois_approximation
