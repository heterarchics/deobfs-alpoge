module
public import Proofs.bounded_coefficient_cond
public import Proofs.modular_assignment_setup

namespace entropy_decomposition_determinant.structure_equiv_lift
end entropy_decomposition_determinant.structure_equiv_lift
open entropy_decomposition_determinant.structure_equiv_lift

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace additive_combinatorics_sieve
open entropy_decomposition_determinant entropy_decomposition_determinant.probabilistic_independence_bounds normed_smul_metric_space

variable {σ : Type} [Fintype σ] [DecidableEq σ]

section Split
variable {q m : ℕ} [NeZero q] [NeZero m]

private def zmod_crt_decompose (p : ZMod q × (ZMod m × Fin (q / m))) : ZMod m × Fin (q / m) :=
  if h : p.1.val < q / m * m then
    ((p.1.val : ZMod m), ⟨p.1.val / m, (Nat.div_lt_iff_lt_mul (NeZero.pos m)).2 h⟩)
  else p.2

private def zmod_crt_reconstruct (c : ZMod m × Fin (q / m)) : ZMod q := ((c.1.val + m * c.2.val : ℕ) : ZMod q)

omit [NeZero q] in
private theorem chinese_remainder_pair_lt_bound (c : ZMod m × Fin (q / m)) : c.1.val + m * c.2.val < q / m * m := by
  have h1 := ZMod.val_lt c.1
  have h2 := c.2.isLt
  calc c.1.val + m * c.2.val < m * (c.2.val + 1) := by rw [Nat.mul_add, Nat.mul_one]; omega
    _ ≤ m * (q / m) := Nat.mul_le_mul_left _ h2
    _ = q / m * m := Nat.mul_comm _ _

omit [NeZero q] in
private theorem chinese_remainder_val_eq (c : ZMod m × Fin (q / m)) : (zmod_crt_reconstruct c : ZMod q).val = c.1.val + m * c.2.val := by
  unfold zmod_crt_reconstruct
  rw [ZMod.val_natCast, Nat.mod_eq_of_lt ((chinese_remainder_pair_lt_bound c).trans_le (Nat.div_mul_le_self q m))]

private theorem crt_decode_encode_inverse {x : ZMod q} (h : x.val < q / m * m) (c : ZMod m × Fin (q / m)) :
    (((x.val : ZMod m), (⟨x.val / m, (Nat.div_lt_iff_lt_mul (NeZero.pos m)).2 h⟩ : Fin (q / m))) = c) ↔
      x = zmod_crt_reconstruct c := by
  have hm := NeZero.pos m
  have hc1 := ZMod.val_lt c.1
  constructor
  · intro he
    have e1 : x.val % m = c.1.val := by
      have := congrArg (fun p : ZMod m × Fin (q / m) => p.1.val) he
      dsimp only at this
      rw [ZMod.val_natCast] at this
      exact this
    have e2 : x.val / m = c.2.val := by rw [← he]
    apply ZMod.val_injective
    rw [chinese_remainder_val_eq, ← e1, ← e2, Nat.mod_add_div]
  · rintro rfl
    have boolean_component_weight := chinese_remainder_val_eq (q := q) c
    have e1 : (c.1.val + m * c.2.val) % m = c.1.val := by
      rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hc1]
    have e2 : (c.1.val + m * c.2.val) / m = c.2.val := by
      rw [Nat.add_mul_div_left _ _ hm, Nat.div_eq_of_lt hc1, zero_add]
    ext
    · apply ZMod.val_injective
      simp only [boolean_component_weight, ZMod.val_natCast, e1]
    · simp only [boolean_component_weight, e2]

omit [NeZero m] in
private theorem crt_subtypes_card : Fintype.card {x : ZMod q // x.val < q / m * m} = q / m * m := by
  have hle : q / m * m ≤ q := Nat.div_mul_le_self q m
  let e : {x : ZMod q // x.val < q / m * m} ≃ Fin (q / m * m) :=
    { toFun := fun x => ⟨x.1.val, x.2⟩
      invFun := fun i => ⟨(i.val : ZMod q), by rw [ZMod.val_natCast, Nat.mod_eq_of_lt (i.isLt.trans_le hle)]; exact i.isLt⟩
      left_inv := fun x => Subtype.ext (ZMod.natCast_zmod_val x.1)
      right_inv := fun i => Fin.ext (by simp only; rw [ZMod.val_natCast, Nat.mod_eq_of_lt (i.isLt.trans_le hle)]) }
  rw [Fintype.card_congr e, Fintype.card_fin]

omit [NeZero m] in
private theorem crt_complement_card : (Finset.univ.filter fun x : ZMod q => ¬ x.val < q / m * m).card = q - q / m * m := by
  have h := Fintype.card_subtype_compl (fun x : ZMod q => x.val < q / m * m)
  rw [crt_subtypes_card, ZMod.card] at h
  rw [← h, Fintype.card_subtype]

private theorem fiber_card_of_crt_map (c : ZMod m × Fin (q / m)) : Fintype.card {p // zmod_crt_decompose p = c} = q := by
  classical
  rw [Fintype.card_subtype, Finset.card_filter, ← Finset.univ_product_univ, Finset.sum_product]
  have hT : ∀ x : ZMod q, (∑ u : ZMod m × Fin (q / m), if zmod_crt_decompose (x, u) = c then 1 else 0) =
      (if x = zmod_crt_reconstruct c then q / m * m else 0) + (if ¬ x.val < q / m * m then 1 else 0) := by
    intro x
    by_cases h : x.val < q / m * m
    · have hx : ∀ u : ZMod m × Fin (q / m), zmod_crt_decompose (x, u) = ((x.val : ZMod m), ⟨x.val / m, (Nat.div_lt_iff_lt_mul (NeZero.pos m)).2 h⟩) :=
        fun u => by simp [zmod_crt_decompose, h]
      simp only [hx, crt_decode_encode_inverse h, h, not_true_eq_false, ite_false, add_zero]
      split_ifs
      · simp [Finset.card_univ, ZMod.card, Nat.mul_comm]
      · simp
    · have kernel_nonzero : x ≠ zmod_crt_reconstruct c := by
        rintro rfl; exact h (by rw [chinese_remainder_val_eq]; exact chinese_remainder_pair_lt_bound c)
      have hx : ∀ u : ZMod m × Fin (q / m), zmod_crt_decompose (x, u) = u := fun u => by simp [zmod_crt_decompose, h]
      simp [hx, kernel_nonzero, h]
  rw [Finset.sum_congr rfl fun x _ => hT x, Finset.sum_add_distrib, Finset.sum_ite_eq' Finset.univ]
  simp only [Finset.mem_univ, ite_true, Finset.sum_boole, crt_complement_card, Nat.cast_id]
  have := Nat.div_mul_le_self q m
  omega

end Split

private def crt_decode_pi {q : σ → ℕ} {m : ℕ} [NeZero m]
    (p : ((α : σ) → ZMod (q α)) × ((α : σ) → ZMod m × Fin (q α / m))) : (α : σ) → ZMod m × Fin (q α / m) :=
  fun α => zmod_crt_decompose (p.1 α, p.2 α)

private theorem crt_decode_pi_surjective {q : σ → ℕ} [∀ α, NeZero (q α)] {m : ℕ} [NeZero m] :
    uniform_fiber_cardinality (crt_decode_pi (q := q) (m := m)) := by
  intro c
  let e : {p // crt_decode_pi (q := q) (m := m) p = c} ≃
      ((α : σ) → {r : ZMod (q α) × (ZMod m × Fin (q α / m)) // zmod_crt_decompose r = c α}) :=
    { toFun := fun p α => ⟨(p.1.1 α, p.1.2 α), congrFun p.2 α⟩
      invFun := fun r => ⟨(fun α => (r α).1.1, fun α => (r α).1.2), funext fun α => (r α).2⟩
      left_inv := fun p => rfl
      right_inv := fun r => rfl }
  rw [Nat.card_congr e, Nat.card_pi]
  simp only [Nat.card_eq_fintype_card, fiber_card_of_crt_map, Fintype.card_prod, Fintype.card_pi, ZMod.card,
    Fintype.card_fin]


theorem field_ext_pigeonhole_decoding {q : σ → ℕ} [∀ α, NeZero (q α)] {X : (α : σ) → saturation_set → ZMod (q α)}
    (hX : proper_analytic_action_data fun o α => X α o) {Δ : Type} {Z : saturation_set → Δ} (one_point_weighted_sum_probabilistic_independence_bounds : Loc Z) (hXZ : Indep (fun o α => X α o) Z) {m : ℕ}
    [NeZero m] (hm : ∀ α, m ≤ q α) :
    ∃ (E : σ → saturation_set → ZMod m) (Q : (α : σ) → saturation_set → Fin (q α / m)),
      proper_analytic_action_data (fun o α => (E α o, Q α o)) ∧
        Indep (fun o => ((fun α => X α o), (fun α => E α o), (fun α => Q α o))) Z ∧
        ∀ α, probability_x (fun o => inv_apply_2 (X α) o ≠ inv_apply_2 (E α) o + (m : ℤ) * ((Q α o : ℕ) : ℤ)) ≤ (m : ℝ) / q α := by
  classical
  obtain ⟨iterated_bound_prop, hIX⟩ := hX.1
  obtain ⟨eval_at_points, h_gamma_bound⟩ := one_point_weighted_sum_probabilistic_independence_bounds
  have hk : ∀ α, 0 < q α / m := fun α => Nat.div_pos (hm α) (NeZero.pos m)
  have : Nonempty ((α : σ) → ZMod m × Fin (q α / m)) := ⟨fun α => (0, ⟨0, hk α⟩)⟩
  obtain ⟨U, J, left_kernel_of_one_minus_eps, hU, fractal_witness⟩ := setup_instance_with_nezero_nat ((α : σ) → ZMod m × Fin (q α / m)) (iterated_bound_prop ∪ eval_at_points)
  have pairwise_disjoint_x := independent_family_measure.is_implies_depends_on_independent_family_measure_3 fractal_witness
  have h_x_le_u : Indep (fun o α => X α o) U :=
    indep_of_disjoint_index_sets hIX pairwise_disjoint_x (Finset.disjoint_of_subset_left Finset.subset_union_left left_kernel_of_one_minus_eps)
  have shifted_indep : Indep U (pair_height_add (fun o α => X α o) Z) :=
    indep_of_disjoint_index_sets pairwise_disjoint_x (independent_family_measure.span_depends_on hIX h_gamma_bound) left_kernel_of_one_minus_eps.symm
  have indep_shifted_3 : Indep (pair_height_add U (fun o α => X α o)) Z := (Indep.shift_associativity shifted_indep hXZ).1
  have hF : proper_analytic_action_data (crt_decode_pi ∘ pair_height_add (fun o α => X α o) U) := (indep_pair_iff_probabilistic_independence_bounds_3.2 ⟨hX, hU, h_x_le_u⟩).comp crt_decode_pi_surjective
  refine ⟨fun α o => (crt_decode_pi ((fun α => X α o), U o) α).1, fun α o => (crt_decode_pi ((fun α => X α o), U o) α).2,
    hF, ?_, ?_⟩
  · refine indep_shifted_3.mono ?_ (independent_family_measure.Z_independent_of_itself Z)
    intro o o' h
    have h1 : U o = U o' := congrArg Prod.fst h
    have h2 : (fun α => X α o) = fun α => X α o' := congrArg Prod.snd h
    simp only [h1, h2]
  · intro α
    have hsub : {o | inv_apply_2 (X α) o ≠ inv_apply_2 (fun o => (crt_decode_pi ((fun α => X α o), U o) α).1) o +
        (m : ℤ) * (((crt_decode_pi ((fun α => X α o), U o) α).2 : ℕ) : ℤ)} ⊆ {o | ¬ (X α o).val < q α / m * m} := by
      intro o ho hlt
      apply ho
      have he : crt_decode_pi ((fun α => X α o), U o) α =
          (((X α o).val : ZMod m), ⟨(X α o).val / m, (Nat.div_lt_iff_lt_mul (NeZero.pos m)).2 hlt⟩) := by
        simp [crt_decode_pi, zmod_crt_decompose, hlt]
      simp only [inv_apply_2, he, ZMod.val_natCast]
      exact_mod_cast (Nat.mod_add_div (X α o).val m).symm
    have h_analytic_at : proper_analytic_action_data (X α) := ((indep_pi_iff.1 hX).1 α)
    calc probability_x (fun o => inv_apply_2 (X α) o ≠ inv_apply_2 (fun o => (crt_decode_pi ((fun α => X α o), U o) α).1) o +
          (m : ℤ) * (((crt_decode_pi ((fun α => X α o), U o) α).2 : ℕ) : ℤ))
        ≤ probability_x (fun o => ¬ (X α o).val < q α / m * m) := measureReal_mono hsub
      _ = ((q α - q α / m * m : ℕ) : ℝ) / q α := by
        rw [independent_family_measure.probability_of_preimage h_analytic_at (fun x => ¬ x.val < q α / m * m)]
        unfold holomorphic_function.probability_x
        rw [ZMod.card]
        congr 2
        convert crt_complement_card (q := q α) (m := m)
      _ ≤ (m : ℝ) / q α := by
        apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
        have h1 := Nat.mod_add_div (q α) m
        have h2 := Nat.mod_lt (q α) (NeZero.pos m)
        have h3 : q α / m * m = m * (q α / m) := Nat.mul_comm _ _
        exact_mod_cast (by omega : q α - q α / m * m ≤ m)

theorem field_ext_transfer_bound {ω : prime_weight_structure} {S : ℝ} (hS : 1 ≤ S) {n : ℕ} {a : Nat.Primes → σ → ℕ → ℝ → ℝ≥0}
    (hst : bounded_coefficient_condition_additive_combinatorics_sieve ω S n a) {q : σ → ℕ} [∀ α, NeZero (q α)] (hq : parameter_size_constraints_complexity_degree_bounds ω S n q) {X : (α : σ) → saturation_set → ZMod (q α)}
    (hX : proper_analytic_action_data fun o α => X α o) : chain_and_tails_property ω S n a fun α => inv_apply_2 (X α) := by
  obtain ⟨hA, hcard, nonvanishing_log_representation⟩ := hst
  obtain ⟨iterated_bound_prop, hIX⟩ := hX.1
  refine ⟨fun α => hX.1.pair_relation_base (fun o o' h => by
    have h' : X α o = X α o' := congrFun h α
    simp only [inv_apply_2, h']), hcard,
    fun P hP => ⟨(hA P hP).1, (hA P hP).2, nonvanishing_log_representation P hP, ?_⟩⟩
  have hP0 : (0 : ℝ) < ((P : ℕ) : ℝ) := Nat.cast_pos.2 P.2.pos
  have s_pow_20_pos : (1 : ℝ) ≤ S ^ 20 := one_le_pow₀ hS
  have integrality_iff_real_cast : ∀ α, (P : ℕ) ^ n ≤ q α := by
    intro α
    have h := (hq α).2 P hP
    have h_find_spec_3 := pow_pos hP0 n
    have : ((P : ℕ) : ℝ) ^ n ≤ q α := by nlinarith
    exact_mod_cast this
  obtain ⟨E, Q, h_adjoin_le_q, -, hpr⟩ := field_ext_pigeonhole_decoding hX (Z := fun _ : saturation_set => ()) ⟨∅, fun _ _ _ => rfl⟩
    (indep_of_disjoint_index_sets hIX (I' := ∅) (fun _ _ _ => rfl) (Finset.disjoint_empty_right _)) integrality_iff_real_cast
  let e : ((α : σ) → ZMod ((P : ℕ) ^ n) × Fin (q α / (P : ℕ) ^ n)) ≃
      ((α : σ) → ZMod ((P : ℕ) ^ n)) × ((α : σ) → Fin (q α / (P : ℕ) ^ n)) :=
    { toFun := fun r => (fun α => (r α).1, fun α => (r α).2)
      invFun := fun r α => (r.1 α, r.2 α)
      left_inv := fun r => rfl
      right_inv := fun r => rfl }
  have hE : proper_analytic_action_data (pair_height_add (fun o α => E α o) (fun o α => Q α o)) := independent_family_measure.equiv_preserves_valid_config h_adjoin_le_q e
  refine ⟨E, independent_family_measure.joint_valid_implies_component_valid hE, fun α => ?_⟩
  have hsub : {o | E α o ≠ real_span_lie ((P : ℕ) ^ n) (inv_apply_2 (X α)) o} ⊆
      {o | inv_apply_2 (X α) o ≠ inv_apply_2 (E α) o + (((P : ℕ) ^ n : ℕ) : ℤ) * ((Q α o : ℕ) : ℤ)} := by
    intro o ho heq
    apply ho
    simp only [real_span_lie]
    rw [heq]
    simp only [inv_apply_2, Int.cast_add, Int.cast_mul, Int.cast_natCast, ZMod.natCast_zmod_val, ZMod.natCast_self,
      zero_mul, add_zero]
  have zero_character_bounded_denominator : (0 : ℝ) < q α := Nat.cast_pos.2 (NeZero.pos (q α))
  have h_good_regime := (hq α).2 P hP
  calc probability_x (fun o => E α o ≠ real_span_lie ((P : ℕ) ^ n) (inv_apply_2 (X α)) o)
      ≤ probability_x (fun o => inv_apply_2 (X α) o ≠ inv_apply_2 (E α) o + (((P : ℕ) ^ n : ℕ) : ℤ) * ((Q α o : ℕ) : ℤ)) := measureReal_mono hsub
    _ ≤ (((P : ℕ) ^ n : ℕ) : ℝ) / q α := hpr α
    _ ≤ delta_i S := by
      rw [div_le_iff₀ zero_character_bounded_denominator, delta_i, inv_pow]
      push_cast
      have hS0 : (0 : ℝ) < S ^ 20 := by linarith
      have h_find_spec_3 := pow_pos hP0 n
      calc ((P : ℕ) : ℝ) ^ n = (S ^ 20)⁻¹ * (((P : ℕ) : ℝ) ^ n * S ^ 20) := by field_simp
        _ ≤ (S ^ 20)⁻¹ * q α := by
          apply mul_le_mul_of_nonneg_left _ (inv_nonneg.2 hS0.le)
          nlinarith

end additive_combinatorics_sieve
