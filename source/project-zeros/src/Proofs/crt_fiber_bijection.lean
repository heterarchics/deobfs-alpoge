module
public import Proofs.sieve_weighted_indicator

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace spectral_character_approximation.normalization_structure.zmod_crt_projection_bijections
open additive_combinatorics_sieve entropy_decomposition_determinant entropy_decomposition_determinant.probabilistic_independence_bounds normed_smul_metric_space

private def mod_projection (Q m : ℕ) (p : ZMod Q × ZMod m) : ZMod m :=
  if Q / m * m ≤ p.1.val then p.2 else (p.1.val : ZMod m)

private theorem mod_projection_neg_case {Q m : ℕ} {a : ZMod Q} (z : ZMod m) (h : ¬ Q / m * m ≤ a.val) :
    mod_projection Q m (a, z) = (a.val : ZMod m) := by
  simp [mod_projection, h]

private theorem filter_card_complement (Q m : ℕ) [NeZero Q] :
    (Finset.univ.filter fun x : ZMod Q => Q / m * m ≤ x.val).card = Q - Q / m * m := by
  rw [← Nat.card_Ico (Q / m * m) Q]
  refine Finset.card_bij (fun x _ => x.val) ?_ ?_ ?_
  · intro x hx
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx
    exact Finset.mem_Ico.2 ⟨hx, ZMod.val_lt x⟩
  · intro a _ b _ h
    exact ZMod.val_injective Q h
  · intro n hn
    rw [Finset.mem_Ico] at hn
    refine ⟨(n : ZMod Q), ?_, ZMod.val_cast_of_lt hn.2⟩
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, ZMod.val_cast_of_lt hn.2]
    exact hn.1

private theorem filter_card_fiber (Q m : ℕ) [NeZero Q] [NeZero m] (c : ZMod m) :
    (Finset.univ.filter fun x : ZMod Q => ¬ Q / m * m ≤ x.val ∧ (x.val : ZMod m) = c).card = Q / m := by
  have hm : 0 < m := Nat.pos_of_ne_zero (NeZero.ne m)
  have final_assembly_result : Q / m * m ≤ Q := Nat.div_mul_le_self Q m
  have hc : ((Finset.range (Q / m * m)).filter fun n => n ≡ c.val [MOD m]).card = Q / m := by
    have h0 := Nat.count_modEq_card (Q / m * m) hm c.val
    rw [Nat.count_eq_card_filter_range] at h0
    rw [h0, Nat.mul_div_cancel _ hm, Nat.mul_mod_left]
    simp
  refine Eq.trans ?_ hc
  refine Finset.card_bij (fun x _ => x.val) ?_ ?_ ?_
  · intro x hx
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_le] at hx
    refine Finset.mem_filter.2 ⟨Finset.mem_range.2 hx.1, ?_⟩
    exact (ZMod.natCast_eq_natCast_iff _ _ _).1 (hx.2.trans (ZMod.natCast_zmod_val c).symm)
  · intro a _ b _ h
    exact ZMod.val_injective Q h
  · intro n hn
    rw [Finset.mem_filter, Finset.mem_range] at hn
    have hnq : n < Q := lt_of_lt_of_le hn.1 final_assembly_result
    refine ⟨(n : ZMod Q), ?_, ZMod.val_cast_of_lt hnq⟩
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_le, ZMod.val_cast_of_lt hnq]
    exact ⟨hn.1, ((ZMod.natCast_eq_natCast_iff _ _ _).2 hn.2).trans (ZMod.natCast_zmod_val c)⟩

private theorem projection_fiber_card (Q m : ℕ) [NeZero Q] [NeZero m] (c : ZMod m) :
    (Finset.univ.filter fun p : ZMod Q × ZMod m => mod_projection Q m p = c).card = Q := by
  classical
  have final_assembly_result : Q / m * m ≤ Q := Nat.div_mul_le_self Q m
  rw [Finset.card_filter, Fintype.sum_prod_type]
  have opaque_X_property_from_group_data : ∀ a : ZMod Q, (∑ z : ZMod m, if mod_projection Q m (a, z) = c then 1 else 0) =
      (if Q / m * m ≤ a.val then 1 else 0) +
        m * (if ¬ Q / m * m ≤ a.val ∧ (a.val : ZMod m) = c then 1 else 0) := by
    intro a
    by_cases hb : Q / m * m ≤ a.val
    · simp [mod_projection, hb]
    · by_cases hc : (a.val : ZMod m) = c
      · simp [mod_projection, hb, hc, ZMod.card]
      · simp [mod_projection, hb]
  simp_rw [opaque_X_property_from_group_data]
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.card_filter, ← Finset.card_filter, filter_card_complement,
    filter_card_fiber Q m c]
  rw [Nat.mul_comm m (Q / m)]
  omega

private theorem bijection_from_pairing (Q m : ℕ) [NeZero Q] [NeZero m] : uniform_fiber_cardinality (mod_projection Q m) := by
  classical
  intro c
  rw [Nat.card_eq_fintype_card, Fintype.card_subtype, projection_fiber_card, Fintype.card_prod, ZMod.card,
    ZMod.card]

private theorem surjection_prod_map {Γ Δ Γ' Δ' : Type} [Fintype Γ] [Fintype Δ] [Fintype Γ'] [Fintype Δ']
    {f : Γ → Δ} {g : Γ' → Δ'} (hf : uniform_fiber_cardinality f) (hg : uniform_fiber_cardinality g) : uniform_fiber_cardinality (Prod.map f g) := by
  intro c
  have e : {p // Prod.map f g p = c} ≃ {a // f a = c.1} × {b // g b = c.2} :=
    (Equiv.subtypeEquivRight (q := fun p : Γ × Γ' => f p.1 = c.1 ∧ g p.2 = c.2) fun _ => Prod.ext_iff).trans
      (Equiv.subtypeProdEquivProd (p := fun a => f a = c.1) (q := fun b => g b = c.2))
  rw [Nat.card_congr e, Nat.card_prod, Fintype.card_prod, Fintype.card_prod, ← hf c.1, ← hg c.2]
  ring

private theorem pi_map_surjective {σ : Type} [Fintype σ] [DecidableEq σ] {Γ Δ : σ → Type} [∀ α, Fintype (Γ α)]
    [∀ α, Fintype (Δ α)] {f : ∀ α, Γ α → Δ α} (hf : ∀ α, uniform_fiber_cardinality (f α)) :
    uniform_fiber_cardinality (fun (x : ∀ α, Γ α) α => f α (x α)) := by
  intro c
  have e : {x : ∀ α, Γ α // (fun α => f α (x α)) = c} ≃ ∀ α, {a // f α a = c α} :=
    (Equiv.subtypeEquivRight (q := fun x : ∀ α, Γ α => ∀ α, f α (x α) = c α) fun _ => funext_iff).trans
      (Equiv.subtypePiEquivPi (p := fun α a => f α a = c α))
  rw [Nat.card_congr e, Nat.card_pi, Fintype.card_pi, Fintype.card_pi, ← Finset.prod_mul_distrib]
  exact Finset.prod_congr rfl fun α _ => hf α (c α)

open entropy_decomposition_determinant.probabilistic_independence_bounds.independent_family_measure in
private theorem measure_large_val_bound {Q m : ℕ} [NeZero Q] [NeZero m] {V : product_finite_type → ZMod Q} (hV : uniform_random_variable V) :
    probability_x (fun o => Q / m * m ≤ (V o).val) ≤ (m : ℝ) / Q := by
  classical
  have hm : 0 < m := Nat.pos_of_ne_zero (NeZero.ne m)
  have final_assembly_result : Q / m * m ≤ Q := Nat.div_mul_le_self Q m
  have hrm : Q - Q / m * m < m := by
    have h1 : m * (Q / m) + Q % m = Q := Nat.div_add_mod Q m
    have h2 : Q % m < m := Nat.mod_lt _ hm
    rw [Nat.mul_comm] at h1
    omega
  rw [probability_of_preimage hV (fun x : ZMod Q => Q / m * m ≤ x.val), gl_index_type.probability_x, ZMod.card]
  have hc := filter_card_complement Q m
  calc _ = ((Q - Q / m * m : ℕ) : ℝ) / Q := by
        congr 2
        convert hc
    _ ≤ (m : ℝ) / Q := by
        apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg Q)
        exact_mod_cast hrm.le

open entropy_decomposition_determinant.probabilistic_independence_bounds.independent_family_measure in
private theorem two_approximations_agree_mostly {Q m : ℕ} [NeZero Q] [NeZero m] {V : product_finite_type → ZMod Q} (hV : uniform_random_variable V) (Z : product_finite_type → ZMod m) :
    probability_x (fun o => mod_projection Q m (V o, Z o) ≠ slice_by_fixed_q m (fun o' => ((V o').val : ℤ)) o) ≤ (m : ℝ) / Q := by
  have hsub : {o | mod_projection Q m (V o, Z o) ≠ slice_by_fixed_q m (fun o' => ((V o').val : ℤ)) o} ⊆
      {o | Q / m * m ≤ (V o).val} := by
    intro o ho
    by_contra hb
    apply ho
    rw [mod_projection_neg_case _ hb]
    simp [slice_by_fixed_q]
  calc probability_x (fun o => mod_projection Q m (V o, Z o) ≠ slice_by_fixed_q m (fun o' => ((V o').val : ℤ)) o)
      = well_typed_assignment.real {o | mod_projection Q m (V o, Z o) ≠ slice_by_fixed_q m (fun o' => ((V o').val : ℤ)) o} := rfl
    _ ≤ well_typed_assignment.real {o | Q / m * m ≤ (V o).val} := measureReal_mono hsub
    _ ≤ (m : ℝ) / Q := measure_large_val_bound hV

private theorem zmod_pair_cardinality_bound_surjection_cardinality_and_zmod_shift (Q : ℕ) [NeZero Q] (x : ℕ) :
    (Finset.univ.filter fun a : ZMod Q => Q ≤ a.val + x).card ≤ x := by
  calc (Finset.univ.filter fun a : ZMod Q => Q ≤ a.val + x).card ≤ (Finset.range x).card := by
        refine Finset.card_le_card_of_injOn (fun a => Q - 1 - a.val) ?_ ?_
        · intro a ha
          simp only [Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_ofPred_eq] at ha
          have := ZMod.val_lt a
          simp only [Finset.coe_range, Set.mem_Iio]
          omega
        · intro a _ b _ h
          have ha := ZMod.val_lt a
          have hb := ZMod.val_lt b
          simp only at h
          exact ZMod.val_injective Q (by omega)
    _ = x := Finset.card_range x

private theorem sum_vals_ZMod_bound (q : ℕ) [NeZero q] : (∑ x : ZMod q, x.val) * 2 ≤ q * q := by
  have h_zero_locus_prop : Finset.univ.image (fun x : ZMod q => x.val) = Finset.range q := by
    ext n
    simp only [Finset.mem_image, Finset.mem_univ, true_and, Finset.mem_range]
    constructor
    · rintro ⟨x, rfl⟩
      exact ZMod.val_lt x
    · intro h
      exact ⟨(n : ZMod q), ZMod.val_cast_of_lt h⟩
  have hs : (∑ x : ZMod q, x.val) = ∑ n ∈ Finset.range q, n := by
    rw [← h_zero_locus_prop, Finset.sum_image fun a _ b _ h => ZMod.val_injective q h]
  rw [hs, Finset.sum_range_id_mul_two]
  exact Nat.mul_le_mul_left q (Nat.sub_le q 1)

open entropy_decomposition_determinant.probabilistic_independence_bounds.independent_family_measure in
private theorem measure_sum_vals_bound {Q q : ℕ} [NeZero Q] [NeZero q] {V : product_finite_type → ZMod Q × ZMod q} (hV : uniform_random_variable V) :
    probability_x (fun o => Q ≤ (V o).1.val + (V o).2.val) ≤ (q : ℝ) / (2 * Q) := by
  classical
  have hQ : (0 : ℝ) < Q := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne Q)
  have hq : (0 : ℝ) < q := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne q)
  have hcard : (Finset.univ.filter fun p : ZMod Q × ZMod q => Q ≤ p.1.val + p.2.val).card * 2 ≤ q * q := by
    have hsplit : (Finset.univ.filter fun p : ZMod Q × ZMod q => Q ≤ p.1.val + p.2.val).card =
        ∑ x : ZMod q, (Finset.univ.filter fun a : ZMod Q => Q ≤ a.val + x.val).card := by
      rw [Finset.card_filter, Fintype.sum_prod_type, Finset.sum_comm]
      exact Finset.sum_congr rfl fun x _ => (Finset.card_filter _ _).symm
    rw [hsplit]
    calc (∑ x : ZMod q, (Finset.univ.filter fun a : ZMod Q => Q ≤ a.val + x.val).card) * 2
        ≤ (∑ x : ZMod q, x.val) * 2 :=
          Nat.mul_le_mul_right 2 (Finset.sum_le_sum fun x _ => zmod_pair_cardinality_bound_surjection_cardinality_and_zmod_shift Q x.val)
      _ ≤ q * q := sum_vals_ZMod_bound q
  rw [probability_of_preimage hV (fun p : ZMod Q × ZMod q => Q ≤ p.1.val + p.2.val), gl_index_type.probability_x, Fintype.card_prod,
    ZMod.card, ZMod.card]
  have hc : ((Finset.univ.filter fun p : ZMod Q × ZMod q => Q ≤ p.1.val + p.2.val).card : ℝ) * 2 ≤
      (q : ℝ) * q := by exact_mod_cast hcard
  calc _ = ((Finset.univ.filter fun p : ZMod Q × ZMod q => Q ≤ p.1.val + p.2.val).card : ℝ) /
        ((Q : ℝ) * q) := by
        congr 1
        · congr 1
          convert rfl
        · push_cast; ring
    _ ≤ (q : ℝ) / (2 * Q) := by
        rw [div_le_div_iff₀ (by positivity) (by positivity)]
        nlinarith

private theorem ZMod_add_val_no_wrap {Q q : ℕ} [NeZero Q] (a : ZMod Q) (x : ZMod q) (h : a.val + x.val < Q) :
    (a + (x.val : ZMod Q)).val = a.val + x.val := by
  rw [ZMod.val_add, ZMod.val_cast_of_lt (by omega), Nat.mod_eq_of_lt h]

variable {σ : Type} [Fintype σ] [DecidableEq σ] {Q q : σ → ℕ} [∀ α, NeZero (Q α)] [∀ α, NeZero (q α)]

theorem decompose_and_bound_collisions (m : ℕ) [NeZero m] {A : product_finite_type → ∀ α, ZMod (Q α)} {X : product_finite_type → ∀ α, ZMod (q α)}
    (h : uniform_random_variable fun o => (A o, X o)) :
    uniform_random_variable (fun o => zmod_shift_add (A o) (X o)) ∧ ∃ E_le_A combined_approximation_property_number_theoretic_transfer : product_finite_type → σ → ZMod m, uniform_random_variable (fun o => (E_le_A o, combined_approximation_property_number_theoretic_transfer o)) ∧
      (∀ α, probability_x (fun o => E_le_A o α ≠ slice_by_fixed_q m (fun o' => ((A o' α).val : ℤ)) o) ≤ (m : ℝ) / Q α) ∧
      (∀ α, probability_x (fun o => combined_approximation_property_number_theoretic_transfer o α ≠ slice_by_fixed_q m (fun o' => ((X o' α).val : ℤ)) o) ≤ (m : ℝ) / q α) ∧
      ∀ α, probability_x (fun o => E_le_A o α + combined_approximation_property_number_theoretic_transfer o α ≠ slice_by_fixed_q m (fun o' => ((zmod_shift_add (A o') (X o') α).val : ℤ)) o) ≤
        (m : ℝ) / Q α + (m : ℝ) / q α + (q α : ℝ) / (2 * Q α) := by
  classical
  obtain ⟨hA, hX, h_mul_le_16⟩ := indep_pair_iff_probabilistic_independence_bounds_3.1 h
  refine ⟨?_, ?_⟩
  · let e : (∀ α, ZMod (Q α)) × (∀ α, ZMod (q α)) ≃ (∀ α, ZMod (Q α)) × (∀ α, ZMod (q α)) :=
      { toFun := fun p => (zmod_shift_add p.1 p.2, p.2)
        invFun := fun p => (fun α => p.1 α - ((p.2 α).val : ZMod (Q α)), p.2)
        left_inv := fun p => Prod.ext (funext fun α => by simp [zmod_shift_add]) rfl
        right_inv := fun p => Prod.ext (funext fun α => by simp [zmod_shift_add]) rfl }
    have h2 : uniform_random_variable (shifted_pair (fun o => zmod_shift_add (A o) (X o)) X) := independent_family_measure.indep_equiv_map h e
    exact independent_family_measure.indep_fst h2
  · obtain ⟨Z, one_point_weighted_sum_probabilistic_independence_bounds, h_surj_3⟩ := exists_independent_rename ((σ → ZMod m) × (σ → ZMod m)) h.1
    let E_le_A : product_finite_type → σ → ZMod m := fun o α => mod_projection (Q α) m (A o α, (Z o).1 α)
    let combined_approximation_property_number_theoretic_transfer : product_finite_type → σ → ZMod m := fun o α => mod_projection (q α) m (X o α, (Z o).2 α)
    have hW : uniform_random_variable (shifted_pair (fun o => (A o, X o)) Z) := indep_pair_iff_probabilistic_independence_bounds_3.2 ⟨h, one_point_weighted_sum_probabilistic_independence_bounds, h_surj_3.symm⟩
    let e : ((∀ α, ZMod (Q α)) × (∀ α, ZMod (q α))) × ((σ → ZMod m) × (σ → ZMod m)) ≃
        (∀ α, ZMod (Q α) × ZMod m) × (∀ α, ZMod (q α) × ZMod m) :=
      { toFun := fun p => ((fun α => (p.1.1 α, p.2.1 α)), fun α => (p.1.2 α, p.2.2 α))
        invFun := fun r => (((fun α => (r.1 α).1), fun α => (r.2 α).1),
          ((fun α => (r.1 α).2), fun α => (r.2 α).2))
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl }
    have hV := independent_family_measure.indep_equiv_map hW e
    have hB : uniform_fiber_cardinality (Prod.map (fun (x : ∀ α, ZMod (Q α) × ZMod m) α => mod_projection (Q α) m (x α))
        (fun (x : ∀ α, ZMod (q α) × ZMod m) α => mod_projection (q α) m (x α))) :=
      surjection_prod_map (pi_map_surjective fun α => bijection_from_pairing (Q α) m)
        (pi_map_surjective fun α => bijection_from_pairing (q α) m)
    have hE : uniform_random_variable (fun o => (E_le_A o, combined_approximation_property_number_theoretic_transfer o)) := hV.comp hB
    have h_weight_drop : ∀ α, uniform_random_variable fun o => A o α := ((indep_pi_iff (E := fun α o => A o α)).1 hA).1
    have proper_analytic_action_4 : ∀ α, uniform_random_variable fun o => X o α := ((indep_pi_iff (E := fun α o => X o α)).1 hX).1
    have subalgebra_le_e : ∀ α, probability_x (fun o => E_le_A o α ≠ slice_by_fixed_q m (fun o' => ((A o' α).val : ℤ)) o) ≤ (m : ℝ) / Q α :=
      fun α => two_approximations_agree_mostly (V := fun o => A o α) (h_weight_drop α) (fun o => (Z o).1 α)
    have h_eval_ne_prob : ∀ α, probability_x (fun o => combined_approximation_property_number_theoretic_transfer o α ≠ slice_by_fixed_q m (fun o' => ((X o' α).val : ℤ)) o) ≤ (m : ℝ) / q α :=
      fun α => two_approximations_agree_mostly (V := fun o => X o α) (proper_analytic_action_4 α) (fun o => (Z o).2 α)
    refine ⟨E_le_A, combined_approximation_property_number_theoretic_transfer, hE, subalgebra_le_e, h_eval_ne_prob, fun α => ?_⟩
    have h_ae_linear : Indep (fun o => A o α) (fun o => X o α) :=
      h_mul_le_16.mono (independent_family_measure.loc_composed_measurable A fun a => a α) (independent_family_measure.loc_composed_measurable X fun x => x α)
    have hP : uniform_random_variable (shifted_pair (fun o => A o α) (fun o => X o α)) := indep_pair_iff_probabilistic_independence_bounds_3.2 ⟨h_weight_drop α, proper_analytic_action_4 α, h_ae_linear⟩
    have hsub : {o | E_le_A o α + combined_approximation_property_number_theoretic_transfer o α ≠ slice_by_fixed_q m (fun o' => ((zmod_shift_add (A o') (X o') α).val : ℤ)) o} ⊆
        ({o | E_le_A o α ≠ slice_by_fixed_q m (fun o' => ((A o' α).val : ℤ)) o} ∪
          {o | combined_approximation_property_number_theoretic_transfer o α ≠ slice_by_fixed_q m (fun o' => ((X o' α).val : ℤ)) o}) ∪
          {o | Q α ≤ (A o α).val + (X o α).val} := by
      intro o ho
      by_contra hc
      simp only [Set.mem_union, Set.mem_ofPred_eq, not_or, not_not, not_le] at hc
      obtain ⟨⟨h1, h2⟩, h3⟩ := hc
      apply ho
      rw [h1, h2]
      simp only [slice_by_fixed_q, zmod_shift_add]
      rw [ZMod_add_val_no_wrap _ _ h3]
      push_cast
      rfl
    calc probability_x (fun o => E_le_A o α + combined_approximation_property_number_theoretic_transfer o α ≠ slice_by_fixed_q m (fun o' => ((zmod_shift_add (A o') (X o') α).val : ℤ)) o)
        = well_typed_assignment.real {o | E_le_A o α + combined_approximation_property_number_theoretic_transfer o α ≠ slice_by_fixed_q m (fun o' => ((zmod_shift_add (A o') (X o') α).val : ℤ)) o} := rfl
      _ ≤ well_typed_assignment.real (({o | E_le_A o α ≠ slice_by_fixed_q m (fun o' => ((A o' α).val : ℤ)) o} ∪
          {o | combined_approximation_property_number_theoretic_transfer o α ≠ slice_by_fixed_q m (fun o' => ((X o' α).val : ℤ)) o}) ∪
          {o | Q α ≤ (A o α).val + (X o α).val}) := measureReal_mono hsub
      _ ≤ well_typed_assignment.real ({o | E_le_A o α ≠ slice_by_fixed_q m (fun o' => ((A o' α).val : ℤ)) o} ∪
          {o | combined_approximation_property_number_theoretic_transfer o α ≠ slice_by_fixed_q m (fun o' => ((X o' α).val : ℤ)) o}) +
          well_typed_assignment.real {o | Q α ≤ (A o α).val + (X o α).val} := measureReal_union_le _ _
      _ ≤ well_typed_assignment.real {o | E_le_A o α ≠ slice_by_fixed_q m (fun o' => ((A o' α).val : ℤ)) o} +
          well_typed_assignment.real {o | combined_approximation_property_number_theoretic_transfer o α ≠ slice_by_fixed_q m (fun o' => ((X o' α).val : ℤ)) o} +
          well_typed_assignment.real {o | Q α ≤ (A o α).val + (X o α).val} := by
        gcongr
        exact measureReal_union_le _ _
      _ ≤ (m : ℝ) / Q α + (m : ℝ) / q α + (q α : ℝ) / (2 * Q α) :=
        add_le_add (add_le_add (subalgebra_le_e α) (h_eval_ne_prob α)) (measure_sum_vals_bound hP)

end spectral_character_approximation.normalization_structure.zmod_crt_projection_bijections
