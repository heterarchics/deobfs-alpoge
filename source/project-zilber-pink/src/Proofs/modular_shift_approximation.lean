module

public import Proofs.modular_eval_independence

@[expose] public section

open scoped BigOperators
noncomputable section
namespace entropy_decomposition_determinant.probabilistic_independence_bounds.modular_update_probability
open independent_family_measure (measurable_function_is_renaming array_satisfies_property_with_shift Z_independent_of_itself indep_prob_mul independent_implies loc_partition_probability
  joint_valid_implies_component_valid pairwise_indep_proj_right)

variable {Δ : Type} {q r m k : ℕ} [NeZero q] [NeZero r] [NeZero m] [NeZero k]

theorem exceptional_set_degree_bound {X : saturation_set → ZMod q} {V : saturation_set → ℤ} (hX : proper_analytic_action_data X) (hi : Indep X V) {b : ℝ}
    (hb : ∀ ω, |(V ω : ℝ)| ≤ b) :
    probability_x (fun ω => (((X ω + V ω).val : ℕ) : ℤ) ≠ (X ω).val + V ω) ≤ b / q := by
  classical
  refine (indep_predicate_probability_bound hX hi (fun (v : ℤ) (x : ZMod q) => ((x + v).val : ℤ) ≠ x.val + v)
    fun ω => ?_).trans_eq (by rw [ZMod.card])
  convert (zmod_addition_carry_count q (V ω)).trans (hb ω)

theorem uniform_zmod_outer_measure_2 {X : saturation_set → ZMod q} {Z : saturation_set → Δ} (hX : proper_analytic_action_data X) (hi : Indep X Z) (c : ℤ)
    (P : Δ → ℤ → Prop) : probability_x (fun ω => P (Z ω) ((X ω).val + c)) =
      𝔼 a ∈ Finset.Ico c (c + q), probability_x fun ω => P (Z ω) a :=
  (indep_expectation_decomposition hX hi fun z (x : ZMod q) => P z (x.val + c)).trans
    (zmod_expectation_as_interval_average q c fun a => probability_x fun ω => P (Z ω) a)

theorem combined_modular_shift_averaging {E : saturation_set → ZMod m} {K : saturation_set → ZMod k} {Z : saturation_set → Δ} (hE : proper_analytic_action_data (pair_height_add E K))
    (hi : Indep (pair_height_add E K) Z) (c : ℤ) (P : Δ → ℤ → Prop) :
    probability_x (fun ω => P (Z ω) ((E ω).val + m * (K ω).val + c)) =
      𝔼 a ∈ Finset.Ico c (c + m * k), probability_x fun ω => P (Z ω) a :=
  (indep_expectation_decomposition hE hi fun z (x : ZMod m × ZMod k) => P z (x.1.val + m * x.2.val + c)).trans
    (product_zmod_expectation_as_interval_average m k c fun a => probability_x fun ω => P (Z ω) a)

theorem dirichlet_data_nonempty (hk : q / m = k) {X : saturation_set → ZMod q} {Z : saturation_set → Δ} (hX : proper_analytic_action_data X)
    (hi : Indep X Z) : ∃ (E : saturation_set → ZMod m) (K : saturation_set → ZMod k), proper_analytic_action_data (pair_height_add E K) ∧
      Indep (pair_height_add E K) Z ∧ probability_x (fun ω => ((X ω).val : ℤ) ≠ (E ω).val + m * (K ω).val) ≤ m / q := by
  classical
  have hN : m * k ≤ q := hk ▸ Nat.mul_div_le q m
  have hm := NeZero.pos m
  have := NeZero.ne (q : ℝ); have := NeZero.ne (m : ℝ); have := NeZero.ne (k : ℝ)
  let d : ℕ → ZMod m × ZMod k := fun n => (n, (n / m : ℕ))
  have hd : ∀ n < m * k, (d n).1.val + m * (d n).2.val = n := fun n hn => by
    simp [d, ZMod.val_natCast, Nat.mod_eq_of_lt (Nat.div_lt_of_lt_mul hn), Nat.mod_add_div]
  have hc : ∀ c : ZMod m × ZMod k, c.1.val + m * c.2.val < m * k ∧ d (c.1.val + m * c.2.val) = c :=
    fun c => ⟨by nlinarith [ZMod.val_lt c.1, ZMod.val_lt c.2], by
      simp [d, Nat.add_mul_div_left _ _ hm, Nat.div_eq_of_lt (ZMod.val_lt c.1)]⟩
  obtain ⟨U, hU, h_indep_subset_3⟩ := integer_module_rank_bound (ZMod m × ZMod k) (hX.1.pair_height_add hi.2.1)
  let W : saturation_set → ZMod m × ZMod k := fun ω => if (X ω).val < m * k then d (X ω).val else U ω
  have hS : Loc fun ω => (X ω).val < m * k := hX.1.comp fun x => x.val < m * k
  have hW : Loc W := (hX.1.pair_height_add hU.1).comp fun p => if p.1.val < m * k then d p.1.val else p.2
  have hcard : (Fintype.card (ZMod m × ZMod k) : ℝ) = m * k := by simp
  have h₁ : ∀ (B : Δ → Prop) c, probability_x (fun ω => W ω = c ∧ B (Z ω) ∧ (X ω).val < m * k) =
      probability_x (fun ω => B (Z ω)) / q := fun B c => by
    rw [probability_congr (B := fun ω => X ω = ((c.1.val + m * c.2.val : ℕ) : ZMod q) ∧ B (Z ω)) fun ω => ?_,
      indep_prob_mul hi (· = _) B, hX.2, ZMod.card, one_div_mul_eq_div]
    have e := ZMod.val_natCast_of_lt (n := q) ((hc c).1.trans_le hN)
    constructor
    · rintro ⟨rfl, hB, h⟩
      simp only [W, h, ite_true, hd _ h, ZMod.natCast_zmod_val, hB, and_self]
    · rintro ⟨e', hB⟩
      simp only [W, e', e, (hc c).1, ite_true, (hc c).2, hB, and_self]
  have h₂ : ∀ (B : Δ → Prop) c, probability_x (fun ω => W ω = c ∧ B (Z ω) ∧ ¬(X ω).val < m * k) =
      probability_x (fun ω => B (Z ω) ∧ ¬(X ω).val < m * k) / (m * k) := fun B c => by
    rw [probability_congr (B := fun ω => U ω = c ∧ B (pair_height_add X Z ω).2 ∧ ¬(pair_height_add X Z ω).1.val < m * k)
      fun ω => by by_cases h : (X ω).val < m * k <;> simp [W, h],
      indep_prob_mul h_indep_subset_3 (· = c) fun p => B p.2 ∧ ¬p.1.val < m * k, hU.2, hcard, one_div_mul_eq_div]
  have h₃ : ∀ B : Δ → Prop, probability_x (fun ω => B (Z ω) ∧ (X ω).val < m * k) =
      m * k * (probability_x (fun ω => B (Z ω)) / q) := fun B => by
    rw [← loc_partition_probability (A := fun ω => B (Z ω) ∧ (X ω).val < m * k) hW
      ((hi.2.1.pair_height_add hX.1).comp fun p => B p.1 ∧ p.2.val < m * k) (s := .univ)
      fun _ _ => Finset.mem_univ _]
    simp only [h₁, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, hcard]
  have key : ∀ (B : Δ → Prop) c, probability_x (fun ω => W ω = c ∧ B (Z ω)) =
      probability_x (fun ω => B (Z ω)) / (m * k) := fun B c => by
    have e := prob_partition (fun ω => B (Z ω)) hS
    rw [prob_partition _ hS]
    simp only [and_assoc, h₁, h₂]
    rw [show probability_x (fun ω => B (Z ω) ∧ ¬(X ω).val < m * k) =
      probability_x (fun ω => B (Z ω)) - m * k * (probability_x (fun ω => B (Z ω)) / q) by linarith [h₃ B]]
    field_simp
    ring
  have hu : ∀ c, probability_x (fun ω => W ω = c) = 1 / (m * k) := fun c => by
    simpa [prob_of_true] using key (fun _ => True) c
  refine ⟨fun ω => (W ω).1, fun ω => (W ω).2, ⟨hW, fun c => (hu c).trans (by rw [hcard])⟩,
    ⟨hW, hi.2.1, fun c z => (key (· = z) c).trans (by rw [hu c]; ring)⟩, ?_⟩
  have e := prob_partition (fun _ => True) hS
  have h₄ := h₃ fun _ => True
  simp only [true_and, prob_of_true] at e h₄
  have hq' : (q : ℝ) ≤ m * k + m := by
    exact_mod_cast (hk ▸ Nat.lt_mul_div_succ q hm).le.trans_eq (by ring)
  refine (density_monotone_equidistribution_zeta_properties_3 (B := fun ω => ¬(X ω).val < m * k) fun ω hb h => hb (by
    simp only [W, h, ite_true]; exact_mod_cast (hd _ h).symm)).trans ?_
  calc _ = (1 : ℝ) - m * k * (1 / q) := by linarith
    _ = ((q : ℝ) - m * k) / q := by field_simp
    _ ≤ m / q := by gcongr; linarith

theorem basis_reindex_existence (hm : m ≤ q) {X : saturation_set → ZMod q} {Z : saturation_set → Δ} (hX : proper_analytic_action_data X) (hi : Indep X Z) :
    ∃ E : saturation_set → ZMod m, proper_analytic_action_data E ∧ Indep E Z ∧ probability_x (fun ω => E ω ≠ (X ω).val) ≤ m / q := by
  have : NeZero (q / m) := ⟨(Nat.div_pos hm (NeZero.pos m)).ne'⟩
  obtain ⟨E, K, hu, hi', h⟩ := dirichlet_data_nonempty (k := q / m) rfl hX hi
  refine ⟨E, joint_valid_implies_component_valid hu, hi'.mono (array_satisfies_property_with_shift E K) (Z_independent_of_itself Z),
    h.trans' (density_monotone_equidistribution_zeta_properties_3 fun ω hE e => hE ?_)⟩
  simpa using (congrArg (Int.cast : ℤ → ZMod m) e).symm

theorem two_level_modular_decomposition {Q : ℕ} [NeZero Q] (hk : q / Q = k) {X : saturation_set → ZMod q} {Y : saturation_set → ZMod r}
    (h : proper_analytic_action_data (pair_height_add X Y)) : ∃ (E : saturation_set → ZMod Q) (Y' : saturation_set → ZMod r) (K : saturation_set → ZMod k),
      proper_analytic_action_data (pair_height_add E Y') ∧ proper_analytic_action_data K ∧ Indep K (pair_height_add E Y') ∧
      probability_x (fun ω => ((X ω).val + Q * (Y ω).val : ℤ) ≠ (E ω).val + Q * (Y' ω).val) ≤
        Q / q + k / r ∧
      probability_x (fun ω => ((Y' ω).val : ℤ) ≠ (Y ω).val + (K ω).val) ≤ k / r := by
  obtain ⟨-, hY, hXY⟩ := indep_pair_iff_probabilistic_independence_bounds_3.1 h
  obtain ⟨E, K, hu, hi, h₁⟩ := dirichlet_data_nonempty hk (joint_valid_implies_component_valid h) hXY
  obtain ⟨hE, hK, energy_eq⟩ := indep_pair_iff_probabilistic_independence_bounds_3.1 hu
  obtain ⟨hY', hi'⟩ := hi.symm.apply_equiv_x hY fun p => Equiv.addRight (((p.2.val : ℤ)) : ZMod r)
  have swap_flag : ∀ {Γ Θ : Type} (Z : saturation_set → Γ) (Z' : saturation_set → Θ), measurable_wrt (pair_height_add Z Z') (pair_height_add Z' Z) :=
    fun _ _ _ _ e => Prod.ext (congrArg Prod.snd e) (congrArg Prod.fst e)
  have h₂ := exceptional_set_degree_bound hY (hi.symm.mono (Z_independent_of_itself Y) (measurable_function_is_renaming _ fun p => (p.2.val : ℤ)))
    (b := k) fun ω => by rw [Int.cast_natCast, Nat.abs_cast]; exact_mod_cast (ZMod.val_lt _).le
  refine ⟨E, _, K, indep_pair_iff_probabilistic_independence_bounds_3.2 ⟨hE, hY', (hi'.mono (Z_independent_of_itself _) (array_satisfies_property_with_shift E K)).symm⟩, hK,
    ((hi'.mono (Z_independent_of_itself _) (swap_flag _ _)).shift_associativity energy_eq.symm).2.mono (Z_independent_of_itself K) (swap_flag _ _),
    (measure_subadditivity_union fun ω hB hC e => e (by
      rw [not_not] at hB hC; simp only [Equiv.coe_addRight] at hC ⊢
      linear_combination hB - (Q : ℤ) * hC)).trans (add_le_add h₁ h₂), h₂⟩

section ball_sup_bound_amplification
variable {A B Q : ℕ} [NeZero Q] {X : saturation_set → ZMod (2 * A + 1)} {Y : saturation_set → ZMod (2 * B + 1)}

open Classical in
theorem shifted_sum_distribution_bound (hk : (2 * A + 1) / Q = k) (h : proper_analytic_action_data (pair_height_add X Y)) {M : ℕ} (h₁ : Q * B ≤ M)
    (h₂ : M ≤ Q * B + Q) (S : Set ℤ) :
    |probability_x (fun ω => ((X ω).val - A + Q * ((Y ω).val - B) : ℤ) ∈ S) -
      𝔼 a ∈ Finset.Icc (-M : ℤ) M, if a ∈ S then (1 : ℝ) else 0| ≤
      Q / (2 * A + 1 : ℕ) + k / (2 * B + 1 : ℕ) + (2 * A + 3 * Q + 1) / (M + 1) := by
  obtain ⟨E, Y', K, hu, -, -, h₃, -⟩ := two_level_modular_decomposition hk h
  have e := combined_modular_shift_averaging hu (loc_implies_indep_trivial hu.1) (-(A + Q * B) : ℤ) fun _ a => a ∈ S
  have hb := interval_expectation_approximation_bound (A := A) (f := fun a => if a ∈ S then (1 : ℝ) else 0)
    (NeZero.pos Q) h₁ h₂ (fun a => by split_ifs <;> norm_num) fun a => by split_ifs <;> norm_num
  rw [← Finset.expect_congr rfl fun a _ => show probability_x (fun _ => a ∈ S) = _ from by
    split_ifs with ha <;> simp [ha, prob_of_true, prob_of_false], ← e] at hb
  have := prob_coupling_symmetric (fun ω => ((X ω).val - A + Q * ((Y ω).val - B) : ℤ))
    (fun ω => (E ω).val + Q * (Y' ω).val + (-(A + Q * B) : ℤ)) (· ∈ S)
  rw [probability_congr (B := fun ω => ((X ω).val + Q * (Y ω).val : ℤ) ≠ (E ω).val + Q * (Y' ω).val)
    fun ω => not_congr ⟨fun e => by linear_combination e, fun e => by linear_combination e⟩] at this
  exact (abs_sub_le _ _ _).trans (add_le_add (this.trans h₃) hb)

theorem approximate_independent_modular_projection (hk : (2 * A + 1) / Q = k) (hm : m ≤ k) (h : proper_analytic_action_data (pair_height_add X Y)) :
    ∃ E : saturation_set → ZMod m, proper_analytic_action_data E ∧ Indep E (fun ω => ((X ω).val - A + Q * ((Y ω).val - B) : ℤ)) ∧
      probability_x (fun ω => E ω ≠ (((Y ω).val - B : ℤ) : ZMod m)) ≤
        m / k + k / (2 * B + 1 : ℕ) + 2 * (Q / (2 * A + 1 : ℕ) + k / (2 * B + 1 : ℕ)) := by
  obtain ⟨E₀, Y', K, -, hK, hi, h₁, h₂⟩ := two_level_modular_decomposition hk h
  obtain ⟨E₁, h_approx_condition, hi₁, h₃⟩ := basis_reindex_existence hm hK hi
  obtain ⟨hE, h_lt_length⟩ := hi₁.apply_equiv_x h_approx_condition fun p => Equiv.subLeft (((p.2.val : ℤ) - B : ℤ) : ZMod m)
  obtain ⟨E, h_k_exists_3, swap_bound, h₄⟩ := independent_swap_inequality
    (L := fun ω => ((X ω).val - A + Q * ((Y ω).val - B) : ℤ))
    (L' := fun ω => (E₀ ω).val + Q * (Y' ω).val + (-(A + Q * B) : ℤ))
    (V := fun ω => (((Y ω).val - B : ℤ) : ZMod m))
    (h.1.comp fun p : ZMod (2 * A + 1) × ZMod (2 * B + 1) =>
      ((p.1.val : ℤ) - A + Q * ((p.2.val : ℤ) - B)))
    ((pairwise_indep_proj_right h).1.comp fun y : ZMod (2 * B + 1) =>
      (((y.val : ℤ) - B : ℤ) : ZMod m)) hE
    (h_lt_length.mono (Z_independent_of_itself _) (measurable_function_is_renaming _
      fun p : ZMod Q × ZMod (2 * B + 1) => (p.1.val + Q * p.2.val + (-(A + Q * B)) : ℤ)))
  have h₅ := (measure_subadditivity_union (A := fun ω => Equiv.subLeft
    ((((pair_height_add E₀ Y' ω).2.val : ℤ) - B : ℤ) : ZMod m) (E₁ ω) ≠ (((Y ω).val - B : ℤ) : ZMod m))
    fun ω hB hC e => e (by
      rw [not_not] at hB hC; simp only [Equiv.subLeft_apply, hB, hC]
      push_cast; ring)).trans (add_le_add h₃ h₂)
  have hL := (probability_congr (A := fun ω => ((X ω).val - A + Q * ((Y ω).val - B) : ℤ) ≠
      (E₀ ω).val + Q * (Y' ω).val + (-(A + Q * B) : ℤ))
    (B := fun ω => ((X ω).val + Q * (Y ω).val : ℤ) ≠ (E₀ ω).val + Q * (Y' ω).val) fun ω =>
    not_congr ⟨fun e => by linear_combination e, fun e => by linear_combination e⟩).trans_le h₁
  exact ⟨E, h_k_exists_3, swap_bound, by linarith⟩

theorem exists_approximation_bound_modular_update_probability (h : proper_analytic_action_data (pair_height_add X Y)) (v : ℤ) : ∃ g : equiv_relabeling_as_monodromy_matrix,
    probability_x (fun ω => loc_action g (fun ω => (((X ω).val - A : ℤ), ((Y ω).val - B : ℤ))) ω ≠
      (((X ω).val - A + v * ((Y ω).val - B) : ℤ), ((Y ω).val - B : ℤ))) ≤
        |(v : ℝ)| * B / (2 * A + 1 : ℕ) := by
  obtain ⟨hX, hY, hi⟩ := indep_pair_iff_probabilistic_independence_bounds_3.1 h
  obtain ⟨hX', hi'⟩ := hi.apply_equiv_x hX fun y => Equiv.addRight (((v * ((y.val : ℤ) - B)) : ℤ) : ZMod _)
  have hu := indep_pair_iff_probabilistic_independence_bounds_3.2 ⟨hX', hY, hi'⟩
  obtain ⟨g, hg⟩ := conj' h.1 hu.1 (independent_implies h hu)
  refine ⟨g, (exceptional_set_degree_bound hX (V := fun ω => v * ((Y ω).val - B))
    (hi.mono (Z_independent_of_itself X) (measurable_function_is_renaming Y fun y => v * ((y.val : ℤ) - B))) fun ω => ?_).trans'
    (density_monotone_equidistribution_zeta_properties_3 fun ω hω e => hω ?_)⟩
  · have hy : ((Y ω).val : ℝ) ≤ 2 * B := by exact_mod_cast Nat.lt_succ_iff.1 (ZMod.val_lt (Y ω))
    push_cast; rw [abs_mul]
    exact mul_le_mul_of_nonneg_left (abs_le.2 ⟨by linarith [(Y ω).val.cast_nonneg (α := ℝ)],
      by linarith⟩) (abs_nonneg _)
  · obtain ⟨e₁, e₂⟩ := Prod.mk.inj (congrFun hg _)
    simp only [loc_action, Function.comp_apply] at e₁ e₂ ⊢; rw [e₁, e₂, Equiv.coe_addRight]
    exact Prod.ext (by linear_combination e) rfl

end ball_sup_bound_amplification

end entropy_decomposition_determinant.probabilistic_independence_bounds.modular_update_probability
