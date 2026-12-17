module
public import Proofs.injective_bool_fin_encoding
public import Proofs.embedding_function_extension

@[expose] public section

namespace entropy_decomposition_determinant.circuit_complexity_encoding.close_to_complement
open Finset sorting_network_permutation_bounds Classical
open cone_color_count (bool_vec)
open W (F)
open Comp (depends_on_single_coord)
open Fintype (card)
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
attribute [local instance] Val.multiplicative_map_preserves_nilpotent

variable {T η : ℕ} {ι hensel_lift_structure Kv : Type}

lemma card_eq_pow_two : card (linear_independence_degree_bound_pair_type T η) = 2 ^ T * 2 ^ η := by
  simp
lemma card_eq_two_pow_multilinear_valuation_construction : card (almost_complex_lattice_automorphic T η) = 2 * (2 ^ T * 2 ^ η) := by
  simp; ring

private lemma sum_inl_preserved {ι B : Type} {f : (ι → F) → F} (h : depends_on_single_coord f) : depends_on_single_coord fun y : ι ⊕ B → F => f fun i => y (.inl i) :=
  let ⟨i, φ, e⟩ := h; ⟨.inl i, φ, fun y => e _⟩
private lemma inr_constant {ι B : Type} (b : B) : depends_on_single_coord fun y : ι ⊕ B → F => y (.inr b) := ⟨.inr b, id, fun _ => rfl⟩
private lemma constant_map_is_linear {ι : Type} [Nonempty ι] (a : F) : depends_on_single_coord fun _ : ι → F => a :=
  ⟨Classical.arbitrary ι, fun _ => a, fun _ => rfl⟩

namespace main_structure_unitary_approximation_setup
variable (G : main_structure_unitary_approximation_setup T η) {m : (ι → F) → linear_independence_degree_bound_pair_type T η → bool_vec η}
lemma composition_preserves_measure_zero (hm : ∀ i t, depends_on_single_coord (m · i t)) (s i t) : depends_on_single_coord fun x => G.combined_selection s (m x) i t :=
  (hm i t).map (· + G.index_var s i.1 t)
lemma midpoint_preserves_property_conditional_midpoint_protocol [Nonempty ι] (hm : ∀ i t, depends_on_single_coord (m · i t)) (i t) : depends_on_single_coord fun x => G.mid (m x) i t := by
  simp only [mid_decomposition_formula]
  exact depends_on_single_coord.if_else_measurable (fun _ => hm i (G.φ t)) fun _ => ⟨Classical.arbitrary ι, fun _ => i.1 t, fun _ => rfl⟩

def iterate_R_ge_two (col : (linear_independence_degree_bound_pair_type T η → bool_vec T) → linear_independence_degree_bound_pair_type T η → bool_vec η) (s : Bool) : linear_independence_degree_bound_pair_type T η → bool_vec η :=
  cond s (col (G.mid (col Prod.fst))) (col Prod.fst)

lemma main_existence_with_adversary (hc : column_extraction_existence) (hensel_lift_structure : Type) [Fintype hensel_lift_structure] (hT : 5 ≤ T) (hη : η ≤ T) :
    ∃ m : (linear_independence_degree_bound_pair_type T η → Bool ⊕ hensel_lift_structure → F) → Bool → linear_independence_degree_bound_pair_type T η → bool_vec η, (∀ c, mf_truncation c → G.base_change_data c (m c)) ∧
    ∀ (ι : Type) (c : (ι → F) → linear_independence_degree_bound_pair_type T η → Bool ⊕ hensel_lift_structure → F) (o : (ι → F) → Bool → almost_complex_lattice_automorphic T η → Option (Bool × Fin η) → F),
      (∀ j t, depends_on_single_coord (c · j t)) → (∀ s p t, depends_on_single_coord (o · s p t)) →
      expressible_by_small_circuit (10 ^ 16 * (2 ^ T * 2 ^ η) * (card hensel_lift_structure + T) ^ 5) fun x => lift_equiv (o x = G.color_weight_function (c x) (m (c x)) ∧ mf_truncation (c x)) := by
  obtain ⟨col, hpc, hcol⟩ := column_existence_with_complexity_bound hc (linear_independence_degree_bound_pair_type T η) hensel_lift_structure (Fin T) (σ := 2 * T) (η := η)
    (by rw [card_eq_pow_two, two_mul, pow_add]; exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by norm_num) hη))
    (by omega)
  have h_theta_param : ∀ c, mf_truncation c → G.base_change_data c (G.iterate_R_ge_two (col c)) := by
    intro c boolean_component_weight
    have h0 : permutation_encoding_structure c Prod.fst (col c Prod.fst) :=
      (hcol c _ boolean_component_weight).2 Prod.snd fun i j _ _ h1 _ h2 => Prod.ext h1 h2
    refine ⟨fun s i a => ?_, fun s => ?_⟩ <;> cases s
    · exact (hcol c _ boolean_component_weight).1 i a
    · exact (hcol c _ boolean_component_weight).1 i a
    · exact h0
    · exact (hcol c _ boolean_component_weight).2 _ (G.mid_preserves_independence_conditional_midpoint_protocol_3 h0)
  refine ⟨fun c => G.iterate_R_ge_two (col c), h_theta_param, ?_⟩
  intro ι c o nonvanishing_persists_on_closed_ball_valuation_transfer_conjugation jet_implies
  have : Nonempty ι := let ⟨i, _⟩ := nonvanishing_persists_on_closed_ball_valuation_transfer_conjugation 0 (.inl true); ⟨i⟩
  let f : (ι → F) → Option Bool × linear_independence_degree_bound_pair_type T η × Fin η → F := fun x b =>
    b.1.elim (lead (c x) (G.combined_selection true (G.iterate_R_ge_two (col (c x)) true)) b.2.1 b.2.2) fun s => G.iterate_R_ge_two (col (c x)) s b.2.1 b.2.2
  have hc' : ∀ j t, depends_on_single_coord fun y : ι ⊕ (Option Bool × linear_independence_degree_bound_pair_type T η × Fin η) → F => c (fun i => y (.inl i)) j t :=
    fun j t => sum_inl_preserved (nonvanishing_persists_on_closed_ball_valuation_transfer_conjugation j t)
  have hm : ∀ s i t, depends_on_single_coord fun y : ι ⊕ (Option Bool × linear_independence_degree_bound_pair_type T η × Fin η) → F => y (.inr (some s, i, t)) :=
    fun s i t => inr_constant _
  have hsrc : ∀ s j t, depends_on_single_coord fun y : ι ⊕ (Option Bool × linear_independence_degree_bound_pair_type T η × Fin η) → F =>
      G.conditional_mid (fun s i t => y (.inr (some s, i, t))) s j t := by
    intro s j t; cases s
    · exact constant_map_is_linear _
    · exact G.midpoint_preserves_property_conditional_midpoint_protocol (m := fun (y : ι ⊕ (Option Bool × linear_independence_degree_bound_pair_type T η × Fin η) → F) i t => y (.inr (some false, i, t))) (hm false) j t
  have depends_on_single_coord_2 : ∀ s i t, depends_on_single_coord fun y : ι ⊕ (Option Bool × linear_independence_degree_bound_pair_type T η × Fin η) → F =>
      G.combined_selection s (fun i t => y (.inr (some s, i, t))) i t :=
    fun s => G.composition_preserves_measure_zero (m := fun (y : ι ⊕ (Option Bool × linear_independence_degree_bound_pair_type T η × Fin η) → F) i t => y (.inr (some s, i, t))) (hm s) s
  have H1 := universal_quantifier_measure_bound (ι := (ι ⊕ (Option Bool × linear_independence_degree_bound_pair_type T η × Fin η))) (J := Bool) fun s => hpc (ι ⊕ (Option Bool × linear_independence_degree_bound_pair_type T η × Fin η)) (fun y => c fun i => y (.inl i))
    (fun y => G.conditional_mid (fun s i t => y (.inr (some s, i, t))) s) (fun y i t => y (.inr (some s, i, t)))
    hc' (hsrc s) (hm s)
  have H2 := lead_predicate_complexity_bound (ι := (ι ⊕ (Option Bool × linear_independence_degree_bound_pair_type T η × Fin η))) (M := 3 * (2 ^ T * 2 ^ η)) (k := 2 * T + 2) (b := 10 * (card hensel_lift_structure + T))
    (c := fun y => c fun i => y (.inl i)) (scaled_ker_projection := fun y => G.combined_selection true fun i t => y (.inr (some true, i, t)))
    (w := fun y i t => y (.inr (none, i, t))) hc' (depends_on_single_coord_2 true) (fun i t => inr_constant _)
    (by rw [card_eq_pow_two]; exact Nat.le_mul_of_pos_left _ (by norm_num))
    (by rw [pow_add, two_mul, pow_add]; nlinarith [Nat.pow_le_pow_right (n := 2) (by norm_num) hη, Nat.one_le_two_pow (n := T)])
    (by simp only [Fintype.card_fin]; omega)
  have ideal_generation_bounds := universal_quantifier_measure_bound (ι := (ι ⊕ (Option Bool × linear_independence_degree_bound_pair_type T η × Fin η))) (J := Bool) fun s => oracle_computation_complexity_bound (ι := (ι ⊕ (Option Bool × linear_independence_degree_bound_pair_type T η × Fin η))) (M := 3 * (2 ^ T * 2 ^ η)) (k := 2 * T + 2)
    (b := 10 * (card hensel_lift_structure + T)) (act := fun y i => c (fun i => y (.inl i)) i (.inl true))
    (ν := fun y => G.build_triple (c fun i => y (.inl i)) (fun s i t => y (.inr (some s, i, t))) s)
    (val := fun y i => conditional_vector_select (cond s (G.combined_selection false (fun i t => y (.inr (some false, i, t))) i) i.2)
      fun t => y (.inr (none, i, t)))
    triple_to_sum_injection (out := fun y => o (fun i => y (.inl i)) s) (fun i => hc' i _)
    (fun i => encoded_tuple_preserves_complexity (hsrc s i) (hc' i _) (depends_on_single_coord_2 s i))
    (fun i r => pairing_preserves_complexity (fun t => by cases s; exacts [constant_map_is_linear _, depends_on_single_coord_2 false i t]) (fun t => inr_constant _) r)
    (fun p t => sum_inl_preserved (jet_implies s p t)) (le_of_eq (by rw [card_eq_pow_two, card_eq_two_pow_multilinear_valuation_construction]; ring))
    (by rw [pow_add, two_mul, pow_add]; nlinarith [Nat.pow_le_pow_right (n := 2) (by norm_num) hη, Nat.one_le_two_pow (n := T)])
    (by simp only [Fintype.card_sum, Fintype.card_prod, Fintype.card_fin, Fintype.card_unit, Fintype.card_bool]; omega)
  have H := sum_elimination_measure (q := fun x => o x = G.color_weight_function (c x) (G.iterate_R_ge_two (col (c x))) ∧ mf_truncation (c x)) (H1.tower_le_prod (H2.tower_le_prod ideal_generation_bounds)) f ?_
  · refine H.mono ?_ fun _ => rfl
    simp only [Fintype.card_bool, Fintype.card_prod, Fintype.card_option, Fintype.card_fin, Fintype.card_fun,
      ZMod.card]
    have hu : card hensel_lift_structure + T + 2 * T + 1 ≤ 4 * (card hensel_lift_structure + T) := by omega
    have h5 : (card hensel_lift_structure + T + 2 * T + 1) ^ 5 ≤ 4 ^ 5 * (card hensel_lift_structure + T) ^ 5 := by
      rw [← mul_pow]; exact Nat.pow_le_pow_left hu 5
    have h3 : (card hensel_lift_structure + T) ^ 3 ≤ (card hensel_lift_structure + T) ^ 5 := Nat.pow_le_pow_right (by omega) (by omega)
    have h1 : η ≤ (card hensel_lift_structure + T) ^ 5 :=
      hη.trans ((by omega : T ≤ card hensel_lift_structure + T).trans (Nat.le_self_pow (by norm_num) _))
    rw [mul_pow]
    have ackermann_bound_by_A := Nat.mul_le_mul_left (2 ^ T * 2 ^ η) h5
    have a3 := Nat.mul_le_mul_left (2 ^ T * 2 ^ η) h3
    have a1 := Nat.mul_le_mul_left (2 ^ T * 2 ^ η) h1
    generalize 2 ^ T * 2 ^ η = N at ackermann_bound_by_A a3 a1 ⊢
    generalize (card hensel_lift_structure + T + 2 * T + 1) ^ 5 = Z at ackermann_bound_by_A ⊢
    generalize (card hensel_lift_structure + T) ^ 5 = X at ackermann_bound_by_A a3 a1 ⊢
    generalize (card hensel_lift_structure + T) ^ 3 = Y at a3 ⊢
    nlinarith [Nat.zero_le (N * X)]
  intro x b
  constructor
  · rintro ⟨hcs, h_log_nonneg_24, eval2_homogeneous_scaling_compatible_embedding_lifting⟩
    obtain ⟨hw, boolean_component_weight⟩ := lead_predicate_equivalence.1 h_log_nonneg_24
    have e0 : (fun i t => b (some false, i, t)) = col (c x) Prod.fst := hcs false
    have e1 : (fun i t => b (some true, i, t)) = col (c x) (G.mid fun i t => b (some false, i, t)) := hcs true
    have ht : (fun i t => b (some true, i, t)) = G.iterate_R_ge_two (col (c x)) true := by rw [e1, e0]; rfl
    have hmp : ∀ s i t, b (some s, i, t) = G.iterate_R_ge_two (col (c x)) s i t := by
      intro s i t; cases s
      · exact congrFun (congrFun e0 i) t
      · exact congrFun (congrFun ht i) t
    have hw' : (fun i t => b (none, i, t)) = lead (c x) (G.combined_selection true (G.iterate_R_ge_two (col (c x)) true)) := by
      rw [← ht]; exact hw
    have hwp : ∀ i t, b (none, i, t) = lead (c x) (G.combined_selection true (G.iterate_R_ge_two (col (c x)) true)) i t :=
      fun i t => congrFun (congrFun hw' i) t
    refine ⟨funext fun ⟨o', i, t⟩ => ?_, funext fun s => ?_, boolean_component_weight⟩
    · cases o' <;> simp only [f, Option.elim, hmp, hwp]
    · have hs := eval2_homogeneous_scaling_compatible_embedding_lifting s
      simp only [Sum.elim_inl, Sum.elim_inr, hmp, hwp] at hs
      exact (oracle_equivalence_characterization encoding_function_injective fun i j a a' e => (h_theta_param _ boolean_component_weight).step_injective s i j a a' e).1 hs
  · rintro ⟨rfl, ho, boolean_component_weight⟩
    refine ⟨fun s => by cases s <;> rfl, lead_predicate_equivalence.2 ⟨rfl, boolean_component_weight⟩, fun s => ?_⟩
    refine (oracle_equivalence_characterization encoding_function_injective fun i j a a' e => (h_theta_param _ boolean_component_weight).step_injective s i j a a' e).2 ?_
    change o x s = _
    rw [ho]
    rfl
