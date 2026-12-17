module
public import Proofs.cocore_extension_characterization
public import Proofs.circuit_complexity_encoding_8

@[expose] public section

namespace entropy_decomposition_determinant.circuit_complexity_encoding.multilinear_valuation_construction
open Finset sorting_network_permutation_bounds Classical
open cone_color_count (bool_vec)
open W (F)
open Comp (depends_on_single_coord)
open Fintype (card)
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
attribute [local instance] Val.sub_base_case

variable {ι I J S N T V R kappa_abs_sum coproduct_type rule_kernel_hilbert_nullstellensatz_core : Type}

def branching_selector (fa first_coord_increases : N → F) (tg : N → T → F) (embed_fin_d_to_V : N → V → F) (p : N × ((Bool ⊕ T) ⊕ V)) : F :=
  p.2.elim (Sum.elim (fun b => cond b (fa p.1) (first_coord_increases p.1)) (tg p.1)) (embed_fin_d_to_V p.1)
lemma commuting_identity (fa first_coord_increases : N → F) (tg : N → T → F) (embed_fin_d_to_V : N → V → F) :
    well_typed_assignment (branching_selector fa first_coord_increases tg embed_fin_d_to_V) = of_submodule (pair_collision_property (fun n => fa n = 1) first_coord_increases tg embed_fin_d_to_V) := by
  exact prob_eq_filter_card_div_total _
lemma multilinear_composition_preserves_complexity {fa first_coord_increases : (ι → F) → N → F} {tg : (ι → F) → N → T → F} {embed_fin_d_to_V : (ι → F) → N → V → F}
    (h1 : ∀ n, depends_on_single_coord (fa · n)) (h2 : ∀ n, depends_on_single_coord (first_coord_increases · n)) (h3 : ∀ n k, depends_on_single_coord (tg · n k)) (h4 : ∀ n k, depends_on_single_coord (embed_fin_d_to_V · n k)) (p) :
    depends_on_single_coord fun x => branching_selector (fa x) (first_coord_increases x) (tg x) (embed_fin_d_to_V x) p := by
  obtain ⟨n, ((_ | _) | k) | k⟩ := p
  exacts [h2 n, h1 n, h3 n k, h4 n k]

variable [Fintype I] [Fintype J] [Fintype S] [Fintype N] [Fintype T] [Fintype V] [Fintype R] [Fintype kappa_abs_sum] [Fintype coproduct_type]
  [Fintype rule_kernel_hilbert_nullstellensatz_core] {M k b : ℕ}

lemma bounded_composition_complexity_bound {fa first_coord_increases : (ι → F) → N → F} {tg : (ι → F) → N → T → F} {embed_fin_d_to_V : (ι → F) → N → V → F}
    (h1 : ∀ n, depends_on_single_coord (fa · n)) (h2 : ∀ n, depends_on_single_coord (first_coord_increases · n)) (h3 : ∀ n k, depends_on_single_coord (tg · n k)) (h4 : ∀ n k, depends_on_single_coord (embed_fin_d_to_V · n k))
    (hN : card N ≤ M) (hM : M ≤ 2 ^ k) (hb : card T + card V + 2 * k + 4 ≤ b) :
    expressible_by_small_circuit (1002 * (M * b ^ 3)) fun x => of_submodule (pair_collision_property (fun n => fa x n = 1) (first_coord_increases x) (tg x) (embed_fin_d_to_V x)) := by
  have hk : (k + 1) ^ 2 ≤ b ^ 2 := Nat.pow_le_pow_left (by omega) 2
  have hs : M * b * (k + 1) ^ 2 ≤ M * b ^ 3 :=
    calc M * b * (k + 1) ^ 2 ≤ M * b * b ^ 2 := Nat.mul_le_mul_left _ hk
      _ = M * b ^ 3 := by ring
  exact ((complexity_bound_N_b (J := N) (coproduct_type := T) (Kv := V) hN hM hb).comp (g := fun x => branching_selector (fa x) (first_coord_increases x) (tg x) (embed_fin_d_to_V x))
    (multilinear_composition_preserves_complexity h1 h2 h3 h4)).mono (Nat.mul_le_mul_left 1002 hs) fun x => commuting_identity _ _ _ _

lemma T_le_T_cubed (h1 : card N ≤ M) {a : ℕ} (h : a ≤ b) : card N * a ≤ M * b ^ 3 := by
  exact Nat.mul_le_mul h1 (h.trans (Nat.le_self_pow (by norm_num) b))

private lemma constant_map_is_linear [Nonempty ι] (a : F) : depends_on_single_coord fun _ : ι → F => a :=
  ⟨Classical.arbitrary ι, fun _ => a, fun _ => rfl⟩

def option_eval_multilinear_valuation_construction (v : R → F) (o : Option R) : F := o.elim 1 v

def assignment_consistency (act : I → F) (ν : I → S) (val : I → R → F) (nm : S → kappa_abs_sum → F) (out : S → Option R → F) : Prop :=
  pair_collision_property (fun n => Sum.elim act (fun s => out s none) n = 1) (Sum.elim (fun _ => 0) fun _ => 1)
    (Sum.elim (fun i => nm (ν i)) nm) (Sum.elim val fun s r => out s (some r)) ∧
  ∀ s r, out s none ≠ 1 → out s (some r) = 0

lemma oracle_equivalence_characterization {act : I → F} {ν : I → S} {val : I → R → F} {nm : S → kappa_abs_sum → F} {out : S → Option R → F}
    (hn : nm.Injective) (hν : ∀ i j, act i = 1 → act j = 1 → ν i = ν j → i = j) :
    assignment_consistency act ν val nm out ↔ out = cyclic_permutation (act · = 1) ν fun i => option_eval_multilinear_valuation_construction (val i) := by
  have key : (∀ s, out s none = 1 ↔ ∃ i, act i = 1 ∧ ν i = s) →
      (assignment_consistency act ν val nm out ↔ out = cyclic_permutation (act · = 1) ν fun i => option_eval_multilinear_valuation_construction (val i)) := by
    intro hb
    have hp := sum_construction_cocore_extend_iff (ac := fun i => act i = 1) (G := Unit) (fun _ => ()) id ν (fa := fun _ => act)
      (fb := fun _ s => out s none) (ta := fun _ i => nm (ν i)) (tb := fun _ => nm) (va := fun _ => val)
      (vb := fun _ s r => out s (some r)) (fun _ n => by simp) (fun _ s => by simpa using hb s) (fun _ _ => rfl)
      (fun i j hi hj _ e => hν i j hi hj (hn e))
    rw [extend_characterization hν]
    constructor
    · rintro ⟨hP, one_point_weighted_sum_probabilistic_independence_bounds⟩
      have h := hp.1 fun _ => hP
      refine ⟨fun i hi => funext fun o => ?_, fun s hs => funext fun o => ?_⟩
      · cases o with
        | none => exact (hb _).2 ⟨i, hi, rfl⟩
        | some r => exact (congrFun (h i hi) r).symm
      · have h1 : out s none ≠ 1 := fun e => hs ((hb s).1 e)
        cases o with
        | none => exact (binary_field_element_circuit_complexity_encoding_3 _).resolve_right h1
        | some r => exact one_point_weighted_sum_probabilistic_independence_bounds s r h1
    · rintro ⟨h1, h2⟩
      refine ⟨hp.2 (fun i hi => funext fun r => (congrFun (h1 i hi) (some r)).symm) (), fun s r hs => ?_⟩
      exact congrFun (h2 s fun ⟨i, hi, e⟩ => hs ((hb s).2 ⟨i, hi, e⟩)) (some r)
  constructor
  · intro h
    refine (key fun s => ?_).1 h
    obtain ⟨hP, -⟩ := h
    constructor
    · intro hs
      obtain ⟨j, hj, ht, hr, -, -⟩ := hP (.inr s) hs
      rcases j with i | s'
      · exact ⟨i, hj, hn ht.symm⟩
      · exact absurd rfl hr
    · rintro ⟨i, hi, rfl⟩
      obtain ⟨j, hj, ht, hr, -, -⟩ := hP (.inl i) hi
      rcases j with i' | s'
      · exact absurd rfl hr
      · obtain rfl : s' = ν i := hn ht.symm
        exact hj
  · intro h
    refine (key fun s => ?_).2 h
    rw [h]
    exact extend_scalar_apply (ac := fun i => act i = 1) (v := fun i => option_eval_multilinear_valuation_construction (val i)) (fun _ => rfl) s

lemma oracle_computation_complexity_bound [Nonempty ι] {act : (ι → F) → I → F} {ν : (ι → F) → I → S} {val : (ι → F) → I → R → F}
    (nm : S → kappa_abs_sum → F) {out : (ι → F) → S → Option R → F} (h1 : ∀ i, depends_on_single_coord (act · i))
    (h2 : ∀ i t, depends_on_single_coord fun x => nm (ν x i) t) (h3 : ∀ i r, depends_on_single_coord (val · i r)) (h4 : ∀ s o, depends_on_single_coord (out · s o))
    (hN : card I + card S ≤ M) (hM : M ≤ 2 ^ k) (hb : card kappa_abs_sum + card R + 2 * k + 4 ≤ b) :
    expressible_by_small_circuit (1003 * (M * b ^ 3)) fun x => of_submodule (assignment_consistency (act x) (ν x) (val x) nm (out x)) := by
  have hP := bounded_composition_complexity_bound (N := I ⊕ S) (T := kappa_abs_sum) (V := R) (M := M) (k := k) (b := b)
    (fa := fun x => Sum.elim (act x) fun s => out x s none) (first_coord_increases := fun _ => Sum.elim (fun _ => 0) fun _ => 1)
    (tg := fun x => Sum.elim (fun i => nm (ν x i)) nm) (embed_fin_d_to_V := fun x => Sum.elim (val x) fun s r => out x s (some r))
    (by rintro (i | s); exacts [h1 i, h4 s none]) (by rintro (i | s); exacts [constant_map_is_linear _, constant_map_is_linear _])
    (by rintro (i | s) t; exacts [h2 i t, constant_map_is_linear _]) (by rintro (i | s) r; exacts [h3 i r, h4 s (some r)])
    (by rw [Fintype.card_sum]; exact hN) hM hb
  have one_point_weighted_sum_probabilistic_independence_bounds : expressible_by_small_circuit (card S * (card R * 1)) fun x => of_submodule (∀ s r, out x s none ≠ 1 → out x s (some r) = 0) :=
    universal_quantifier_measure_bound fun s => universal_quantifier_measure_bound fun r => measurable_ternary_op (h4 s none) (h4 s (some r)) (h4 s none) fun a v _ => a ≠ 1 → v = 0
  have hc := T_le_T_cubed (N := S) (M := M) (b := b) (a := card R) (by omega) (by omega)
  exact (conjunction_measure_additive hP one_point_weighted_sum_probabilistic_independence_bounds).mono (by nlinarith) fun x => rfl

def lead_condition (c : J → Bool ⊕ coproduct_type → F) (approximation_step_frobenius_approximation_convergence w : J → rule_kernel_hilbert_nullstellensatz_core → F) : Prop :=
  pair_collision_property (group_action_on_matroid c) (non_pivot_value c) (fun j k => c j (.inr k)) w ∧
    ∀ j t, (¬ group_action_on_matroid c j → w j t = 0) ∧ (group_action_on_matroid c j → (non_pivot_value c j = 0 → w j t = approximation_step_frobenius_approximation_convergence j t))

lemma lead_predicate_equivalence {c : J → Bool ⊕ coproduct_type → F} {approximation_step_frobenius_approximation_convergence w : J → rule_kernel_hilbert_nullstellensatz_core → F} : lead_condition c approximation_step_frobenius_approximation_convergence w ↔ w = lead c approximation_step_frobenius_approximation_convergence ∧ mf_truncation c := by
  rw [lead_condition, cocore_pair_extend_iff]
  constructor
  · rintro ⟨⟨boolean_component_weight, hm⟩, h⟩
    refine ⟨funext fun j => funext fun t => ?_, boolean_component_weight⟩
    by_cases a : group_action_on_matroid c j
    · rw [lead, ite_eq_left a]
      have e : w j = w (component_map c j) := by
        rcases alt_pair_dichotomy (c := c) j with e | e <;> rw [e]
        exact hm j a
      rw [e]
      exact (h _ t).2 (alt_pair_preserves_domain boolean_component_weight a) (alt_pair_cocore_vanishes boolean_component_weight a)
    · rw [lead, ite_eq_right a]
      exact (h j t).1 a
  · rintro ⟨rfl, boolean_component_weight⟩
    refine ⟨⟨boolean_component_weight, fun i a => ?_⟩, fun j t => ⟨fun a => ?_, fun a r => ?_⟩⟩
    · rw [lead, lead, ite_eq_left a, ite_eq_left (pair_preserves_pivot boolean_component_weight a), alt_pair_of_involution_eq boolean_component_weight a]
    · rw [lead, ite_eq_right a]
      rfl
    · rw [lead, ite_eq_left a, component_map, ite_eq_left r]

lemma lead_predicate_complexity_bound {c : (ι → F) → J → Bool ⊕ coproduct_type → F} {approximation_step_frobenius_approximation_convergence w : (ι → F) → J → rule_kernel_hilbert_nullstellensatz_core → F} (h1 : ∀ j t, depends_on_single_coord (c · j t))
    (h2 : ∀ j t, depends_on_single_coord (approximation_step_frobenius_approximation_convergence · j t)) (h3 : ∀ j t, depends_on_single_coord (w · j t)) (hN : card J ≤ M) (hM : M ≤ 2 ^ k)
    (hb : card coproduct_type + card rule_kernel_hilbert_nullstellensatz_core + 2 * k + 4 ≤ b) :
    expressible_by_small_circuit (1131 * (M * b ^ 3)) fun x => of_submodule (lead_condition (c x) (approximation_step_frobenius_approximation_convergence x) (w x)) := by
  have hP := bounded_composition_complexity_bound (N := J) (T := coproduct_type) (V := rule_kernel_hilbert_nullstellensatz_core) (M := M) (k := k) (b := b) (fa := fun x j => c x j (.inl true))
    (first_coord_increases := fun x j => c x j (.inl false)) (tg := fun x j t => c x j (.inr t)) (embed_fin_d_to_V := w) (fun j => h1 j _)
    (fun j => h1 j _) (fun j t => h1 j _) (fun j t => h3 j t) hN hM hb
  have one_point_weighted_sum_probabilistic_independence_bounds : expressible_by_small_circuit (card J * (card rule_kernel_hilbert_nullstellensatz_core * 128)) fun x => of_submodule (∀ j t, (¬group_action_on_matroid (c x) j → w x j t = 0) ∧
      (group_action_on_matroid (c x) j → (non_pivot_value (c x) j = 0 → w x j t = approximation_step_frobenius_approximation_convergence x j t))) :=
    universal_quantifier_measure_bound fun j => universal_quantifier_measure_bound fun t => four_argument_predicate_bound (h1 j (.inl true)) (h1 j (.inl false)) (h3 j t) (h2 j t)
      fun a r v l => (¬a = 1 → v = 0) ∧ (a = 1 → (r = 0 → v = l))
  have hc := T_le_T_cubed (N := J) (M := M) (b := b) (a := card rule_kernel_hilbert_nullstellensatz_core) hN (by omega)
  exact (conjunction_measure_additive hP one_point_weighted_sum_probabilistic_independence_bounds).mono (by nlinarith) fun x => rfl

def column_extraction_existence : Prop := ∀ (J coproduct_type Kg : Type) [Fintype J] [Fintype coproduct_type] [Fintype Kg] (σ η : ℕ), card J ≤ 2 ^ σ → η ≤ σ →
    ∃ col : (J × ((Bool ⊕ coproduct_type) ⊕ Kg) → F) → J × Fin η → F,
      expressible_with_equality_constraint (10 ^ 12 * card J * (card coproduct_type + card Kg + σ + 1) ^ 5) col ∧ ∀ c, mf_truncation (fun j k => c (j, .inl k)) →
        (∀ i j, compatible_pair_circuit_complexity_encoding (fun j k => c (j, .inl k)) i j → ∀ t, col c (i, t) = col c (j, t)) ∧
        ∀ (γ : Kg → F) (m : Fin η → F) (ρ : F),
          2 ^ η * #{j | (c (j, .inl (.inl true)) = 1 ∧ c (j, .inl (.inl false)) = ρ ∧ ∀ t, c (j, .inr t) = γ t) ∧
            ∀ t, col c (j, t) = m t} <
          #{j | c (j, .inl (.inl true)) = 1 ∧ c (j, .inl (.inl false)) = ρ ∧ ∀ t, c (j, .inr t) = γ t} + 2 ^ η

def permutation_encoding_structure {A B : Type} (c : J → Bool ⊕ coproduct_type → F) (γ : J → A) (nm : J → B) : Prop :=
  ∀ i j, group_action_on_matroid c i → group_action_on_matroid c j → γ i = γ j → non_pivot_value c i = non_pivot_value c j → nm i = nm j → i = j

lemma small_set_injectivity_implies_singleton {η : ℕ} {A B : Finset J} (nm : J → bool_vec η) (h : 2 ^ η * #A < #B + 2 ^ η)
    (hn : ∀ i ∈ B, ∀ j ∈ B, nm i = nm j → i = j) {i j : J} (hi : i ∈ A) (hj : j ∈ A) : i = j := by
  have hB : #B ≤ 2 ^ η := by
    have h' := Finset.card_le_card_of_injOn nm (t := Finset.univ) (by intro a _; simp)
      fun a ha b hb e => hn a ha b hb e
    simpa [Fintype.card_fun, ZMod.card] using h'
  have hA : #A ≤ 1 := by
    by_contra hc
    have : 2 ^ η * 2 ≤ 2 ^ η * #A := Nat.mul_le_mul_left _ (by omega)
    linarith
  exact Finset.card_le_one.1 hA i hi j hj

private def sum_elim_pair_selector {Kg : Type} (c : J → Bool ⊕ coproduct_type → F) (γ : J → Kg → F) (p : J × ((Bool ⊕ coproduct_type) ⊕ Kg)) : F :=
  Sum.elim (c p.1) (γ p.1) p.2

lemma column_existence_with_complexity_bound (hc : column_extraction_existence) (J coproduct_type Kg : Type) [Fintype J] [Fintype coproduct_type] [Fintype Kg] {σ η : ℕ}
    (left_kernel_of_one_minus_eps : card J ≤ 2 ^ σ) (hη : η ≤ σ) : ∃ col : (J → Bool ⊕ coproduct_type → F) → (J → Kg → F) → J → bool_vec η,
      (∀ (ι : Type) (c : (ι → F) → J → Bool ⊕ coproduct_type → F) (γ : (ι → F) → J → Kg → F) (o : (ι → F) → J → bool_vec η),
        (∀ j t, depends_on_single_coord (c · j t)) → (∀ j t, depends_on_single_coord (γ · j t)) → (∀ j t, depends_on_single_coord (o · j t)) →
        expressible_by_small_circuit (10 ^ 12 * card J * (card coproduct_type + card Kg + σ + 1) ^ 5) fun x => of_submodule (o x = col (c x) (γ x))) ∧
      ∀ c γ, mf_truncation c → (∀ i, group_action_on_matroid c i → col c γ (pair_index_multilinear_valuation_construction c i) = col c γ i) ∧
        ∀ nm : J → bool_vec η, permutation_encoding_structure c γ nm → permutation_encoding_structure c γ (col c γ) := by
  obtain ⟨C, hF, hC⟩ := hc J coproduct_type Kg σ η left_kernel_of_one_minus_eps hη
  refine ⟨fun c γ j t => C (sum_elim_pair_selector c γ) (j, t), ?_, ?_⟩
  · intro ι c γ o h1 h2 h3
    unfold expressible_with_equality_constraint at hF
    refine (expressible_by_small_circuit.comp hF (g := fun x => Sum.elim (sum_elim_pair_selector (c x) (γ x)) fun p => o x p.1 p.2) ?_).mono le_rfl fun x =>
      congrArg of_submodule (propext ⟨fun h => funext fun j => funext fun t => congrFun h (j, t),
        fun h => funext fun p => congrFun (congrFun h p.1) p.2⟩)
    rintro (⟨j, k | k⟩ | ⟨j, t⟩)
    exacts [h1 j k, h2 j k, h3 j t]
  · intro c γ boolean_component_weight
    obtain ⟨hm, hk⟩ := hC (sum_elim_pair_selector c γ) boolean_component_weight
    refine ⟨fun i a => funext fun t => (hm i (pair_index_multilinear_valuation_construction c i) (pairing_preserves_membership boolean_component_weight a) t).symm, fun nm hn i j independent_x transition_matrix_e7_padic_matrix_and_dense_action hg hr hcol => ?_⟩
    refine small_set_injectivity_implies_singleton nm (hk (γ i) (fun t => C (sum_elim_pair_selector c γ) (i, t)) (non_pivot_value c i)) ?_
      (Finset.mem_filter.2 ⟨Finset.mem_univ _, ⟨independent_x, rfl, fun t => rfl⟩, fun t => rfl⟩)
      (Finset.mem_filter.2 ⟨Finset.mem_univ _, ⟨transition_matrix_e7_padic_matrix_and_dense_action, hr.symm, fun t => congrFun hg.symm t⟩, fun t => congrFun hcol.symm t⟩)
    intro a ha b hb e
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ha hb
    exact hn a b ha.1 hb.1 (funext fun t => (ha.2.2 t).trans (hb.2.2 t).symm) (ha.2.1.trans hb.2.1.symm) e

def triple_to_sum_injection {a η : ℕ} (s : bool_vec a × F × bool_vec η) : Fin a ⊕ Unit ⊕ Fin η → F :=
  Sum.elim s.1 (Sum.elim (fun _ => s.2.1) s.2.2)
lemma encoding_function_injective {a η : ℕ} : Function.Injective (triple_to_sum_injection (a := a) (η := η)) := by
  rintro ⟨g, r, m⟩ ⟨g', r', m'⟩ e
  have h1 : g = g' := funext fun t => congrFun e (.inl t)
  have h2 : r = r' := congrFun e (.inr (.inl ()))
  have h3 : m = m' := funext fun t => congrFun e (.inr (.inr t))
  subst h1 h2 h3
  rfl
lemma encoded_tuple_preserves_complexity {a η : ℕ} {g : (ι → F) → bool_vec a} {r : (ι → F) → F} {m : (ι → F) → bool_vec η} (hg : ∀ t, depends_on_single_coord (g · t))
    (hr : depends_on_single_coord r) (hm : ∀ t, depends_on_single_coord (m · t)) (t) : depends_on_single_coord fun x => triple_to_sum_injection (g x, r x, m x) t := by
  rcases t with t | u | t
  exacts [hg t, hr, hm t]

def conditional_vector_select {η : ℕ} (nm w : bool_vec η) (r : Bool × Fin η) : F := cond r.1 (w r.2) (nm r.2)
lemma pairing_preserves_complexity {η : ℕ} {nm w : (ι → F) → bool_vec η} (hn : ∀ t, depends_on_single_coord (nm · t)) (hw : ∀ t, depends_on_single_coord (w · t)) (r) :
    depends_on_single_coord fun x => conditional_vector_select (nm x) (w x) r := by
  obtain ⟨_ | _, t⟩ := r
  exacts [hn t, hw t]

end
end entropy_decomposition_determinant.circuit_complexity_encoding.multilinear_valuation_construction
