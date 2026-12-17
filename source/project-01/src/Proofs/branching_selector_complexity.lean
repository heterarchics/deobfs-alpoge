module

public import Proofs.fiberwise_extension_pivot
public import Proofs.sign_involution_complexity

@[expose] public section

namespace entropy_decomposition_determinant.decomposition_data_ball_containment_transcendence.close_to_complement
open Finset sorting_network_permutation_bounds Classical
open cone_color_count (bool_vec)
open W (F)
open Comp (depends_on_single_coord)
open Fintype (card)
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
attribute [local instance] Val.nil_list

variable {ι I J S N T V R kappa_abs_sum coproduct_type rule_kernel_hilbert_nullstellensatz_core : Type}

def branching_selector (fa hermitian_ratio : N → F) (tg : N → T → F) (family_restrict_to_inl : N → V → F) (p : N × ((Bool ⊕ T) ⊕ V)) : F :=
  p.2.elim (Sum.elim (fun b => cond b (fa p.1) (hermitian_ratio p.1)) (tg p.1)) (family_restrict_to_inl p.1)
lemma selector_composition_identity (fa hermitian_ratio : N → F) (tg : N → T → F) (family_restrict_to_inl : N → V → F) :
    homogeneous_prime_annihilator (branching_selector fa hermitian_ratio tg family_restrict_to_inl) = is_unit_of_is_unit_submodule (pair_collision_property (fun n => fa n = 1) hermitian_ratio tg family_restrict_to_inl) := indicator_eq_sum _
lemma selector_preserves_degree_bound {fa hermitian_ratio : (ι → F) → N → F} {tg : (ι → F) → N → T → F} {family_restrict_to_inl : (ι → F) → N → V → F}
    (h1 : ∀ n, depends_on_single_coord (fa · n)) (h2 : ∀ n, depends_on_single_coord (hermitian_ratio · n)) (h3 : ∀ n k, depends_on_single_coord (tg · n k)) (h4 : ∀ n k, depends_on_single_coord (family_restrict_to_inl · n k)) (p) :
    depends_on_single_coord fun x => branching_selector (fa x) (hermitian_ratio x) (tg x) (family_restrict_to_inl x) p := by
  rcases p with ⟨n, ((_ | _) | k) | k⟩
  exacts [h2 n, h1 n, h3 n k, h4 n k]

variable [Fintype I] [Fintype J] [Fintype S] [Fintype N] [Fintype T] [Fintype V] [Fintype R] [Fintype kappa_abs_sum] [Fintype coproduct_type]
  [Fintype rule_kernel_hilbert_nullstellensatz_core] {M k b : ℕ}

lemma selector_complexity_bound {fa hermitian_ratio : (ι → F) → N → F} {tg : (ι → F) → N → T → F} {family_restrict_to_inl : (ι → F) → N → V → F}
    (h1 : ∀ n, depends_on_single_coord (fa · n)) (h2 : ∀ n, depends_on_single_coord (hermitian_ratio · n)) (h3 : ∀ n k, depends_on_single_coord (tg · n k)) (h4 : ∀ n k, depends_on_single_coord (family_restrict_to_inl · n k))
    (hN : card N ≤ M) (hM : M ≤ 2 ^ k) (hb : card T + card V + 2 * k + 4 ≤ b) :
    is_pi_partial_homeomorph (1002 * (M * b ^ 3)) fun x => is_unit_of_is_unit_submodule (pair_collision_property (fun n => fa x n = 1) (hermitian_ratio x) (tg x) (family_restrict_to_inl x)) := by
  refine ((complexity_bound_via_parameters_circuit_complexity_encoding hN hM hb).comp (selector_preserves_degree_bound h1 h2 h3 h4)).mono ?_ fun x => selector_composition_identity ..
  have : (k + 1) ^ 2 ≤ b ^ 2 := Nat.pow_le_pow_left (by omega) 2
  calc 1002 * (M * b * (k + 1) ^ 2) ≤ 1002 * (M * b * b ^ 2) := by gcongr
    _ = _ := by ring

lemma m_le_m_cubed (h1 : card N ≤ M) {a : ℕ} (h : a ≤ b) : card N * a ≤ M * b ^ 3 :=
  Nat.mul_le_mul h1 (h.trans (Nat.le_self_pow (by omega) b))

def option_eval_multilinear_valuation_construction (v : R → F) (o : Option R) : F := o.elim 1 v

def assignment_consistency (act : I → F) (ν : I → S) (val : I → R → F) (nm : S → kappa_abs_sum → F) (out : S → Option R → F) : Prop :=
  pair_collision_property (fun n => Sum.elim act (fun s => out s none) n = 1) (Sum.elim (fun _ => 0) fun _ => 1)
    (Sum.elim (fun i => nm (ν i)) nm) (Sum.elim val fun s r => out s (some r)) ∧
  ∀ s r, out s none ≠ 1 → out s (some r) = 0

lemma assignment_consistency_iff {act : I → F} {ν : I → S} {val : I → R → F} {nm : S → kappa_abs_sum → F} {out : S → Option R → F}
    (hn : nm.Injective) (hν : ∀ i j, act i = 1 → act j = 1 → ν i = ν j → i = j) :
    assignment_consistency act ν val nm out ↔ out = sigma_fst_is_type_fn (act · = 1) ν fun i => option_eval_multilinear_valuation_construction (val i) := by
  have base_result_concludes_main_package := fun hb : ∀ s, out s none = 1 ↔ ∃ i, act i = 1 ∧ ν i = s =>
    sum_type_fiberwise_condition_equiv (G := Unit) (ac := (act · = 1)) (fun _ => ()) id ν (fa := fun _ => act) (fb := fun _ s => out s none)
      (ta := fun _ i => nm (ν i)) (tb := fun _ => nm) (va := fun _ => val) (vb := fun _ s r => out s (some r))
      (by simp) (by simpa using hb) (fun _ _ => rfl) fun i j a b _ e => hν i j a b (hn e)
  constructor
  · rintro ⟨H, Z⟩
    have hb : ∀ s, out s none = 1 ↔ ∃ i, act i = 1 ∧ ν i = s := fun s => by
      constructor
      · intro a
        obtain ⟨i | s', b, e, r, -⟩ := H (.inr s) a
        exacts [⟨i, b, hn e.symm⟩, absurd rfl r]
      · rintro ⟨i, a, rfl⟩
        obtain ⟨i' | s', b, e, r, -⟩ := H (.inl i) a
        exacts [absurd rfl r, hn e ▸ b]
    refine (extend_iff_characterization hν).2 ⟨fun i a => funext ?_, fun s a => funext ?_⟩
    · rintro (_ | r)
      exacts [(hb _).2 ⟨i, a, rfl⟩, (congrFun ((base_result_concludes_main_package hb).1 (fun _ => H) i a) r).symm]
    · rintro (_ | r)
      exacts [(field_element_is_zero_or_one _).resolve_right (a ∘ (hb s).1), Z s r (a ∘ (hb s).1)]
  · intro e
    have hb : ∀ s, out s none = 1 ↔ ∃ i, act i = 1 ∧ ν i = s := fun s => e ▸ extend_const_one_eq_one_iff (r := none) (fun _ => rfl) s
    obtain ⟨e1, e2⟩ := (extend_iff_characterization hν).1 e
    exact ⟨(base_result_concludes_main_package hb).2 (fun i a => funext fun r => (congrFun (e1 i a) (some r)).symm) (),
      fun s r a => congrFun (e2 s (a ∘ (hb s).2)) _⟩

lemma assignment_complexity_bound [Nonempty ι] {act : (ι → F) → I → F} {ν : (ι → F) → I → S} {val : (ι → F) → I → R → F}
    (nm : S → kappa_abs_sum → F) {out : (ι → F) → S → Option R → F} (h1 : ∀ i, depends_on_single_coord (act · i))
    (h2 : ∀ i t, depends_on_single_coord fun x => nm (ν x i) t) (h3 : ∀ i r, depends_on_single_coord (val · i r)) (h4 : ∀ s o, depends_on_single_coord (out · s o))
    (hN : card I + card S ≤ M) (hM : M ≤ 2 ^ k) (hb : card kappa_abs_sum + card R + 2 * k + 4 ≤ b) :
    is_pi_partial_homeomorph (1003 * (M * b ^ 3)) fun x => is_unit_of_is_unit_submodule (assignment_consistency (act x) (ν x) (val x) nm (out x)) := by
  refine degree_monotone_circuit_complexity_encoding (measurable_and (selector_complexity_bound (fa := fun x => Sum.elim (act x) fun s => out x s none) ?_ ?_ ?_ ?_ (by simpa) hM hb)
    (measurable_forall fun s => measurable_forall fun r => measurable_ternary_op (h4 s none) (h4 s (some r)) (h4 s none) fun a b _ => a ≠ 1 → b = 0)) ?_
  · rintro (i | s)
    exacts [h1 i, h4 s none]
  · rintro (i | s) <;> exact .const _
  · rintro (i | s) t
    exacts [h2 i t, .const _]
  · rintro (i | s) r
    exacts [h3 i r, h4 s _]
  · have := m_le_m_cubed (N := S) (M := M) (b := b) (a := card R * 1) (by omega) (by omega)
    omega

def is_leading_term_filtered_submodule_leading_term_transcendence (c : J → Bool ⊕ coproduct_type → F) (approximation_step_frobenius_approximation_convergence w : J → rule_kernel_hilbert_nullstellensatz_core → F) : Prop :=
  pair_collision_property (group_action_on_matroid c) (non_pivot_value c) (fun j k => c j (.inr k)) w ∧
    ∀ j t, (¬ group_action_on_matroid c j → w j t = 0) ∧ (group_action_on_matroid c j → (non_pivot_value c j = 0 → w j t = approximation_step_frobenius_approximation_convergence j t))

lemma lead_condition_iff {c : J → Bool ⊕ coproduct_type → F} {approximation_step_frobenius_approximation_convergence w : J → rule_kernel_hilbert_nullstellensatz_core → F} : is_leading_term_filtered_submodule_leading_term_transcendence c approximation_step_frobenius_approximation_convergence w ↔ w = lead c approximation_step_frobenius_approximation_convergence ∧ mf_truncation c := by
  rw [is_leading_term_filtered_submodule_leading_term_transcendence, sum_over_indexed_family_characterization]
  constructor
  · rintro ⟨⟨h, H⟩, Z⟩
    refine ⟨funext₂ fun j t => ?_, h⟩
    by_cases a : group_action_on_matroid c j
    · rw [lead, ite_eq_left a, ← (Z _ t).2 (successor_is_valid_index h a) (successor_label_is_zero h a)]
      rcases safe_pair_index_cases (c := c) j with e | e <;> rw [e]
      exact congrFun (H j a) t
    · rw [lead, ite_eq_right a]
      exact (Z j t).1 a
  · rintro ⟨rfl, h⟩
    refine ⟨⟨h, fun i a => ?_⟩, fun j t => ⟨fun a => ?_, fun a r => ?_⟩⟩
    · simp only [lead, ite_eq_left a, ite_eq_left (pair_preserves_pivot h a), successor_of_successor_eq_identity h a]
    · simp only [lead, ite_eq_right a, Pi.zero_apply]
    · simp only [lead, ite_eq_left a, safe_pair_index, ite_eq_left r]

lemma lead_complexity_bound {c : (ι → F) → J → Bool ⊕ coproduct_type → F} {approximation_step_frobenius_approximation_convergence w : (ι → F) → J → rule_kernel_hilbert_nullstellensatz_core → F} (h1 : ∀ j t, depends_on_single_coord (c · j t))
    (h2 : ∀ j t, depends_on_single_coord (approximation_step_frobenius_approximation_convergence · j t)) (h3 : ∀ j t, depends_on_single_coord (w · j t)) (hN : card J ≤ M) (hM : M ≤ 2 ^ k)
    (hb : card coproduct_type + card rule_kernel_hilbert_nullstellensatz_core + 2 * k + 4 ≤ b) :
    is_pi_partial_homeomorph (1131 * (M * b ^ 3)) fun x => is_unit_of_is_unit_submodule (is_leading_term_filtered_submodule_leading_term_transcendence (c x) (approximation_step_frobenius_approximation_convergence x) (w x)) := by
  refine degree_monotone_circuit_complexity_encoding (measurable_and (selector_complexity_bound (fun j => h1 j _) (fun j => h1 j _) (fun j t => h1 j _) h3 hN hM hb)
    (measurable_forall fun j => measurable_forall fun t => measurable_and
      (measurable_ternary_op (h1 j (.inl true)) (h3 j t) (h3 j t) fun a b _ => ¬ a = 1 → b = 0)
      (encode_quadruple_predicate (h1 j (.inl true)) (h1 j (.inl false)) (h3 j t) (h2 j t) fun a r p q => a = 1 → (r = 0 → p = q)))) ?_
  have := m_le_m_cubed (N := J) (M := M) (b := b) (a := card rule_kernel_hilbert_nullstellensatz_core) hN (by omega)
  rw [← mul_assoc (card J)]
  omega

def column_extraction_existence : Prop := ∀ (J coproduct_type Kg : Type) [Fintype J] [Fintype coproduct_type] [Fintype Kg] (σ η : ℕ), card J ≤ 2 ^ σ → η ≤ σ →
    ∃ col : (J × ((Bool ⊕ coproduct_type) ⊕ Kg) → F) → J × Fin η → F,
      expressible_with_equality_constraint (10 ^ 12 * card J * (card coproduct_type + card Kg + σ + 1) ^ 5) col ∧ ∀ c, mf_truncation (fun j k => c (j, .inl k)) →
        (∀ i j, compatible_pair_circuit_complexity_encoding (fun j k => c (j, .inl k)) i j → ∀ t, col c (i, t) = col c (j, t)) ∧
        ∀ (γ : Kg → F) (m : Fin η → F) (ρ : F),
          2 ^ η * #{j | (c (j, .inl (.inl true)) = 1 ∧ c (j, .inl (.inl false)) = ρ ∧ ∀ t, c (j, .inr t) = γ t) ∧
            ∀ t, col c (j, t) = m t} <
          #{j | c (j, .inl (.inl true)) = 1 ∧ c (j, .inl (.inl false)) = ρ ∧ ∀ t, c (j, .inr t) = γ t} + 2 ^ η

def auxiliary_structure_hensel_lift_main_2 {A B : Type} (c : J → Bool ⊕ coproduct_type → F) (γ : J → A) (nm : J → B) : Prop :=
  ∀ i j, group_action_on_matroid c i → group_action_on_matroid c j → γ i = γ j → non_pivot_value c i = non_pivot_value c j → nm i = nm j → i = j

lemma injective_nm_on_small_set {η : ℕ} {A B : Finset J} (nm : J → bool_vec η) (h : 2 ^ η * #A < #B + 2 ^ η)
    (hn : ∀ i ∈ B, ∀ j ∈ B, nm i = nm j → i = j) {i j : J} (hi : i ∈ A) (hj : j ∈ A) : i = j := by
  have k : #B ≤ 2 ^ η := (card_le_card_of_injOn nm (fun _ _ => mem_univ _) hn).trans (by simp)
  have := Nat.lt_of_mul_lt_mul_left (h.trans_le (show _ ≤ 2 ^ η * 2 by omega))
  exact card_le_one.1 (Nat.le_of_lt_succ this) i hi j hj

lemma main_encoding_existence_multilinear_valuation_construction (hc : column_extraction_existence) (J coproduct_type Kg : Type) [Fintype J] [Fintype coproduct_type] [Fintype Kg] {σ η : ℕ}
    (left_kernel_of_one_minus_eps : card J ≤ 2 ^ σ) (hη : η ≤ σ) : ∃ col : (J → Bool ⊕ coproduct_type → F) → (J → Kg → F) → J → bool_vec η,
      (∀ (ι : Type) (c : (ι → F) → J → Bool ⊕ coproduct_type → F) (γ : (ι → F) → J → Kg → F) (o : (ι → F) → J → bool_vec η),
        (∀ j t, depends_on_single_coord (c · j t)) → (∀ j t, depends_on_single_coord (γ · j t)) → (∀ j t, depends_on_single_coord (o · j t)) →
        is_pi_partial_homeomorph (10 ^ 12 * card J * (card coproduct_type + card Kg + σ + 1) ^ 5) fun x => is_unit_of_is_unit_submodule (o x = col (c x) (γ x))) ∧
      ∀ c γ, mf_truncation c → (∀ i, group_action_on_matroid c i → col c γ (minimal_sub_object c i) = col c γ i) ∧
        ∀ nm : J → bool_vec η, auxiliary_structure_hensel_lift_main_2 c γ nm → auxiliary_structure_hensel_lift_main_2 c γ (col c γ) := by
  obtain ⟨col, h1, h2⟩ := hc J coproduct_type Kg σ η left_kernel_of_one_minus_eps hη
  refine ⟨fun c γ j t => col (fun p => p.2.elim (c p.1) (γ p.1)) (j, t), fun ι c γ o l1 sum_type_cardinality_bound H1_pi_plus_terms_le_exp_T => ?_, fun c γ h => ?_⟩
  · refine (is_pi_partial_homeomorph.comp h1 (g := fun x => Sum.elim (fun p => p.2.elim (c x p.1) (γ x p.1)) fun p => o x p.1 p.2) ?_).mono
      le_rfl fun x => prop_to_field_indicator_iff ?_
    · rintro (⟨j, t | t⟩ | ⟨j, t⟩)
      exacts [l1 j t, sum_type_cardinality_bound j t, H1_pi_plus_terms_le_exp_T j t]
    · simp only [Sum.elim_inl, Sum.elim_inr, funext_iff, Prod.forall]
  · obtain ⟨nat_index_eq, pair_two_eq_add⟩ := h2 (fun p => p.2.elim (c p.1) (γ p.1)) h
    refine ⟨fun i a => funext fun t => (nat_index_eq i _ (pair_relation_self h a) t).symm, fun nm hn i j a b e r m => ?_⟩
    refine injective_nm_on_small_set nm (pair_two_eq_add (γ i) (fun t => col (fun p => p.2.elim (c p.1) (γ p.1)) (i, t)) (non_pivot_value c i))
      (fun p hp q hq e => ?_) (mem_filter.2 ⟨mem_univ _, ⟨a, rfl, fun _ => rfl⟩, fun _ => rfl⟩)
      (mem_filter.2 ⟨mem_univ _, ⟨b, r.symm, fun t => (congrFun e t).symm⟩, fun t => (congrFun m t).symm⟩)
    obtain ⟨-, p1, p2, main_composite_result_height_bounds⟩ := mem_filter.1 hp
    obtain ⟨-, field_extension_valuation_closure, existence_of_t_and_pi, ev_negation_identity⟩ := mem_filter.1 hq
    exact hn p q p1 field_extension_valuation_closure (funext fun t => (main_composite_result_height_bounds t).trans (ev_negation_identity t).symm) (p2.trans existence_of_t_and_pi.symm) e

def triple_to_sum_injection {a η : ℕ} (s : bool_vec a × F × bool_vec η) : Fin a ⊕ Unit ⊕ Fin η → F :=
  Sum.elim s.1 (Sum.elim (fun _ => s.2.1) s.2.2)
lemma triple_to_sum_injection_injective {a η : ℕ} : Function.Injective (triple_to_sum_injection (a := a) (η := η)) := fun s s' e =>
  Prod.ext (funext fun t => congrFun e (.inl t))
    (Prod.ext (congrFun e (.inr (.inl ()))) (funext fun t => congrFun e (.inr (.inr t))))
lemma triple_preserves_bounded_complexity {a η : ℕ} {g : (ι → F) → bool_vec a} {r : (ι → F) → F} {m : (ι → F) → bool_vec η} (hg : ∀ t, depends_on_single_coord (g · t))
    (hr : depends_on_single_coord r) (hm : ∀ t, depends_on_single_coord (m · t)) (t) : depends_on_single_coord fun x => triple_to_sum_injection (g x, r x, m x) t := by
  rcases t with t | t | t
  exacts [hg t, hr, hm t]

def conditional_vector_select {η : ℕ} (nm w : bool_vec η) (r : Bool × Fin η) : F := cond r.1 (w r.2) (nm r.2)
lemma conditional_preserves_bounded_complexity {η : ℕ} {nm w : (ι → F) → bool_vec η} (hn : ∀ t, depends_on_single_coord (nm · t)) (hw : ∀ t, depends_on_single_coord (w · t)) (r) :
    depends_on_single_coord fun x => conditional_vector_select (nm x) (w x) r := by
  rcases r with ⟨_ | _, t⟩
  exacts [hn t, hw t]

end
end entropy_decomposition_determinant.decomposition_data_ball_containment_transcendence.close_to_complement
