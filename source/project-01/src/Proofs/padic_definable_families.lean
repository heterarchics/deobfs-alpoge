import Proofs.empty_module_29
import Proofs.primitive_root_unity
import Proofs.quadratic_fourier_lattice
import Proofs.twisted_pair_action
import Proofs.padic_unit_norm
import Proofs.padic_norm_integral_element
import Proofs.finite_aut_orbit_range
import Proofs.valuation_subring_surjective
import Proofs.hilbert_degree_inequality
import Proofs.lift_exponential_property
import Proofs.theta_kernel_existence
import Proofs.padic_encode_decode

namespace padic_definable_families.U

open galois_stabilizer_arithmetic
open ring_automorphism_lifting.compatible_complex_real_algebra_structure (good_structure_bilinear_form_shift_operator matrix_patch decode_with_default decode_encode_roundtrip_padic_encoding_computability padic_equiv_on_prefix preserves_under_reindexing)
variable {A B : Type} [Primcodable A] [Primcodable B] [Primcodable algebraic_closure_Q_galois_stabilizer_arithmetic] (e : valuation_transfer_main)

abbrev eventually_periodic_derivation_conductor_valuation (A : Type) := A → ∀ (l : ℕ) [Fact l.Prime], good_structure_bilinear_form_shift_operator l → Prop

abbrev arithmetical_definability (A : Type) := A → ∀ (l : ℕ) [Fact l.Prime], good_structure_bilinear_form_shift_operator l → PadicAlgCl l

def is_eigenform_under_fixing_subgroup (P : eventually_periodic_derivation_conductor_valuation A) : Prop :=
  ∃ Q : p_adic_family_predicate A, arith_formula_definable Q ∧ ∀ a l [Fact l.Prime] V, P a l V ↔ Q a l (matrix_patch (e l) V)

def bounded_degree_condition_witness_weighted_valuation (F : arithmetical_definability A) : Prop :=
  ∃ G : valuation_class_entropy_decomposition_determinant_2 (A × ℕ), computably_representable G ∧ ∀ a k l [Fact l.Prime] V,
    F a l (fun s => V (s + k)) = G (a, k) l (matrix_patch (e l) V)

variable {e} {P Q : eventually_periodic_derivation_conductor_valuation A} {F G : arithmetical_definability A}
namespace bounded_degree_condition_witness_weighted_valuation

theorem G_base_variable (s : ℕ) {i : A → ℕ} (hi : Computable i) : bounded_degree_condition_witness_weighted_valuation e fun a _ _ V => V s (i a) :=
  ⟨_, computably_representable.G_base_variable (i := fun x : A × ℕ => Nat.pair (s + x.2 + 1) (i x.1)) (by fun_prop),
    fun a k l _ V => by simp [matrix_patch]⟩

theorem const {c : A → algebraic_closure_Q_galois_stabilizer_arithmetic} (hc : Computable c) : bounded_degree_condition_witness_weighted_valuation e fun a l _ _ => e l (c a) :=
  ⟨_, computably_representable.G_base_variable (i := fun x : A × ℕ => Nat.pair 0 (Encodable.encode (c x.1))) (by fun_prop),
    fun a k l _ V => by simp [matrix_patch, decode_encode_roundtrip_padic_encoding_computability]⟩

theorem zero_2 : bounded_degree_condition_witness_weighted_valuation e fun (_ : A) _ _ _ => 0 := ⟨_, computably_representable.zero_2, fun _ _ _ _ _ => rfl⟩

theorem mul (h : bounded_degree_condition_witness_weighted_valuation e F) (h' : bounded_degree_condition_witness_weighted_valuation e G) : bounded_degree_condition_witness_weighted_valuation e fun a l _ V => F a l V * G a l V := by
  obtain ⟨f, hf, h⟩ := h
  obtain ⟨g, hg, h'⟩ := h'
  exact ⟨_, hf.mul hg, fun a k l _ V => by simp only [h, h']⟩

theorem padic_alg_cl_list_sum {F : arithmetical_definability (A × B)} (h : bounded_degree_condition_witness_weighted_valuation e F) {L : A → List B}
    (hL : Computable L) : bounded_degree_condition_witness_weighted_valuation e fun a l _ V => ((L a).map fun b => F (a, b) l V).sum := by
  obtain ⟨f, hf, h⟩ := h
  exact ⟨_, computably_representable.padic_alg_cl_list_sum (hf.comp (g := fun x : (A × ℕ) × B => ((x.1.1, x.2), x.1.2))
    (by fun_prop)) (l := fun x => L x.1) (by fun_prop), fun a k l _ V => by simp only [h]⟩

theorem list_prod_x {F : arithmetical_definability (A × B)} (h : bounded_degree_condition_witness_weighted_valuation e F) {L : A → List B}
    (hL : Computable L) : bounded_degree_condition_witness_weighted_valuation e fun a l _ V => ((L a).map fun b => F (a, b) l V).prod := by
  obtain ⟨f, hf, h⟩ := h
  exact ⟨_, computably_representable.list_prod_x (hf.comp (g := fun x : (A × ℕ) × B => ((x.1.1, x.2), x.1.2))
    (by fun_prop)) (l := fun x => L x.1) (by fun_prop), fun a k l _ V => by simp only [h]⟩

theorem eq (h : bounded_degree_condition_witness_weighted_valuation e F) (h' : bounded_degree_condition_witness_weighted_valuation e G) : is_eigenform_under_fixing_subgroup e fun a l _ V => F a l V = G a l V := by
  obtain ⟨f, hf, h⟩ := h
  obtain ⟨g, hg, h'⟩ := h'
  exact ⟨_, (hf.eq hg).index (g := fun a : A => (a, 0)) (by fun_prop), fun a l _ V => by
    rw [← h, ← h']; rfl⟩

end bounded_degree_condition_witness_weighted_valuation

namespace is_eigenform_under_fixing_subgroup

theorem primcodable_congr_number_field_discriminant_height_bounds (h : is_eigenform_under_fixing_subgroup e P) (h' : ∀ a l [Fact l.Prime] V, P a l V ↔ Q a l V) : is_eigenform_under_fixing_subgroup e Q := by
  obtain ⟨g, hg, h⟩ := h
  exact ⟨g, hg, fun a l _ V => (h' _ _ _).symm.trans (h a l V)⟩

theorem comp (h : is_eigenform_under_fixing_subgroup e P) {g : B → A} (hg : Computable g) : is_eigenform_under_fixing_subgroup e fun b l _ V => P (g b) l V := by
  obtain ⟨f, hf, h⟩ := h
  exact ⟨_, hf.index hg, fun a l _ V => h _ l V⟩

theorem holds_for_neg (h : is_eigenform_under_fixing_subgroup e P) : is_eigenform_under_fixing_subgroup e fun a l _ V => ¬ P a l V := by
  obtain ⟨f, hf, h⟩ := h
  exact ⟨_, hf.holds_for_neg, fun a l _ V => by simp only [h]⟩

theorem holds_for_and (h : is_eigenform_under_fixing_subgroup e P) (h' : is_eigenform_under_fixing_subgroup e Q) : is_eigenform_under_fixing_subgroup e fun a l _ V => P a l V ∧ Q a l V := by
  obtain ⟨f, hf, h⟩ := h
  obtain ⟨g, hg, h'⟩ := h'
  exact ⟨_, hf.holds_for_and hg, fun a l _ V => by simp only [h, h']⟩

theorem holds_for_imp (h : is_eigenform_under_fixing_subgroup e P) (h' : is_eigenform_under_fixing_subgroup e Q) : is_eigenform_under_fixing_subgroup e fun a l _ V => P a l V → Q a l V :=
  (h.holds_for_and h'.holds_for_neg).holds_for_neg.primcodable_congr_number_field_discriminant_height_bounds fun _ _ _ _ => by tauto

theorem const {q : A → Prop} (hq : ComputablePred q) : is_eigenform_under_fixing_subgroup e fun a _ _ _ => q a :=
  ⟨_, arith_formula_definable.const hq, fun _ _ _ _ => Iff.rfl⟩

theorem computable_forall_list {R : A → eventually_periodic_derivation_conductor_valuation B} {L : A → List B} (hL : Computable L)
    (h : is_eigenform_under_fixing_subgroup e fun (x : A × B) l _ V => R x.1 x.2 l V) :
    is_eigenform_under_fixing_subgroup e fun a l _ V => ∀ b ∈ L a, R a b l V := by
  obtain ⟨f, hf, h⟩ := h
  exact ⟨_, hf.computable_forall_list hL, fun a l _ V => forall₂_congr fun b _ => h (a, b) l V⟩

theorem exists_list {R : A → eventually_periodic_derivation_conductor_valuation B} {L : A → List B} (hL : Computable L)
    (h : is_eigenform_under_fixing_subgroup e fun (x : A × B) l _ V => R x.1 x.2 l V) : is_eigenform_under_fixing_subgroup e fun a l _ V => ∃ b ∈ L a, R a b l V :=
  (computable_forall_list (R := fun a b l _ V => ¬ R a b l V) hL h.holds_for_neg).holds_for_neg.primcodable_congr_number_field_discriminant_height_bounds fun _ _ _ _ => by simp

theorem forall_nat_bounded {R : A → eventually_periodic_derivation_conductor_valuation ℕ} {n : A → ℕ} (hn : Computable n)
    (h : is_eigenform_under_fixing_subgroup e fun (x : A × ℕ) l _ V => R x.1 x.2 l V) : is_eigenform_under_fixing_subgroup e fun a l _ V => ∀ b < n a, R a b l V :=
  (computable_forall_list (prime_ideal_containment_set.computable_list_range_computable_function_closure_5 hn) h).primcodable_congr_number_field_discriminant_height_bounds fun _ _ _ _ => by simp

theorem exists_nat_bounded {R : A → eventually_periodic_derivation_conductor_valuation ℕ} {n : A → ℕ} (hn : Computable n)
    (h : is_eigenform_under_fixing_subgroup e fun (x : A × ℕ) l _ V => R x.1 x.2 l V) : is_eigenform_under_fixing_subgroup e fun a l _ V => ∃ b < n a, R a b l V :=
  (exists_list (prime_ideal_containment_set.computable_list_range_computable_function_closure_5 hn) h).primcodable_congr_number_field_discriminant_height_bounds fun _ _ _ _ => by simp

theorem ex {R : A → ∀ (l : ℕ) [Fact l.Prime], (ℕ → PadicAlgCl l) → good_structure_bilinear_form_shift_operator l → Prop}
    (h : is_eigenform_under_fixing_subgroup e fun a l _ V => R a l (V 0) fun s => V (s + 1)) :
    is_eigenform_under_fixing_subgroup e fun a l _ V => ∃ w, R a l w V := by
  obtain ⟨_, ⟨φ, hφ, h0⟩, h⟩ := h
  have h1 : arith_formula_definable fun a p _ v => (φ a).truncation_cone_approximation p v := ⟨φ, hφ, fun _ _ _ _ => Iff.rfl⟩
  let r : A → ℕ → ℕ := fun a i => if i.unpair.1 = 1 then i.unpair.2 else (φ a).arith_term_encode + 1 +
    if i.unpair.1 = 0 then i else Nat.pair (i.unpair.1 - 1) i.unpair.2
  have hr : Computable fun x : A × ℕ => r x.1 x.2 :=
    prime_ideal_containment_set.computable_if_computable_function_closure_5 (prime_ideal_containment_set.computable_pred_eq_computable_function_closure_5 (by fun_prop) (by fun_prop)) (by fun_prop) (prime_ideal_containment_set.add (prime_ideal_containment_set.computable_succ_computable_function_closure_5 (hφ.comp Computable.fst))
      (prime_ideal_containment_set.computable_if_computable_function_closure_5 (prime_ideal_containment_set.computable_pred_eq_computable_function_closure_5 (by fun_prop) (by fun_prop)) (by fun_prop) (by fun_prop)))
  refine ⟨_, (preserves_under_reindexing h1 hr).computable_exists_list_shift (prime_ideal_containment_set.computable_succ_computable_function_closure_5 hφ), fun a l _ V => ?_⟩
  have key : ∀ (w : ℕ → PadicAlgCl l) (wl : List (PadicAlgCl l)), wl.length = (φ a).arith_term_encode + 1 →
      (∀ i ≤ (φ a).arith_term_encode, wl.getD i 0 = w i) →
      (R a l w V ↔ (φ a).truncation_cone_approximation l fun i => primrec_fst_of_tuple wl (matrix_patch (e l) V) (r a i)) := by
    intro w wl h2 h3
    refine ((h a l fun s => Nat.casesOn s w V).trans (h0 _ _ _)).trans (padic_equiv_on_prefix _ fun i hi => ?_)
    have h4 := (Nat.unpair_right_le i).trans hi
    simp only [r]
    rcases h5 : i.unpair.1 with _ | _ | s
    · simp only [zero_ne_one, if_false, if_true, list_append_stream_beyond_length h2, matrix_patch, h5]
      rfl
    · rw [if_pos (by rfl), list_append_stream_within_bounds _ (by omega), ← List.getD_eq_getElem _ 0, h3 _ h4]
      simp only [matrix_patch, h5]
      rfl
    · rw [if_neg (by omega), if_neg (by omega), list_append_stream_beyond_length h2]
      simp [matrix_patch, h5]
  constructor
  · rintro ⟨w, hw⟩
    refine ⟨(List.range ((φ a).arith_term_encode + 1)).map w, by simp, (key w _ (by simp) fun i hi => ?_).mp hw⟩
    rw [List.getD_eq_getElem _ _ (by simpa using Nat.lt_succ_of_le hi)]
    simp
  · rintro ⟨wl, h2, h3⟩
    exact ⟨_, (key (fun i => wl.getD i 0) wl h2 fun _ _ => rfl).mpr h3⟩

theorem all {R : A → ∀ (l : ℕ) [Fact l.Prime], (ℕ → PadicAlgCl l) → good_structure_bilinear_form_shift_operator l → Prop}
    (h : is_eigenform_under_fixing_subgroup e fun a l _ V => R a l (V 0) fun s => V (s + 1)) :
    is_eigenform_under_fixing_subgroup e fun a l _ V => ∀ w, R a l w V :=
  (ex (R := fun a l _ w V => ¬ R a l w V) h.holds_for_neg).holds_for_neg.primcodable_congr_number_field_discriminant_height_bounds fun _ _ _ _ => by simp

theorem computable_pred_prime_specialization (he : computable_ring_with_prime_decomposition e) (h : is_eigenform_under_fixing_subgroup e P) :
    ComputablePred fun x : A × ℕ => ∃ _ : Fact x.2.Prime, P x.1 x.2 fun _ _ => 0 := by
  obtain ⟨_, ⟨φ, hφ, h0⟩, h⟩ := h
  have h1 : arith_formula_definable fun a p _ v => (φ a).truncation_cone_approximation p v := ⟨φ, hφ, fun _ _ _ _ => Iff.rfl⟩
  refine (prime_ideal_containment_set.computable_pred_comp_computable_function_closure_5 (h1.computable_pred_from_encoding he) (g := fun x : A × ℕ => (x.1, x.2,
    (List.range ((φ x.1).arith_term_encode + 1)).map fun i => if i.unpair.1 = 0 then decode_with_default algebraic_closure_Q_galois_stabilizer_arithmetic i.unpair.2 else 0))
    (Computable.fst.pair (Computable.snd.pair (prime_ideal_containment_set.map (prime_ideal_containment_set.computable_list_range_computable_function_closure_5 (prime_ideal_containment_set.computable_succ_computable_function_closure_5 (hφ.comp Computable.fst)))
      (prime_ideal_containment_set.computable_if_computable_function_closure_5 (prime_ideal_containment_set.computable_pred_eq_computable_function_closure_5 (by fun_prop) (by fun_prop)) (by fun_prop) (by fun_prop)))))).of_eq
    fun x => ?_
  obtain ⟨a, l⟩ := x
  refine exists_congr fun _ => ?_
  refine (padic_equiv_on_prefix _ fun i hi => ?_).trans ((h a l fun _ _ => 0).trans (h0 _ _ _)).symm
  rw [List.getD_eq_getElem _ _ (by simpa using Nat.lt_succ_of_le hi)]
  simp only [List.getElem_map, List.getElem_range, matrix_patch]
  rcases i.unpair.1 with _ | s <;> simp

end is_eigenform_under_fixing_subgroup

end padic_definable_families.U
