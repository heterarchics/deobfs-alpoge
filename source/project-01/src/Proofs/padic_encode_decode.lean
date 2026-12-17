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
import Proofs.list_append_stream_lookup
import Proofs.additive_spec_hom

namespace ring_automorphism_lifting.compatible_complex_real_algebra_structure

open galois_stabilizer_arithmetic

theorem eval_agrees_on_prefix {Ω : Type} [Field Ω] {v v' : ℕ → Ω} (t : expr_x)
    (h : ∀ i ≤ t.arith_term_encode, v i = v' i) : t.eval v = t.eval v' := by
  induction t with
  | var i => exact h i (Nat.right_le_pair _ _)
  | nat n => rfl
  | add a b ia ib =>
    simp only [expr_x.eval]
    rw [ia fun i hi => h i (hi.trans ((Nat.left_le_pair _ _).trans (Nat.right_le_pair _ _))),
      ib fun i hi => h i (hi.trans ((Nat.right_le_pair _ _).trans (Nat.right_le_pair _ _)))]
  | mul a b ia ib =>
    simp only [expr_x.eval]
    rw [ia fun i hi => h i (hi.trans ((Nat.left_le_pair _ _).trans (Nat.right_le_pair _ _))),
      ib fun i hi => h i (hi.trans ((Nat.right_le_pair _ _).trans (Nat.right_le_pair _ _)))]
  | neg a ia =>
    simp only [expr_x.eval]
    rw [ia fun i hi => h i (hi.trans (Nat.right_le_pair _ _))]
  | inv a ia =>
    simp only [expr_x.eval]
    rw [ia fun i hi => h i (hi.trans (Nat.right_le_pair _ _))]

theorem getD_le_encode (L : List ℕ) (i : ℕ) : L.getD i 0 ≤ Encodable.encode L := by
  induction L generalizing i with
  | nil => simp
  | cons a L ih =>
    rw [Encodable.encode_list_cons]
    cases i with
    | zero => exact (Nat.left_le_pair _ _).trans (Nat.le_succ _)
    | succ i => exact ((ih i).trans (Nat.right_le_pair _ _)).trans (Nat.le_succ _)

theorem padic_equiv_on_prefix {p : ℕ} [Fact p.Prime] (φ : arith_formula) {v v' : ℕ → PadicAlgCl p}
    (h : ∀ i ≤ φ.arith_term_encode, v i = v' i) : φ.truncation_cone_approximation p v ↔ φ.truncation_cone_approximation p v' := by
  have l := @Nat.left_le_pair
  have r := @Nat.right_le_pair
  induction φ generalizing v v' with
  | eq a b =>
    simp only [arith_formula.truncation_cone_approximation]
    rw [eval_agrees_on_prefix a fun i hi => h i (hi.trans ((l _ _).trans (r _ _))),
      eval_agrees_on_prefix b fun i hi => h i (hi.trans ((r _ _).trans (r _ _)))]
  | base a => simp only [arith_formula.truncation_cone_approximation]; rw [eval_agrees_on_prefix a fun i hi => h i (hi.trans (r _ _))]
  | int a => simp only [arith_formula.truncation_cone_approximation]; rw [eval_agrees_on_prefix a fun i hi => h i (hi.trans (r _ _))]
  | not φ ih => exact not_congr (ih fun i hi => h i (hi.trans (r _ _)))
  | and φ ψ choice_I2_lower_bound choice_alpha_exponential_bound =>
    exact and_congr (choice_I2_lower_bound fun i hi => h i (hi.trans ((l _ _).trans (r _ _))))
      (choice_alpha_exponential_bound fun i hi => h i (hi.trans ((r _ _).trans (r _ _))))
  | ex φ ih =>
    refine exists_congr fun x => ih fun i hi => ?_
    cases i with
    | zero => rfl
    | succ i => exact h i ((Nat.le_succ i).trans (hi.trans (r _ _)))
  | multi_poly_index_map L φ _ =>
    simp only [arith_formula.truncation_cone_approximation]
    rw [show (fun i => v (L.getD i 0)) = fun i => v' (L.getD i 0) from
      funext fun i => h _ ((getD_le_encode L i).trans ((l _ _).trans (r _ _)))]

variable {A B : Type} [Primcodable A] [Primcodable B]

theorem preserves_under_reindexing {Q : p_adic_family_predicate A} (h : arith_formula_definable Q) {r : A → ℕ → ℕ}
    (hr : Computable fun x : A × ℕ => r x.1 x.2) :
    arith_formula_definable fun a p _ v => Q a p fun i => v (r a i) := by
  obtain ⟨φ, hφ, h⟩ := h
  have h0 : arith_formula_definable fun a p _ v => (φ a).truncation_cone_approximation p v := ⟨φ, hφ, fun _ _ _ _ => Iff.rfl⟩
  refine (h0.comp Computable.id (l := fun a => (List.range ((φ a).arith_term_encode + 1)).map (r a))
    (prime_ideal_containment_set.map (prime_ideal_containment_set.computable_list_range_computable_function_closure_5 (prime_ideal_containment_set.computable_succ_computable_function_closure_5 hφ)) hr)).primcodable_congr_number_field_discriminant_height_bounds fun a p _ v => ?_
  rw [h]
  refine padic_equiv_on_prefix _ fun i hi => ?_
  rw [List.getD_eq_getElem _ _ (by simpa using Nat.lt_succ_of_le hi)]
  simp

def decode_with_default (B : Type) [Primcodable B] [Inhabited B] (n : ℕ) : B :=
  (Encodable.decode n : Option B).getD default

theorem decode_encode_roundtrip_padic_encoding_computability [Inhabited B] (b : B) : decode_with_default B (Encodable.encode b) = b := by simp [decode_with_default]

@[fun_prop] theorem computable_decode [Inhabited B] {f : A → ℕ} (hf : Computable f) :
    Computable fun a => decode_with_default B (f a) :=
  Computable.option_getD (Computable.decode.comp hf) (Computable.const _)

variable {l : ℕ} [Fact l.Prime] [Primcodable algebraic_closure_Q_galois_stabilizer_arithmetic] (e : algebraic_closure_Q_galois_stabilizer_arithmetic →+* PadicAlgCl l)

abbrev good_structure_bilinear_form_shift_operator (l : ℕ) [Fact l.Prime] := ℕ → ℕ → PadicAlgCl l

noncomputable def matrix_patch (V : good_structure_bilinear_form_shift_operator l) (n : ℕ) : PadicAlgCl l :=
  Nat.casesOn n.unpair.1 (e (decode_with_default algebraic_closure_Q_galois_stabilizer_arithmetic n.unpair.2)) fun s => V s n.unpair.2

variable {e} {P Q : A → good_structure_bilinear_form_shift_operator l → Prop} {F G : A → good_structure_bilinear_form_shift_operator l → PadicAlgCl l}
  {Z Z' : A → good_structure_bilinear_form_shift_operator l → List (PadicAlgCl l)}
end ring_automorphism_lifting.compatible_complex_real_algebra_structure
