import Proofs.field_separation_computability
import Proofs.constructible_set_lifts

namespace number_field_discriminant_height_bounds

open number_field_discriminant_height_bounds.K MvPolynomial

abbrev integral_closure_of_integers_in_algebraic_closure : Type := integralClosure ℤ algebraic_closure_Q_galois_stabilizer_arithmetic

def representable_via {α β : Type} [Primcodable α] (d : α → β) (P : β → Prop) : Prop :=
  ∃ T : α → Prop, REPred T ∧ (∃ a, T a) ∧ ∀ a, T a → P (d a)

section
variable {α β : Type} [Primcodable α] {d : α → β} {P Q : β → Prop}

theorem representable_via.preimage_2 (h : representable_via d P) : ∃ b, P b :=
  let ⟨_, _, ⟨a, h₁⟩, h₂⟩ := h
  ⟨d a, h₂ a h₁⟩

theorem representable_via.mono (h : representable_via d P) (k : ∀ b, P b → Q b) : representable_via d Q :=
  let ⟨T, h₁, h₂, h₃⟩ := h
  ⟨T, h₁, h₂, fun a t => k _ (h₃ a t)⟩

theorem representable_via.replace_form (h : REPred fun a => P (d a)) (k : ∃ a, P (d a)) : representable_via d P :=
  ⟨_, h, k, fun _ => id⟩

theorem representable_via.val (a : α) (h : P (d a)) : representable_via d P :=
  ⟨(· = a), (prime_ideal_containment_set.computable_pred_eq_computable_function_closure_5 Computable.id (Computable.const a)).to_re, ⟨a, rfl⟩, fun _ e => e ▸ h⟩

end

variable [Primcodable algebraic_closure_Q_galois_stabilizer_arithmetic]

class computable_surjection_class (R : Type) [CommRing R] [Algebra R algebraic_closure_Q_galois_stabilizer_arithmetic] where
  commutator_N_d : ℕ → R
  surj : Function.Surjective commutator_N_d
  comp : Computable fun n => algebraMap R algebraic_closure_Q_galois_stabilizer_arithmetic (commutator_N_d n)
  inj : Function.Injective (algebraMap R algebraic_closure_Q_galois_stabilizer_arithmetic)

export computable_surjection_class (commutator_N_d)

noncomputable instance : computable_surjection_class algebraic_closure_Q_galois_stabilizer_arithmetic where
  commutator_N_d n := (Encodable.decode n).getD 0
  surj x := ⟨Encodable.encode x, by simp⟩
  comp := Computable.option_getD Computable.decode (Computable.const 0)
  inj := fun _ _ h => h

variable {R : Type} [CommRing R] [Algebra R algebraic_closure_Q_galois_stabilizer_arithmetic] [computable_surjection_class R]

def build_context_list {Ω : Type} [Field Ω] (e : R →+* Ω) (v : ℕ → Ω) (i : ℕ) : Ω :=
  if i % 2 = 0 then v (i / 2) else e (commutator_N_d (i / 2))

section
variable {I : Type 1} {Ω : I → Type} [∀ i, Field (Ω i)] (e : ∀ i, R →+* Ω i) {A ι : Type}
  [Primcodable A]

def periodicity_data_structure (F : A → ∀ i, (ℕ → Ω i) → Ω i) : Prop :=
  ∃ t : A → expr_x, Computable (fun a => (t a).arith_term_encode) ∧ ∀ a i v, F a i v = (t a).eval (build_context_list (e i) v)

def dual_basis_structure_galois_valuation_descent (P : A → ∀ i, (ℕ → Ω i) → Prop) : Prop :=
  ∃ φ : A → arith_formula, Computable (fun a => (φ a).arith_term_encode) ∧
    ∀ a i v, P a i v ↔ (φ a).representable ∅ ∅ (build_context_list (e i) v)

def bounded_degree_condition_witness_weighted_valuation (F : A → ∀ i, (ι → Ω i) → Ω i) : Prop :=
  ∀ n : ι → ℕ, periodicity_data_structure e fun a i v => F a i fun k => v (n k)

def indexed_computable_predicate_family (P : A → ∀ i, (ι → Ω i) → Prop) : Prop :=
  ∀ n : ι → ℕ, dual_basis_structure_galois_valuation_descent e fun a i v => P a i fun k => v (n k)

end

abbrev tale_point_data {Ω : Type} [Field Ω] (e : R →+* Ω) : ∀ _ : PUnit.{2}, R →+* Ω := fun _ => e

abbrev eval_zero_var_zsatisfies {Ω ι : Type} [Field Ω] (e : R →+* Ω) (Z : (ι → Ω) → Prop) : Prop :=
  indexed_computable_predicate_family (Ω := fun _ => Ω) (tale_point_data e) fun (_ : Unit) _ x => Z x

variable (R) in
structure main_construction_polynomial_degree_height_tower : Type 1 where
  Ω : Type
  [subfield_gen : Field Ω]
  [cl : IsAlgClosed Ω]
  e : R →+* Ω

attribute [instance] main_construction_polynomial_degree_height_tower.subfield_gen main_construction_polynomial_degree_height_tower.cl

abbrev domain_conditions : Type := List (List ℕ × ℕ)

variable (R) (σ : Type) [Fintype σ]

noncomputable def family_restrict_to_inr (k : ℕ) : MvPolynomial σ R :=
  if h : k < Fintype.card σ then X ((Fintype.equivFin σ).symm ⟨k, h⟩) else 1

noncomputable def map_aeval_2 (m : domain_conditions) : MvPolynomial σ R :=
  (m.map fun t => C (commutator_N_d t.2) * (t.1.map (family_restrict_to_inr R σ)).prod).sum

open Classical in
noncomputable def eval_monomial_list_to_finset (L : List domain_conditions) : Finset (MvPolynomial σ R) := (L.map (map_aeval_2 R σ)).toFinset

variable {R σ}

def support_in_range {A : Type} [Primcodable A] (S : A → Finset (MvPolynomial σ R)) : Prop :=
  ∃ L : A → List domain_conditions, Computable L ∧ ∀ a, S a = eval_monomial_list_to_finset R σ (L a)

end number_field_discriminant_height_bounds
