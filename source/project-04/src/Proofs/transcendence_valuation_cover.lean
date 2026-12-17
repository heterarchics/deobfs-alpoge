import Proofs.degree_bound_reduction
import Proofs.valuation_degree_transcendence
set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace reduction_valuation_roth
open MvPolynomial IntermediateField Filter
noncomputable section

def trace_and_rank_formula (κ : Type) {Ω : Type} [Field κ] [Field Ω] [Algebra κ Ω] (s : Set Ω) : Cardinal := Algebra.trdeg κ (adjoin κ s)

def quotient_set_of_family {ι Ω : Type} [Field Ω] (y : ι → Ω) : Set Ω := {a | ∃ i j, a = y i / y j}

def witt_ideal (k : Type) {ι Ω : Type} [Field k] [Field Ω] [Algebra k Ω] (y : ι → Ω) : Ideal (MvPolynomial ι k) :=
  RingHom.ker (aeval y : MvPolynomial ι k →ₐ[k] Ω)

def Over (k : Type) {Ω : Type} [Field k] [Field Ω] [Algebra k Ω] (O : ValuationSubring Ω) : Prop :=
  ∀ c : k, algebraMap k Ω c ∈ O

def valuation_ideal_condition {k ι Ω : Type} [Field k] [Field Ω] [Algebra k Ω] (O : ValuationSubring Ω) (y : ι → Ω)
    (D : Ideal (MvPolynomial ι k)) : Prop :=
  Over k O ∧ (∀ i, y i ∈ O) ∧ ∀ P, P ∈ D ↔ O.valuation (aeval y P) < 1

def valuation_cover {Ω : Type} [Field Ω] (O : ValuationSubring Ω) (E' E : Set Ω) : Prop :=
  ∀ a ∈ E', ∃ b ∈ E, O.valuation a = O.valuation b

def value_group_of_family {ι Ω : Type} [Fintype ι] [Field Ω] (O : ValuationSubring Ω) (y : ι → Ω) : O.ValueGroup :=
  Finset.univ.sup fun i => O.valuation (y i)

def multivariate_ideal_membership (s : Set ℕ) : Prop :=
  Tendsto (fun n : ℕ => ((s ∩ Set.Iio n).ncard : ℝ) / n) (hyperfilter ℕ) (nhds 0)

structure geometric_setup_reduction_valuation_roth (k : Type) [Field k] where
  n : ℕ
  M : ℕ
  d : ℕ
  two_le : 2 ≤ d
  I : Ideal (MvPolynomial (Fin n ⊕ Fin M) k)
  prime : I.IsPrime
  normal : IsIntegrallyClosed (MvPolynomial (Fin n ⊕ Fin M) k ⧸ I)
  indep : ∀ P : MvPolynomial (Fin n) k, rename Sum.inl P ∈ I → P = 0
  integral : ∀ j, ∃ χ : Polynomial (MvPolynomial (Fin n) k), χ.Monic ∧
    χ.eval₂ (rename Sum.inl : _ →ₐ[k] _).toRingHom (X (Sum.inr j)) ∈ I
  F : Fin n ⊕ Fin M → MvPolynomial (Fin n ⊕ Fin M) k
  maps : ∀ P ∈ I, bind₁ F P ∈ I
  pole : ∀ (Ω : Type) [Field Ω] [Algebra k Ω] (y : Fin n ⊕ Fin M → Ω) (O : ValuationSubring Ω), Over k O →
    I ≤ witt_ideal k y → max 1 (value_group_of_family O fun i => aeval y (F (.inl i))) = max 1 (value_group_of_family O fun i => y (.inl i)) ^ d

namespace geometric_setup_reduction_valuation_roth
variable {k : Type} [Field k] (S : geometric_setup_reduction_valuation_roth k) {Ω : Type} [Field Ω] [Algebra k Ω]

abbrev ι : Type := Fin S.n ⊕ Fin S.M
abbrev R : Type := MvPolynomial S.ι k
def is_pull_family (y : S.ι → Ω) : Prop := S.I ≤ witt_ideal k y
def span_relation_weighted_sum_generators (y : S.ι → Ω) : Prop := witt_ideal k y = S.I
def ack_le_add_iter (y : S.ι → Ω) : S.ι → Ω := fun i => aeval y (S.F i)
def subfield_gen (y : S.ι → Ω) : IntermediateField k Ω := adjoin k (Set.range y)
def push (D : Ideal S.R) : Ideal S.R := D.comap (bind₁ S.F)
def is_good_prime (D : Ideal S.R) : Prop := D.IsPrime ∧ S.I ≤ D ∧ Algebra.trdeg k (S.R ⧸ D) + 1 = S.n
def independent_pair_structure (C : Set (Ideal S.R)) (D : Ideal S.R) : Prop := ∀ j, ∀ c ∈ C, S.push^[j] c ≠ D
def finite_preimage_x (D : Ideal S.R) : Prop := {D' | S.is_good_prime D' ∧ ∃ j, S.push^[j] D' = D}.Finite
def chain_and_tails_property : Prop := ∀ (p : ℕ), p.Prime → (p : k) = 0 → ∀ (Ω : Type) [Field Ω] [Algebra k Ω] (y : S.ι → Ω), S.span_relation_weighted_sum_generators y →
  (adjoin k (Set.range fun i => y (.inl i))).relfinrank (S.subfield_gen y) * S.d ^ S.n < p
def of_target (O : ValuationSubring Ω) (l : ℕ) (y : S.ι → Ω) : Set (S.ι → Ω) :=
  {y' | S.is_pull_family y' ∧ S.ack_le_add_iter^[l] y' = S.ack_le_add_iter^[l] y ∧ ∀ i, O.valuation (y' i - y i) < 1}
def Loc (l : ℕ) (D : Ideal S.R) (e : ℕ) : Prop := ∀ (Ω : Type) [Field Ω] [Algebra k Ω] [IsAlgClosed Ω]
  (y : S.ι → Ω) (O : ValuationSubring Ω), S.span_relation_weighted_sum_generators y → valuation_ideal_condition O y D → (S.of_target O l y).ncard = e
def split_structure (D : Ideal S.R) : Prop := ¬ S.Loc 1 D 1
def is_shift_invariant_sequence (y : ℤ → S.ι → Ω) : Prop := (∀ b, S.span_relation_weighted_sum_generators (y b)) ∧ ∀ b, S.ack_le_add_iter (y (b + 1)) = y b
def bounded_divisibility_equivalence (C : Set (Ideal S.R)) (y y' : ℤ → S.ι → Ω) : Prop := ∀ b (O : ValuationSubring Ω) D D', S.is_good_prime D →
  valuation_ideal_condition O (y b) D → valuation_ideal_condition O (y' b) D' → S.independent_pair_structure C D → S.independent_pair_structure C D' →
    valuation_cover O (S.subfield_gen (y' b)) (S.subfield_gen (y b)) ∧ valuation_cover O (S.subfield_gen (y b)) (S.subfield_gen (y' b))
def single_map_equivalence_data (y y' : ℤ → S.ι → Ω) : Prop := ∃ C : Set (Ideal S.R), C.Finite ∧ ∀ b (O : ValuationSubring Ω) D D', S.is_good_prime D →
  valuation_ideal_condition O (y b) D → valuation_ideal_condition O (y' b) D' → S.independent_pair_structure C D → S.independent_pair_structure C D' → valuation_cover O (S.subfield_gen (y' b)) (S.subfield_gen (y b))
structure compatible_shift_sequences (y y' : ℤ → S.ι → Ω) : Prop where
  h_shift_invariant : S.is_shift_invariant_sequence y
  h_shift_invariant_2 : S.is_shift_invariant_sequence y'
  meet : ∃ a, y a = y' a
  exact : ∃ C : Set (Ideal S.R), C.Finite ∧ S.bounded_divisibility_equivalence C y y'
def nondegenerate_shift_orbit (z : S.ι → k) : Prop := ∀ P ∉ S.I, ∃ (j : ℕ) (z' : S.ι → k), S.is_pull_family z' ∧ S.ack_le_add_iter^[j] z' = z ∧ eval z' P ≠ 0
end geometric_setup_reduction_valuation_roth

def Hom {k ι : Type} [Field k] (I : Ideal (MvPolynomial ι k)) : Prop := ∀ P ∈ I, ∀ m, homogeneousComponent m P ∈ I

structure graded_system (k : Type) [Field k] extends geometric_setup_reduction_valuation_roth k where
  pos : 0 < n
  hom : Hom I
  map_field_element : ∀ i, (F i).IsHomogeneous d

namespace graded_system
variable {k : Type} [Field k] (S : graded_system k)
def strong_nondegeneracy (x : S.ι → k) : Prop := S.is_pull_family x ∧ ∀ (a b m : ℕ) (P : S.R), 0 < b → P.IsHomogeneous m → P ∉ S.I →
  ∃ j, eval (S.ack_le_add_iter^[a + b * j] x) P ≠ 0
def finite_vanishing_set_homogeneous_scaling_prime_ideals : Prop := ∀ x, S.strong_nondegeneracy x → ∀ (m : ℕ) (P : S.R), P.IsHomogeneous m → P ∉ S.I →
  {n | eval (S.ack_le_add_iter^[n] x) P = 0}.Finite
end graded_system

structure Quot {k : Type} [Field k] (S : graded_system k) where
  T : graded_system k
  b : ℕ
  m : ℕ
  b_pos : 0 < b
  deg : T.d = S.d ^ b
  dim : T.n + m = S.n
  D : Ideal (MvPolynomial (S.ι ⊕ T.ι) k)
  prime : D.IsPrime
  left : D.comap (rename Sum.inl) = S.I
  right : D.comap (rename Sum.inr) = T.I
  scale : ∀ (Ω : Type) [Field Ω] [Algebra k Ω] (y : S.ι → Ω) (q : T.ι → Ω) (c c' : Ω),
    D ≤ witt_ideal k (Sum.elim y q) → D ≤ witt_ideal k (Sum.elim (c • y) (c' • q))
  trdeg : Algebra.trdeg k (MvPolynomial (S.ι ⊕ T.ι) k ⧸ D) = S.n + 1
  step : ∀ (Ω : Type) [Field Ω] [Algebra k Ω] (y : S.ι → Ω) (q : T.ι → Ω), witt_ideal k (Sum.elim y q) = D →
    witt_ideal k (Sum.elim (S.ack_le_add_iter^[b] y) (T.ack_le_add_iter q)) = D ∧ quotient_set_of_family q ⊆ adjoin k (quotient_set_of_family y ∪ quotient_set_of_family (T.ack_le_add_iter q))
  surjective_cover : ∀ (Ω : Type) [Field Ω] [Algebra k Ω] [IsAlgClosed Ω] (y : S.ι → Ω) (q : T.ι → Ω), S.is_pull_family y →
    D ≤ witt_ideal k (Sum.elim (S.ack_le_add_iter^[b] y) q) → ∃ q', D ≤ witt_ideal k (Sum.elim y q') ∧ T.ack_le_add_iter q' = q
  fibre : ∀ (Ω : Type) [Field Ω] [Algebra k Ω] (y : S.ι → Ω) (q : T.ι → Ω), D ≤ witt_ideal k (Sum.elim y q) → q ≠ 0 →
    trace_and_rank_formula (adjoin k (quotient_set_of_family q)) (quotient_set_of_family y) ≤ m

end
end reduction_valuation_roth
