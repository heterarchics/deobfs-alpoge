module
public import Proofs.projective_nullstellensatz
public import Proofs.diophantine_approx_bound_2

@[expose] public section

noncomputable section

namespace bounded_height_framework.effective_nullstellensatz_projective.good_hypothesis

open diophantine_approximation_height_bounds MvPolynomial Module

structure ranked_field_data (R : ℕ) : Type 1 where
  K : Type
  [field : Field K]
  [charZero : CharZero K]
  x : Fin (R + 1) → K
  x_zero : x 0 = 1
  x_ne : ∀ i, x i ≠ 0
  adjoin_eq_top_2 : IntermediateField.adjoin ℚ (Set.range x) = ⊤

attribute [instance] ranked_field_data.field ranked_field_data.charZero

variable {R : ℕ}

def ranked_field_data.algebraic_dependence_condition_derivations_transcendence_basis (Q : ranked_field_data R) {F : Type} [Field F] [CharZero F] (T : Set (Fin (R + 1) → F)) :
    Prop :=
  ∀ G : MvPolynomial (Fin (R + 1)) ℚ, (∀ v ∈ T, aeval v G = 0) → aeval Q.x G = 0

def ranked_field_data.hom_dense_approximation (Q : ranked_field_data R) {F : Type} [Field F] [CharZero F] (T : Set (Fin (R + 1) → F)) :
    Prop :=
  ∀ A : Subalgebra ℚ Q.K, A.FG → ∀ hA : ∀ i, Q.x i ∈ A,
    {v ∈ T | ¬ ∃ φ : A →ₐ[ℚ] F, ∀ i, φ ⟨Q.x i, hA i⟩ = v i}.Finite

def ranked_field_data.trivial_pair_construction_derivations_transcendence_basis (Q : ranked_field_data R) (n : ℕ) (shift_deriv : Basis (Fin n) Q.K (Derivation ℚ Q.K Q.K)) : Pair where
  K := Q.K
  M := R
  x := Q.x
  x_zero := Q.x_zero
  x_ne := Q.x_ne
  adjoin_eq_top_2 := Q.adjoin_eq_top_2
  n := n
  shift_deriv := shift_deriv
  r := 1
  g := fun _ => 1
  deg := fun _ => 0
  homogeneous := fun _ => isHomogeneous_one _ _
  proper := ⟨0, by simp⟩

def cone_connection_matrix {K : Type} [Field K] [CharZero K] {ι : Type} {n k : ℕ} (x : ι → K) (shift_deriv : Fin n → Derivation ℚ K K)
    (e : Fin k → ι) (I : Fin (n + 1) → Fin k) : K :=
  wronskian_determinant_effective_nullstellensatz_projective (x ∘ e) (fun j i => shift_deriv j (x (e i))) I

def option_elim_to_sum {F : Type} [Field F] {k : ℕ} (z : Fin k → F) (θ : F) : Fin (k + 2) → F :=
  Fin.cons (α := fun _ => F) 1 (Fin.snoc (α := fun _ => F) z θ)

def embed_fin_succ_succ {k : ℕ} (l : Fin k) : Fin (k + 2) := l.castSucc.succ

theorem recursive_seq_at_embedded_index {F : Type} [Field F] {k : ℕ} (z : Fin k → F) (θ : F) (l : Fin k) :
    option_elim_to_sum z θ (embed_fin_succ_succ l) = z l := by
  simp [option_elim_to_sum, embed_fin_succ_succ]

theorem recursive_seq_at_zero {F : Type} [Field F] {k : ℕ} (z : Fin k → F) (θ : F) : option_elim_to_sum z θ 0 = 1 := by
  simp [option_elim_to_sum]

theorem recursive_seq_at_last {F : Type} [Field F] {k : ℕ} (z : Fin k → F) (θ : F) : option_elim_to_sum z θ (Fin.last (k + 1)) = θ := by
  rw [← Fin.succ_last]
  simp [option_elim_to_sum]

end bounded_height_framework.effective_nullstellensatz_projective.good_hypothesis
