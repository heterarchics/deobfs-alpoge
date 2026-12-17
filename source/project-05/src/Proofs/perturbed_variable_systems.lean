module
public import Proofs.differential_transcendence_construction
public import Proofs.schanuel_span_adjoin
public import Proofs.transcendence_wronskian_heights

@[expose] public section

noncomputable section
namespace valuation_height_bounds_4.derivation_height_main.derivation_interpolation_setup
open NumberField Height Module MvPolynomial bounded_height_framework.V.algebraic_independence_bounding

structure derivation_interpolation_data (r p : ℕ) (γ K : Type) [Field K] [CharZero K] where
  W : γ ⊕ Fin (r + 1) → K
  U : Finset γ
  T : Finset (Fin (r + 1))
  D : T → Derivation ℚ K K
  Λ : Fin (r + 1) → Finset (Fin (r + 1))
  o : Fin (r + 1)
  q : Fin p → Fin (r + 1) → Fin (r + 1) → MvPolynomial (γ ⊕ Fin (r + 1)) ℤ
  J : Option T → T → Fin p

namespace derivation_interpolation_data
variable {r p : ℕ} {γ K : Type} [Field K] [CharZero K] (X : derivation_interpolation_data r p γ K)

def v : X.U ⊕ X.T → K := Sum.elim (fun j => X.W (.inl j)) fun t => X.W (.inr t)

def t_variable_eval (l : Fin (r + 1)) : K := X.W (.inr l)

def base_weighted_sum (i : Fin p) (t : X.T) : K := ∑ l, aeval X.W (X.q i X.o l) * X.D t (X.t_variable_eval l)

def f (s : Option X.T) : K := (Matrix.of fun t t' : X.T => X.base_weighted_sum (X.J s t) t').det

structure valid_induction_hypothesis [Fintype γ] (g : ℕ) : Prop where
  card_le : Fintype.card γ + r + p + 1 ≤ g
  gen_well_defined : gen X.W = ⊤
  indep : AlgebraicIndependent ℚ X.v
  size : ∀ i, bounded_dependence_with_constant g X.v (X.W i)
  dual : ∀ t, (∀ j, X.D t (X.W (.inl j)) = 0) ∧ ∀ t' : X.T, X.D t (X.t_variable_eval t') = if t = t' then 1 else 0
  bounded : ∀ i b l, bounded_height_number_field_structure g (X.q i b l)
  def_height_eq_one : X.t_variable_eval X.o = 1
  base_change_index : ∀ b, X.t_variable_eval b ≠ 0 → (∀ l ∈ X.Λ b, X.t_variable_eval l ≠ 0) ∧ ∀ i t, X.base_weighted_sum i t = witt_derivation_formula (X.Λ b) b X.t_variable_eval
    (fun l => aeval (Sum.elim (fun j => X.W (.inl j)) fun j => X.t_variable_eval j / X.t_variable_eval b) (X.q i b l)) (X.D t)
  h_f_none_ne_zero : X.f none ≠ 0
  jacobian : (Matrix.of fun s t : X.T => X.D t (X.f (some s) / X.f none)).det ≠ 0

def ratio_def (b l : Fin (r + 1)) : K := X.t_variable_eval l / X.t_variable_eval b

def coeff (b : Fin (r + 1)) (i : Fin p) (l : Fin (r + 1)) : K :=
  aeval (Sum.elim (fun j => X.W (.inl j)) (X.ratio_def b)) (X.q i b l)

def perturbed_ratio (b : Fin (r + 1)) (ε : Fin (r + 1) → Bool) (l : Fin (r + 1)) : K :=
  if l ∉ X.Λ b ∧ ε l = true then 1 + X.ratio_def b l else X.ratio_def b l

def action_2 (b : Fin (r + 1)) (ε : Fin (r + 1) → Bool) (l : Fin (r + 1)) : K :=
  if l ∈ X.Λ b then 1 else X.perturbed_ratio b ε l

def param_matrix (b : Fin (r + 1)) (ε : Fin (r + 1) → Bool) (φ : X.T → Fin (r + 1)) : X.U ⊕ X.T → K :=
  Sum.elim (fun j => X.W (.inl j)) fun t => X.perturbed_ratio b ε (φ t)

open Classical in
def dual_basis_prop (shift_deriv : Basis (X.U ⊕ X.T) K (Derivation ℚ K K)) : Prop :=
  (∀ j a, shift_deriv (.inl j) (X.v a) = if a = .inl j then 1 else 0) ∧ ∀ t, shift_deriv (.inr t) = X.D t

variable {F : Type} [Field F]

def generic_ratio (x : Fin (r + 1) → F) (b l : Fin (r + 1)) : F := x l / x b

def generic_coeff_eval (c : γ → F) (x : Fin (r + 1) → F) (b : Fin (r + 1)) (i : Fin p) (l : Fin (r + 1)) : F :=
  aeval (Sum.elim c (generic_ratio x b)) (X.q i b l)

def generic_perturbed_ratio (x : Fin (r + 1) → F) (b : Fin (r + 1)) (ε : Fin (r + 1) → Bool) (l : Fin (r + 1)) : F :=
  if l ∉ X.Λ b ∧ ε l = true then 1 + generic_ratio x b l else generic_ratio x b l

def generic_masked_perturbed_ratio (x : Fin (r + 1) → F) (b : Fin (r + 1)) (ε : Fin (r + 1) → Bool) (l : Fin (r + 1)) : F :=
  if l ∈ X.Λ b then 1 else X.generic_perturbed_ratio x b ε l

def generic_perturbed_map (c : γ → F) (x : Fin (r + 1) → F) (b : Fin (r + 1)) (ε : Fin (r + 1) → Bool)
    (φ : X.T → Fin (r + 1)) : X.U ⊕ X.T → F :=
  Sum.elim (fun j => c j) fun t => X.generic_perturbed_ratio x b ε (φ t)

section Pair
variable [Fintype γ] {g : ℕ}

abbrev pad_with_one : Fin (Fintype.card (γ ⊕ Fin (r + 1)) + 1) → K := schanuel_main_existence_2.cons_one_nonzero_or_one X.W

def index (a : X.U ⊕ X.T) : Fin (Fintype.card (γ ⊕ Fin (r + 1)) + 1) :=
  (Fintype.equivFin (γ ⊕ Fin (r + 1)) (Sum.map Subtype.val Subtype.val a)).succ

def shifted_pair (hX : X.valid_induction_hypothesis g) (shift_deriv : Basis (X.U ⊕ X.T) K (Derivation ℚ K K)) : diophantine_approximation_height_bounds.Pair where
  K := K
  M := Fintype.card (γ ⊕ Fin (r + 1))
  x := X.pad_with_one
  x_zero := by simp [schanuel_main_existence_2.cons_one_nonzero_or_one]
  x_ne b h := by
    induction b using Fin.cases with
    | zero => simp [schanuel_main_existence_2.cons_one_nonzero_or_one] at h
    | succ b => exact schanuel_main_existence_2.nonzero_or_one_ne_zero X.W _ (by simpa [schanuel_main_existence_2.cons_one_nonzero_or_one] using h)
  adjoin_eq_top_4 := (schanuel_main_existence_2.adjoin_cons_one_eq_gen X.W).trans hX.gen_well_defined
  n := Fintype.card (X.U ⊕ X.T)
  shift_deriv := shift_deriv.reindex (Fintype.equivFin _)
  r := 1
  g _ := 1
  deg _ := 0
  homogeneous _ := isHomogeneous_one _ _
  proper := ⟨0, by simp⟩

def index_map_x (hX : X.valid_induction_hypothesis g) (shift_deriv : Basis (X.U ⊕ X.T) K (Derivation ℚ K K)) :
    Fin (X.shifted_pair hX shift_deriv).n → Fin ((X.shifted_pair hX shift_deriv).M + 1) :=
  fun i => X.index ((Fintype.equivFin (X.U ⊕ X.T)).symm i)

def perturbed_var_map_indexed_evaluation (hX : X.valid_induction_hypothesis g) (shift_deriv : Basis (X.U ⊕ X.T) K (Derivation ℚ K K)) (b : Fin (r + 1))
    (ε : Fin (r + 1) → Bool) (φ : X.T → Fin (r + 1)) : Fin (X.shifted_pair hX shift_deriv).n → (X.shifted_pair hX shift_deriv).K :=
  fun i => X.param_matrix b ε φ ((Fintype.equivFin (X.U ⊕ X.T)).symm i)

end Pair

end derivation_interpolation_data

end valuation_height_bounds_4.derivation_height_main.derivation_interpolation_setup
