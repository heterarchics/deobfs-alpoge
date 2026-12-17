module
public import Proofs.transcendence_wronskian_heights

@[expose] public section

noncomputable section
namespace bounded_height_framework.V.adelic_transcendence_setup
open NumberField Module diophantine_approximation_height_bounds Filter Matrix

structure ultrafilter_limit_field_structure (U : Ultrafilter ℕ) (J : ℕ → ℝ) (F : ℕ → Type) [∀ i, Field (F i)] [∀ i, NumberField (F i)] :
    Type 1 where
  L : Type
  [field : Field L]
  [charZero : CharZero L]
  val : ∀ i, L → F i
  val_one : ∀ᶠ i in U, val i 1 = 1
  val_add : ∀ x y, ∀ᶠ i in U, val i (x + y) = val i x + val i y
  val_mul : ∀ x y, ∀ᶠ i in U, val i (x * y) = val i x * val i y
  bounded : ∀ x, ∃ C : ℝ, ∀ᶠ i in U, ht (val i x) ≤ C * J i
  complete : ∀ (a : ∀ i, F i) (C : ℝ), (∀ᶠ i in U, ht (a i) ≤ C * J i) → ∃ x, ∀ᶠ i in U, val i x = a i

attribute [instance] ultrafilter_limit_field_structure.field ultrafilter_limit_field_structure.charZero

def ultrafilter_limit_field_structure.height_bound_algebraic_independence {U : Ultrafilter ℕ} {J : ℕ → ℝ} {F : ℕ → Type} [∀ i, Field (F i)] [∀ i, NumberField (F i)]
    (𝔸 : ultrafilter_limit_field_structure U J F) (x : 𝔸.L) : Prop := ∀ ε > (0 : ℝ), ∀ᶠ i in U, ht (𝔸.val i x) ≤ ε * J i

def weighted_norm_adelic_transcendence_setup (w : Option Nat.Primes) (x : ℚ) : ℝ := w.elim |(x : ℝ)| fun q => (padicNorm q x : ℚ)

structure number_field_setup : Type 1 where
  U : Ultrafilter ℕ
  J : ℕ → ℝ
  tendsto : Tendsto J U atTop
  𝔸 : ultrafilter_limit_field_structure U J fun _ => ℚ
  E : ℕ → Finset Nat.Primes
  η : ℝ
  mass : ∀ᶠ i in U, ∑ q ∈ E i, Real.log (q : ℕ) ≤ η * J i

structure structure_submodule_embedding_data (𝒮 : number_field_setup) : Type 1 where
  K : Type
  [field : Field K]
  [charZero : CharZero K]
  ι : K →+* 𝒮.𝔸.L
  κ : IntermediateField ℚ K
  mem_iff : ∀ x, x ∈ κ ↔ 𝒮.𝔸.height_bound_algebraic_independence (ι x)
  surjective_cover : ∀ y, 𝒮.𝔸.height_bound_algebraic_independence y → ∃ x, ι x = y
  fg : (⊤ : IntermediateField κ K).FG
  s : ℕ
  T : Fin s → K
  basis : IsTranscendenceBasis κ T
  D : Fin s → Derivation ℚ K K
  vertical : ∀ i, ∀ x ∈ κ, D i x = 0
  dual : ∀ i j, D i (T j) = if i = j then 1 else 0

attribute [instance] structure_submodule_embedding_data.field structure_submodule_embedding_data.charZero

namespace structure_submodule_embedding_data
variable {𝒮 : number_field_setup} (X : structure_submodule_embedding_data 𝒮)

def fiber_data_structure (Φ : Finset X.K) : Prop :=
  (∀ f ∈ Φ, f ≠ 0) ∧ ∀ i, X.T i ∈ Φ ∧ 1 + X.T i ∈ Φ ∧ 1 + (X.T i)⁻¹ ∈ Φ

def valid_row_add_condition (i : ℕ) (w : Option Nat.Primes) (f : X.K) : Prop :=
  ∀ q, w = some q → q ∉ 𝒮.E i → weighted_norm_adelic_transcendence_setup w (𝒮.𝔸.val i (X.ι f)) = 1

def log_derivatives {r : ℕ} (v : Fin r → Derivation ℚ X.K X.K) (f : X.K) : Fin r → 𝒮.𝔸.L := fun a => X.ι (v a f / f)

def max_det_norm {r : ℕ} (Φ : Finset X.K) (m : X.K → Fin r → 𝒮.𝔸.L) (i : ℕ) (w : Option Nat.Primes) : ℝ :=
  ⨆ f : {f : Fin r → X.K // ∀ k, f k ∈ Φ ∧ X.valid_row_add_condition i w (f k)},
    weighted_norm_adelic_transcendence_setup w (𝒮.𝔸.val i (Matrix.of fun a k => m (f.1 k) a).det)

def atom_2 {r : ℕ} (Φ : Finset X.K) (m : X.K → Fin r → 𝒮.𝔸.L) : ℝ :=
  limsup (fun i => (∑ᶠ w, Real.log (X.max_det_norm Φ m i w)) / 𝒮.J i) 𝒮.U

def noncontracting_embedding {r : ℕ} (Φ : Finset X.K) (m : X.K → Fin r → 𝒮.𝔸.L) (a : Fin r) (μ : ℝ) : Prop :=
  ∀ᶠ i in 𝒮.U, ∀ w, ∀ f ∈ Φ, X.valid_row_add_condition i w f →
    weighted_norm_adelic_transcendence_setup w (𝒮.𝔸.val i (m f a)) ≤ w.elim (Real.exp (μ * 𝒮.J i)) fun _ => 1

def invertible_bounded {r : ℕ} (Φ : Finset X.K) (v : Fin r → Derivation ℚ X.K X.K) (μ : ℝ) : Prop :=
  ∃ e : Matrix (Fin r) (Fin r) 𝒮.𝔸.L, e.det ≠ 0 ∧ ∀ a, X.noncontracting_embedding Φ (fun f => e *ᵥ X.log_derivatives v f) a μ

def admissible_data_condition_linear_recurrence_and_polynomial_bounds {r : ℕ} (v : Fin r → Derivation ℚ X.K X.K) : Prop :=
  (∀ a, ∀ x ∈ X.κ, v a x = 0) ∧ LinearIndependent X.K v

def lie_closed {r : ℕ} (v : Fin r → Derivation ℚ X.K X.K) : Prop :=
  X.admissible_data_condition_linear_recurrence_and_polynomial_bounds v ∧ ∀ a b, ⁅v a, v b⁆ ∈ Submodule.span X.K (Set.range v)

def defect_at_b {r : ℕ} (Φ : Finset X.K) (v : Fin r → Derivation ℚ X.K X.K) : ℝ :=
  X.atom_2 Φ (X.log_derivatives X.D) - X.atom_2 Φ (X.log_derivatives v)

def completable_to_basis {r : ℕ} (v : Fin r → Derivation ℚ X.K X.K) : Prop :=
  ∃ (b : ℕ) (t : Fin b → X.K), b + r = X.s ∧ AlgebraicIndependent X.κ t ∧ ∀ a k, v a (t k) = 0
end structure_submodule_embedding_data

def adelic_ring_exists : Prop := ∀ (U : Ultrafilter ℕ) (J : ℕ → ℝ) (F : ℕ → Type) [∀ i, Field (F i)]
  [∀ i, NumberField (F i)], Tendsto J U atTop → Nonempty (ultrafilter_limit_field_structure U J F)

def field_generation_and_discriminant_condition : Prop := ∀ 𝒮 : number_field_setup, (∀ y : Finset 𝒮.𝔸.L, ∃ X : structure_submodule_embedding_data 𝒮,
    X.ι.fieldRange = Subfield.closure ({x | 𝒮.𝔸.height_bound_algebraic_independence x} ∪ y)) ∧ ∀ X : structure_submodule_embedding_data 𝒮, X.lie_closed X.D

open Classical in
def log_sum_bounded_by_epsilon : Prop := ∀ (𝒮 : number_field_setup) (X : structure_submodule_embedding_data 𝒮) (B : Type) [Fintype B] (ξ : B → Fin X.s → X.K),
  (∀ β, wronskian_determinant_diophantine_approximation_framework_2_2 X.D (ξ β) ≠ 0) → ∀ ε > (0 : ℝ), ∀ᶠ i in 𝒮.U, ∀ b : Option Nat.Primes → B,
    ∑ᶠ w, (Real.log (weighted_norm_adelic_transcendence_setup w (𝒮.𝔸.val i (X.ι (wronskian_determinant_diophantine_approximation_framework_2_2 X.D (ξ (b w)))))) -
      w.elim 0 fun q => if ∃ k, weighted_norm_adelic_transcendence_setup w (𝒮.𝔸.val i (X.ι (ξ (b w) k))) ≠ 1 then Real.log (q : ℕ) else 0) ≤ ε * 𝒮.J i

def log_sum_monotonicity : Prop := ∀ (𝒮 : number_field_setup) (X : structure_submodule_embedding_data 𝒮) (Φ Φ' : Finset X.K) (r : ℕ) (v : Fin r → Derivation ℚ X.K X.K),
  X.fiber_data_structure Φ → X.fiber_data_structure Φ' → Φ ⊆ Φ' → X.admissible_data_condition_linear_recurrence_and_polynomial_bounds v → X.defect_at_b Φ v ≤ X.defect_at_b Φ' v

def germ_existence_condition : Prop := ∀ (𝒮 : number_field_setup) (X : structure_submodule_embedding_data 𝒮) (Φ : Finset X.K) (r : ℕ)
  (v : Fin r → Derivation ℚ X.K X.K) (lam : ℝ), 0 < lam → X.fiber_data_structure Φ → X.lie_closed v →
    (∀ Φ', X.fiber_data_structure Φ' → Φ ⊆ Φ' → X.invertible_bounded Φ' v (-lam)) → X.completable_to_basis v

def main_assembly_and_implication_chain : Prop := ∀ (𝒮 : number_field_setup) (X : structure_submodule_embedding_data 𝒮) (Φ : Finset X.K) (r : ℕ) (v : Fin r → Derivation ℚ X.K X.K),
  X.fiber_data_structure Φ → X.admissible_data_condition_linear_recurrence_and_polynomial_bounds v → X.completable_to_basis v → X.defect_at_b Φ v ≤ 𝒮.η

def bounded_degree_inequality : Prop := ∀ (𝒮 : number_field_setup) (X : structure_submodule_embedding_data 𝒮) (Φ : Finset X.K), X.fiber_data_structure Φ →
  ∀ ε > (0 : ℝ), X.invertible_bounded Φ X.D (𝒮.η + ε)

def log_sum_bound_from_preliminaries : Prop := dual_derivations_exist_diophantine_approximation_framework_2 → matrix_word_data {1} → log_sum_bounded_by_epsilon

end bounded_height_framework.V.adelic_transcendence_setup
