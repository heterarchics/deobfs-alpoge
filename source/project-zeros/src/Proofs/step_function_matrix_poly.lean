module

public import Proofs.empty_module_placeholder_2

@[expose] public section

open MeasureTheory Filter Topology Polynomial
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace entropy_decomposition_determinant
open normed_smul_metric_space katet_metric_space

def step_function_props.to_module_map {L : Type*} [valued_complete_lattice L] {f : ℝ → L} (h : step_function_props f) : step_function_structure_entropy_decomposition_determinant L := step_function_structure_entropy_decomposition_determinant.intro_2 f h
@[simp] theorem step_function_props.step_eval_eq {L : Type*} [valued_complete_lattice L] {f : ℝ → L} (h : step_function_props f) (a : ℝ) :
    h.to_module_map.step a = f a := rfl
namespace matrix_step_filtration_foundations
variable {K : Type} [Field K] {M : finite_strict_complete_distance.{0} K}

open Classical in
def singletons_iInf {J : Type} [Fintype J] (A : J → M.Sub Unit) : M.Sub J :=
  ⨅ j, (A j).preimage_2 fun (_ : Unit) i => if i = j then 1 else 0
def is_step_function_matrix_step_filtration_foundations (z : M.F) (R : ℕ) : Prop :=
  (∀ a, z.step a = z.step (⌈a⌉ : ℤ)) ∧ z.step (-R) = ⊤ ∧ z.step (R + 1) = ⊥
def trunc_id_of_bounded (R : ℕ) (z : M.F) : M.F := (z.is_rat_trunc R).quantize_step 1 0 one_pos

section Ring
variable {A : Type} [CommRing A] {B : Type} [CommRing B]
def matrix_row_to_poly (g : Matrix (Fin 2) (Fin 2) A) (i : Fin 2) : A[X] := C (g i 0) * X + C (g i 1)
def matrix_from_poly_coeffs (g : Matrix (Fin 2) (Fin 2) A) (e : ℕ) : Matrix (Fin e) (Fin e) A :=
  fun i j =>
  (matrix_row_to_poly g 0 ^ (j : ℕ) * matrix_row_to_poly g 1 ^ (e - 1 - j)).coeff i
def row_vector_from_pair (p : A × A) (e : ℕ) : Matrix Unit (Fin e) A :=
  fun _ i => p.1 ^ (i : ℕ) * p.2 ^ (e - 1 - i)
def poly_coeff_matrix_matrix_step_filtration_foundations (q : A[X]) (e e' : ℕ) : Matrix (Fin e') (Fin e) A :=
  fun r i => (q * X ^ (i : ℕ)).coeff r
def bidiagonal_matrix (α β : A) (e : ℕ) : Matrix (Fin (e + 1)) (Fin e) A := fun i j =>
  (if (i : ℕ) = j + 1 then α else 0) + if (i : ℕ) = j then β else 0
def trunc (A : Type) [CommRing A] (q e : ℕ) : Matrix (Fin q) (Fin e) A :=
  fun i j => if (i : ℕ) = j then 1 else 0
def crt_push_filter (A : Type) [CommRing A] (e i : ℕ) : Matrix Unit (Fin e) A :=
  fun _ j => if (j : ℕ) = i then 1 else 0
end Ring
def matrix_to_pair (g : Matrix (Fin 2) (Fin 2) K) : K × K := (-g 0 1, g 0 0)
def matrix_from_fin3 (s : OnePoint K) : Matrix (Fin 2) (Fin 2) K :=
  s.elim !![0, 1; -1, 0] fun a => !![1, -a; 0, 1]
def def_height_bounds_and_constructions_3 (s : OnePoint K) : K × K := s.elim (1, 0) fun a => (a, 1)

def trunc_times_inverse (g : Matrix (Fin 2) (Fin 2) K) (q e : ℕ) : Matrix (Fin q) (Fin e) K :=
  trunc K q e * (matrix_from_poly_coeffs g e)⁻¹

structure chain_threshold_structure (K : Type) [Field K] where
  q : ℕ
  q_pos : 0 < q
  φ : K ≃+* K
  phi_factorization : ∀ x, φ x = x ^ q
  poly : ∀ s, (X - C s) ^ q = X ^ q - C (φ s)
namespace chain_threshold_structure
def stab_one (K : Type) [Field K] : chain_threshold_structure K := ⟨1, one_pos, RingEquiv.refl K, by simp, by simp⟩
def up_one_order_equiv (K : Type) [Field K] (p : ℕ) [Fact p.Prime] [CharP K p] [PerfectRing K p] : chain_threshold_structure K :=
  ⟨p, (Fact.out : p.Prime).pos, frobeniusEquiv K p, fun _ => rfl, fun s => by
    rw [sub_pow_char, ← C_pow]; rfl⟩
variable (Λ : chain_threshold_structure K)
def Q (f : ℕ) : ℝ≥0 := (Λ.q ^ f : ℕ)
def up (f : ℕ) : OnePoint K → OnePoint K := OnePoint.map Λ.φ^[f]
def tensor_decomposition_full (f : ℕ) : OnePoint K → OnePoint K := OnePoint.map Λ.φ.symm^[f]
theorem lambda_Q_positive (f : ℕ) : 0 < Λ.Q f :=
  Nat.cast_pos.2 (pow_pos Λ.q_pos f)
@[simp] theorem Q_eq_one (f : ℕ) : (stab_one K).Q f = 1 := by
  simp [Q, stab_one]
end chain_threshold_structure

end matrix_step_filtration_foundations
end entropy_decomposition_determinant
