import Mathlib

set_option autoImplicit false
namespace almost_complex_lattice_automorphic.LT.R
open Matrix Finset

def base_vectors_list : List (List ℤ) :=
  [[1,0,0,0,0,0,0],[0,1,0,0,0,0,0],[0,0,1,0,0,0,0],[0,0,0,1,0,0,0],[0,0,0,0,1,0,0],[0,0,0,0,0,1,0],[0,0,0,0,0,0,1],
   [1,0,1,0,0,0,0],[0,1,0,1,0,0,0],[0,0,1,1,0,0,0],[0,0,0,1,1,0,0],[0,0,0,0,1,1,0],[0,0,0,0,0,1,1],[1,0,1,1,0,0,0],
   [0,1,1,1,0,0,0],[0,1,0,1,1,0,0],[0,0,1,1,1,0,0],[0,0,0,1,1,1,0],[0,0,0,0,1,1,1],[1,1,1,1,0,0,0],[1,0,1,1,1,0,0],
   [0,1,1,1,1,0,0],[0,1,0,1,1,1,0],[0,0,1,1,1,1,0],[0,0,0,1,1,1,1],[1,1,1,1,1,0,0],[1,0,1,1,1,1,0],[0,1,1,2,1,0,0],
   [0,1,1,1,1,1,0],[0,1,0,1,1,1,1],[0,0,1,1,1,1,1],[1,1,1,2,1,0,0],[1,1,1,1,1,1,0],[1,0,1,1,1,1,1],[0,1,1,2,1,1,0],
   [0,1,1,1,1,1,1],[1,1,2,2,1,0,0],[1,1,1,2,1,1,0],[1,1,1,1,1,1,1],[0,1,1,2,2,1,0],[0,1,1,2,1,1,1],[1,1,2,2,1,1,0],
   [1,1,1,2,2,1,0],[1,1,1,2,1,1,1],[0,1,1,2,2,1,1],[1,1,2,2,2,1,0],[1,1,2,2,1,1,1],[1,1,1,2,2,1,1],[0,1,1,2,2,2,1],
   [1,1,2,3,2,1,0],[1,1,2,2,2,1,1],[1,1,1,2,2,2,1],[1,2,2,3,2,1,0],[1,1,2,3,2,1,1],[1,1,2,2,2,2,1],[1,2,2,3,2,1,1],
   [1,1,2,3,2,2,1],[1,2,2,3,2,2,1],[1,1,2,3,3,2,1],[1,2,2,3,3,2,1],[1,2,2,4,3,2,1],[1,2,3,4,3,2,1],[2,2,3,4,3,2,1]]
def pm (L : List (List ℤ)) : List (List ℤ) := L ++ L.map (·.map Neg.neg)
def list_to_fin_function (n : ℕ) (l : List ℤ) : Fin n → ℤ := fun i => l.getD i 0
def dot_product_eval : List ℤ → List ℤ → ℤ
  | a :: l, b :: m => a * b + dot_product_eval l m
  | _, _ => 0
def uniform_ball : ℕ → List (List ℤ)
  | 0 => [[]]
  | n + 1 => (uniform_ball n).flatMap fun l => [-1 :: l, 0 :: l, 1 :: l]
theorem ofFn_roundtrip {n : ℕ} (x : Fin n → ℤ) : list_to_fin_function n (List.ofFn x) = x := funext fun i => by simp [list_to_fin_function]
theorem dot_product_equals_matrix_vector {n : ℕ} (l : List ℤ) (x : Fin n → ℤ) : dot_product_eval l (List.ofFn x) = list_to_fin_function n l ⬝ᵥ x := by
  induction n generalizing l with
  | zero => cases l <;> rfl
  | succ n i => cases l <;> simp [dot_product_eval, list_to_fin_function, dotProduct, Fin.sum_univ_succ, i]
theorem bounded_entries_in_ternary_vectors {n : ℕ} (x : Fin n → ℤ) (h : ∀ i, -1 ≤ x i ∧ x i ≤ 1) : List.ofFn x ∈ uniform_ball n := by
  induction n with
  | zero => simp [uniform_ball]
  | succ n i =>
    refine List.mem_flatMap.2 ⟨_, i (fun j => x j.succ) fun j => h _, ?_⟩
    have := h 0
    simp only [List.ofFn_succ, List.mem_cons, List.cons.injEq, and_true]
    omega
structure root_system_properties_root_system_killing_form {n : ℕ} (M : Matrix (Fin n) (Fin n) ℤ) (L : List (List ℤ)) (g : ℤ) (d : ℕ) : Prop where
  nd : L.Nodup ∧ ∀ l ∈ L, List.ofFn (list_to_fin_function n l) = l ∧ list_to_fin_function n l ⬝ᵥ M *ᵥ list_to_fin_function n l = 2
  one : ∀ i, List.ofFn (Pi.single i 1 : Fin n → ℤ) ∈ L
  zeta_norm_bounds : ∀ l ∈ L, ∀ i, List.ofFn (list_to_fin_function n l - Pi.single i ((list_to_fin_function n l ᵥ* M) i)) ∈ L
  transpose_relation : ∀ i j, (L.map fun l => (list_to_fin_function n l ᵥ* M) i * list_to_fin_function n l j).sum = if i = j then g else 0
  min : ∀ x ∈ uniform_ball n, (∀ l ∈ L, -1 ≤ dot_product_eval l x ∧ dot_product_eval l x ≤ 1) → x = List.replicate n 0 ∨ L.countP (dot_product_eval · x = 1) = d
def transfer_data_structure_lie_adjugation_intertwining := pm base_vectors_list
def block_matrix_decomposition_2 := pm ((base_vectors_list.filter (·.getD 6 0 = 0)).map (·.take 6))
theorem e7_root_system_verified : root_system_properties_root_system_killing_form CartanMatrix.E₇ transfer_data_structure_lie_adjugation_intertwining 36 27 ∧ transfer_data_structure_lie_adjugation_intertwining.length = 126 :=
  ⟨⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩, by decide +kernel⟩
theorem e6_root_system_verified : root_system_properties_root_system_killing_form CartanMatrix.E₆ block_matrix_decomposition_2 24 16 ∧ block_matrix_decomposition_2.length = 72 :=
  ⟨⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩, by decide +kernel⟩

def matrix_degree_bounded (n : ℕ) : Matrix (Fin (n + 3)) (Fin (n + 3)) ℤ := of fun a => Pi.single ⟨min a (n + 1), by omega⟩ 1 +
  Pi.single ⟨min (a + 1) (n + 2), by omega⟩ (if a.1 = n + 2 then 1 else -1)
theorem d_type_cartan_factorization_property (n : ℕ) : CartanMatrix.D (n + 3) = matrix_degree_bounded n * (matrix_degree_bounded n)ᵀ ∧
    ∀ i j, (∃ v, v ᵥ* matrix_degree_bounded n = Pi.single i 1 + Pi.single j 1) ∧ ∃ v, v ᵥ* matrix_degree_bounded n = Pi.single i 1 - Pi.single j 1 := by
  let M := matrix_degree_bounded n
  let Λ := LinearMap.range M.vecMulLinear
  have r : ∀ a, M a ∈ Λ := fun a => ⟨Pi.single a 1, single_one_vecMul a M⟩
  have s : ∀ i, Pi.single 0 1 - Pi.single i 1 ∈ Λ := fun i => by
    induction i using Fin.induction with
    | zero => simp
    | succ i h =>
      convert add_mem h (r i.castSucc) using 1
      ext j
      have := i.2
      simp only [M, matrix_degree_bounded, of_apply, Pi.add_apply, Pi.sub_apply, Pi.single_apply, Fin.ext_iff, Fin.val_succ, Fin.val_castSucc]
      split_ifs <;> omega
  refine ⟨Matrix.ext fun a b => ?_, fun i j => ⟨(?_ : _ ∈ Λ), (?_ : _ ∈ Λ)⟩⟩
  · change _ = (_ + _) ⬝ᵥ M b
    simp only [M, matrix_degree_bounded, CartanMatrix.D, add_dotProduct, single_dotProduct, of_apply, Pi.add_apply, Pi.single_apply, Fin.ext_iff]
    split_ifs <;> omega
  · convert sub_mem (add_mem (r (Fin.last _)) (add_mem (s ⟨n + 1, by omega⟩) (s (Fin.last _)))) (add_mem (s i) (s j)) using 1
    rw [show M (Fin.last _) = Pi.single ⟨n + 1, by omega⟩ 1 + Pi.single (Fin.last _) 1 from funext fun j => by simp [M, matrix_degree_bounded, Fin.last]]
    abel
  convert sub_mem (s j) (s i) using 1
  abel

end almost_complex_lattice_automorphic.LT.R
