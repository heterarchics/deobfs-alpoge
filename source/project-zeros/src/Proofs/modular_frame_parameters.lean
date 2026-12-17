module

public import Proofs.galois_matrix_unramified_prime
public import Proofs.independent_uniform_measure

@[expose] public section

noncomputable section
open scoped BigOperators

namespace spectral_character_approximation.modular_action_structure.modular_frame_parameters

open entropy_decomposition_determinant entropy_decomposition_determinant.probabilistic_independence_bounds additive_combinatorics_sieve.Field

structure parameter_structure_modular_frame_parameters where
  P : ℕ
  w : ℕ
  υ : ℕ
  a : ℕ
  r : ℕ
  frame_determinant_bounded : ℕ
  lower_bound : 2 ≤ P
  weight_positive : 0 < w
  h_r_ge_one_2 : 1 ≤ r
  h_det_pos : 0 < frame_determinant_bounded

namespace parameter_structure_modular_frame_parameters

variable (S : parameter_structure_modular_frame_parameters)

def Ω : ℕ := S.P ^ S.r * S.w

def N (j : ℕ) : ℕ := S.Ω * S.P ^ (S.a + (S.r - j) * (S.υ + 1))

def scaled_N_def (j : ℕ) : ℕ := S.P ^ (S.r - 1) * S.w * S.P ^ (S.a + (S.r - j) * (S.υ + 1))

def max_power_def : ℕ := S.P ^ (S.a + S.r * (S.υ + 1))

instance P_ne_zero : NeZero S.P := ⟨by have := S.lower_bound; omega⟩

instance omega_ne_zero_x : NeZero S.Ω := ⟨(Nat.mul_pos (pow_pos (Nat.pos_of_ne_zero (NeZero.ne S.P)) _) S.weight_positive).ne'⟩

instance N_ne_zero (j : ℕ) : NeZero (S.N j) :=
  ⟨(Nat.mul_pos (Nat.pos_of_ne_zero (NeZero.ne S.Ω)) (pow_pos (Nat.pos_of_ne_zero (NeZero.ne S.P)) _)).ne'⟩

instance scaled_N_ne_zero (j : ℕ) : NeZero (S.scaled_N_def j) :=
  ⟨(Nat.mul_pos (Nat.mul_pos (pow_pos (Nat.pos_of_ne_zero (NeZero.ne S.P)) _) S.weight_positive) (pow_pos (Nat.pos_of_ne_zero (NeZero.ne S.P)) _)).ne'⟩

instance ne_zero_P_pow : NeZero S.max_power_def := ⟨(pow_pos (Nat.pos_of_ne_zero (NeZero.ne S.P)) _).ne'⟩

instance ne_zero_Q : NeZero S.frame_determinant_bounded := ⟨S.h_det_pos.ne'⟩

instance ne_zero_P_pow_k (k : ℕ) : NeZero (S.P ^ k) := ⟨(pow_pos (Nat.pos_of_ne_zero (NeZero.ne S.P)) _).ne'⟩

end parameter_structure_modular_frame_parameters

variable {D : Type} [Fintype D] [DecidableEq D]

structure local_data_modular_frame_parameters (S : parameter_structure_modular_frame_parameters) (D : Type) [Fintype D] [DecidableEq D] where
  select_vector : product_finite_type → vec_mod_q D S.Ω
  V : product_finite_type → vec_mod_q D S.max_power_def
  A : product_finite_type → (j : Fin S.r) → vec_mod_q D (S.N (j + 1))
  U : product_finite_type → Fin S.r → vec_mod_q D S.frame_determinant_bounded
  unit_interval_measure : uniform_random_variable fun ω => (select_vector ω, V ω, A ω, U ω)

def reduce_mod_q (q : ℕ) {n : ℕ} (x : vec_mod_q D n) : vec_mod_q D q := fun c => (((x c).val : ℕ) : ZMod q)

def reduce_div_mod_m (P m : ℕ) {n : ℕ} (x : vec_mod_q D n) : vec_mod_q D m := fun c => (((x c).val / P : ℕ) : ZMod m)

def prop_to_sign (j : ℕ) : ℤ := (-1) ^ j

def slice_function (P : ℕ) (j : ℕ) (a T : ℤ) : ℤ :=
  if Even j then (T + a % P) % P - a % P else a % P - (a % P - T) % P

namespace local_data_modular_frame_parameters

variable {S : parameter_structure_modular_frame_parameters} (L : local_data_modular_frame_parameters S D)

def local_coefficient (j : ℕ) (ω : product_finite_type) (c : D) : ℤ :=
  if h0 : j = 0 then (S.Ω : ℤ) * ((L.V ω c).val : ℤ)
  else if h : j ≤ S.r then ((L.A ω ⟨j - 1, by omega⟩ c).val : ℤ) else 0

def T : ℕ → product_finite_type → D → ℤ
  | 0 => fun ω c => ((L.select_vector ω c).val : ℤ)
  | j + 1 => fun ω c => (T j ω c - slice_function S.P j (L.local_coefficient j ω c) (T j ω c)) / S.P

def X (j : ℕ) : product_finite_type → vec_mod_q D (S.N j) := fun ω c => ((L.local_coefficient j ω c + prop_to_sign j * L.T j ω c : ℤ) : ZMod (S.N j))

def X' (j : ℕ) : product_finite_type → vec_mod_q D (S.N j) := fun ω c =>
  L.X j ω c + (S.P : ZMod (S.N j)) * (((L.X (j + 1) ω c).val : ℕ) : ZMod (S.N j))

def δ (j : ℕ) : product_finite_type → vec_mod_q D S.P := fun ω c => ((L.local_coefficient j ω c + prop_to_sign j * L.T j ω c : ℤ) : ZMod S.P)

def H (j : ℕ) : product_finite_type → vec_mod_q D (S.scaled_N_def j) := fun ω c => ((L.local_coefficient j ω c / S.P + L.local_coefficient (j + 1) ω c : ℤ) : ZMod (S.scaled_N_def j))

def lift_to_power (k : ℕ) : product_finite_type → vec_mod_q D (S.P ^ k) := fun ω => reduce_mod_q (S.P ^ k) (L.select_vector ω)

end local_data_modular_frame_parameters

end spectral_character_approximation.modular_action_structure.modular_frame_parameters
