import Mathlib

noncomputable section

open Polynomial Finset Function
open scoped Classical

namespace bounded_height_framework.partial_fraction_and_approximation_framework

structure chain_and_tails_property {L : Type} [Field L] (v : AbsoluteValue L ℝ) : Prop where
  lattice_hom_data : IsNonarchimedean v
  nat : ∀ m : ℕ, m ≠ 0 → v (m : L) = 1

section Points
variable {L ι : Type} [Field L] [Fintype ι] (v : AbsoluteValue L ℝ) (B : ι → L)

def valuation_log_sup (r : ι → L) (z : L) : L := ∑ p, r p / (z - B p)
def adjoin_inverse_eval (z : L) : ℝ := ⨅ p, v (z - B p)
def choice_admissibility (r : ι → L) (κ : ℝ) : Prop := ∀ z, (∀ p, z ≠ B p) → v (valuation_log_sup B r z) * adjoin_inverse_eval v B z ^ 2 ≤ κ
def decreasing_sequence_condition (β : ι → L) : Prop := ∀ p q, v (β p - β q) ≤ v (B p - B q)
end Points

def resultant_like_determinant {L : Type} [Field L] {e : ℕ} (f : L[X]) (g : Fin e → L[X]) : L :=
  (Matrix.of fun (i j : Fin (e + 2)) =>
    ((Fin.cons (1 - derivative f) (Fin.cons (f - X * derivative f) g : Fin (e + 1) → L[X]) :
      Fin (e + 2) → L[X]) i).coeff j).det

structure periodic_orbit_structure (L : Type) [Field L] (e n : ℕ) where
  f : L[X]
  x : ZMod n → L
  pos : 1 ≤ e
  two : 2 ≤ n
  deg : f.natDegree = e + 1
  inj : Injective x
  step : ∀ a, f.eval (x a) = x (a + 1)

namespace periodic_orbit_structure
variable {L : Type} [Field L] {e n : ℕ} [NeZero n] (Z : periodic_orbit_structure L e n)

def shift_deriv (a : ZMod n) : L := (derivative Z.f).eval (Z.x a)
def summand_weight : L := ∏ a, Z.shift_deriv a
def trivial_square_zero_spec (g : L[X]) (β : ZMod n → L) : Prop :=
  g.natDegree ≤ e + 1 ∧ ∀ a, β (a + 1) = g.eval (Z.x a) + Z.shift_deriv a * β a
def peeling_degree_n_element (S : Finset (ZMod n)) : L := ∏ a ∈ S, ∏ b ∈ S with a.val < b.val, (Z.x a - Z.x b)
def lower_step_map (p : ZMod n × Finset (ZMod n)) : Finset (ZMod n) := ((univ \ p.2).erase p.1).erase (p.1 + 1)
def theta_shift_product (p : ZMod n × Finset (ZMod n)) : L := Z.peeling_degree_n_element p.2 * ∏ t ∈ lower_step_map p, Z.shift_deriv t
end periodic_orbit_structure

def valid_pairs (e n : ℕ) [NeZero n] : Finset (ZMod n × Finset (ZMod n)) :=
  {p | #p.2 = e + 1 ∧ p.1 ∉ p.2 ∧ p.1 + 1 ∉ p.2}
def special_pair_condition (e n : ℕ) [NeZero n] (S : Finset (ZMod n)) : Prop :=
  (0, S) ∈ valid_pairs e n ∧ (Even n → ∃ j ∈ S, j + (n / 2 : ℕ) ∈ S)
def action_2 (e n : ℕ) [NeZero n] : ℕ := #(valid_pairs e n) * (n + 1)

namespace periodic_orbit_structure
variable {L : Type} [Field L] {e n : ℕ} [NeZero n] (Z : periodic_orbit_structure L e n) (v : AbsoluteValue L ℝ)

def root_element (S : Finset (ZMod n)) : L :=
  (∏ j, Z.theta_shift_product (j, S.image (· + j))) * (1 - Z.summand_weight⁻¹) ^ (n - (e + 3))
def jac_times_prod (S : Finset (ZMod n)) : L := Z.root_element S ^ #(valid_pairs e n) * ∏ p ∈ valid_pairs e n, Z.theta_shift_product p
def min_val_distance (a : ZMod n) : ℝ := ⨅ b : {b // b ≠ a}, v (Z.x a - Z.x b)
def eventually_proj_converges : Prop := (∀ k, v (Z.f.coeff k) ≤ 1) ∧ v Z.f.leadingCoeff = 1 ∧ (∀ a, v (Z.x a) ≤ 1) ∧
  ∀ a b, a ≠ b → v (Z.x a - Z.x b) = 1
end periodic_orbit_structure

structure split_structure (L : Type) [Field L] (e n : ℕ) extends periodic_orbit_structure L e n where
  c : Fin e → L
  split : derivative f = C ((e + 1 : ℕ) * f.leadingCoeff) * ∏ j, (X - C (c j))
  reduced_matrix_construction : Injective (Sum.elim x fun j => f.eval (c j))

namespace split_structure
variable {L : Type} [Field L] {e n : ℕ} [NeZero n] (Z : split_structure L e n) (v : AbsoluteValue L ℝ)

def B : ZMod n ⊕ Fin e → L := Sum.elim Z.x fun j => Z.f.eval (Z.c j)
def ext (g : L[X]) (β : ZMod n → L) : ZMod n ⊕ Fin e → L := Sum.elim β fun j => g.eval (Z.c j)
def push (r : ZMod n → L) : ZMod n ⊕ Fin e → L := Sum.elim (fun a => r (a - 1) / Z.shift_deriv (a - 1))
  fun j => valuation_log_sup Z.x r (Z.c j) / (derivative (derivative Z.f)).eval (Z.c j)
def extend_r_to_sum (r : ZMod n → L) : ZMod n ⊕ Fin e → L := Sum.elim r 0 - Z.push r
def discriminant_product_evaluation_maps_and_weighted_bounds : L := ∏ i, ∏ j with i < j, (Z.c i - Z.c j)
def of_target (j : Fin e) : ℝ :=
  ⨅ p : {p : ZMod n ⊕ Fin e // ∀ i, p = Sum.inr i → i < j}, v (Z.B (Sum.inr j) - Z.B p)
def weighted_max_bound (z : L) (s : ℝ) : ℝ := v Z.f.leadingCoeff * ∏ j, max s (v (z - Z.c j))
def scaled_weighted_bound (z : L) (s : ℝ) : ℝ := s * Z.weighted_max_bound v z s
def count_close_points (z : L) (s : ℝ) : ℕ := #{j | v (z - Z.c j) ≤ s}
def bound : ℝ := v Z.f.leadingCoeff ^ 2 * (∏ j, Z.of_target v j) / (v Z.summand_weight * v Z.discriminant_product_evaluation_maps_and_weighted_bounds)
def modified_energy_functional (p : ZMod n × Finset (ZMod n)) : ℝ :=
  Z.weighted_max_bound v (Z.x p.1) (v (Z.x p.1 - Z.x (p.1 + 1))) * ∏ t ∈ periodic_orbit_structure.lower_step_map p, Z.weighted_max_bound v (Z.x t) (Z.min_val_distance v t)
def stewart_theorem_identity (S : Finset (ZMod n)) : Prop := ∀ a s, 0 < s →
  #{b ∈ S | v (Z.x a - Z.x b) ≤ s} = Z.count_close_points v (Z.x a) s ∨ #{b ∈ S | v (Z.x a - Z.x b) ≤ s} = Z.count_close_points v (Z.x a) s + 1
def Top (r : ZMod n → L) (M : ℝ) (a : ZMod n) (s : ℝ) : Prop :=
  0 < s ∧ ∃ z, v (z - Z.x a) = s ∧ adjoin_inverse_eval v Z.x z = s ∧ v (valuation_log_sup Z.x r z) * s ^ 2 = M
structure witt_congruence_pair (r : ZMod n → L) (M : ℝ) : Prop where
  sum : ∑ a, r a = 0
  small : choice_admissibility v Z.x r M
  approximation_valuation_monotone : ∃ κ, 0 ≤ κ ∧ κ < M ∧ choice_admissibility v Z.B (Z.extend_r_to_sum r) κ
structure chain_of_boxes (max_distance : ZMod n → ℝ) : Prop where
  val : ∀ a, ∃ s : L, s ≠ 0 ∧ v s = max_distance a
  step : ∀ a, Z.scaled_weighted_bound v (Z.x a) (max_distance a) = max_distance (a + 1)
  factor_coefficient_valuation_bound : ∃ a, 0 < Z.count_close_points v (Z.x a) (max_distance a)
structure Integral (q : ℝ) : Prop where
  pos : 0 < q
  lt : q < 1
  pair : ∀ a b, a ≠ b → ∃ z : ℤ, v (Z.x a - Z.x b) = q ^ z
  shift_deriv : ∀ a, ∃ z : ℤ, v (Z.shift_deriv a) = q ^ z
  weighted_max_bound : ∀ a b, a ≠ b → ∃ z : ℤ, Z.weighted_max_bound v (Z.x a) (v (Z.x a - Z.x b)) = q ^ z
structure surjective_valuation_structure (q W : ℝ) : Prop where
  quotient_property : chain_and_tails_property v
  three : 2 ≤ e
  long : e + 3 ≤ n
  zero : Z.x 0 = 0
  one : Z.x 1 = 1
  int : Z.Integral v q
  pair_AD_satisfies : ∃ t : L, v t = q
  pow : ∃ z : ℤ, W = q ^ z
  le : W ≤ Z.bound v
  good : Z.eventually_proj_converges v → W ≤ q
def size (W : ℝ) (p : ZMod n × Finset (ZMod n)) : ℝ :=
  W * v (Z.peeling_degree_n_element p.2) * ∏ t ∈ periodic_orbit_structure.lower_step_map p, Z.weighted_max_bound v (Z.x t) (Z.min_val_distance v t)
def divisor_condition_evaluation_maps_and_weighted_bounds (q : ℝ) (m : ℕ) : Prop := m ∣ n ∧ e + 1 ≤ m ∧ m < n ∧ (∀ a, v (Z.x a) ≤ 1) ∧ (∀ a, v (Z.shift_deriv a) = 1) ∧
  (∀ a b, v (Z.x a - Z.x b) < 1 ↔ ∃ k : ℕ, b = a + (k * m : ℕ)) ∧ v (Z.summand_weight - 1) ≤ q ^ (n / m)
end split_structure

end bounded_height_framework.partial_fraction_and_approximation_framework
