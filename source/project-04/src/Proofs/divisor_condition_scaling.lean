import Proofs.derivation_valuation_bound_2
import Proofs.transcendence_basis_transfer_2
set_option autoImplicit false

namespace transcendence_main_conjectures.divisor_filtered_submodules.C
open derivation_approximation_framework Set transcendence_bounded_freeness.dual_pair_separation.J
variable {k K σ ι : Type} [Field k] [Field K] [Algebra k K] [Fintype σ] [DecidableEq σ] [Fintype ι] {z : σ → K}
  {D : σ → Derivation k K K} {μ : ValuationSubring K → ℕ} {m : ℕ} {w w' : ∀ O : ValuationSubring K, O.ValueGroup} {g : K}

theorem generic_point_preservation (h : type_g D μ m w g) {a : K} (l : ∀ O, derivation_on_ideal_derivation_extension_algebraic k O → O.valuation a * w O ≤ w' O) : type_g D μ m w' (a * g) :=
  fun O o π u => mul_assoc a g _ ▸ (h O o π u).smul (l O o)

theorem degree_bound_s : type_g D μ 0 (fun _ => 1) 1 := fun O _ π _ => pred_zero_iff.2 (by simp)

theorem low {y : ι → K} (h : ∀ a ∈ insert 1 (range y), type_g D μ m (fun _ => 1) (g * a)) :
    type_g D μ m (fun O => (ht y O)⁻¹) g := fun O o π u => by
  obtain ⟨β, a, b, c⟩ := height_attained y O
  have := (h β a O o π u).smul (g' := β⁻¹) (γ' := (ht y O)⁻¹) (by rw [mul_one, map_inv₀, c])
  rwa [mul_right_comm, mul_comm β⁻¹, mul_inv_cancel_right₀ b] at this

variable [CharZero k] (differential_ideal_condition_holds_algebraic_independence_transfer_4 : def_differential_ideal_condition) (f : tangent_space_structure z D)
include differential_ideal_condition_holds_algebraic_independence_transfer_4 f

theorem divisor_multiplicative {m' : ℕ} {g' : K} (h : type_g D μ m w g) (h' : type_g D μ m' w' g') : type_g D μ (m + m') (fun O => w O * w' O) (g * g') :=
  ((differential_ideal_condition_holds_algebraic_independence_transfer_4 k K f.fg σ z D f μ m w).2.2 g h).1 m' w' g' h'

theorem derivation_power_rule_divisor_conditions_and_filtered_submodules (h : type_g D μ m w g) (n : ℕ) : type_g D μ (m * n) (fun O => w O ^ n) (g ^ n) := by
  induction n with
  | zero => simpa using degree_bound_s
  | succ n ih => simpa only [← pow_succ, ← Nat.mul_succ] using divisor_multiplicative differential_ideal_condition_holds_algebraic_independence_transfer_4 f ih h

theorem transcendence_basis_constant_bound (lifted_char_poly_eval : implies_full_data) (height_function_diameter_properties_from_analyticity : height_function_diameter_properties_derivation_approximation_framework) {y : σ → K} (tb : IsTranscendenceBasis k y) (n : g ≠ 0)
    (h : type_g D μ m (fun O => (ht y O)⁻¹) g) : ∃ c ≠ 0, type_g D μ (m * (2 * Fintype.card σ) + 1) (fun _ => 1) c := by
  obtain ⟨⟨D', f', -⟩, r⟩ := lifted_char_poly_eval k K f.fg σ y tb
  have := divisor_multiplicative differential_ideal_condition_holds_algebraic_independence_transfer_4 f (derivation_power_rule_divisor_conditions_and_filtered_submodules differential_ideal_condition_holds_algebraic_independence_transfer_4 f h (2 * Fintype.card σ)) ((differential_ideal_condition_holds_algebraic_independence_transfer_4 k K f.fg σ z D f μ 1 fun O => ht y O ^ (2 * Fintype.card σ)).2.1
    (wronskian_det_derivation_valuation_bounds_6 D y) fun O o => ((height_function_diameter_properties_from_analyticity k K f.fg σ y D' f' O o).1).imp fun u p => ⟨p.1, by
      rw [(r z D f).2 D' f' u, pow_one, map_mul, mul_left_comm]
      exact le_mul_of_one_le_right' (by simpa using p.2)⟩)
  exact ⟨_, mul_ne_zero one_ne_zero (mul_ne_zero (pow_ne_zero _ n) (r z D f).1), generic_point_preservation this fun O _ => by
    rw [map_one, one_mul, ← mul_pow, inv_mul_cancel₀ (height_pos_derivation_approximation_framework y O).ne', one_pow]⟩

theorem den (tag_of : uniform_bounded_property) {y : σ → K} (tb : IsTranscendenceBasis k y) (n : g ≠ 0) (h : type_g D μ m (fun O => (ht y O)⁻¹) g)
    (x : ι → K) : ∃ d ≠ 0, ∃ L, ∀ a ∈ insert 1 (range x), type_g D μ (m * L) (fun _ => 1) (d * a) := by
  obtain ⟨d, d0, L, hL⟩ := tag_of k K σ ι y x fun i => tb.isAlgebraic_field.isAlgebraic _
  refine ⟨d * g ^ L, mul_ne_zero d0 (pow_ne_zero _ n), L, fun a m => mul_right_comm d a _ ▸ generic_point_preservation (derivation_power_rule_divisor_conditions_and_filtered_submodules differential_ideal_condition_holds_algebraic_independence_transfer_4 f h L) fun O o => ?_⟩
  rw [inv_pow, mul_inv_le_iff₀ (pow_pos (height_pos_derivation_approximation_framework y O) L), one_mul, map_mul]
  refine le_trans (mul_le_mul' le_rfl ?_) (hL O o.2)
  obtain rfl | ⟨i, rfl⟩ := m
  exacts [(map_one _).trans_le (height_one_le_derivation_approximation_framework x O), valuation_le_height x O i]

end transcendence_main_conjectures.divisor_filtered_submodules.C
