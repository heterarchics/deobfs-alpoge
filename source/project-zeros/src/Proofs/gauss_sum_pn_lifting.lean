module
public import Proofs.cone_construction_properties
public import Proofs.independence_factorization

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace additive_combinatorics_sieve.convolution_product_pairing
open entropy_decomposition_determinant entropy_decomposition_determinant.probabilistic_independence_bounds entropy_decomposition_determinant.module_map_teichmuller normed_smul_metric_space katet_metric_space

variable {p : ℕ} [Fact p.Prime] {n : ℕ}

def lift_mod_pn_plus_one (n : ℕ) (t : ZMod p) (r : ZMod (p ^ n)) : ZMod (p ^ (n + 1)) :=
  (t.val : ZMod (p ^ (n + 1))) + up p n r

theorem lift_mod_zero_recovers_t (t : ZMod p) (r : ZMod (p ^ n)) : tensor_decomposition_constrained p 0 (lift_mod_pn_plus_one n t r) = t := by
  unfold lift_mod_pn_plus_one
  rw [(trunc_up_complement n _ r).2]
  have ht : t.val < p ^ (n + 1) :=
    (ZMod.val_lt t).trans_le (Nat.le_self_pow (Nat.succ_ne_zero n) p)
  unfold tensor_decomposition_constrained
  rw [ZMod.val_natCast, Nat.mod_eq_of_lt ht, pow_zero, Nat.div_one, ZMod.natCast_zmod_val]

theorem lift_mod_n_recovers_r (t : ZMod p) (r : ZMod (p ^ n)) : divide_to_zmod_p_pow_j p n (lift_mod_pn_plus_one n t r) = r := by
  unfold lift_mod_pn_plus_one
  rw [(trunc_up_complement n _ r).1]
  have ht : t.val < p ^ (n + 1) :=
    (ZMod.val_lt t).trans_le (Nat.le_self_pow (Nat.succ_ne_zero n) p)
  unfold divide_to_zmod_p_pow_j
  rw [ZMod.val_natCast, Nat.mod_eq_of_lt ht, Nat.div_eq_of_lt (ZMod.val_lt t), Nat.cast_zero, zero_add]

theorem p_times_y_is_up_of_projection (y : ZMod (p ^ (n + 1))) : (p : ZMod (p ^ (n + 1))) * y = up p n (residual_map p n y) :=
  (up_eq_mul_p n y).symm

theorem unit_mod_zero_nonzero (β : (ZMod (p ^ (n + 1)))ˣ) : tensor_decomposition_constrained p 0 (β : ZMod (p ^ (n + 1))) ≠ 0 :=
  (isUnit_iff_coeff_zero_ne _).1 β.isUnit

theorem val_decomposition_convolution_product_pairing (y : ZMod (p ^ (n + 1))) : y.val = (residual_map p n y).val + p ^ n * (tensor_decomposition_constrained p n y).val := by
  have hp : 0 < p ^ n := pow_pos (Fact.out : p.Prime).pos n
  have hlt : y.val / p ^ n < p := by
    rw [Nat.div_lt_iff_lt_mul hp, ← pow_succ']
    exact ZMod.val_lt y
  unfold residual_map tensor_decomposition_constrained
  rw [ZMod.val_natCast, ZMod.val_natCast, Nat.mod_eq_of_lt hlt, Nat.mod_add_div]

theorem pair_determines_element_convolution_product_pairing {y y' : ZMod (p ^ (n + 1))} (h : residual_map p n y = residual_map p n y') (h' : tensor_decomposition_constrained p n y = tensor_decomposition_constrained p n y') :
    y = y' := by
  apply ZMod.val_injective
  rw [val_decomposition_convolution_product_pairing y, val_decomposition_convolution_product_pairing y', h, h']

variable {E₁ E₂ : product_finite_type → ZMod (p ^ (n + 1))}

theorem pair_rearrangement_preserves_property (hE : uniform_random_variable (shifted_pair E₁ E₂)) :
    uniform_random_variable (shifted_pair E₁ fun ω => lift_mod_pn_plus_one n (tensor_decomposition_constrained p n (E₂ ω)) (residual_map p n (E₂ ω))) := by
  refine uniform_random_variable.indep_respects_indistinguishability hE fun ω ω' => ?_
  simp only [shifted_pair, Prod.mk.injEq]
  constructor
  · rintro ⟨h1, h2⟩
    exact ⟨h1, by rw [h2]⟩
  · rintro ⟨h1, h2⟩
    refine ⟨h1, pair_determines_element_convolution_product_pairing ?_ ?_⟩
    · simpa [lift_mod_n_recovers_r] using congrArg (divide_to_zmod_p_pow_j p n) h2
    · simpa [lift_mod_zero_recovers_t] using congrArg (tensor_decomposition_constrained p 0) h2

theorem top_level_predicate_holds (hE : uniform_random_variable (shifted_pair E₁ E₂)) : uniform_random_variable (shifted_pair (shifted_pair E₁ (residual_map p n ∘ E₂)) (tensor_decomposition_constrained p n ∘ E₂)) := by
  have hb : Function.Bijective fun x : ZMod (p ^ (n + 1)) × ZMod (p ^ (n + 1)) =>
      ((x.1, residual_map p n x.2), tensor_decomposition_constrained p n x.2) := by
    refine (Fintype.bijective_iff_injective_and_card _).2 ⟨fun x y h => ?_, ?_⟩
    · simp only [Prod.mk.injEq] at h
      exact Prod.ext h.1.1 (pair_determines_element_convolution_product_pairing h.1.2 h.2)
    · simp only [Fintype.card_prod, ZMod.card]
      ring
  exact independent_family_measure.indep_equiv_map hE (Equiv.ofBijective _ hb)

theorem linear_combination_preserves_property_convolution_product_pairing (hE : uniform_random_variable (shifted_pair E₁ E₂)) (β κ : (ZMod (p ^ (n + 1)))ˣ) :
    uniform_random_variable (shifted_pair (shifted_pair (fun ω => (β : ZMod (p ^ (n + 1))) * E₁ ω +
      (κ : ZMod (p ^ (n + 1))) * lift_mod_pn_plus_one n (tensor_decomposition_constrained p n (E₂ ω)) (residual_map p n (E₂ ω))) (tensor_decomposition_constrained p n ∘ E₂)) (residual_map p n ∘ E₂)) := by
  have hb : Function.Bijective fun x : ZMod (p ^ (n + 1)) × ZMod (p ^ (n + 1)) =>
      (((β : ZMod (p ^ (n + 1))) * x.1 + (κ : ZMod (p ^ (n + 1))) * lift_mod_pn_plus_one n (tensor_decomposition_constrained p n x.2) (residual_map p n x.2),
        tensor_decomposition_constrained p n x.2), residual_map p n x.2) := by
    refine (Fintype.bijective_iff_injective_and_card _).2 ⟨fun x y h => ?_, ?_⟩
    · simp only [Prod.mk.injEq] at h
      have h2 : x.2 = y.2 := pair_determines_element_convolution_product_pairing h.2 h.1.2
      rw [h2, add_left_inj] at h
      exact Prod.ext ((Units.mul_right_inj β).1 h.1.1) h2
    · simp only [Fintype.card_prod, ZMod.card]
      ring
  exact independent_family_measure.indep_equiv_map hE (Equiv.ofBijective _ hb)

theorem scaled_linear_combination_property (β κ : ZMod (p ^ (n + 1))) :
    measurable_wrt (fun ω => β * E₁ ω + (p : ZMod (p ^ (n + 1))) * κ * E₂ ω) (shifted_pair E₁ (residual_map p n ∘ E₂)) := by
  have hk : ∀ y : ZMod (p ^ (n + 1)), (p : ZMod (p ^ (n + 1))) * κ * y = κ * up p n (residual_map p n y) := fun y => by
    rw [← p_times_y_is_up_of_projection]
    ring
  intro ω ω' h
  simp only [shifted_pair, Prod.mk.injEq, Function.comp_apply] at h
  simp only [hk, h.1, h.2]

end additive_combinatorics_sieve.convolution_product_pairing
