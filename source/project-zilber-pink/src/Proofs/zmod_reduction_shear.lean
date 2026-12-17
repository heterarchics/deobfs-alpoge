module
public import Proofs.sieve_truncated_sequence
public import Proofs.independent_family_props
public import Proofs.coordinate_dependence_reindex

namespace entropy_decomposition_determinant.structure_equiv_lift
end entropy_decomposition_determinant.structure_equiv_lift
open entropy_decomposition_determinant.structure_equiv_lift

@[expose] public section

noncomputable section
namespace additive_combinatorics_sieve
open entropy_decomposition_determinant entropy_decomposition_determinant.probabilistic_independence_bounds entropy_decomposition_determinant.probabilistic_independence_bounds.independent_family_measure

def zmod_pow_one_equiv_zmod (p : ℕ) [NeZero p] : ZMod (p ^ 1) ≃ ZMod p where
  toFun := distribution_concentration_property p 0
  invFun y := (y.val : ZMod (p ^ 1))
  left_inv x := by
    have hx : x.val < p := by simpa using ZMod.val_lt x
    show (((distribution_concentration_property p 0 x).val : ℕ) : ZMod (p ^ 1)) = x
    rw [show distribution_concentration_property p 0 x = (x.val : ZMod p) by simp [distribution_concentration_property], ZMod.val_natCast_of_lt hx, ZMod.natCast_zmod_val]
  right_inv y := by
    have hy : y.val < p ^ 1 := by simpa using ZMod.val_lt y
    show distribution_concentration_property p 0 ((y.val : ZMod (p ^ 1))) = y
    rw [show distribution_concentration_property p 0 ((y.val : ZMod (p ^ 1))) = (((y.val : ZMod (p ^ 1))).val : ZMod p) by simp [distribution_concentration_property],
      ZMod.val_natCast_of_lt hy, ZMod.natCast_zmod_val]

variable {p : ℕ} [NeZero p]

theorem teichmuller_zero_is_cast (x : ZMod (p ^ 1)) : distribution_concentration_property p 0 x = (x.cast : ZMod p) := by
  simp [distribution_concentration_property, ZMod.natCast_val]

theorem reduce_mod_p_respects_sub_mul (a b : ZMod (p ^ 1)) (c : ℕ) :
    distribution_concentration_property p 0 (a - (c : ZMod (p ^ 1)) * b) = distribution_concentration_property p 0 a - (c : ZMod p) * distribution_concentration_property p 0 b := by
  have hd : p ∣ p ^ 1 := by simp
  rw [teichmuller_zero_is_cast, teichmuller_zero_is_cast, teichmuller_zero_is_cast, ZMod.cast_sub hd, ZMod.cast_mul hd,
    ZMod.cast_natCast hd]

theorem digit_preserves_equidistribution {E : saturation_set → ZMod (p ^ 1)} (h : proper_analytic_action_data E) : proper_analytic_action_data (distribution_concentration_property p 0 ∘ E) :=
  equiv_preserves_valid_config h (zmod_pow_one_equiv_zmod p)

theorem frobenius_satisfies_property {E E₀ : saturation_set → ZMod (p ^ 1)} (h : proper_analytic_action_data (pair_height_add E E₀)) :
    proper_analytic_action_data (pair_height_add (distribution_concentration_property p 0 ∘ E) (distribution_concentration_property p 0 ∘ E₀)) :=
  equiv_preserves_valid_config h ((zmod_pow_one_equiv_zmod p).prodCongr (zmod_pow_one_equiv_zmod p))

private def decode_equiv (c : ZMod p) : ZMod p × ZMod p ≃ ZMod p × ZMod p where
  toFun x := (x.1 - c * x.2, x.2)
  invFun x := (x.1 + c * x.2, x.2)
  left_inv x := by simp
  right_inv x := by simp

theorem independence_add_right {a b : saturation_set → ZMod p} (h : proper_analytic_action_data (pair_height_add a b)) (c : ZMod p) :
    proper_analytic_action_data (pair_height_add (fun ω => a ω - c * b ω) b) :=
  equiv_preserves_valid_config h (decode_equiv c)

end additive_combinatorics_sieve
