module
public import Proofs.mollifier_step_functions
public import Proofs.independent_family_props
public import Proofs.coordinate_dependence_reindex

@[expose] public section

noncomputable section
namespace additive_combinatorics_sieve
open entropy_decomposition_determinant entropy_decomposition_determinant.probabilistic_independence_bounds entropy_decomposition_determinant.probabilistic_independence_bounds.independent_family_measure

def zmod_pow_one_equiv_zmod (p : ℕ) [NeZero p] : ZMod (p ^ 1) ≃ ZMod p where
  toFun := tensor_decomposition_constrained p 0
  invFun y := (y.val : ZMod (p ^ 1))
  left_inv x := by
    have hx : x.val < p := by simpa using ZMod.val_lt x
    show (((tensor_decomposition_constrained p 0 x).val : ℕ) : ZMod (p ^ 1)) = x
    rw [show tensor_decomposition_constrained p 0 x = (x.val : ZMod p) by simp [tensor_decomposition_constrained], ZMod.val_natCast_of_lt hx, ZMod.natCast_zmod_val]
  right_inv y := by
    have hy : y.val < p ^ 1 := by simpa using ZMod.val_lt y
    show tensor_decomposition_constrained p 0 ((y.val : ZMod (p ^ 1))) = y
    rw [show tensor_decomposition_constrained p 0 ((y.val : ZMod (p ^ 1))) = (((y.val : ZMod (p ^ 1))).val : ZMod p) by simp [tensor_decomposition_constrained],
      ZMod.val_natCast_of_lt hy, ZMod.natCast_zmod_val]

variable {p : ℕ} [NeZero p]

theorem reduce_mod_p_eq_cast (x : ZMod (p ^ 1)) : tensor_decomposition_constrained p 0 x = (x.cast : ZMod p) := by
  simp [tensor_decomposition_constrained, ZMod.natCast_val]

theorem reduce_mod_p_respects_sub_mul (a b : ZMod (p ^ 1)) (c : ℕ) :
    tensor_decomposition_constrained p 0 (a - (c : ZMod (p ^ 1)) * b) = tensor_decomposition_constrained p 0 a - (c : ZMod p) * tensor_decomposition_constrained p 0 b := by
  have hd : p ∣ p ^ 1 := by simp
  rw [reduce_mod_p_eq_cast, reduce_mod_p_eq_cast, reduce_mod_p_eq_cast, ZMod.cast_sub hd, ZMod.cast_mul hd,
    ZMod.cast_natCast hd]

theorem digit_map_measurable {E : product_finite_type → ZMod (p ^ 1)} (h : uniform_random_variable E) : uniform_random_variable (tensor_decomposition_constrained p 0 ∘ E) :=
  indep_equiv_map h (zmod_pow_one_equiv_zmod p)

theorem frobenius_satisfies_property {E E₀ : product_finite_type → ZMod (p ^ 1)} (h : uniform_random_variable (shifted_pair E E₀)) :
    uniform_random_variable (shifted_pair (tensor_decomposition_constrained p 0 ∘ E) (tensor_decomposition_constrained p 0 ∘ E₀)) :=
  indep_equiv_map h ((zmod_pow_one_equiv_zmod p).prodCongr (zmod_pow_one_equiv_zmod p))

private def decode_equiv (c : ZMod p) : ZMod p × ZMod p ≃ ZMod p × ZMod p where
  toFun x := (x.1 - c * x.2, x.2)
  invFun x := (x.1 + c * x.2, x.2)
  left_inv x := by simp
  right_inv x := by simp

theorem independence_add_right {a b : product_finite_type → ZMod p} (h : uniform_random_variable (shifted_pair a b)) (c : ZMod p) :
    uniform_random_variable (shifted_pair (fun ω => a ω - c * b ω) b) :=
  indep_equiv_map h (decode_equiv c)

end additive_combinatorics_sieve
