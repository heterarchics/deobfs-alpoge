import Mathlib
set_option autoImplicit false

namespace theta_abelian_variety_heights.P.automorphic_form_data_2
open Matrix
variable {E G k I I' : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] [AddCommGroup G] [Field k]
structure automorphic_form_data (e : k →+* ℂ) (Λ : AddSubgroup E) (u : AddSubgroup (E × G)) (c : E → E → ℂ) (α : E → I → ℂ) (y : G → I → k) : Prop where
  diff : Differentiable ℂ α
  ne : ∀ z, α z ≠ 0
  affine_transform : ∀ l ∈ Λ, ∀ z, α (z + l) = Complex.exp (c z l) • α z
  val : ∀ z a, (z, a) ∈ u → ∃ s : ℂ, α z = s • (e ∘ y a)
variable {e : k →+* ℂ} {Λ : AddSubgroup E} {u : AddSubgroup (E × G)} {c c' : E → E → ℂ} {α : E → I → ℂ} {β : E → I' → ℂ} {y : G → I → k} {y' : G → I' → k}
theorem chart_det_nonzero {a : I → ℂ} {b : I' → ℂ} (h : a ≠ 0) (h' : b ≠ 0) : (fun p : I × I' => a p.1 * b p.2) ≠ 0 :=
  (Function.ne_iff.1 h).elim fun i q => (Function.ne_iff.1 h').elim fun j r z => mul_ne_zero q r (congrFun z (i, j))
theorem scalar_factor_nonzero {a : I → ℂ} {s : ℂ} {w : I → k} (n : a ≠ 0) (h : a = s • (e ∘ w)) : w ≠ 0 := fun z => n (h.trans (funext fun i => by simp [z]))
theorem automorphic_form_data.to_function (h : automorphic_form_data e Λ u c α y) (h' : automorphic_form_data e Λ u c' β y') : automorphic_form_data e Λ u (c + c') (fun z (p : I × I') => α z p.1 * β z p.2) fun a p => y a p.1 * y' a p.2 :=
  ⟨differentiable_pi.2 fun p => (differentiable_pi.1 h.diff p.1).mul (differentiable_pi.1 h'.diff p.2), fun z => chart_det_nonzero (h.ne z) (h'.ne z),
    fun l m z => funext fun p => by simp only [h.affine_transform l m, h'.affine_transform l m, Pi.smul_apply, Pi.add_apply, smul_eq_mul, Complex.exp_add]; ring,
    fun z a m => (h.val z a m).elim fun s q => (h'.val z a m).elim fun t r => ⟨s * t, funext fun p => by simp only [q, r, Pi.smul_apply, smul_eq_mul, Function.comp_apply, map_mul]; ring⟩⟩
theorem automorphic_form_data.product_powers (h : automorphic_form_data e Λ u c α y) (j : ℕ) : automorphic_form_data e Λ u (j • c) (fun z (w : Fin j → I) => ∏ s, α z (w s)) fun a w => ∏ s, y a (w s) :=
  ⟨differentiable_pi.2 fun w => (Finset.prod_fn Finset.univ fun s z => α z (w s)) ▸ Finset.prod_induction (fun s z => α z (w s)) (Differentiable ℂ) (fun _ _ => .mul) (differentiable_const 1)
      fun s _ => differentiable_pi.1 h.diff (w s),
    fun z => (Function.ne_iff.1 (h.ne z)).elim fun i q r => Finset.prod_ne_zero_iff.2 (fun _ _ => q) (congrFun r fun _ => i),
    fun l m z => funext fun w => by simp [h.affine_transform l m, Finset.prod_mul_distrib, Complex.exp_nat_mul],
    fun z a m => (h.val z a m).elim fun s q => ⟨s ^ j, funext fun w => by simp [q, Finset.prod_mul_distrib]⟩⟩
theorem sym (b : E → E →+ ℂ) (d : Differentiable ℂ α) (n : ∀ z, α z ≠ 0) (p : ∀ l ∈ Λ, ∃ χ : ℂ, ‖χ‖ = 1 ∧ ∀ z, α (z + l) = (χ * Complex.exp (Real.pi * (b l z + b l l / 2))) • α z)
    (v : ∀ z a, (z, a) ∈ u → ∃ s : ℂ, α z = s • (e ∘ y a)) :
    automorphic_form_data e Λ u (fun z l => Real.pi * (2 * b l z + b l l)) (fun z (p : I × I) => α z p.1 * α (-z) p.2) fun a p => y a p.1 * y (-a) p.2 := by
  refine ⟨differentiable_pi.2 fun p => (differentiable_pi.1 d p.1).mul ((differentiable_pi.1 d p.2).comp differentiable_id.neg), fun z => chart_det_nonzero (n z) (n _), fun l m z => funext fun q => ?_,
    fun z a m => (v z a m).elim fun s q => (v (-z) (-a) (neg_mem m)).elim fun t r => ⟨s * t, funext fun p => by simp only [q, r, Pi.smul_apply, smul_eq_mul, Function.comp_apply, map_mul]; ring⟩⟩
  obtain ⟨χ, -, h⟩ := p l m
  have w := h (-(z + l))
  have x : Complex.exp (Real.pi * (b l z + b l l / 2)) = Complex.exp (Real.pi * (2 * b l z + b l l)) * Complex.exp (Real.pi * (b l (-(z + l)) + b l l / 2)) := by
    rw [← Complex.exp_add, map_neg, map_add]
    exact congrArg _ (by ring)
  rw [show -(z + l) + l = -z by abel] at w
  simp only [h z, w, x, Pi.smul_apply, smul_eq_mul]
  ring
def monomial_power_basis {g : ℕ} (H : Matrix (Fin g) (Fin g) ℂ) (l : Fin g → ℂ) : (Fin g → ℂ) →+ ℂ := .mk' (fun z => star l ⬝ᵥ H *ᵥ z) fun z w => by rw [mulVec_add, dotProduct_add]
theorem linear_map_preserves_reduction {g j n : ℕ} {H₁ H₂ H : Matrix (Fin g) (Fin g) ℂ} (h : j • H₁ + H₂ = n • H) : (j • fun z l => Real.pi * (2 * monomial_power_basis H₁ l z + monomial_power_basis H₁ l l)) + (fun z l => Real.pi * (2 * monomial_power_basis H₂ l z + monomial_power_basis H₂ l l)) =
    n • fun z l => Real.pi * (2 * monomial_power_basis H l z + monomial_power_basis H l l) := by
  have q : ∀ l z, j * monomial_power_basis H₁ l z + monomial_power_basis H₂ l z = n * monomial_power_basis H l z := fun l z => by
    simpa only [monomial_power_basis, AddMonoidHom.mk'_apply, add_mulVec, smul_mulVec, dotProduct_add, dotProduct_smul, nsmul_eq_mul j (_ : ℂ), nsmul_eq_mul n (_ : ℂ)] using congrArg (fun M => star l ⬝ᵥ M *ᵥ z) h
  funext z l
  simp only [Pi.add_apply, Pi.smul_apply]
  rw [nsmul_eq_mul, nsmul_eq_mul]
  linear_combination Real.pi * (2 * q l z + q l l)
theorem fin {x y K : ℝ} (h : ∀ n : ℤ, n ^ 2 * x ≤ n ^ 2 * y + K) : x ≤ y := by
  by_contra! c
  obtain ⟨n, q⟩ := exists_nat_gt (K / (x - y))
  rw [div_lt_iff₀ (sub_pos.2 c)] at q
  have := h n
  have w : (n : ℝ) ≤ n ^ 2 := by exact_mod_cast Nat.le_self_pow two_ne_zero n
  rw [Int.cast_natCast] at this
  nlinarith [mul_le_mul_of_nonneg_right w (sub_pos.2 c).le]
end theta_abelian_variety_heights.P.automorphic_form_data_2
