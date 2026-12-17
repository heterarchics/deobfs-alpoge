module
public import Proofs.schwarz_lemma_derivations
public import Mathlib.Analysis.Complex.TaylorSeries

@[expose] public section

noncomputable section
namespace valuation_height_bounds_4.main_result_and_hypothesis_chain
open MvPowerSeries _root_.valuation_height_bounds_4.main_result_and_hypothesis_chain.entire_function_subalgebra_derivations

namespace taylor_isomorphism_properties

variable {f g : (Fin 2 → ℂ) → ℂ}

theorem taylor_coeff_formula_taylor_expansion_and_partial_derivatives (x : Fin 2 → ℂ) (μ : Fin 2 →₀ ℕ) :
    coeff μ (taylor_series_at x f) = (((μ 0).factorial * (μ 1).factorial : ℕ) : ℂ)⁻¹ *
      (partial_fderiv 0)^[μ 0] ((partial_fderiv 1)^[μ 1] f) x := rfl

theorem constant_coeff_is_value (x : Fin 2 → ℂ) : constantCoeff (taylor_series_at x f) = f x := by
  simp [← coeff_zero_eq_constantCoeff_apply, taylor_coeff_formula_taylor_expansion_and_partial_derivatives]

theorem up_decomposition_additive (hf : f ∈ entire_function_subalgebra) (hg : g ∈ entire_function_subalgebra) (x : Fin 2 → ℂ) : taylor_series_at x (f + g) = taylor_series_at x f + taylor_series_at x g := by
  ext μ
  rw [map_add, taylor_coeff_formula_taylor_expansion_and_partial_derivatives, taylor_coeff_formula_taylor_expansion_and_partial_derivatives, taylor_coeff_formula_taylor_expansion_and_partial_derivatives, derivative_iterate_add hf hg, derivative_iterate_add (schwarzlemma_class_iterated_partial_derivative hf 1 _) (schwarzlemma_class_iterated_partial_derivative hg 1 _)]
  simp [mul_add]

theorem taylor_expansion_smul_theta_products_and_lattice_avoidance (hf : f ∈ entire_function_subalgebra) (c : ℂ) (x : Fin 2 → ℂ) : taylor_series_at x (c • f) = c • taylor_series_at x f := by
  ext μ
  rw [map_smul, taylor_coeff_formula_taylor_expansion_and_partial_derivatives, taylor_coeff_formula_taylor_expansion_and_partial_derivatives, derivative_iterate_smul hf, derivative_iterate_smul (schwarzlemma_class_iterated_partial_derivative hf 1 _)]
  simp [smul_eq_mul]
  ring

theorem eval_partial_deriv_commutes (hf : f ∈ entire_function_subalgebra) (x : Fin 2 → ℂ) (i : Fin 2) :
    taylor_series_at x (partial_fderiv i f) = pderiv i (taylor_series_at x f) := by
  ext μ
  rw [coeff_pderiv, taylor_coeff_formula_taylor_expansion_and_partial_derivatives, taylor_coeff_formula_taylor_expansion_and_partial_derivatives]
  revert i
  refine Fin.forall_fin_two.2 ⟨?_, ?_⟩
  · simp only [Finsupp.add_apply, Finsupp.single_eq_same, Finsupp.single_eq_of_ne (show (1 : Fin 2) ≠ 0 by decide),
      add_zero, derivative_iterate_commute hf]
    rw [Nat.factorial_succ, Function.iterate_succ_apply]
    push_cast
    field_simp
  · simp only [Finsupp.add_apply, Finsupp.single_eq_same, Finsupp.single_eq_of_ne (show (0 : Fin 2) ≠ 1 by decide),
      add_zero, ← Function.iterate_succ_apply (partial_fderiv 1)]
    rw [Nat.factorial_succ]
    push_cast
    field_simp

theorem multivariate_induction_on_finsupp {P : (Fin 2 →₀ ℕ) → Prop} (h₀ : P 0) (h : ∀ μ i, P μ → P (μ + Finsupp.single i 1))
    (μ : Fin 2 →₀ ℕ) : P μ := by
  refine Finsupp.induction μ h₀ fun a b ν _ hb hν => ?_
  clear hb
  induction b with
  | zero => simpa using hν
  | succ b ih => rw [Finsupp.single_add, add_right_comm]; exact h _ _ ih

theorem coeff_add_single_pderiv (F : is_adic_power_series_pair ℂ) (ν : Fin 2 →₀ ℕ) (i : Fin 2) :
    coeff (ν + Finsupp.single i 1) F = ((ν i : ℂ) + 1)⁻¹ * coeff ν (pderiv i F) := by
  rw [coeff_pderiv, mul_comm, mul_inv_cancel_right₀ (Nat.cast_add_one_ne_zero _)]

theorem partial_deriv_zero (i : Fin 2) : partial_fderiv i 0 = 0 := derivative_const_entire_function_subalgebra_derivations 0 i

theorem taylor_expansion_zero (x : Fin 2 → ℂ) : taylor_series_at x 0 = 0 := by
  ext μ
  rw [taylor_coeff_formula_taylor_expansion_and_partial_derivatives, Function.iterate_fixed (partial_deriv_zero 1), Function.iterate_fixed (partial_deriv_zero 0)]
  simp

theorem basis_map_one_eq (x : Fin 2 → ℂ) : taylor_series_at x 1 = 1 := by
  refine pderiv.ext (fun i => ?_) ?_
  · rw [← eval_partial_deriv_commutes (one_mem entire_function_subalgebra), show (1 : (Fin 2 → ℂ) → ℂ) = fun _ => 1 from rfl, derivative_const_entire_function_subalgebra_derivations,
      taylor_expansion_zero, pderiv_one]
  · rw [constant_coeff_is_value, map_one]
    rfl

theorem taylor_expansion_multiplicative (hf : f ∈ entire_function_subalgebra) (hg : g ∈ entire_function_subalgebra) (x : Fin 2 → ℂ) : taylor_series_at x (f * g) = taylor_series_at x f * taylor_series_at x g := by
  suffices h : ∀ μ f g, f ∈ entire_function_subalgebra → g ∈ entire_function_subalgebra → coeff μ (taylor_series_at x (f * g)) = coeff μ (taylor_series_at x f * taylor_series_at x g) from
    MvPowerSeries.ext fun μ => h μ f g hf hg
  refine multivariate_induction_on_finsupp (fun f g _ _ => ?_) fun ν i ih f g hf hg => ?_
  · rw [coeff_zero_eq_constantCoeff_apply, coeff_zero_eq_constantCoeff_apply, map_mul, constant_coeff_is_value,
      constant_coeff_is_value, constant_coeff_is_value]
    rfl
  · rw [coeff_add_single_pderiv, coeff_add_single_pderiv, ← eval_partial_deriv_commutes (mul_mem hf hg), derivative_mul_entire_function_subalgebra_derivations hf hg,
      up_decomposition_additive (mul_mem (schwarzlemma_class_partial_derivative_in_class hf i) hg) (mul_mem hf (schwarzlemma_class_partial_derivative_in_class hg i)), map_add,
      ih _ _ (schwarzlemma_class_partial_derivative_in_class hf i) hg, ih _ _ hf (schwarzlemma_class_partial_derivative_in_class hg i), Derivation.leibniz, ← eval_partial_deriv_commutes hf,
      ← eval_partial_deriv_commutes hg, smul_eq_mul, smul_eq_mul, map_add, add_comm (coeff ν (taylor_series_at x f * _)), mul_comm (taylor_series_at x g)]

def eval_alg_hom_taylor_expansion_and_partial_derivatives (x : Fin 2 → ℂ) : entire_function_subalgebra →ₐ[ℂ] is_adic_power_series_pair ℂ :=
  AlgHom.ofLinearMap
    { toFun := fun f => taylor_series_at x f
      map_add' := fun f g => up_decomposition_additive f.2 g.2 x
      map_smul' := fun c f => taylor_expansion_smul_theta_products_and_lattice_avoidance f.2 c x }
    (basis_map_one_eq x) fun f g => taylor_expansion_multiplicative f.2 g.2 x

theorem eval_shift_commutes (f : (Fin 2 → ℂ) → ℂ) (x y : Fin 2 → ℂ) : taylor_series_at x (fun z => f (z + y)) = taylor_series_at (x + y) f := by
  ext μ
  rw [taylor_coeff_formula_taylor_expansion_and_partial_derivatives, taylor_coeff_formula_taylor_expansion_and_partial_derivatives, derivative_iterate_translation, derivative_iterate_translation]

theorem chain_rule_directional (hf : f ∈ entire_function_subalgebra) (x v : Fin 2 → ℂ) :
    deriv (fun t : ℂ => f (x + t • v)) = fun t => fderiv ℂ f (x + t • v) v := by
  funext t
  have hl : HasDerivAt (fun t : ℂ => x + t • v) v t := by
    simpa using ((hasDerivAt_id t).smul_const v).const_add x
  exact ((schwarzlemma_class_differentiable_at hf _).hasFDerivAt.comp_hasDerivAt t hl).deriv

theorem fderiv_linear_combination (v : Fin 2 → ℂ) :
    (fun z => fderiv ℂ f z v) = v 0 • partial_fderiv 0 f + v 1 • partial_fderiv 1 f := funext fun z => by
  have fatou_component : v = v 0 • Pi.single 0 1 + v 1 • Pi.single 1 1 := by
    ext j
    fin_cases j <;> simp
  conv_lhs => rw [fatou_component]
  simp [partial_fderiv]

theorem eval_fderiv_directional (hf : f ∈ entire_function_subalgebra) (x v : Fin 2 → ℂ) :
    taylor_series_at x (fun z => fderiv ℂ f z v) = edge_point v (taylor_series_at x f) := by
  rw [fderiv_linear_combination, up_decomposition_additive (entire_function_subalgebra.smul_mem (schwarzlemma_class_partial_derivative_in_class hf 0) _) (entire_function_subalgebra.smul_mem (schwarzlemma_class_partial_derivative_in_class hf 1) _),
    taylor_expansion_smul_theta_products_and_lattice_avoidance (schwarzlemma_class_partial_derivative_in_class hf 0), taylor_expansion_smul_theta_products_and_lattice_avoidance (schwarzlemma_class_partial_derivative_in_class hf 1), eval_partial_deriv_commutes hf, eval_partial_deriv_commutes hf, edge_point,
    Fin.sum_univ_two]

theorem iterated_fderiv_morphism (hf : f ∈ entire_function_subalgebra) (v : Fin 2 → ℂ) (k : ℕ) :
    (fun (g : (Fin 2 → ℂ) → ℂ) z => fderiv ℂ g z v)^[k] f ∈ entire_function_subalgebra := by
  induction k generalizing f with
  | zero => exact hf
  | succ k ih => exact Function.iterate_succ_apply _ _ _ ▸ ih (schwarzlemma_class_fderiv_in_class hf v)

theorem iterated_fderiv_eval_commutes (hf : f ∈ entire_function_subalgebra) (x v : Fin 2 → ℂ) (k : ℕ) :
    (edge_point v)^[k] (taylor_series_at x f) = taylor_series_at x ((fun (g : (Fin 2 → ℂ) → ℂ) z => fderiv ℂ g z v)^[k] f) := by
  induction k generalizing f with
  | zero => rfl
  | succ k ih => rw [Function.iterate_succ_apply, ← eval_fderiv_directional hf, ih (schwarzlemma_class_fderiv_in_class hf v),
      Function.iterate_succ_apply]

theorem iterated_deriv_shift (hf : f ∈ entire_function_subalgebra) (x v : Fin 2 → ℂ) (k : ℕ) :
    iteratedDeriv k (fun t : ℂ => f (x + t • v)) =
      fun t => (fun (g : (Fin 2 → ℂ) → ℂ) z => fderiv ℂ g z v)^[k] f (x + t • v) := by
  induction k generalizing f with
  | zero => rfl
  | succ k ih => rw [iteratedDeriv_succ', chain_rule_directional hf, ih (schwarzlemma_class_fderiv_in_class hf v), Function.iterate_succ_apply]

theorem iterated_deriv_at_zero_constant_coeff (hf : f ∈ entire_function_subalgebra) (x v : Fin 2 → ℂ) (k : ℕ) :
    iteratedDeriv k (fun t : ℂ => f (x + t • v)) 0 = constantCoeff ((edge_point v)^[k] (taylor_series_at x f)) := by
  rw [iterated_deriv_shift hf, iterated_fderiv_eval_commutes hf, constant_coeff_is_value]
  simp only [zero_smul, add_zero]

theorem f_is_zero_if_transform_vanishes (hf : f ∈ entire_function_subalgebra) (x : Fin 2 → ℂ) (h : taylor_series_at x f = 0) : f = 0 := funext fun z => by
  have hk : ∀ k, iteratedDeriv k (fun t : ℂ => f (x + t • (z - x))) 0 = 0 := fun k => by
    rw [iterated_deriv_at_zero_constant_coeff hf, h, Function.iterate_fixed (by simp [edge_point]), map_zero]
  have hd : Differentiable ℂ fun t : ℂ => f (x + t • (z - x)) := fun t =>
    (schwarzlemma_class_differentiable_at hf _).comp t ((differentiableAt_id.smul_const _).const_add x)
  have e := Complex.taylorSeries_eq_of_entire hd 0 1
  simp only [hk, smul_zero, tsum_zero, one_smul, add_sub_cancel] at e
  exact e.symm

end taylor_isomorphism_properties

open taylor_isomorphism_properties in
theorem main_result_55 : taylor_isomorphism_properties := fun x =>
  ⟨⟨eval_alg_hom_taylor_expansion_and_partial_derivatives x, (injective_iff_map_eq_zero _).2 fun f hf => Subtype.ext (f_is_zero_if_transform_vanishes f.2 x hf), fun _ => rfl⟩,
    fun _ hf => ⟨fun i => ⟨schwarzlemma_class_partial_derivative_in_class hf i, eval_partial_deriv_commutes hf x i⟩, eval_shift_commutes _ x,
      iterated_deriv_at_zero_constant_coeff hf x⟩⟩

end valuation_height_bounds_4.main_result_and_hypothesis_chain
