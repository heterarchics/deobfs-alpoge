module
public import Proofs.bivariate_series_derivatives

@[expose] public section

noncomputable section

namespace valuation_height_bounds_4.main_result_and_hypothesis_chain

namespace analytic_growth_submodule_bounds

open TensorProduct

variable (Λ : PeriodPair) (η : ℂ →ₗ[ℝ] ℂ)

def single_variable_power_series (N : ℕ) : Submodule ℂ (ℂ → ℂ) where
  carrier := {u | automorphic_function Λ η N u}
  zero_mem' := ⟨differentiable_const 0, fun _ _ _ => by simp⟩
  add_mem' := fun {u v} hu boolean_component_weight => ⟨hu.1.add boolean_component_weight.1, fun ω hω z => by
    simp only [Pi.add_apply, hu.2 ω hω z, boolean_component_weight.2 ω hω z, mul_add]⟩
  smul_mem' := fun c u hu => ⟨hu.1.const_smul c, fun ω hω z => by
    simp only [Pi.smul_apply, smul_eq_mul, hu.2 ω hω z]; ring⟩

def iterated_deriv_eval_map (N : ℕ) : single_variable_power_series Λ η N →ₗ[ℂ] Fin (2 * N + 1) → ℂ where
  toFun u k := iteratedDeriv k (u : ℂ → ℂ) 0
  map_add' u v := by
    ext k
    exact iteratedDeriv_add (u.2.1.contDiff.contDiffAt) (v.2.1.contDiff.contDiffAt)
  map_smul' c u := by
    ext k
    exact iteratedDeriv_const_smul_field c _

theorem iterated_deriv_map_injective (hz : multiplicity_bound_via_derivatives_main_result_and_hypothesis_chain_3) {θ : ℂ → ℂ} (hθ : weierstrass_sigma_properties Λ η θ) (N : ℕ) :
    Function.Injective (iterated_deriv_eval_map Λ η N) := by
  rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
  intro u hu
  have h0 : ∀ k < 2 * N + 1, iteratedDeriv k (u : ℂ → ℂ) 0 = 0 := fun k hk =>
    congrFun hu ⟨k, hk⟩
  rcases hz Λ η θ hθ N (2 * N + 1) u Unit (fun _ => 0) u.2 (fun _ _ _ => rfl)
    (fun _ k hk => h0 k hk) with h | h
  · exact Subtype.ext h
  · simp at h

theorem analytic_submodule_rank_bound (hz : multiplicity_bound_via_derivatives_main_result_and_hypothesis_chain_3) {θ : ℂ → ℂ} (hθ : weierstrass_sigma_properties Λ η θ) (N : ℕ) :
    Module.rank ℂ (single_variable_power_series Λ η N) ≤ (2 * N + 1 : ℕ) := by
  simpa using (iterated_deriv_eval_map Λ η N).rank_le_of_injective (iterated_deriv_map_injective Λ η hz hθ N)


def finset_prod_x (u v : ℂ → ℂ) (z : Fin 2 → ℂ) : ℂ := u (z 0) * v (z 1)

theorem entire_function_pairwise_product_in_subalgebra {u v : ℂ → ℂ} (hu : Differentiable ℂ u) (boolean_component_weight : Differentiable ℂ v) :
    finset_prod_x u v ∈ entire_function_subalgebra := fun z _ => by
  have h0 : AnalyticAt ℂ (u ∘ fun w : Fin 2 → ℂ => w 0) z :=
    (hu.analyticAt _).comp ((ContinuousLinearMap.proj 0 : (Fin 2 → ℂ) →L[ℂ] ℂ).analyticAt z)
  have h1 : AnalyticAt ℂ (v ∘ fun w : Fin 2 → ℂ => w 1) z :=
    (boolean_component_weight.analyticAt _).comp ((ContinuousLinearMap.proj 1 : (Fin 2 → ℂ) →L[ℂ] ℂ).analyticAt z)
  exact h0.mul h1

theorem analytic_growth_product {N N' : ℕ} {u v : ℂ → ℂ} (hu : automorphic_function Λ η N u) (boolean_component_weight : automorphic_function Λ η N' v) :
    automorphic_function Λ η (N + N') (u * v) := ⟨hu.1.mul boolean_component_weight.1, fun ω hω z => by
  simp only [Pi.mul_apply, hu.2 ω hω z, boolean_component_weight.2 ω hω z, Nat.cast_add, add_mul, Complex.exp_add]; ring⟩

theorem slice_preserves_analytic_growth {N : ℕ} {f : (Fin 2 → ℂ) → ℂ} (hf : f ∈ automorphic_product_span Λ η N) (z : Fin 2 → ℂ)
    (i : Fin 2) : automorphic_function Λ η N fun t => f (Function.update z i t) := by
  change (fun t => f (Function.update z i t)) ∈ single_variable_power_series Λ η N
  induction hf using Submodule.span_induction with
  | mem f hf =>
    obtain ⟨u, v, hu, boolean_component_weight, rfl⟩ := hf
    fin_cases i
    · convert (single_variable_power_series Λ η N).smul_mem (v (z 1)) hu using 1
      ext t
      simp [mul_comm]
    · convert (single_variable_power_series Λ η N).smul_mem (u (z 0)) boolean_component_weight using 1
      ext t
      simp
  | zero => exact (single_variable_power_series Λ η N).zero_mem
  | add f g _ _ hf hg => exact (single_variable_power_series Λ η N).add_mem hf hg
  | smul c f _ hf => exact (single_variable_power_series Λ η N).smul_mem c hf

theorem analytic_subalgebra_in_submodule (N : ℕ) : automorphic_product_span Λ η N ≤ Subalgebra.toSubmodule entire_function_subalgebra := by
  refine Submodule.span_le.2 ?_
  rintro _ ⟨u, v, hu, boolean_component_weight, rfl⟩
  exact entire_function_pairwise_product_in_subalgebra hu.1 boolean_component_weight.1

theorem analytic_subalgebra_product_bound (N N' : ℕ) : automorphic_product_span Λ η N * automorphic_product_span Λ η N' ≤ automorphic_product_span Λ η (N + N') := by
  rw [automorphic_product_span, automorphic_product_span, Submodule.span_mul_span]
  refine Submodule.span_le.2 ?_
  rintro _ ⟨_, ⟨u, v, hu, boolean_component_weight, rfl⟩, _, ⟨u', v', hu', hv', rfl⟩, rfl⟩
  refine Submodule.subset_span ⟨u * u', v * v', analytic_growth_product Λ η hu hu', analytic_growth_product Λ η boolean_component_weight hv', ?_⟩
  ext z
  simp only [Pi.mul_apply]
  ring

def bilinear_pairing_on_pole_power_module (N : ℕ) : single_variable_power_series Λ η N →ₗ[ℂ] single_variable_power_series Λ η N →ₗ[ℂ] (Fin 2 → ℂ) → ℂ :=
  LinearMap.mk₂ ℂ (fun u v => finset_prod_x u v) (fun u u' v => by ext z; simp [finset_prod_x, add_mul])
    (fun c u v => by ext z; simp [finset_prod_x, mul_assoc]) (fun u v v' => by ext z; simp [finset_prod_x, mul_add])
    (fun c u v => by ext z; simp [finset_prod_x]; ring)

theorem pole_power_submodule_in_tensor_range (N : ℕ) :
    automorphic_product_span Λ η N ≤ LinearMap.range (TensorProduct.lift (bilinear_pairing_on_pole_power_module Λ η N)) := by
  refine Submodule.span_le.2 ?_
  rintro _ ⟨u, v, hu, boolean_component_weight, rfl⟩
  exact ⟨(⟨u, hu⟩ : single_variable_power_series Λ η N) ⊗ₜ (⟨v, boolean_component_weight⟩ : single_variable_power_series Λ η N), by simp [bilinear_pairing_on_pole_power_module]; rfl⟩

theorem pole_power_submodule_rank_bound (hz : multiplicity_bound_via_derivatives_main_result_and_hypothesis_chain_3) {θ : ℂ → ℂ} (hθ : weierstrass_sigma_properties Λ η θ) (N : ℕ) :
    Module.rank ℂ (automorphic_product_span Λ η N) ≤ ((2 * N + 1) ^ 2 : ℕ) := by
  have h := analytic_submodule_rank_bound Λ η hz hθ N
  calc Module.rank ℂ (automorphic_product_span Λ η N)
      ≤ Module.rank ℂ (LinearMap.range (TensorProduct.lift (bilinear_pairing_on_pole_power_module Λ η N))) :=
        Submodule.rank_mono (pole_power_submodule_in_tensor_range Λ η N)
    _ ≤ Module.rank ℂ (single_variable_power_series Λ η N ⊗[ℂ] single_variable_power_series Λ η N) := rank_range_le _
    _ = Module.rank ℂ (single_variable_power_series Λ η N) * Module.rank ℂ (single_variable_power_series Λ η N) := rank_tensorProduct'
    _ ≤ ((2 * N + 1 : ℕ) : Cardinal) * ((2 * N + 1 : ℕ) : Cardinal) := mul_le_mul' h h
    _ = ((2 * N + 1) ^ 2 : ℕ) := by push_cast; ring

end analytic_growth_submodule_bounds

theorem namespace_main_result_and_hypothesis_chain : analytic_growth_submodule_bounds := by
  intro hz Λ η θ hθ N
  exact ⟨fun f hf => ⟨analytic_growth_submodule_bounds.analytic_subalgebra_in_submodule Λ η N hf, analytic_growth_submodule_bounds.slice_preserves_analytic_growth Λ η hf⟩,
    analytic_growth_submodule_bounds.analytic_subalgebra_product_bound Λ η N, analytic_growth_submodule_bounds.pole_power_submodule_rank_bound Λ η hz hθ N⟩

end valuation_height_bounds_4.main_result_and_hypothesis_chain
