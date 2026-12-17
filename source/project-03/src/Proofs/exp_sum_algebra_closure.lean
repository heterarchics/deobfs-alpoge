module
public import Proofs.bounded_height_diophantine

@[expose] public section

noncomputable section
namespace bounded_height_framework.diophantine_approximation_bounds_2.height_and_lattice_definitions

section section_bounds_2

variable {K : Type} [Field K] {k : ℕ}

private lemma power_product_multiplicative (γ δ : Fin k → Kˣ) (n : Fin k → ℤ) :
    prod_units_pow (γ * δ) n = prod_units_pow γ n * prod_units_pow δ n := by
  simp only [prod_units_pow, Pi.mul_apply, mul_zpow, Finset.prod_mul_distrib]

private lemma power_single_index (i : Fin k) (μ : Kˣ) (n : Fin k → ℤ) :
    prod_units_pow (Pi.mulSingle i μ) n = μ ^ n i := by
  unfold prod_units_pow
  rw [Fintype.prod_eq_single i fun l hl => by simp [Pi.mulSingle_eq_of_ne hl]]
  simp

private lemma power_one_is_one (n : Fin k → ℤ) : prod_units_pow (1 : Fin k → Kˣ) n = 1 := by
  simp [prod_units_pow]

private lemma constant_function_is_poly (c : K) : exponential_sum_function (fun _ : Fin k → ℤ => c) :=
  ⟨1, fun _ => c, fun _ => 1, fun n => by simp [linear_combination_units, power_one_is_one]⟩

private lemma unit_power_is_poly (i : Fin k) (μ : Kˣ) :
    exponential_sum_function (fun n : Fin k → ℤ => ((μ ^ n i : Kˣ) : K)) :=
  ⟨1, fun _ => 1, fun _ => Pi.mulSingle i μ, fun n => by simp [linear_combination_units, power_single_index]⟩

private lemma poly_sum_is_poly {f g : (Fin k → ℤ) → K} (hf : exponential_sum_function f)
    (hg : exponential_sum_function g) : exponential_sum_function (f + g) := by
  obtain ⟨r₁, a₁, β₁, h₁⟩ := hf
  obtain ⟨r₂, a₂, β₂, h₂⟩ := hg
  refine ⟨r₁ + r₂, Fin.append a₁ a₂, Fin.append β₁ β₂, fun n => ?_⟩
  simp [linear_combination_units, Fin.sum_univ_add, h₁ n, h₂ n]

private lemma mul_preserves_property_height_and_lattice_definitions {f g : (Fin k → ℤ) → K} (hf : exponential_sum_function f)
    (hg : exponential_sum_function g) : exponential_sum_function (f * g) := by
  obtain ⟨r₁, a₁, β₁, h₁⟩ := hf
  obtain ⟨r₂, a₂, β₂, h₂⟩ := hg
  refine ⟨r₁ * r₂, fun j => a₁ (finProdFinEquiv.symm j).1 * a₂ (finProdFinEquiv.symm j).2,
    fun j => β₁ (finProdFinEquiv.symm j).1 * β₂ (finProdFinEquiv.symm j).2, fun n => ?_⟩
  rw [Pi.mul_apply, h₁ n, h₂ n]
  unfold linear_combination_units
  rw [← finProdFinEquiv.sum_comp, Finset.sum_mul_sum, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun j₁ _ => Finset.sum_congr rfl fun j₂ _ => ?_
  simp only [Equiv.symm_apply_apply, power_product_multiplicative, Units.val_mul]
  ring

theorem algebraic_closure_property_instance_height_and_lattice_definitions : algebraic_closure_property_height_and_lattice_definitions := fun _ _ _ =>
  ⟨constant_function_is_poly, unit_power_is_poly, fun _ _ => poly_sum_is_poly,
    fun _ _ => mul_preserves_property_height_and_lattice_definitions⟩

end section_bounds_2

end bounded_height_framework.diophantine_approximation_bounds_2.height_and_lattice_definitions
