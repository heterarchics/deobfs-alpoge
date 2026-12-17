module
public import Proofs.bounded_height_diophantine

@[expose] public section

noncomputable section
namespace bounded_height_framework.diophantine_approximation_bounds_2.height_and_lattice_definitions
open NumberField

private lemma scaling_preserves_vanishing_height_and_lattice_definitions {ι R : Type} [Field R] {y : ι → R} {I : Finset ι}
    (h : minimal_vanishing_subset y I) {c : R} (hc : c ≠ 0) :
    minimal_vanishing_subset (fun i => c * y i) I := by
  obtain ⟨hcard, kernel_nonzero, hsum, exists_orthogonal_nilpotent_element⟩ := h
  refine ⟨hcard, fun i hi => mul_ne_zero hc (kernel_nonzero i hi), ?_, fun J left_kernel_of_one_minus_eps j_nonzero => ?_⟩
  · rw [← Finset.mul_sum, hsum, mul_zero]
  · rw [← Finset.mul_sum]
    exact mul_ne_zero hc (exists_orthogonal_nilpotent_element J left_kernel_of_one_minus_eps j_nonzero)

private lemma product_preserves_T_condition {K : Type} [Field K] [NumberField K]
    {T : Finset (FinitePlace K)} {k : ℕ} {γ : Fin k → Kˣ}
    (hγ : ∀ i, unit_outside_finite_places T (γ i : K)) (n : Fin k → ℤ) :
    unit_outside_finite_places T (prod_units_pow γ n : K) := by
  refine ⟨Units.ne_zero _, fun v boolean_component_weight => ?_⟩
  simp only [prod_units_pow, Units.coe_prod, Units.val_zpow_eq_zpow_val, map_prod, map_zpow₀]
  exact Finset.prod_eq_one fun i _ => by rw [(hγ i).2 v boolean_component_weight, one_zpow]

private lemma quotient_preserves_T_condition {K : Type} [Field K] [NumberField K]
    {T : Finset (FinitePlace K)} {u w : Kˣ} (hu : unit_outside_finite_places T (u : K))
    (hw : unit_outside_finite_places T (w : K)) : unit_outside_finite_places T ((u / w : Kˣ) : K) := by
  refine ⟨Units.ne_zero _, fun v boolean_component_weight => ?_⟩
  rw [Units.val_div_eq_div_val, map_div₀, hu.2 v boolean_component_weight, hw.2 v boolean_component_weight, div_one]

theorem main_theorem_property (A : ℕ → ℕ → ℕ) : prop_triple_implication_height_and_lattice_definitions A := by
  intro h_main_2 gaussian_theta_chain K _ _ d hd T r k a β hβ n hn
  set y : Fin r → K := fun j => a j * (prod_units_pow (β j) n : K) with hy
  obtain ⟨P, exists_orthogonal_nilpotent_element, hdisj, hcov⟩ := h_main_2 K (Fin r) y hn
  refine ⟨P, exists_orthogonal_nilpotent_element, hdisj, fun j hj => hcov j (mul_ne_zero hj (Units.ne_zero _)), ?_⟩
  intro I hI j₀ sieve_bound j hj
  set x : Fin r → K := fun j' =>
    ((prod_units_pow (β j') n / prod_units_pow (β j₀) n : Kˣ) : K) with hx
  have hx₀ : x j₀ = 1 := by simp [hx]
  have germ_hom_is_unit : ∀ j' ∈ I, unit_outside_finite_places T (x j') := fun j' _ =>
    quotient_preserves_T_condition (product_preserves_T_condition (hβ j') n)
      (product_preserves_T_condition (hβ j₀) n)
  have hax : (fun j' => a j' * x j') =
      fun j' => ((prod_units_pow (β j₀) n : K))⁻¹ * y j' := by
    funext j'
    simp only [hx, hy, Units.val_div_eq_div_val]
    ring
  have h_mem_maximal : minimal_vanishing_subset (fun j' => a j' * x j') I := by
    rw [hax]
    exact scaling_preserves_vanishing_height_and_lattice_definitions (exists_orthogonal_nilpotent_element I hI) (inv_ne_zero (Units.ne_zero _))
  exact gaussian_theta_chain K d hd T r a x I j₀ sieve_bound hx₀ germ_hom_is_unit h_mem_maximal j hj

end bounded_height_framework.diophantine_approximation_bounds_2.height_and_lattice_definitions
