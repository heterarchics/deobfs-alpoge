module
public import Proofs.power_smooth_coefficients
public import Proofs.filtration_product_bound

@[expose] public section

noncomputable section

open valuation_derivation_degree.V char_p_frobenius_coefficients Polynomial IntermediateField
open scoped WithZero Polynomial.Bivariate

namespace bounded_height_framework.linear_recurrence_and_polynomial_bounds

variable {k F : Type} [Field k] [IsAlgClosed k] [Field F] [Algebra k F] [transcendental_extension_class_valuation_derivation_degree k F]

variable (k) in
def valuation_eigenfunction_def (x : F) {ι : Type} (f : ι → F) (δ : ι → k) (α : place_type_measure_minkowski_constructions k F → F) : Prop :=
  α ∈ valuation_module k F ∧ ∀ c, eval_finite_support_sum k x (f c • α) = δ c

theorem natural_number_decomposition_linear_recurrence_and_polynomial_bounds {n p : ℕ} (hn : 2 ≤ n) (hp : 3 ≤ p) :
    ∃ m j : ℕ, n * m + j + p = p * n + 1 ∧ n + 2 ≤ j ∧ j ≤ 2 * n + 1 ∧ m + 2 ≤ p := by
  have h1 : p + n + 1 ≤ p * n := by nlinarith
  have infimum_related_value := Nat.mod_lt (p * n - p - n - 1) (by omega : 0 < n)
  have log_height_division_bound := Nat.div_add_mod (p * n - p - n - 1) n
  refine ⟨(p * n - p - n - 1) / n, (p * n - p - n - 1) % n + n + 2, by omega, by omega,
    by omega, ?_⟩
  by_contra hc
  have h2 : n * p ≤ n * ((p * n - p - n - 1) / n + 1) := Nat.mul_le_mul_left n (by omega)
  rw [mul_add, mul_one, mul_comm n p] at h2
  omega

variable {p : ℕ} [Fact p.Prime] [CharP F p] {x : F} (hx : dual_separation_condition k x) {ι : Type} {f : ι → F}
  {δ : ι → k} {α β : place_type_measure_minkowski_constructions k F → F}
include hx

theorem valuation_eigenfunction_def.valuation_eigenfunction_power_uniqueness {n M : ℕ} (hM : M + p = p * n + 1)
    (hf : def_zsmul_submodule k x n ≤ Submodule.span k (Set.range f)) (hα : valuation_eigenfunction_def k x f δ α)
    (hβ : valuation_eigenfunction_def k x f δ β) {h : F} (hh : h ∈ def_zsmul_submodule k x M) :
    eval_finite_support_sum k x (h • α ^ p) = eval_finite_support_sum k x (h • β ^ p) := by
  obtain ⟨φ, hφ⟩ := derivation_induces_linear_map hx hα.1
  obtain ⟨ψ, hψ⟩ := derivation_induces_linear_map hx hβ.1
  refine equal_coefficients_implies_power_equal hx hM hα.1 hβ.1 (fun g hg => ?_) h hh
  have heq : Set.EqOn φ ψ (Set.range f) := by
    rintro _ ⟨c, rfl⟩
    rw [hφ, hψ, hα.2, hβ.2]
  have := LinearMap.eqOn_span heq (hf hg)
  rwa [hφ, hψ] at this

theorem valuation_eigenfunction_def.nonvanishing_eigenfunction_product (hg : 2 ≤ genus_2 k F) {n m j : ℕ} (hn : 2 ≤ n)
    (hj : n + 2 ≤ j) (hM : n * m + j + p = p * n + 1)
    (hf : def_zsmul_submodule k x n ≤ Submodule.span k (Set.range f)) {κ : Type} {η : κ → F}
    (hη : def_zsmul_submodule k x j ≤ Submodule.span k (Set.range η)) (hα : valuation_eigenfunction_def k x f δ α) {b : ι}
    (hb : f b ∈ def_zsmul_submodule k x n) (hδ : δ b ≠ 0) :
    ∃ (σ : Fin m → ι) (i : κ), eval_finite_support_sum k x (((∏ s, f (σ s)) * η i) • α ^ p) ≠ 0 := by
  by_contra hcon
  push Not at hcon
  obtain ⟨φ, hφ⟩ := derivation_induces_linear_map hx (bounded_set_closed_pow hα.1 p)
  have house_zero_eq_zero_house_function_and_theta_polynomials : ∀ g ∈ def_zsmul_submodule k x (n * m + j), eval_finite_support_sum k x (g • α ^ p) = 0 := by
    intro g hg'
    have heq : Set.EqOn φ (0 : F →ₗ[k] k)
        (Set.range fun q : (Fin m → ι) × κ => (∏ s, f (q.1 s)) * η q.2) := by
      rintro _ ⟨q, rfl⟩
      rw [hφ, LinearMap.zero_apply]
      exact hcon q.1 q.2
    rw [← hφ]
    exact LinearMap.eqOn_span heq (filtration_span_product_bound hx hg hn hj hf hη m hg')
  apply hδ
  rw [← hα.2 b]
  exact vanishing_power_implies_vanishing hx hM hg hn hα.1 house_zero_eq_zero_house_function_and_theta_polynomials (f b) hb

end bounded_height_framework.linear_recurrence_and_polynomial_bounds
