module
public import Proofs.lattice_point_energy_bound

@[expose] public section

noncomputable section
namespace bounded_height_framework.divisor_bound_lattice_geometry.lattice_counting_energy_bound
open bounded_height_framework.divisor_bound_lattice_geometry bounded_height_framework.divisor_bound_lattice_geometry.gowers_sphere_energy_bounds

namespace vector_component_bounds

theorem component_sq_le_quadratic_form (x : Fin 4 → ℤ) (i : Fin 4) : x i ^ 2 ≤ squared_norm x := by
  unfold squared_norm dotProduct
  rw [sq]
  exact Finset.single_le_sum (f := fun j => x j * x j) (fun j _ => mul_self_nonneg (x j))
    (Finset.mem_univ i)

theorem component_abs_le_sqrt_bound {B : ℕ} {x : Fin 4 → ℤ} (h : squared_norm x ≤ B) (i : Fin 4) :
    |(x i : ℝ)| ≤ Real.sqrt B := by
  apply Real.abs_le_sqrt
  exact_mod_cast (component_sq_le_quadratic_form x i).trans h

theorem vector_decomposition_vector_component_bounds (y : Fin 4 → ℤ) : y = vector_gcd y • primitive_part y := by
  funext i
  simp only [Pi.smul_apply, smul_eq_mul, primitive_part]
  exact (Int.mul_ediv_cancel' (Finset.gcd_dvd (Finset.mem_univ i))).symm

theorem finite_set_ncard_bound_vector_component_bounds {S : Set (Fin 4 → ℤ)} {c : ℝ} (hc : 0 ≤ c)
    (h : ∀ hS : S.Finite, (hS.toFinset.card : ℝ) ≤ c) : (S.ncard : ℝ) ≤ c := by
  by_cases hS : S.Finite
  · rw [Set.ncard_eq_toFinset_card S hS]
    exact h hS
  · rw [Set.Infinite.ncard hS]
    simpa using hc

theorem sqrt_pow_le_eps_pow {ε : ℝ} (hε : 0 < ε) {B : ℝ} (hB : 1 ≤ B) :
    Real.sqrt B ^ (1 / ((⌈1 / ε⌉₊ : ℕ) + 1 : ℝ)) ≤ B ^ ε := by
  have hn : 1 / ε ≤ (⌈1 / ε⌉₊ : ℝ) := Nat.le_ceil _
  have hpos : (0 : ℝ) < (⌈1 / ε⌉₊ : ℕ) + 1 := by positivity
  have exp_nilpotent_intertiner : 1 / ((⌈1 / ε⌉₊ : ℕ) + 1 : ℝ) ≤ ε := by
    rw [div_le_iff₀ hpos]
    rw [div_le_iff₀ hε] at hn
    nlinarith
  have hsq : Real.sqrt B ≤ B := Real.sqrt_le_iff.mpr ⟨by linarith, by nlinarith⟩
  calc Real.sqrt B ^ (1 / ((⌈1 / ε⌉₊ : ℕ) + 1 : ℝ))
      ≤ B ^ (1 / ((⌈1 / ε⌉₊ : ℕ) + 1 : ℝ)) :=
        Real.rpow_le_rpow (Real.sqrt_nonneg _) hsq (by positivity)
    _ ≤ B ^ ε := Real.rpow_le_rpow_of_exponent_le hB exp_nilpotent_intertiner

end vector_component_bounds

open vector_component_bounds in
theorem point_count_implies_energy_bound_holds : vector_component_bounds := by
  intro K hK ε hε B e z hB he heB h_indexed_eq
  have hB' : (1 : ℝ) ≤ B := by exact_mod_cast hB
  refine finite_set_ncard_bound_vector_component_bounds (by positivity) fun hS => ?_
  rcases hS.toFinset.eq_empty_or_nonempty with h0 | ⟨y₀, hy₀⟩
  · rw [h0, Finset.card_empty, Nat.cast_zero]
    positivity
  obtain ⟨-, -, h₁, h₂, -, -, -⟩ := hS.mem_toFinset.mp hy₀
  have hz_mem : e ⬝ᵥ z = 0 := by
    have : e ⬝ᵥ z = e ⬝ᵥ y₀ + e ⬝ᵥ (z - y₀) := by rw [← dotProduct_add, add_sub_cancel]
    rw [this, h₁, h₂, add_zero]
  have hX : (1 : ℝ) ≤ Real.sqrt B := Real.one_le_sqrt.mpr hB'
  have hT := hK ⌈1 / ε⌉₊ (Real.sqrt B) hX e z hS.toFinset he hz_mem
    (fun i => ⟨component_abs_le_sqrt_bound heB i, component_abs_le_sqrt_bound h_indexed_eq i⟩) (fun y hy => by
      obtain ⟨-, -, hy₁, -, common_multiple, choose_y4, -⟩ := hS.mem_toFinset.mp hy
      exact ⟨hy₁, common_multiple, vector_gcd y, primitive_part y, vector_decomposition_vector_component_bounds y, choose_y4⟩)
  exact hT.trans (mul_le_mul_of_nonneg_left (sqrt_pow_le_eps_pow hε hB') (Nat.cast_nonneg _))

end bounded_height_framework.divisor_bound_lattice_geometry.lattice_counting_energy_bound
