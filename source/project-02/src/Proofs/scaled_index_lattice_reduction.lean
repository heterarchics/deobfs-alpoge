import Proofs.tensor_norm_box_property
import Proofs.tensor_box_submodule_filtration

namespace bounded_height_framework.reduced_basis_valuation.integral_closure_condition_integral_closure_valuation_correspondence

open Module TensorProduct
open scoped NNReal Classical

theorem scaled_index_existence_lattice_reduction_valuation_main_results_2 : prop_imp_chain_k := by
  intro hQ hD hF hB hS hO k F _ _ _ _ X hs j hj
  have hg : 2 ≤ genus_2 k F := by omega
  obtain ⟨Q⟩ := hQ k F X
  obtain ⟨Δ, hΔ, -⟩ := hD k F X hg Q
  obtain ⟨h0, h1⟩ := hF k F X hg Q hs Δ hΔ
  obtain ⟨j₀, sieve_bound, hle, h1⟩ := h1 j hj
  choose c hc using fun i => hB k F X 24 i hg
  obtain ⟨c₀, hc₀, hb⟩ : ∃ c₀ : ℕ, 22 ≤ c₀ ∧ ∀ i ≤ j₀, modular_form_existence_property X c₀ 24 i := by
    refine ⟨22 + ∑ i ∈ Finset.range (j₀ + 1), (c i).toNat, by omega, fun i hi => hc i _ ?_⟩
    have := Finset.single_le_sum (f := fun i => (c i).toNat) (fun _ _ => Nat.zero_le _)
      (Finset.mem_range.2 (by omega : i < j₀ + 1))
    omega
  have hg' : (2 : ℤ) ≤ genus_2 k F := by exact_mod_cast hg
  have hle' : (j₀ : ℤ) + 6 ≤ 6 * genus_2 k F := by exact_mod_cast hle
  have key : ∀ n i : ℕ, i ≤ (n + 1) * j₀ → modular_form_existence_property X (12 * n + c₀) (12 * n + 24) i := by
    intro n
    induction n with
    | zero => simpa using hb
    | succ n ih =>
      have step : ∀ i i' : ℕ, i ≤ (n + 1) * j₀ → Q.independent_pair_structure Δ 12 12 i' →
          modular_form_existence_property X (12 * (n + 1 : ℕ) + c₀) (12 * (n + 1 : ℕ) + 24) (i + i') := by
        intro i i' hi hf
        have hi' : (i : ℤ) ≤ (n + 1) * j₀ := by exact_mod_cast hi
        have hn : (0 : ℤ) ≤ n := by positivity
        have := hS k F X hg Q Δ hΔ _ _ 12 12 i i' (by omega) (by nlinarith) hf (ih i hi)
        convert this using 1 <;> push_cast <;> ring
      intro i hi
      by_cases h : i ≤ (n + 1) * j₀
      · exact step i 0 h h0
      · have e : (n + 1 + 1) * j₀ = (n + 1) * j₀ + j₀ := by ring
        have e' : j₀ ≤ (n + 1) * j₀ := Nat.le_mul_of_pos_left _ (by omega)
        have := step (i - j₀) j₀ (by omega) h1
        rwa [Nat.sub_add_cancel (by omega)] at this
  refine ⟨j₀, sieve_bound, c₀ + 2, by omega, fun n i hi => ?_⟩
  have hi' : (i : ℤ) < n * j₀ := by exact_mod_cast hi
  have hn : (0 : ℤ) ≤ n := by positivity
  have e : (n + 1) * j₀ = n * j₀ + j₀ := by ring
  have := hO k F X _ _ i hg (by nlinarith) (key n (i + 1) (by omega))
  convert this using 1 <;> push_cast <;> ring

end bounded_height_framework.reduced_basis_valuation.integral_closure_condition_integral_closure_valuation_correspondence
