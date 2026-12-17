import Proofs.tensor_norm_box_property
import Proofs.tensor_box_submodule_filtration

namespace bounded_height_framework.reduced_basis_valuation.integral_closure_condition_integral_closure_valuation_correspondence

open Module TensorProduct
open scoped NNReal Classical

theorem implication_chain_instance_lattice_reduction_valuation_main_results : implication_chain_f_lattice_reduction_valuation_main_results := by
  intro hR hG hP L Ω F _ _ _ _ _ _ t ht hg X b S M hM hB β hβ h1 hd a a' i r e c ha ha' hl
  obtain ⟨φ, hφ, kernel_nonzero⟩ := hP L Ω F t ht hg X b S M hM hB (a + a' + i) (fun β' => if β' = β then i else 0) r e
    (by omega) hl.span hl.on fun v frame_derivative_formula => by
      have : ∑ β' ∈ S.two_element_finset with β'.1 = v, ((if β' = β then i else 0 : ℕ) : ℤ) ≤ i := by
        push_cast
        rw [Finset.sum_ite_eq']
        split_ifs <;> omega
      have hi : (0 : ℤ) ≤ i := by positivity
      nlinarith
  let ψ : Fin i → Fin r := fun N => φ ⟨(β, N.1 + 1), hβ, by simp⟩
  have hψ : Function.Injective ψ := fun N N' h => by
    have := congrArg (fun p => p.1.2) (hφ h)
    exact Fin.ext (by simpa using this)
  have red := (hR L Ω F t ht hg X b S M hM).2 (a + a' + i) β.1
  have modified_energy_functional : ∀ N, (4 * i - a - a' : ℝ) * M.chain_property β / 2 ≤ neg_log (b.1 (c (ψ N))) := fun N => by
    obtain ⟨s, hs, h⟩ := hl.lead (ψ N)
    have hm : e (ψ N) ∈ X.R (a + a' + i) 0 := hl.span ▸ Submodule.subset_span ⟨_, rfl⟩
    have hle := ((red.2.2.2.1 (by omega)).2 _ hm).trans (valuation_basis_eq_one hl.on _).le
    exact hG L Ω F t ht hg X b S M hM hB β hβ h1 hd a a' i ha ha' s hs _ _ (hl.size _).1 h
      ((red.2.2.1 _ hle).1 (kernel_nonzero ⟨(β, N.1 + 1), hβ, by simp⟩).1)
  calc (i : ℝ) * ((4 * i - a - a') * M.chain_property β / 2) = ∑ _N : Fin i, (4 * i - a - a' : ℝ) * M.chain_property β / 2 := by simp
    _ ≤ ∑ N, neg_log (b.1 (c (ψ N))) := Finset.sum_le_sum fun N _ => modified_energy_functional N
    _ = ∑ l ∈ Finset.univ.map ⟨ψ, hψ⟩, neg_log (b.1 (c l)) := by simp
    _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun l _ _ => log_nonneg_le_one (hl.size l).2

end bounded_height_framework.reduced_basis_valuation.integral_closure_condition_integral_closure_valuation_correspondence
