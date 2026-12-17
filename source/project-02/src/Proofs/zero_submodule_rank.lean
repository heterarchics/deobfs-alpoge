import Proofs.ultraproduct_fiber_transfer
import Proofs.frame_derivative_root

noncomputable section

namespace bounded_height_framework.scheme_height_bounds.ultraproduct_transfer_framework

open Module reduced_basis_valuation

namespace zero_submodule_rank

variable {k K : Type} [Field k] [Field K] [Algebra k K] [alg_closed_char_zero_with_transcendental_ext k K]

theorem zero_submodule_is_span_one (L : conjecture_bundle_reduced_basis_valuation) : bounded_element_submodule k (0 : divisor_data k K) = Submodule.span k {(1 : K)} := by
  apply le_antisymm
  · intro f hf
    rw [L.valuation_ring_membership k K] at hf
    obtain ⟨c, rfl⟩ := L.valuation_ring_implies_base_2 k K f fun P => by simpa using hf P
    rw [Algebra.algebraMap_eq_smul_one]
    exact Submodule.smul_mem _ c (Submodule.mem_span_singleton_self 1)
  · rw [Submodule.span_le, Set.singleton_subset_iff]
    simpa using algebraMap_zero_in_valuation (F := K) L.valuation_ring_membership L.trivial_on_base (1 : k)

theorem frame_zero_finrank_one (L : conjecture_bundle_reduced_basis_valuation) : finrank k (bounded_element_submodule k (0 : divisor_data k K)) = 1 := by
  rw [zero_submodule_is_span_one L]
  exact finrank_span_singleton one_ne_zero

end zero_submodule_rank

open zero_submodule_rank in
theorem prop_b_implication_main : prop_b_implication := by
  intro L k K _ _ _ _ X w hg
  have hK : X.K.degree_2 = 2 * (genus_2 k K : ℤ) - 2 := L.rank_formula_3 k K X
  refine ⟨?_, ?_, ?_⟩
  · exact L.h_finite_dim_7 k K _
  · rintro rfl
    have h := L.linear_dim_growth k K X X.K
    rw [sub_self, frame_zero_finrank_one L, hK] at h
    have h1 : finrank k (bounded_element_submodule k X.K) = genus_2 k K := by omega
    unfold Frame.R
    have e : ((1 : ℕ) : ℤ) • X.K + 0 = X.K := by
      ext P
      simp
    rw [e]
    exact h1
  · intro hw
    have total_coeff_degree : ((w : ℤ) • X.K + 0).degree_2 = w * (2 * (genus_2 k K : ℤ) - 2) := by
      rw [add_zero, divisor_data.divisor_smul_coeff, hK]
    have hlt : 2 * (genus_2 k K : ℤ) - 2 < ((w : ℤ) • X.K + 0).degree_2 := by
      rw [total_coeff_degree]
      have hg' : (2 : ℤ) ≤ genus_2 k K := by exact_mod_cast hg
      have hw' : (2 : ℤ) ≤ w := by exact_mod_cast hw
      nlinarith
    have h := L.finrank_degree k K _ hlt
    rw [total_coeff_degree] at h
    unfold Frame.R
    have e : ((dim (genus_2 k K) w : ℕ) : ℤ) = (2 * w - 1) * (genus_2 k K - 1) := by
      unfold dim
      push_cast [Nat.cast_sub (by omega : 1 ≤ 2 * w), Nat.cast_sub (by omega : 1 ≤ genus_2 k K)]
      ring
    have : (finrank k (bounded_element_submodule k ((w : ℤ) • X.K + 0)) : ℤ) = (dim (genus_2 k K) w : ℕ) := by
      rw [h, e]
      ring
    exact_mod_cast this

end bounded_height_framework.scheme_height_bounds.ultraproduct_transfer_framework
