import Proofs.valuation_intermediate_field
import Proofs.transcendence_basis_transfer_3
import Proofs.dvr_transcendence_basis
import Proofs.derivation_scaling_transcendence
set_option autoImplicit false
noncomputable section
namespace derivation_approximation_framework.derivation_scaling_transcendence
open GT reduction_valuation_roth transcendence_bounded_freeness.dual_basis_structure_galois_valuation_descent.J Set

theorem derivation_sum_equiv_reindex {k K σ τ : Type} [Field k] [Field K] [Algebra k K] [Fintype σ] [DecidableEq σ] [Fintype τ] [DecidableEq τ] (ε : τ ≃ σ) (D : σ → Derivation k K K) (w : τ → K) :
    wronskian_2x2 D (w ∘ ε.symm) = wronskian_2x2 (D ∘ ε) w := by
  unfold wronskian_2x2
  rw [← Matrix.det_submatrix_equiv_self ε]
  congr 1
  ext a b
  simp

theorem trivial_restatement : derivation_approximation_framework.finite_gen_submodule_implication := by
  intro main_result_6_2 fn mollified_bound k K _ _ _ _ ac fg
  obtain ⟨N, ξ, hξ⟩ := coeff_invert_map fg
  obtain ⟨n, y, hy⟩ := fg_top_has_transcendence_basis fg
  obtain ⟨D, hD, -⟩ := (main_result_6_2 k K fg (Fin n) y hy).1
  choose m₀ hm using mollified_bound
  obtain ⟨m, le⟩ : ∃ m, ∀ d ≤ n, m₀ d ≤ m := ⟨(Finset.range (n + 1)).sup m₀, fun d h => Finset.le_sup (Finset.mem_range.2 (Nat.lt_succ_of_le h))⟩
  obtain ⟨δ, δ0, c₀, r, μ, hμ⟩ := fn k K fg (Fin n) y D hD (Fin N) ξ
  refine ⟨Submodule.span k {(δ ^ (m + 2 * n * m + 1))⁻¹} * (Submodule.span k (insert 1 (range y)) ^ (c₀ * (m + 2 * n * m + 1)) * card_product_bound_T k μ),
    (Submodule.fg_span_singleton _).mul (((Submodule.fg_span ((finite_range y).insert 1)).pow _).mul (finite_index_family_fg μ)), fun W gt => ?_⟩
  obtain ⟨h_finitely_generated, d, z, D₀, -, -, hz, du, -⟩ := id gt
  obtain ⟨l, s, sub, hs⟩ := transcendence_basis_extraction ξ hξ W
  have join_span_pair_torus_invariant := transcendence_basis_glue hz hs
  have e := main_result_3_2 hy join_span_pair_torus_invariant
  obtain ⟨ε⟩ : Nonempty (Fin d ⊕ Fin l ≃ Fin n) := ⟨finSumFinEquiv.trans (finCongr e)⟩
  have pair_zero_eq_eq : tangent_space_structure z D₀ := ⟨h_finitely_generated, hz, fun a b => (congrFun (congrFun du a) b).trans Matrix.one_apply⟩
  have f1 : tangent_space_structure (y ∘ ε) (D ∘ ε) := ⟨fg, hy.comp_equiv ε, fun a b => (hD.dual (ε a) (ε b)).trans (by simp)⟩
  obtain ⟨⟨D', f2, -⟩, field_extension_of_algebraic_closure_has_char_zero⟩ := main_result_6_2 k K fg _ _ join_span_pair_torus_invariant
  obtain ⟨J, eisenstein_lambert_series, ch⟩ : ∃ J : K, J ≠ 0 ∧ ∀ u, wronskian_2x2 (D ∘ ε) u = J * wronskian_2x2 D' u := ⟨_, (field_extension_of_algebraic_closure_has_char_zero _ _ f1).1, (field_extension_of_algebraic_closure_has_char_zero _ _ f1).2 D' f2⟩
  refine ⟨_, Submodule.span_le.2 ?_, ratio_in_field W (analytic_extension_into_cone D₀ m) (hm d m (le d (by omega)) k W z D₀ holds_commutation_under_algebra_map gt hz du) (pow_ne_zero m eisenstein_lambert_series)⟩
  rintro _ ⟨g, hg, rfl⟩
  have G : full_data_transcendence_bounded_freeness D m (fun O => ht ξ O ^ (2 * n * m)) ((g : K) * J ^ m) := fun O o => by
    obtain ⟨a, ha, u, hu, eg⟩ : ∃ a : W, algebraMap W K a ∈ O ∧ ∃ u : Fin d → W, (∀ i, algebraMap W K (u i) ∈ O) ∧ g = a * wronskian_2x2 D₀ u ^ m := by
      rcases wronskian_resultant_transcendence_invariance.valuation_ring_comap_dichotomy O o.1 (algebraMap W K) with h | h
      · exact ⟨g, h g, z, fun i => h _, by rw [wronskian_2x2, du, Matrix.det_one, one_pow, mul_one]⟩
      · obtain ⟨a, u, e⟩ := hg _ h fun c => o.2 c
        exact ⟨a, a.2, fun i => u i, fun i => (u i).2, e⟩
    have hb : ∀ j, O.valuation (s j) ≤ ht ξ O := fun j => (valuation_le_height s O j).trans (log_height_monomial_bound sub)
    choose v ratio_le_sum_cross c hc hd using fun j => derivation_scaling_transcendence.inv_2 (k := k) O (s j) (height_one_le_derivation_approximation_framework ξ O) (hb j)
    have b : wronskian_2x2 D' (Sum.elim (algebraMap W K ∘ u) v) = algebraMap W K (wronskian_2x2 D₀ u) * ∏ j, c j :=
      main_existence_theorem_homogeneous_approximation_4 (algebraMap W K) _ _ c (fun i j => (pair_zero_eq_eq.lift_to_extended_index f2 (u j)).1 i) (fun i j => (pair_zero_eq_eq.lift_to_extended_index f2 (u j)).2 i) fun i j =>
        (hd j (D' (.inr i))).trans (congrArg (c j * ·) ((f2.dual (.inr i) (.inr j)).trans (by simp)))
    have m1 : ∀ o, Sum.elim (algebraMap W K ∘ u) v o ∈ O := Sum.forall.2 ⟨hu, ratio_le_sum_cross⟩
    have e1 : (g : K) = algebraMap W K a * algebraMap W K (wronskian_2x2 D₀ u) ^ m := by
      rw [← map_pow, ← map_mul, ← eg]
      rfl
    refine ⟨Sum.elim (algebraMap W K ∘ u) v ∘ ε.symm, fun i => m1 _, ?_⟩
    rw [derivation_sum_equiv_reindex, ch, b, e1]
    exact monoid_inequality_bound O c (height_one_le_derivation_approximation_framework ξ O) hc (by omega) ha _ J
  have := Submodule.mul_mem_mul (Submodule.mem_span_singleton_self (R := k) (δ ^ (m + 2 * n * m + 1))⁻¹) (hμ m _ _ G)
  rwa [inv_mul_cancel_left₀ (pow_ne_zero _ δ0)] at this
end derivation_approximation_framework.derivation_scaling_transcendence
