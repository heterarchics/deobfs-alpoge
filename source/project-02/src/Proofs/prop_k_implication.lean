import Proofs.constrained_solution_lattice
import Proofs.valuation_scaling_properties
import Proofs.valuation_lattice_reduction_2

namespace bounded_height_framework.reduced_basis_valuation.lattice_reduction_dimension_formula

open Module lattice_reduction_core
open scoped Classical NNReal

theorem prop_k_implication_holds : prop_k_implication_chain_six_hypotheses := by
  intro grothendieck_group teichmuller_rep_eval de coordinate_cell ga L Ω F _ _ _ _ _ _ t ht hg C b n hn
  have fin : Module.Finite Ω (C.X.R n 0) := grothendieck_group.def_X.h_finite_dim_7 _ _ _
  have mv := fun γ : Ω ≃ₐ[C.N.1] Ω => teichmuller_rep_eval Ω F C.X ⟨C.ρ γ, γ.toRingEquiv, C.aeval_intertwining γ⟩ (C.fix γ)
  obtain ⟨r, e, he, li, inv, rat⟩ := de L Ω F t ht hg C _ fin fun γ => (mv γ).2.1 n
  have poly_ring : ∀ γ (a : Ω) f, C.ρ γ (a • f) = γ a • C.ρ γ f := fun γ a f => by
    rw [Algebra.smul_def, map_mul, C.aeval_intertwining, Algebra.smul_def]
  obtain ⟨g, c, exponent_q_P, hon⟩ := (grothendieck_group.combined_axioms.degree L Ω t ht F F F).lift_relation_to_base_field C.N (C.ν n) r e b li (fun γ b b' h a => by
    rw [derivation_interpolation_data.ν, (mv γ).2.2 n b.1 b'.1 h]
    simp [poly_ring, inv, derivation_interpolation_data.ν]) (he ▸ (coordinate_cell L Ω F t ht hg C b n hn).1)
  have projection_preserves_inverse := fun γ i => (rat (g i)).2 (exponent_q_P i) γ
  have pm : ∀ i, ∑ j, g i j • e j ∈ C.X.R n 0 := fun i =>
    he ▸ Submodule.sum_mem _ fun j _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨j, rfl⟩)
  have fx : ∀ i : Fin r, ∀ a : Ω, (∀ γ : Ω ≃ₐ[C.N.1] Ω, γ a = a) → a ∈ C.N.1 := fun i a h =>
    (rat fun _ => a).1 (fun γ => by simp [poly_ring, inv, h]) i
  generalize hp : (fun i => ∑ j, g i j • e j) = p at *
  replace hp := fun i => congrFun hp i
  simp only [hp] at hon projection_preserves_inverse pm
  have weight_bound_mul : C.ν n b 0 = 0 := by simpa using (hon 0).trans_le (Finset.sup_le fun _ _ => (map_zero b.1).le)
  have c0 : ∀ j, c j ≠ 0 := fun j h => by simpa [h, weight_bound_mul] using (orthonormal_basis_norm_bound hon).1 j
  obtain ⟨u0, ⟨w, h_integrability, hw⟩, affine_ratio_map⟩ := (grothendieck_group.combined_axioms.mean L Ω t ht).pair_AD_satisfies C.N b
  have kronecker_delta_index : w ≠ 0 := fun h => by simp [← hw, h, neg_log] at u0
  have ex : ∀ j, ∃ a ∈ C.N.1, a ≠ 0 ∧ b.1 a ≤ b.1 (c j) ∧ ∀ x ∈ C.N.1, b.1 x ≤ b.1 (c j) → b.1 x ≤ b.1 a := fun j => by
    have a0 := zpow_ne_zero ⌈neg_log (b.1 (c j)) / b.stdBasis_x C.N⌉ kronecker_delta_index
    refine ⟨_, zpow_mem h_integrability _, a0, ?_, fun x hx h => (eq_or_ne x 0).elim (fun h => by simp [h]) fun x0 => ?_⟩
    · rw [← valuation_antitone_reduced_basis_valuation_3 ((map_ne_zero _).2 (c0 j)) ((map_ne_zero _).2 a0), map_zpow₀, valuation_mul_pow, hw, ← div_le_iff₀ u0]
      exact Int.le_ceil _
    · obtain ⟨m, hm⟩ := affine_ratio_map x hx
      rw [← valuation_antitone_reduced_basis_valuation_3 ((map_ne_zero _).2 (c0 j)) ((map_ne_zero _).2 x0), hm, ← div_le_iff₀ u0, ← Int.ceil_le] at h
      rw [← valuation_antitone_reduced_basis_valuation_3 ((map_ne_zero _).2 a0) ((map_ne_zero _).2 x0), map_zpow₀, valuation_mul_pow, hw, hm]
      exact mul_le_mul_of_nonneg_right (Int.cast_le.2 h) u0.le
  choose a linear_factor_bound_expression_positivity a0 a1 a2 using ex
  have cp : ∀ j, 0 < b.1 (c j) := fun j => pos_iff_ne_zero.2 ((map_ne_zero _).2 (c0 j))
  have nu : ∀ (x : Fin r → Ω) s, C.ν n b (∑ j, x j • a j • p j) ≤ s ↔ ∀ j, b.1 (x j * a j) ≤ s * b.1 (c j) := by
    intro x s
    have := hon fun j => x j * a j / c j
    simp only [smul_smul, div_mul_cancel₀ _ (c0 _)] at this ⊢
    simp only [this, Finset.sup_le_iff, map_div₀, div_le_iff₀ (cp _), Finset.mem_univ, true_imp_iff]
  have h_independence : LinearIndependent Ω fun j => a j • p j := Fintype.linearIndependent_iff.2 fun x hx j => by
    simpa [a0] using (nu x 0).1 (by rw [hx, weight_bound_mul]) j
  have sp : Submodule.span Ω (Set.range fun j => a j • p j) = C.X.R n 0 :=
    Submodule.eq_of_le_of_finrank_eq (Submodule.span_le.2 (by rintro _ ⟨j, rfl⟩; exact Submodule.smul_mem _ _ (pm j)))
      (by rw [← he, finrank_span_eq_card li, finrank_span_eq_card h_independence])
  have inv' : ∀ γ j, C.ρ γ (a j • p j) = a j • p j := fun γ j => by
    rw [poly_ring, projection_preserves_inverse, show γ (a j) = a j from γ.commutes ⟨_, linear_factor_bound_expression_positivity j⟩]
  have le_of_eq_translate : ∀ j, C.ν n b (a j • p j) ≤ 1 := fun j => by
    simpa [Pi.single_apply] using (nu (Pi.single j 1) 1).2 fun l => by
      rw [Pi.single_apply]
      split_ifs <;> simp [a1]
  have rational_inner_product_under_cubic_eigenvalue : ∀ x : Fin r → Ω, (∀ γ, C.ρ γ (∑ j, x j • a j • p j) = ∑ j, x j • a j • p j) → ∀ j, x j ∈ C.N.1 :=
    fun x h j => fx j _ fun γ => Fintype.linearIndependent_iffₛ.1 h_independence (fun j => γ (x j)) x (by
      simpa only [map_sum, poly_ring γ (x _), inv'] using h γ) j
  refine ⟨r, _, sp, inv', le_of_eq_translate, ga Ω F b.1 _ r _ h_independence (fun j => ⟨Submodule.smul_mem _ _ (pm j), fun γ => inv' γ j, le_of_eq_translate j⟩)
    fun q hq => ?_, rational_inner_product_under_cubic_eigenvalue⟩
  obtain ⟨x, rfl⟩ := (Submodule.mem_span_range_iff_exists_fun Ω).1 (sp.ge hq.1)
  refine ⟨x, fun j => ?_, rfl⟩
  have := a2 j _ (mul_mem (rational_inner_product_under_cubic_eigenvalue x hq.2.1 j) (linear_factor_bound_expression_positivity j)) (by simpa using (nu x 1).1 hq.2.2 j)
  rwa [map_mul, mul_le_iff_le_one_left (pos_iff_ne_zero.2 ((map_ne_zero _).2 (a0 j)))] at this

end bounded_height_framework.reduced_basis_valuation.lattice_reduction_dimension_formula
