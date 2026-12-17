import Proofs.reduced_basis_valuation
import Proofs.reduction_approximation_main

noncomputable section

namespace bounded_height_framework.reduced_basis_valuation

open IntermediateField nonarchimedean_seminorm_submodule
open scoped NNReal

theorem opaque_prop_p_holds : implies_valuation_and_integral_structure_to_conclusion := by
  intro hN hM L Ω _ _ _ t hb V V' V'' _ _ _ _ _ _ N ν r e b hli log_height_rational_bound h_det_bound_2
  have hML := hM L Ω t hb
  have hU := nonarchimedean_seminorm_on_submodule.nonarchimedean_seminorm_from h_det_bound_2
  have house_one_le_one_house_function_and_theta_polynomials : ∀ n : ℕ, n ≠ 0 → b.1 (n : Ω) = 1 := by
    intro n hn
    have := hb.char
    simpa using b.2.1 (n : L) (Nat.cast_ne_zero.mpr hn)
  have happ : ∀ s : Finset Ω, ∃ (K : Subfield Ω) (n : ℕ) (γ : Ω ≃ₐ[N.1] Ω), 0 < n ∧ (∀ a ∈ s, a ∈ K) ∧
      b.row_op_closed_property γ b ∧ (∀ a ∈ K, γ a ∈ K) ∧ (∀ a ∈ K, (γ ^ n) a = a) ∧
      ∀ a ∈ K, γ a = a → ∀ ε : ℝ≥0, 0 < ε → ∃ a' ∈ N.1, b.1 (a - a') < ε := by
    intro s
    obtain ⟨N', -, s_ne_shifted, h_extra_78⟩ := hML.level N s
    obtain ⟨w, h_eval_eq_one, hw⟩ := (hML.pair_AD_satisfies N b).2.1
    obtain ⟨n, -, -, γ, hn, -, -, alg_hom_result, -, w_embedding, -, -, h_conv_3⟩ := hML.chain_from_atTop_convergence N N' b w h_eval_eq_one hw
    have : Normal L⟮t⟯ Ω := { toIsAlgebraic := hb.alg, splits' := fun _ => hb.closed.splits _ }
    have is_unit_preserved_under_ring_map := (normal_iff_forall_map_le (K := N'.1)).mp h_extra_78.to_normal
      (γ.restrictScalars L⟮t⟯ : Ω →ₐ[L⟮t⟯] Ω)
    exact ⟨N'.1.toSubfield, n, γ, hn, s_ne_shifted, alg_hom_result, fun a ha => is_unit_preserved_under_ring_map ⟨a, ha, rfl⟩, w_embedding, h_conv_3⟩
  obtain ⟨g, h_g_le_n, -, hgne, h_gen_bound⟩ :=
    exists_basis_from_det N b (ν b) e hU (fun U hUW y hy => admissible_family_local_condition (hN Ω V V b.1) h_det_bound_2 hUW hy) hli
      (fun γ hγ a => log_height_rational_bound γ b b hγ a) house_one_le_one_house_function_and_theta_polynomials happ r le_rfl
  have complex_sign_to_zmod2 : ∀ i, ∃ c : Ω, b.1 c * ν b (∑ j, g i j • e j) = 1 := by
    intro i
    obtain ⟨r', f, hf, h_witness_3⟩ := h_det_bound_2
    have hmem : ∑ j, g i j • e j ∈ Submodule.span Ω (Set.range f) := by
      rw [hf]
      exact Submodule.sum_mem _ fun j _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨j, rfl⟩)
    obtain ⟨a, ha⟩ := orthogonal_basis.basis_image_in_span _ hmem
    have kernel_nonzero : (Finset.univ : Finset (Fin r')).Nonempty := by
      rw [Finset.univ_nonempty_iff]
      by_contra hemp
      rw [not_nonempty_iff] at hemp
      exact hgne i (by rw [ha]; simp)
    obtain ⟨l, -, hl⟩ := Finset.exists_mem_eq_sup _ kernel_nonzero fun l => b.1 (a l)
    have implies_hecke_eigenvec_and_sl2_triple_3 : a l ≠ 0 := by
      intro h0
      refine hgne i (hU.eq_zero _ ?_ ?_)
      · exact Submodule.sum_mem _ fun j _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨j, rfl⟩)
      · rw [ha, h_witness_3, hl, h0, map_zero]
    refine ⟨(a l)⁻¹, ?_⟩
    rw [ha, h_witness_3, hl, map_inv₀, inv_mul_cancel₀ ((Valuation.ne_zero_iff _).mpr implies_hecke_eigenvec_and_sl2_triple_3)]
  choose c hc using complex_sign_to_zmod2
  refine ⟨g, c, h_g_le_n, fun a => ?_⟩
  show ν b (∑ i, a i • (c i • ∑ j, g i j • e j)) = _
  have hs : ∑ i, a i • (c i • ∑ j, g i j • e j) = ∑ i, (a i * c i) • ∑ j, g i j • e j := by
    simp only [smul_smul]
  rw [hs, h_gen_bound]
  congr 1
  funext i
  rw [map_mul, mul_assoc, hc i, mul_one]

end bounded_height_framework.reduced_basis_valuation
