import Proofs.valuation_basis_coordinate

noncomputable section

namespace bounded_height_framework.reduced_basis_valuation.Pair

open Module IntermediateField pair_valuation_basis_coordinate
open scoped NNReal

theorem pair_main_result_pair_lattice_reduction_properties_5 : pair_prop_5 := by
  intro hA hG h_module_ext h_zero_locus_line twisted_period_equiv h_local_analytic_frac h_omega L Ω _ _ _ t hB N σ V V' _ _ _ _ r j ν ν' e hT hH
  have hM := hA.mean L Ω t hB
  have hD := hA.degree L Ω t hB (V × V') (Fin r → Ω) (Fin r → Ω)
  obtain ⟨aeval_injective, -⟩ := twisted_period_equiv L Ω t hB N σ V V' r j ν ν' e hT
  have main_estimate_2 := h_local_analytic_frac L Ω t hB N σ V V' r j ν ν' e hT
  have has_deriv_g := h_omega L Ω t hB N σ V V' r j ν ν' e hT
  obtain ⟨C, hC⟩ := flat_data_existence hT.ind
  obtain ⟨C', h_nonneg_c_prime⟩ := flat_data_existence aeval_injective
  have hC' : ∀ a : Fin r → Ω, C' (∑ i, a i • j (e i)) = a := h_nonneg_c_prime
  set f : V × V' →ₗ[Ω] (Fin r → Ω) := C ∘ₗ LinearMap.fst Ω V V' - C' ∘ₗ LinearMap.snd Ω V V' with hf
  have h_decomp_eq : ∀ p, f p = C p.1 - C' p.2 := fun p => rfl
  have h_t2_in_e : ∀ a : Fin r → Ω, ∑ i, a i • e i ∈ Submodule.span Ω (Set.range e) := fun a =>
    Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)
  have h_mem_iff_7 : ∀ a : Fin r → Ω, ∑ i, a i • j (e i) ∈ Submodule.span Ω (Set.range (j ∘ e)) := fun a =>
    Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)
  have shift_deriv_mem_2 : ∀ a : Fin r → Ω,
      ∑ i, a i • (e i, j (e i)) ∈ Submodule.span Ω (Set.range fun i => (e i, j (e i))) := fun a =>
    Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)
  have h_witness_91 : both Ω j e ⊓ LinearMap.ker f = Submodule.span Ω (Set.range fun i => (e i, j (e i))) := by
    apply le_antisymm
    · rintro p ⟨hp, hk⟩
      obtain ⟨h1, h2⟩ := Submodule.mem_prod.mp hp
      obtain ⟨a, ha⟩ := (Submodule.mem_span_range_iff_exists_fun Ω).mp h1
      obtain ⟨a', ha'⟩ := (Submodule.mem_span_range_iff_exists_fun Ω).mp h2
      simp only [Function.comp_apply] at ha'
      have hk' : f p = 0 := LinearMap.mem_ker.mp hk
      rw [h_decomp_eq, ← ha, ← ha', hC, hC', sub_eq_zero] at hk'
      have hp' : p = ∑ i, a i • (e i, j (e i)) := by
        rw [smul_prod_distributes]
        exact Prod.ext ha.symm (by rw [hk', ha'])
      rw [hp']
      exact shift_deriv_mem_2 a
    · intro p hp
      obtain ⟨a, rfl⟩ := (Submodule.mem_span_range_iff_exists_fun Ω).mp hp
      rw [smul_prod_distributes]
      refine Submodule.mem_inf.mpr ⟨Submodule.mem_prod.mpr ⟨h_t2_in_e a, h_mem_iff_7 a⟩, LinearMap.mem_ker.mpr ?_⟩
      rw [h_decomp_eq, hC, hC', sub_self]
  have h_param_power_bound : Submodule.span Ω (Set.range fun i => (e i, j (e i))) ≤ both Ω j e := h_witness_91 ▸ inf_le_left
  refine ⟨?_, ?_⟩
  · have hsurj : (both Ω j e).map f = ⊤ := by
      rw [eq_top_iff]
      intro y _
      refine Submodule.mem_map.mpr ⟨(∑ i, y i • e i, 0),
        Submodule.mem_prod.mpr ⟨h_t2_in_e y, Submodule.zero_mem _⟩, ?_⟩
      rw [h_decomp_eq, hC, map_zero, sub_zero]
    have injective_mod_p : (fun b => neg_log (epsilon_nnreal N σ b)) = galois_invariant_weight N σ := funext fun b => epsilon_log_equals_exponent b
    have hle := hD.map_le (pair_norm_function N σ j ν ν' e) (fun b x => matrix_max_abs_entry b.1 x) f (both Ω j e)
      (fun b => epsilon_nnreal N σ b) has_deriv_g.1 (by rw [hsurj]; exact valuation_map_eq_top)
      (fun b => epsilon_pos_pair_valuation_basis_coordinate b) (by rw [injective_mod_p]; exact (h_module_ext L Ω t hB N).1 σ hT.sieve_swap_invariance)
      (fun b v frame_derivative_formula => pair_projection_bound hM hG hT hH hC hC' b (main_estimate_2 b).1 v frame_derivative_formula)
    rw [hsurj, valuation_kernel_is_zero hA hB, finrank_top, Module.finrank_fin_fun, h_witness_91, injective_mod_p, has_deriv_g.2.1] at hle
    linarith
  · intro W' hW'
    have h_bound_99 : W' ≤ both Ω j e := hW'.trans h_param_power_bound
    have h_k_g_snd := (h_zero_locus_line L Ω t hB (V × V') (pair_norm_function N σ j ν ν' e) W' (hD.sub _ _ _ has_deriv_g.1 h_bound_99)).2.2.1 0 ?_
    · simpa using h_k_g_snd
    intro v frame_derivative_formula kernel_nonzero
    have hvb := h_bound_99 frame_derivative_formula
    obtain ⟨a, rfl⟩ := (Submodule.mem_span_range_iff_exists_fun Ω).mp (hW' frame_derivative_formula)
    obtain ⟨k, hk⟩ : ∃ k, a k ≠ 0 := by
      by_contra hc
      apply kernel_nonzero
      simp [not_exists] at hc
      simp [hc]
    have has_deriv_at_smul_single := (hD.line (pair_norm_function N σ j ν ν' e) (both Ω j e) _ has_deriv_g.1 hvb kernel_nonzero).1
    have H_product_rule := hM.product (a k) hk
    refine (hM.integral_axioms_2.mono hM.both has_deriv_at_smul_single H_product_rule.1 fun b => ?_).trans_eq H_product_rule.2
    refine valuation_antitone_reduced_basis_valuation_2 (pos_iff_ne_zero.mpr ((Valuation.ne_zero_iff _).mpr hk)) ?_
    calc b.1 (a k) ≤ ν b (∑ l, a l • e l) := hH b a k
      _ = ν b (∑ i, a i • (e i, j (e i))).1 := by rw [smul_prod_distributes]
      _ ≤ ν b (∑ i, a i • (e i, j (e i))).1 ⊔ ν' b (∑ i, a i • (e i, j (e i))).2 := le_sup_left
      _ ≤ pair_norm_function N σ j ν ν' e b (∑ i, a i • (e i, j (e i))) := ((main_estimate_2 b).2.2.2 _ hvb).1

end bounded_height_framework.reduced_basis_valuation.Pair
