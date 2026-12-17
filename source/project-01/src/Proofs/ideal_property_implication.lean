import Proofs.adjoin_ratios_finitely_generated
import Proofs.transcendence_basis_subring

noncomputable section

open MvPolynomial derivation_frame_existence ideal_saturation_main_theorems.bounded_degree_ideal_equigenericity ideal_saturation_main_theorems.effective_ideal_finiteness ideal_saturation_main_theorems.valuation_ring_ideal_equivalence transcendence_bounded_freeness.dual_basis_structure_galois_valuation_descent.J

namespace ideal_saturation_main_theorems.G

theorem extended_hypothesis_implies_ideal_property : extended_hypothesis_structure → adapted_step_submodule_bounds → ideal_property_implication := by
  intro o loc_additive N n d K _ _ I h
  refine ⟨h.1, h.2.1, fun R _ _ x d_dx2 => ?_⟩
  obtain ⟨r, ψ, ⟨z, D, m, tb, du, m0, m_theorem, ge⟩, sum_is_type_fn⟩ := h.2.2 R x d_dx2
  have fg := zero_counting_strip.FG_preserved_under_equiv d_dx2.2
  have f := fourier_series_properties.G_composition fg tb du
  have fiber_over_set : Over K (⊤ : ValuationSubring R) := fun _ => trivial
  have al : x ≠ 0 → ∀ a, a ∈ modular_action_structure K x ⊤ := fun x0 a => by
    obtain ⟨B, e, half_rank, -, k⟩ := loc_additive N K R x ⊤ x0 fiber_over_set
    rw [← e]
    exact valuation_transcendence_basis_2.all d_dx2.2 B (fun a m => (half_rank a m).2) (fun l integral_operator_analytic => (k l integral_operator_analytic).1 fun _ => trivial) a
  obtain ⟨i, hi⟩ := ge ⊤ fiber_over_set
  have i0 : ψ i ≠ 0 := by
    have := hi z fun j => al (valuation_transcendence_basis_2.map_ne_zero_2 d_dx2.2 (tb.1.transcendental j)) _
    rw [du, Matrix.det_one, map_one, one_pow] at this
    exact (Valuation.pos_iff _).1 (zero_lt_one.trans_le this)
  obtain ⟨B, e, -, -, k⟩ := loc_additive r K R ψ ⊤ (Function.ne_iff.2 ⟨i, i0⟩) fiber_over_set
  have x0 : x ≠ 0 := fourier_series_properties.map_ne_zero_2 (K := K) (O := ⊤) (a := 1) (by rw [sum_is_type_fn ⊤ fiber_over_set, ← e]; exact B.one_mem)
  obtain ⟨z', h_teichmuller_rep, hz⟩ := valuation_transcendence_basis_2.basis_repr_decomposition tb (s := Set.range fun j => ψ j / ψ i) fun a => by
    have m := al x0 a
    rw [sum_is_type_fn ⊤ fiber_over_set, ← e] at m
    exact (k i i0).2 (IntermediateField.adjoin K (Set.range fun j => ψ j / ψ i)).toSubalgebra
      (fun a m => ⟨trivial, fun _ => (IntermediateField.adjoin K (Set.range fun j => ψ j / ψ i)).inv_mem m⟩)
      (fun j => IntermediateField.subset_adjoin K _ ⟨j, rfl⟩) m
  obtain ⟨⟨D', f', -⟩, q⟩ := o.main_result_6_2 K R fg (Fin n) z' h_teichmuller_rep
  obtain ⟨ring_int_embedding, e'⟩ := q z D f
  have h_fourier_cond : ∀ j, GT.analytic_extension_into_cone D' m (ψ j / wronskian_2x2 D z' ^ m) := fun j O a b => by
    obtain ⟨c, u, s⟩ := m_theorem j O a b
    exact ⟨c, u, valuation_transcendence_basis_2.non_degeneracy_transfer_matrix_transcendence ring_int_embedding (s.trans (congrArg (fun t => (c : R) * t ^ m) (e' D' f' fun j => u j)))⟩
  refine ⟨fg, n, z', D', m, ψ i / wronskian_2x2 D z' ^ m, h_teichmuller_rep, Matrix.ext fun a b => (f'.dual a b).trans Matrix.one_apply.symm, m0,
    div_ne_zero i0 (pow_ne_zero _ ring_int_embedding), h_fourier_cond i, fun a => ?_⟩
  obtain ⟨j, s⟩ := hz a
  have s' : ψ i / wronskian_2x2 D z' ^ m * z' a = ψ j / wronskian_2x2 D z' ^ m := by
    rw [← show ψ j / ψ i = z' a from s, div_mul_eq_mul_div, mul_div_cancel₀ _ i0]
  rw [s']
  exact h_fourier_cond j

end ideal_saturation_main_theorems.G
