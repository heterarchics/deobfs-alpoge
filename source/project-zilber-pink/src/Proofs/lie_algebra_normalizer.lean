import Proofs.rational_span_characterization

set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
namespace almost_complex_lattice_automorphic.L
open Matrix Module

theorem lie_algebra_normalizer_from_invariant (hc : Lie.main_structural_properties) (co : Lie.coefficient_integral_formula) (le_H_plus_one_times_pi : F.gram_matrix_determinant) (galois_gl_finite_fiber_3 : F.galois_gl_finite_fiber) : F.field_descent_valuation := by
  intro D
  have A : ∀ U y, D.compatible_tau_lie U y → ∃ U₀ ≤ U, D.stewart_theorem_identity U₀ y ∧ D.shifted_set U₀ y = D.shifted_set U y := fun U y h => by
    obtain ⟨V, h1, h2, h3⟩ : ∃ V, D.Sub V ∧ real_span_lie U ⊓ D.pp y ≤ real_span_lie V ∧ ∀ U', D.Sub U' → real_span_lie U ⊓ D.pp y ≤ real_span_lie U' → V ≤ U' :=
      ⟨sInf {U' | D.Sub U' ∧ real_span_lie U ⊓ D.pp y ≤ real_span_lie U'}, sub_sInf fun _ => And.left, fun x a => mem_real_span_sInf.2 fun _ b => b.2 a,
        fun U' a b => sInf_le ⟨a, b⟩⟩
    have h4 := h3 U h.2.1 inf_le_left
    have h5 : D.compatible_tau_lie V y := ⟨h.1, h1, fun x a => h2 ⟨h.2.2 x (h4 a), _, rfl⟩⟩
    refine ⟨V, h4, ⟨h5, fun U' a b => h3 U' a ((le_inf h2 inf_le_right).trans b)⟩,
      Set.Subset.antisymm (fun x a => ⟨a.1, real_span_mono.2 h4 a.2⟩) fun x a => ⟨a.1, ?_⟩⟩
    obtain ⟨b, bound_iterated, k_leq_R_bound⟩ := submodule_finite_support_basis hc co h.1 a.1
    exact (k_leq_R_bound _ (sub_implies_lie_sub h1) (ad_real_span_closure h5.2.2)).2 (h2 ⟨(k_leq_R_bound _ (sub_implies_lie_sub h.2.1) (ad_real_span_closure h.2.2)).1 a.2, bound_iterated⟩)
  refine fun U y => ⟨A U y, fun t => ?_⟩
  have C : ∀ U' y', D.compatible_tau_lie U' y' → D.shifted_set U y ⊆ D.shifted_set U' y' → U ≤ U' := fun U' y' h s => by
    have m := s ⟨t.1.1, (sub_self y).symm ▸ zero_mem _⟩
    have N := inter_simultaneous_diagonalization_lie t.1 ((galois_gl_finite_fiber_3 D U' y' h).1 y m).1
    have k := ((galois_gl_finite_fiber_3 D U y t.1).2.1 _ N fun x a => ⟨a.1, real_span_inf.ge ⟨a.2, sub_sub_sub_cancel_right x y y' ▸
      sub_mem (s a).2 m.2⟩⟩).1
    exact t.2 U' h.2.1 ((Submodule.eq_of_le_of_finrank_le (inf_le_inf_right _ (real_span_mono.2 inf_le_left)) (by
      rw [finrank_meet_eq_double_dim t.1, finrank_meet_eq_double_dim N]; omega)).ge.trans (inf_le_left.trans (real_span_mono.2 inf_le_right)))
  have d : D.shift_deriv U ≤ U := Submodule.span_le.2 fun z ⟨x, a, x', b, e⟩ => e ▸ t.1.2.1 x a x' b
  refine ⟨fun x a => ?_, d.antisymm (t.2 _ (fun x a z b => Submodule.subset_span ⟨x, d a, z, d b, rfl⟩) fun w a => ?_), C⟩
  · obtain ⟨V, h1, h2, h3⟩ := A U x ((galois_gl_finite_fiber_3 D U y t.1).1 x a).1
    exact h1.antisymm (C V x h2.1 fun z b => h3.ge ⟨b.1, sub_sub_sub_cancel_right z x y ▸ sub_mem b.2 a.2⟩) ▸ h2
  · obtain ⟨c, c1, c2⟩ := (le_H_plus_one_times_pi D U y t.1).2.2.1
    have v := ad_real_span_closure t.1.2.2 w a.1
    have e := mem_span_iff_ad_zero.1 c2 _ v
    rw [mulVec_sub, sub_eq_zero, ad_antisymmetric_simultaneous_diagonalization_lie, ad_y_squared_neg_one t.1.1 a.2, neg_neg] at e
    exact (congrArg (· ∈ real_span_lie (D.shift_deriv U)) e).mpr
      (ad_real_span_pair_closure (fun x a z b => by exact coe_mem_real_span (Submodule.subset_span ⟨x, a, z, b, rfl⟩)) _ v c c1)

end almost_complex_lattice_automorphic.L
