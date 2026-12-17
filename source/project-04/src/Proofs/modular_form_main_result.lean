import Proofs.valuation_submodule_constructions
import Proofs.transcendence_basis_scaling
set_option autoImplicit false
namespace transcendence_main_conjectures.valuation_integral_closure_2.C
open Set derivation_approximation_framework transcendence_main_conjectures.C
open transcendence_bounded_freeness.dual_pair_separation.J (wronskian_det_derivation_valuation_bounds_6)

theorem C_implies_main_result (differential_ideal_condition_holds_algebraic_independence_transfer_4 : derivation_approximation_framework.def_differential_ideal_condition) (fin : derivation_approximation_framework.inductive_step_over_Q) (lifted_char_poly_eval : derivation_approximation_framework.implies_full_data) (rel : derivation_approximation_framework.multivariate_polynomial_vanishing_condition) : transcendence_main_conjectures.C.witt_vector_axioms := by
  intro k K _ _ _ _ h_fg_extension σ _ _ z D teichmuller_rep_eval
  classical
  have mem : ∀ μ m g, g ∈ C_valuation_submodule_constructions_2 D μ m ↔ type_g D μ m (fun _ => 1) g := fun μ m g => by
    obtain ⟨U, hU⟩ := (differential_ideal_condition_holds_algebraic_independence_transfer_4 k K h_fg_extension σ z D teichmuller_rep_eval μ m fun _ => 1).1
    exact ⟨fun h => (hU g).1 (Submodule.span_le.2 (fun a p => (hU a).2 p) h), fun h => Submodule.subset_span h⟩
  refine ⟨fun μ m => ⟨mem μ m, fun ⟨T, hT⟩ => ?_, fun p g h O o π u => ?_, fun p n a => ⟨p, quotient_set_of_family teichmuller_rep_eval.tb n a⟩⟩, fun ι _ b w kronecker_delta_index => ⟨?_, fun h i => (mem _ _ _).2 fun O o => ?_⟩,
    fun F τ _ _ _ _ _ _ y D' f => ?_⟩
  · obtain ⟨δ, δ0, c, n, ν, h⟩ := fin k K h_fg_extension σ z D teichmuller_rep_eval _ fun i => (T.equivFin.symm i : K)
    refine fg_submodule_scaling (((Submodule.fg_span ((finite_range z).insert 1)).pow _).mul (Submodule.fg_span (finite_range ν))) (pow_ne_zero _ δ0) fun g p => h m m g fun O o => ?_
    exact (((differential_ideal_condition_holds_algebraic_independence_transfer_4 k K h_fg_extension σ z D teichmuller_rep_eval μ m fun _ => 1).2.2 g ((mem _ _ _).1 p)).2.2 _ (fun i => (T.equivFin.symm i : K))
      (fun O o q => hT O o fun t a => by simpa using q (T.equivFin ⟨t, a⟩)) O o).mono (one_mul _).le
  · obtain ⟨d, e⟩ := Nat.exists_eq_add_of_le (ex m (p O))
    rw [e, pow_add, ← mul_assoc, mul_comm]
    exact ((mem _ _ _).1 h O o π u).smul (by rw [mul_one, map_pow]; exact pow_le_one' u.2.1.le d)
  · refine ⟨((finite_range z).union (finite_range b)).toFinset, fun O _ h => max_eq_left (Nat.sInf_le ⟨one_pos, fun i π _ => ⟨z, fun j => h _ (by simp), ?_⟩⟩)⟩
    rw [ceilDiv_one, Nat.sub_self, pow_zero, mul_one, wronskian_det_derivation_valuation_bounds_6, show (Matrix.of fun a c => D a (z c)) = 1 from Matrix.ext fun a c => (teichmuller_rep_eval.dual a c).trans Matrix.one_apply.symm,
      Matrix.det_one, map_one, one_pow, mul_one]
    exact (O.valuation_le_one_iff _).2 (h _ (by simp))
  · have q := Nat.sInf_mem (s := {r | 0 < r ∧ ∀ i, transcendence_main_conjectures.P.uniformizer_weighted_valuation_condition D (fun _ => r) O w (b i) 1}) ⟨w, kronecker_delta_index, fun i => h i O o⟩
    rw [reduction_maps_element_into_image, max_eq_right q.1]
    exact q.2 i
  · obtain ⟨z', e, tb, rfl, h⟩ := ext teichmuller_rep_eval.tb f.tb
    obtain ⟨⟨E, lift_to_zmod_p_pow, -⟩, r⟩ := lifted_char_poly_eval k K h_fg_extension σ z' tb
    obtain ⟨eisenstein_lambert_series, left_kernel_of_one_minus_eps⟩ := r z D teichmuller_rep_eval
    exact ⟨(wronskian_det_derivation_valuation_bounds_6 D z')⁻¹, inv_ne_zero eisenstein_lambert_series, fun O o m g γ => ((rel k F K σ τ z' E D' e lift_to_zmod_p_pow f h).2 O o m _ γ).symm.trans
      (exists_congr fun u => and_congr_right fun _ => by rw [left_kernel_of_one_minus_eps E lift_to_zmod_p_pow u]; exact bound_scaling O eisenstein_lambert_series g _ γ m)⟩

end transcendence_main_conjectures.valuation_integral_closure_2.C
