module
public import Proofs.spectral_approximation_main
public import Proofs.crt_zmod_gauss_sum
public import Proofs.field_encoding_injectivity

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace spectral_character_approximation.density_estimate_extension
open entropy_decomposition_determinant entropy_decomposition_determinant.probabilistic_independence_bounds normed_smul_metric_space katet_metric_space additive_combinatorics_sieve additive_combinatorics_sieve.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

theorem eval_linear_combination_identity (E : main_structure_spectral_character_approximation L) {r : ℕ} (hr : r ≤ ⌈E.Z ^ 5⌉₊) (Ê : product_finite_type → vec_mod_q E.w.D (E.P ^ r))
    (H : product_finite_type → vec_mod_q E.w.D (E.complement_power r)) (h : uniform_random_variable fun ω => (Ê ω, H ω)) :
    uniform_random_variable (fun ω => basis_repr_to_zmod (E.w.basis_poly_term 1) E.top (E.w.twisted_module_map 1 Ê ω + ((E.P ^ r : ℕ) : 𝓞 L) * E.w.twisted_module_map 1 H ω)) ∧
      ∀ ω, E.w.twisted_module_map 1 (fun ω => basis_repr_to_zmod (E.w.basis_poly_term 1) E.top
          (E.w.twisted_module_map 1 Ê ω + ((E.P ^ r : ℕ) : 𝓞 L) * E.w.twisted_module_map 1 H ω)) ω =
        E.w.twisted_module_map 1 Ê ω + ((E.P ^ r : ℕ) : 𝓞 L) * E.w.twisted_module_map 1 H ω := by
  haveI : NeZero (E.P ^ r) := ⟨pow_ne_zero _ E.p.1.P.prop.ne_zero⟩
  have hm : E.P ^ r * E.complement_power r = E.top := by
    simp only [main_structure_spectral_character_approximation.complement_power, main_structure_spectral_character_approximation.top, ← pow_add, Nat.add_sub_cancel' hr]
  have hrep : ∀ ω j, (E.w.basis_poly_term 1).repr (lift_vec_to_O (E.w.basis_poly_term 1) (Ê ω) + ((E.P ^ r : ℕ) : 𝓞 L) * lift_vec_to_O (E.w.basis_poly_term 1) (H ω)) j =
      (((Ê ω j).val + E.P ^ r * (H ω j).val : ℕ) : ℤ) := by
    intro ω j
    rw [map_add, Finsupp.add_apply, ← nsmul_eq_mul, map_nsmul, Finsupp.smul_apply, basis_repr_rounding, basis_repr_rounding]
    push_cast
    simp [nsmul_eq_mul]
  have v_le_bound_expr : ∀ ω, basis_repr_to_zmod (E.w.basis_poly_term 1) E.top (lift_vec_to_O (E.w.basis_poly_term 1) (Ê ω) + ((E.P ^ r : ℕ) : 𝓞 L) * lift_vec_to_O (E.w.basis_poly_term 1) (H ω)) =
      crt_zmod_equivalence.finprod_crt_equiv (E.P ^ r) (E.complement_power r) E.top hm (Ê ω, H ω) := by
    intro ω
    funext j
    rw [crt_zmod_equivalence.finprod_crt_equiv_apply]
    simp only [basis_repr_to_zmod, hrep ω j, Int.cast_natCast]
  refine ⟨?_, fun ω => ?_⟩
  · have hU := independent_family_measure.indep_equiv_map h (crt_zmod_equivalence.finprod_crt_equiv (E.P ^ r) (E.complement_power r) E.top hm)
    convert hU using 1
    funext ω
    exact v_le_bound_expr ω
  · show lift_vec_to_O (E.w.basis_poly_term 1) (basis_repr_to_zmod (E.w.basis_poly_term 1) E.top (lift_vec_to_O (E.w.basis_poly_term 1) (Ê ω) +
        ((E.P ^ r : ℕ) : 𝓞 L) * lift_vec_to_O (E.w.basis_poly_term 1) (H ω))) =
      lift_vec_to_O (E.w.basis_poly_term 1) (Ê ω) + ((E.P ^ r : ℕ) : 𝓞 L) * lift_vec_to_O (E.w.basis_poly_term 1) (H ω)
    apply (E.w.basis_poly_term 1).repr.injective
    ext j
    rw [basis_repr_rounding]
    simp only [basis_repr_to_zmod]
    rw [hrep ω j, Int.cast_natCast, ZMod.val_natCast, Nat.mod_eq_of_lt]
    have h1 := ZMod.val_lt (Ê ω j)
    have h2 := ZMod.val_lt (H ω j)
    rw [← hm]
    calc (Ê ω j).val + E.P ^ r * (H ω j).val < E.P ^ r + E.P ^ r * (H ω j).val := Nat.add_lt_add_right h1 _
      _ = E.P ^ r * ((H ω j).val + 1) := by ring
      _ ≤ E.P ^ r * E.complement_power r := Nat.mul_le_mul_left _ h2

end spectral_character_approximation.density_estimate_extension

end
