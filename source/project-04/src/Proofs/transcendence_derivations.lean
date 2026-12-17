import Proofs.degree_finrank_bounds
import Proofs.intermediate_field_generation
import Proofs.transcendence_fiber_finite
import Proofs.transcendence_basis_bounds
import Proofs.linear_indep_degree_bound
set_option autoImplicit false

noncomputable section
namespace transcendence_main_conjectures.trans_basis_degree_bound.S
open MvPolynomial IntermediateField Set Module GT
variable {k L : Type} [Field k] [Field L] [Algebra k L]
theorem hyp {n : ℕ} {w : Option (Fin n) → L} (tb : IsTranscendenceBasis k (w ∘ some)) :
    ∃ R : MvPolynomial (Fin (n + 1)) k, aeval (w ∘ finSuccEquiv n) R = 0 ∧ ∀ P, aeval (w ∘ finSuccEquiv n) P = 0 → R ∣ P := by
  have embed_torsion : (fun o : Option (Fin n) => o.elim (w none) (w ∘ some)) = w := funext (by rintro (_ | _) <;> rfl)
  have le_add_dup : ¬ AlgebraicIndependent k w := fun i => (tb.1.option_iff_transcendental (w none)).1 (embed_torsion.symm ▸ i) (tb.isAlgebraic.1 _)
  obtain ⟨R, z, p⟩ := (RingHom.ker_isPrime (aeval (R := k) w)).exists_mem_prime_of_ne_bot (mt algebraicIndependent_iff_ker_eq_bot.2 le_add_dup)
  have a := transcendence_main_conjectures.separating_poly_degree.S.probability_x (a := w none) tb.1 p (embed_torsion.symm ▸ z)
  rw [embed_torsion] at a
  refine ⟨rename (finSuccEquiv n).symm R, ?_, fun P u => ?_⟩
  · rw [aeval_rename, Function.comp_assoc, Equiv.self_comp_symm]; exact z
  · have := map_dvd (rename (finSuccEquiv n).symm) (a.1 (rename (finSuccEquiv n) P) (by rwa [aeval_rename]))
    rwa [rename_rename, Equiv.symm_comp_self, rename_id_apply] at this
theorem gt_degree_membership {n : ℕ} (D : Fin n → Derivation k L L) (j : ℕ) (g : L) : integrality_condition_valuation_transcendence D j g ↔ g ∈ derivation_approximation_framework.cubic_rational_function_identity D j := by
  refine ⟨fun h => derivation_approximation_framework.pred_intersection_iff.2 fun O o => ?_, fun h O o o' => ?_⟩
  · obtain ⟨a, u, e⟩ := h O o.1 o.2
    refine ⟨fun i => u i, fun i => (u i).2, ?_⟩
    rw [one_mul, ← map_pow]
    exact (O.valuation_le_iff _ _).2 ⟨a, e.symm⟩
  · obtain ⟨u, hu, l⟩ := derivation_approximation_framework.pred_intersection_iff.1 h O ⟨o, o'⟩
    rw [one_mul, ← map_pow] at l
    obtain ⟨a, e⟩ := (O.valuation_le_iff _ _).1 l
    exact ⟨a, fun i => ⟨u i, hu i⟩, e.symm⟩
theorem sc_inv_lam_pow_c (main_result_assembly_valuation_subring_algebra_extension_invariance : derivation_approximation_framework.limit_system_def) : transcendence_main_conjectures.S.main_implication_from_degree := by
  intro va build_step_result k L _ _ _ _ _ n v z D gt tb quotient_finite_rank ev
  have teichmuller_rep_eval : derivation_approximation_framework.tangent_space_structure z D := ⟨gt.1, tb, fun a b => (congrFun (congrFun quotient_finite_rank a) b).trans Matrix.one_apply⟩
  have sp : ∀ j, Submodule.span k {g | integrality_condition_valuation_transcendence D j g} = derivation_approximation_framework.cubic_rational_function_identity D j := fun j => by
    rw [show {g | integrality_condition_valuation_transcendence D j g} = (derivation_approximation_framework.cubic_rational_function_identity D j : Set L) from Set.ext (gt_degree_membership D j), Submodule.span_eq]
  have lv := main_result_assembly_valuation_subring_algebra_extension_invariance k L gt.1 (Fin n) z D teichmuller_rep_eval
  have : SetLike.GradedMonoid (derivation_approximation_framework.cubic_rational_function_identity D) :=
    { one_mem := (gt_degree_membership D 0 1).1 fun O _ _ => ⟨1, fun _ => 1, by rw [pow_zero, mul_one]; rfl⟩
      mul_mem := fun i j _ _ a b => (lv i).2.1 j (Submodule.mul_mem_mul a b) }
  obtain ⟨m, hm⟩ : ∃ m, m = 2 ^ 2 ^ (n + 12) := ⟨_, rfl⟩
  obtain ⟨g, degree_bound_s, a, w, period_matrix_col0, period_matrix_col1, weight_vector_root_height_bounds_3_3⟩ := transcendence_main_conjectures.derivation_wronskian_transfer.S.quotient_set_of_family gt.1 tb (va n k L z D gt.1 derivation_approximation_framework.span_power_intermediate_field.property_transfer_to_module tb quotient_finite_rank gt m hm.ge)
    fun _ O _ _ => ⟨1, fun _ => 1, by rw [Matrix.det_isEmpty, one_pow, mul_one]; rfl⟩
  simp only [sp] at weight_vector_root_height_bounds_3_3
  obtain ⟨R, z, h⟩ := hyp period_matrix_col0
  have d := le_of_le_default hm (max_fiber_cardinality (hm ▸ Nat.two_pow_pos _) _ h (derivation_approximation_framework.cubic_rational_function_identity D) (fun j => (lv j).1) (ev.mono fun j u => by rwa [sp] at u) degree_bound_s ((gt_degree_membership D m g).1 a) fun i => weight_vector_root_height_bounds_3_3 _)
  have f := build_step_result k L (n + 1) R.totalDegree _ (w ∘ finSuccEquiv n) ⟨{R}, fun A e => (congrArg _ e).le, rfl⟩ (gen z h)
    (by rwa [(finSuccEquiv n).surjective.range_comp])
  have l := (Nat.cast_le (α := ℕ∞)).2 (Nat.pow_le_pow_right two_pos d)
  exact ⟨f.1.trans l, fun W _ _ q => (f.2 W q).trans l⟩
end transcendence_main_conjectures.trans_basis_degree_bound.S
