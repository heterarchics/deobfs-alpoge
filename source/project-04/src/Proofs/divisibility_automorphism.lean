import Proofs.derivation_galois_properties
import Proofs.derivation_retraction_properties
set_option autoImplicit false
set_option linter.unusedSectionVars false

noncomputable section
namespace transcendence_main_conjectures.divisibility_automorphism.P
open IntermediateField Set derivation_approximation_framework derivation_approximation_framework.valuation_subring_algebra_extension_invariance transcendence_main_conjectures.P transcendence_bounded_freeness.dual_pair_separation.J
variable {k K N σ σ' : Type} [Field k] [CharZero k] [Field K] [Field N] [Algebra k K] [Algebra K N] [Algebra k N] [IsScalarTower k K N] [Fintype σ] [DecidableEq σ] [Fintype σ'] [DecidableEq σ']
  {z : σ → K} {D : σ → Derivation k N N} {z' : σ' → K} {D' : σ' → Derivation k N N} {m : ℕ}
theorem membership_transfer_algebra_map {g : K} : g ∈ dependent_on_subset K D m ↔ algebraMap K N g ∈ cubic_rational_function_identity D m :=
  SetLike.ext_iff.1 (Submodule.span_eq ((cubic_rational_function_identity D m).comap (IsScalarTower.toAlgHom k K N).toLinearMap)) g
theorem height_data_distance (s : N ≃ₐ[K] N) {O : ValuationSubring N} (o : derivation_on_ideal_derivation_extension_algebraic k O) : derivation_on_ideal_derivation_extension_algebraic k (O.comap (s : N →+* N)) := by
  have := o.1
  refine ⟨IsDiscreteValuationRing.RingEquivClass.isDiscreteValuationRing (RingEquiv.ofBijective ((s : N →+* N).restrict (O.comap (s : N →+* N)) O fun _ h => h)
    ⟨fun a b e => Subtype.ext (s.injective (congrArg Subtype.val e)), fun a => ⟨⟨s.symm a, show s (s.symm a) ∈ O by rw [s.apply_symm_apply]; exact a.2⟩,
      Subtype.ext (s.apply_symm_apply a)⟩⟩).symm, fun c => ?_⟩
  show s (algebraMap k N c) ∈ O
  rw [show s (algebraMap k N c) = algebraMap k N c from (s.restrictScalars k).commutes c]
  exact o.2 c
variable (lifted_char_poly_eval : derivation_approximation_framework.implies_full_data) (f : tangent_space_structure (k := k) (algebraMap K N ∘ z) D)
include lifted_char_poly_eval f
theorem derivation_commutes_automorphism (s : N ≃ₐ[K] N) (i : σ) (a : N) : D i (s a) = s (D i a) := by
  let E : σ → Derivation k N N := fun i => .mk' ((s.symm.restrictScalars k).toLinearMap ∘ₗ (D i).toLinearMap ∘ₗ (s.restrictScalars k).toLinearMap) fun a b => by
    show s.symm (D i (s (a * b))) = a * s.symm (D i (s b)) + b * s.symm (D i (s a))
    rw [map_mul, Derivation.leibniz, smul_eq_mul, smul_eq_mul, map_add, map_mul, map_mul, s.symm_apply_apply, s.symm_apply_apply]
  have e : E = D := (lifted_char_poly_eval k N f.fg σ _ f.tb).1.unique ⟨f.fg, f.tb, fun a b => by
    show s.symm (D a (s (algebraMap K N (z b)))) = _
    rw [s.commutes, show D a (algebraMap K N (z b)) = _ from f.dual a b, apply_ite s.symm, map_one, map_zero]⟩ f
  exact s.symm_apply_eq.1 (congrArg (fun F : σ → Derivation k N N => F i a) e)
theorem derivation_tuple_commutes_automorphism (s : N ≃ₐ[K] N) (u : σ → N) : wronskian_det_derivation_valuation_bounds_6 D (s ∘ u) = s (wronskian_det_derivation_valuation_bounds_6 D u) :=
  (congrArg Matrix.det (Matrix.ext fun a b => derivation_commutes_automorphism lifted_char_poly_eval f s a (u b))).trans ((s : N →+* N).map_det (Matrix.of fun a b => D a (u b))).symm
theorem inv_2 (s : N ≃ₐ[K] N) {g : N} (h : g ∈ cubic_rational_function_identity D m) : s g ∈ cubic_rational_function_identity D m := eq_unit.2 fun O o => by
  obtain ⟨u, p, q⟩ := eq_unit.1 h _ (height_data_distance s o)
  rw [one_mul, ← map_pow, ValuationSubring.valuation_le_iff] at q
  obtain ⟨a, rfl⟩ := q
  refine ⟨s ∘ u, p, ?_⟩
  rw [derivation_tuple_commutes_automorphism lifted_char_poly_eval f, map_mul, map_mul, map_pow, map_pow]
  exact mul_le_mul' ((O.valuation_le_one_iff _).2 a.2) le_rfl
variable [IsGalois K N] [FiniteDimensional K N]
theorem divisibility_set_scaling_equivalence (f' : tangent_space_structure (k := k) (algebraMap K N ∘ z') D') : ∃ c ≠ (0 : K), ∀ m g, g ∈ dependent_on_subset K D m ↔ c ^ m * g ∈ dependent_on_subset K D' m := by
  obtain ⟨e⟩ := transcendence_basis_index_bijection f.tb f'.tb
  obtain ⟨c0, hc⟩ := (lifted_char_poly_eval k N f.fg σ _ f.tb).2 _ _ (reindex_preserves_structure_valuation_bound_lemmas f' e)
  obtain ⟨c, q⟩ := (IsGalois.mem_range_algebraMap_iff_fixed (F := K) (wronskian_det_derivation_valuation_bounds_6 (D' ∘ e) (algebraMap K N ∘ z))).2 fun s =>
    (derivation_tuple_commutes_automorphism lifted_char_poly_eval (z := z' ∘ e) (reindex_preserves_structure_valuation_bound_lemmas f' e) s _).symm.trans (congrArg _ (funext fun i => s.commutes _))
  rw [← q] at c0 hc
  refine ⟨c, (_root_.map_ne_zero _).1 c0, fun m g => ?_⟩
  rw [membership_transfer_algebra_map, membership_transfer_algebra_map, eq_unit, eq_unit]
  refine forall₂_congr fun O _ => ?_
  rw [← valuation_condition_equiv_invariance D' e]
  refine exists_congr fun u => and_congr_right fun _ => ?_
  rw [hc D f u, map_mul, map_mul, map_mul, map_pow, map_pow, mul_pow, mul_left_comm]
  exact (mul_le_mul_iff_right₀ (pow_pos (O.valuation.pos_iff.2 c0) m)).symm
omit lifted_char_poly_eval f in
theorem divisibility_criterion_with_scaling {ι : Type} [Fintype ι] {x : ι → K} {g : K} : full_diophantine_data D m (fun O => (ht (algebraMap K N ∘ x) O)⁻¹) (algebraMap K N g) ↔ g ∈ dependent_on_subset K D m ∧ ∀ i, x i * g ∈ dependent_on_subset K D m := by
  simp only [inverse_valuation_membership_characterization, membership_transfer_algebra_map, map_mul, Function.comp_apply]
theorem transcendence_basis_divisibility_characterization : has_weighted_order k K N m ↔ ∃ y : σ → K, IsTranscendenceBasis k y ∧ ∃ g ≠ 0, g ∈ dependent_on_subset K D m ∧ ∀ i, y i * g ∈ dependent_on_subset K D m := by
  constructor
  · rintro ⟨σ', _, _, z', D', f', g, degree_bound_s, h⟩
    obtain ⟨c, c0, hc⟩ := divisibility_set_scaling_equivalence lifted_char_poly_eval f' f
    obtain ⟨e⟩ := transcendence_basis_index_bijection f.tb f'.tb
    exact ⟨z' ∘ e, f'.tb.of_comp_algebraMap.comp_equiv e, c ^ m * g, mul_ne_zero (pow_ne_zero _ c0) degree_bound_s, (hc m g).1 (divisibility_criterion_with_scaling.1 h).1,
      fun i => by rw [mul_left_comm]; exact (hc m _).1 ((divisibility_criterion_with_scaling.1 h).2 _)⟩
  · rintro ⟨y, tb, g, degree_bound_s, h⟩
    obtain ⟨D', f', -⟩ := (lifted_char_poly_eval k N f.fg σ (algebraMap K N ∘ y) tb.algebraMap_comp).1
    obtain ⟨c, c0, hc⟩ := divisibility_set_scaling_equivalence lifted_char_poly_eval f f'
    exact ⟨σ, _, _, y, D', f', c ^ m * g, mul_ne_zero (pow_ne_zero _ c0) degree_bound_s, divisibility_criterion_with_scaling.2 ⟨(hc m g).1 h.1, fun i => by rw [mul_left_comm]; exact (hc m _).1 (h.2 i)⟩⟩
omit lifted_char_poly_eval f

theorem graded_family_properties_assembly_divisibility_automorphism (lifted_char_poly_eval : derivation_approximation_framework.implies_full_data) (main_result_assembly_valuation_subring_algebra_extension_invariance : derivation_approximation_framework.limit_system_def) (sigma_tendsto_at_top : derivation_approximation_framework.height_reduction_statement) : transcendence_main_conjectures.P.trace_and_integral_closure_property := by
  intro k K N _ _ _ _ _ _ _ _ ga σ _ _ z D f
  have : FiniteDimensional K N := field_extension_finitely_generated.fin (field_extension_finitely_generated.top K f.fg)
  refine ⟨fun m => ⟨fun g h => membership_transfer_algebra_map.2 ?_, Submodule.fg_of_fg_map_injective (IsScalarTower.toAlgHom k K N).toLinearMap (algebraMap K N).injective
    ((main_result_assembly_valuation_subring_algebra_extension_invariance k N f.fg σ _ D f m).1.of_le fun _ ⟨a, h, e⟩ => e ▸ membership_transfer_algebra_map.1 h), fun j ring_int_embedding h => ?_, fun h => ?_, fun ⟨h, al⟩ => ?_⟩, fun gt ι _ x => ?_⟩
  · rw [trace_eq_sum_automorphisms]
    exact sum_mem fun s _ => inv_2 lifted_char_poly_eval f s h
  · obtain ⟨σ', _, _, z', D', f', g, degree_bound_s, h⟩ := h
    refine ⟨σ', inferInstance, inferInstance, z', D', f', g ^ j, pow_ne_zero _ degree_bound_s, fun O o => ?_⟩
    rw [map_pow]
    exact ((h O o).pow j).mono (pow_le_of_le_one zero_le (inv_le_one_of_one_le₀ (height_one_le_derivation_approximation_framework _ _)) ring_int_embedding.ne')
  · obtain ⟨y, tb, g, degree_bound_s, h1, h2⟩ := (transcendence_basis_divisibility_characterization lifted_char_poly_eval f).1 h
    refine ⟨(Submodule.ne_bot_iff _).2 ⟨g, h1, degree_bound_s⟩, algebraic_extension_of_subfield_valuation_subring_algebra_extension_invariance (adjoin.mono k _ _ ?_) tb.isAlgebraic_field⟩
    rintro _ ⟨i, rfl⟩
    exact ⟨_, h2 i, g, h1, (mul_div_cancel_right₀ _ degree_bound_s).symm⟩
  · obtain ⟨g, h1, degree_bound_s⟩ := (Submodule.ne_bot_iff _).1 h
    have q : ∀ a ∈ dependent_on_subset K D m, a / g ∈ adjoin k {a | a * g ∈ dependent_on_subset K D m} := fun a ha =>
      subset_adjoin k _ (show a / g * g ∈ dependent_on_subset K D m by rwa [div_mul_cancel₀ _ degree_bound_s])
    have a2 : Algebra.IsAlgebraic (adjoin k {a | a * g ∈ dependent_on_subset K D m}) K := algebraic_extension_of_subfield_valuation_subring_algebra_extension_invariance (adjoin_le_iff.2 (by
      rintro _ ⟨a, ha, b, hb, rfl⟩
      rw [← div_div_div_cancel_right₀ degree_bound_s]
      exact div_mem (q a ha) (q b hb))) al
    have := isAlgebraic_adjoin_iff_top.1 a2
    obtain ⟨t, t1, t2⟩ := exists_isTranscendenceBasis_subset (R := k) {a | a * g ∈ dependent_on_subset K D m}
    obtain ⟨e⟩ := transcendence_basis_index_bijection f.tb.of_comp_algebraMap t2
    exact (transcendence_basis_divisibility_characterization lifted_char_poly_eval f).2 ⟨_, t2.comp_equiv e, g, degree_bound_s, h1, fun i => t1 (e i).2⟩
  · classical
    obtain ⟨m, m0, g, degree_bound_s, h⟩ := (sigma_tendsto_at_top k N f.fg σ _ D f ι x).1 gt
    refine ⟨m + ∑ _s ∈ Finset.univ.erase (1 : N ≃ₐ[K] N), m, by omega, Algebra.norm K g, Algebra.norm_ne_zero_iff.2 degree_bound_s, fun O o => ?_⟩
    rw [Algebra.norm_eq_prod_automorphisms, ← Finset.mul_prod_erase _ _ (Finset.mem_univ 1)]
    exact ((h O o).mul (pred_finset_prod _ (γ := fun _ => 1) fun s _ => eq_unit.1 (inv_2 lifted_char_poly_eval f s (inverse_valuation_membership_characterization.1 h).1) O o)).mono (by rw [Finset.prod_const_one, mul_one])
end transcendence_main_conjectures.divisibility_automorphism.P
