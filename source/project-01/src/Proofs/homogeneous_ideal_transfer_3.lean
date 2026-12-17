import Proofs.equiv_polynomial_axioms
set_option autoImplicit false

namespace ideal_saturation_main_theorems.C.finite_value_set_bound
open MvPolynomial derivation_frame_existence Set IntermediateField
variable {N n d a b : ℕ} {K R R' : Type} [Field K] [Field R] [Field R'] [Algebra K R] [Algebra K R'] {I : Ideal (exponential_map_posdef N K)}

theorem homogeneous_ideal_generation (h : ∀ f, f ∈ I ↔ truncation_cone_approximation (Ideal.span {g | g ∈ I ∧ g.IsHomogeneous d}) f) : ∃ (J : Type) (_ : Fintype J) (G : J → exponential_map_posdef N K), (∀ j, (G j).IsHomogeneous d) ∧ saturation_2 (gen G) = I := by
  obtain ⟨s, p, q⟩ := (Submodule.fg_span_iff_fg_span_finset_subset _).1 (IsNoetherian.noetherian (Ideal.span {g | g ∈ I ∧ g.IsHomogeneous d}))
  refine ⟨s, inferInstance, Subtype.val, fun j => (p j.2).2, Ideal.ext fun f => Iff.trans ?_ (h f).symm⟩
  rw [show gen (Subtype.val : s → exponential_map_posdef N K) = Ideal.span {g | g ∈ I ∧ g.IsHomogeneous d} from (congrArg Ideal.span Subtype.range_coe).trans q.symm]
  rfl
variable [CharZero K]
theorem sqrt_eight_lambda_eta (sub : derivation_approximation_framework.subgroup_from_local_data) (e : R ≃ₐ[K] R') (h : GT.transcendence_basis_derivation_property K R) (f : derivation_approximation_framework.field_extension_finitely_generated K R') : GT.transcendence_basis_derivation_property K R' :=
  sub K K R' R e h f ⟨fun y => isAlgebraic_algebraMap (⟨y, subset_adjoin K _ (e.surjective y)⟩ : adjoin K (range (e : R →ₐ[K] R')))⟩
theorem scaled_y0 (o : auxiliary_data_spectral_sl2_analytic) (perm_cond_apply : valuation_reduction_lift) (fr : bounded_degree_growth_ideal_saturation_main_theorems) (a0 : 0 < a) (index_three : 0 < b) {J : Type} [Fintype J] {G : J → exponential_map_posdef N K} (h : ∀ j, (G j).IsHomogeneous d) (M : entropy_axioms_full n d a b (saturation_2 (gen G))) :
    (∃ l, X l ∉ saturation_2 (gen G)) ∧ ∃ (R : Type) (_ : Field R) (_ : Algebra K R) (x : Fin N → R), (good_hypothesis G x ∧ adjoin K {w | ∃ i j, w = x i / x j} = ⊤) ∧ GT.transcendence_basis_derivation_property K R := by
  obtain ⟨R, _, _, l, S, x, D, p⟩ := perm_cond_apply N n d a b K J G h M
  obtain ⟨e, γ, c⟩ := M.canonical
  exact ⟨⟨l, fun m => one_ne_zero (((aeval_X x l).trans p.one).symm.trans ((p.build_monic_poly.2 _ 1 (isHomogeneous_X K l)).1 m))⟩, R, inferInstance, inferInstance, x,
    ⟨p.build_monic_poly, top_le_iff.1 (p.top.ge.trans (adjoin.mono K _ _ (range_subset_iff.2 fun i => ⟨i, l, by rw [p.one, div_one]⟩)))⟩,
    (fr N n d K R J G l S x D h p a b e γ (((o.sat N K _).2.2.2.2.2.1 n a b e γ).1 c)).2 a0 index_three⟩
end ideal_saturation_main_theorems.C.finite_value_set_bound
