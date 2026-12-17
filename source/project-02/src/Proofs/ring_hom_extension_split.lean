import Proofs.curve_integral_extension
import Proofs.valuation_subring_transfer_4

noncomputable section
namespace bounded_height_framework.filter_structure_shift_lift_convexity
open IntermediateField smooth_proper_integral_curve valuation_derivation_degree.V

namespace valuation_subring_transfer

theorem exists_isometry_to_cls {E₀ N₀ E N k M : Type} [Field E₀] [PerfectField E₀] [Field N₀] [Field E] [Field N] [Field k]
    [Field M] [Algebra E₀ N₀] [Algebra E N] [Algebra k M] [Algebra E₀ E] [Algebra E k] [Algebra E₀ k]
    [IsScalarTower E₀ E k] [ha : Algebra.IsAlgebraic E₀ E] (hN : purely_transcendental E₀ N₀) {i : N₀ →+* N} {i' : N₀ →+* M}
    (h : ∀ a, i (algebraMap E₀ _ a) = algebraMap E _ (algebraMap E₀ E a)) (ht : adjoin E (Set.range i) = ⊤)
    (h' : ∀ a, i' (algebraMap E₀ _ a) = algebraMap k _ (algebraMap E₀ k a)) :
    ∃ θ : N →+* M, (∀ f, θ (i f) = i' f) ∧ ∀ a, θ (algebraMap E N a) = algebraMap k M (algebraMap E k a) := by
  let _ : Algebra N₀ N := i.toAlgebra
  let _ : Algebra E₀ N := ((algebraMap E N).comp (algebraMap E₀ E)).toAlgebra
  let _ : Algebra E₀ M := ((algebraMap k M).comp (algebraMap E₀ k)).toAlgebra
  have : IsScalarTower E₀ E N := .of_algebraMap_eq fun _ => rfl
  have : IsScalarTower E₀ N₀ N := .of_algebraMap_eq fun a => (h a).symm
  have : IsScalarTower E₀ k M := .of_algebraMap_eq fun _ => rfl
  have := (main_construction.preserves_trans_degree E₀ N₀ E N hN ha ht).1
  let f : N₀ →ₐ[E₀] M := { i' with commutes' := h' }
  let g : E →ₐ[E₀] M := (IsScalarTower.toAlgHom E₀ k M).comp (IsScalarTower.toAlgHom E₀ E k)
  exact ⟨(Algebra.pushoutDesc N f g fun _ _ => mul_comm _ _).toRingHom, Algebra.pushoutDesc_left N f g _,
    Algebra.pushoutDesc_right N f g _⟩

theorem split (h : filter_structure_shift_lift_convexity.frame_element_transcendence) {F E₀ : Type} (k : Type) [Field F] [Field E₀] [NumberField E₀] [Field k]
    [IsAlgClosed k] [CharZero k] [Algebra F E₀] [Algebra E₀ k] [Algebra.IsAlgebraic E₀ k] {P : Pair F} {m : ℕ}
    (τ : P.matrix_split_data E₀ m) : ∃ (M : Type) (_ : Field M) (_ : Algebra k M) (_ : transcendence_cone_data k M) (y : Fin m → place_type_measure_minkowski_constructions k M),
    valuation_derivation_degree.V.genus_2 k M = τ.C.genus_2 ∧ Function.Injective y ∧ ∀ σ : derivation_setup m,
      σ.compatibility_condition_extension_data_boundedness k (Set.range fun j => (y j).1.valuationSubring) → ∃ (E : Type) (_ : Field E) (_ : NumberField E)
        (_ : Algebra F E) (τ : P.matrix_split_data E m),
          σ.compatibility_condition_extension_data_boundedness E {O : ValuationSubring τ.C.field | ∃ j, O.toSubring = stalk_image_subring (τ.y j).sequence_term} := by
  obtain ⟨C', p', i', e', hp', hg', hi', ht', coroot_commutes_with_other_e, h_comap_bound⟩ := exists_admissible_extension (E' := k) τ.C
  obtain ⟨hF, -, hG, -⟩ := feasible_set_def k C'
  have fn : transcendence_cone_data k C'.field := ⟨hF.1⟩
  obtain ⟨y, hy, hy'⟩ := exists_valuation_strict_on_ideal C'
  refine ⟨C'.field, inferInstance, inferInstance, fn, fun j => y (e' (τ.y j)), (v_rank_eq_g h hG).trans hg', ?_,
    fun σ ⟨Φ⟩ => ?_⟩
  · let _ : Algebra F k := ((algebraMap E₀ k).comp (algebraMap F E₀)).toAlgebra
    have : IsScalarTower F E₀ k := .of_algebraMap_eq fun _ => rfl
    exact hy.comp (pullback_configuration_along_morphism τ e' hp' coroot_commutes_with_other_e).injective
  obtain ⟨s, hs, hΦ⟩ := fiber_set_finite Φ ht'
  have := hs.to_subtype
  have fin : FiniteDimensional E₀ (adjoin E₀ s) :=
    finiteDimensional_adjoin fun x _ => (Algebra.IsAlgebraic.isAlgebraic x).isIntegral
  have h_witness_2 : s ⊆ adjoin E₀ s := subset_adjoin _ _
  generalize adjoin E₀ s = E at fin h_witness_2
  have approx_construction : NumberField E := .of_module_finite E₀ E
  let bound_A_by_F : Algebra F E := ((algebraMap E₀ E).comp (algebraMap F E₀)).toAlgebra
  have : IsScalarTower F E₀ E := .of_algebraMap_eq fun _ => rfl
  obtain ⟨C, p, i, e, hp, -, hi, ht, he, hO⟩ := exists_admissible_extension (E' := E) τ.C
  obtain ⟨θ, h1, h2⟩ := exists_isometry_to_cls (feasible_set_def E₀ τ.C).1 hi ht hi'
  refine ⟨E, inferInstance, approx_construction, bound_A_by_F, pullback_configuration_along_morphism τ e hp he, ?_⟩
  let _ : Algebra C.field C'.field := θ.toAlgebra
  have : IsScalarTower E C.field C'.field := .of_algebraMap_eq fun a => (h2 a).symm
  have r : Set.range i' ⊆ Set.range θ := by
    rintro _ ⟨f, rfl⟩
    exact ⟨_, h1 f⟩
  obtain ⟨a, b, c⟩ := hΦ E.toSubfield θ.fieldRange h_witness_2 r fun a ha => ⟨_, h2 ⟨a, ha⟩⟩
  refine valuation_subring_transfer_across_algebraic_extension (N := C.field) (feasible_set_def E C).1 (top_unique (ht'.ge.trans (adjoin.mono _ _ _ r))) Φ
    (fun x => ⟨⟨_, a x⟩, rfl⟩) b c fun O O' o o' d => exists_congr fun j => ?_
  refine .trans ?_ (hO (τ.y j) O o).symm
  refine .trans ?_ ((h_comap_bound (τ.y j) O' o').trans (forall_congr' fun f => by rw [← d, ← h1]; exact Iff.rfl))
  rw [← hy']
  exact ⟨fun z => z ▸ rfl, fun z => (ValuationSubring.toSubring_injective z).symm⟩

end valuation_subring_transfer

theorem condition_level_8_implies_subgroup_polynomial_coefficient_avoidance (h : condition_level_8_valuation_ring_axioms) : ramification_height := by
  rintro F _ _ P _ rfl
  obtain ⟨E₀, _, _, _, -, -, ⟨τ⟩⟩ := (pair_swap_equiv F P F).2
  have : Module.Finite F E₀ := .of_restrictScalars_finite ℚ F E₀
  let _ : Algebra E₀ (AlgebraicClosure ℚ) := (IsAlgClosed.lift : E₀ →ₐ[ℚ] AlgebraicClosure ℚ).toRingHom.toAlgebra
  have : Algebra.IsAlgebraic E₀ (AlgebraicClosure ℚ) := .tower_top (K := ℚ) E₀
  rw [← ((base_change_compatibility_condition_holds F E₀ P.C).2 τ.C τ.p τ.change).1]
  exact valuation_subring_transfer.split h.closure _ τ

end bounded_height_framework.filter_structure_shift_lift_convexity
