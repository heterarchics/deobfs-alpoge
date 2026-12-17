module
public import Proofs.galois_twist_approximation
public import Proofs.sum_elim_family_construction
public import Proofs.measure_lift_carry_bounds
public import Proofs.field_encoding_injectivity
public import Proofs.renaming_dependent_functions
public import Proofs.independent_family_props
public import Proofs.convex_cone_partial_sums
public import Proofs.kernel_equivariance_local

namespace entropy_decomposition_determinant.structure_equiv_lift
end entropy_decomposition_determinant.structure_equiv_lift
open entropy_decomposition_determinant.structure_equiv_lift

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace additive_combinatorics_sieve.Field.field_galois_approximation.main_existence_theorem.gluon_element_construction
open entropy_decomposition_determinant entropy_decomposition_determinant.probabilistic_independence_bounds entropy_decomposition_determinant.probabilistic_independence_bounds.independent_family_measure normed_smul_metric_space additive_combinatorics_sieve additive_combinatorics_sieve.Field additive_combinatorics_sieve.Field.field_galois_approximation additive_combinatorics_sieve.Field.field_galois_approximation.main_existence_theorem

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

theorem exists_gluon_element (w : main_construction_data_additive_combinatorics_sieve L) {ν : Type} [Fintype ν] [DecidableEq ν] {algebraic_closure_Q_in_C : ν → ℕ} [∀ γ, NeZero (algebraic_closure_Q_in_C γ)]
    (X : ∀ γ, saturation_set → uniform_ball w.D (algebraic_closure_Q_in_C γ)) (hX : proper_analytic_action_data fun o γ => X γ o) {x y : ν} (hxy : x ≠ y) (u : ℤ) :
    ∃ g : equiv_relabeling_as_monodromy_matrix, loc_action g (X x) = w.elementary_row_map 1 (X x) (fun o => (u : 𝓞 L) * w.twisted_module_map 1 (X y) o) ∧
      loc_action g⁻¹ (X x) = w.elementary_row_map 1 (X x) (fun o => (-u : 𝓞 L) * w.twisted_module_map 1 (X y) o) ∧
      ∀ γ, γ ≠ x → loc_action g (X γ) = X γ ∧ loc_action g⁻¹ (X γ) = X γ := by
  let Z : saturation_set → (∀ γ : {γ // γ ≠ x}, uniform_ball w.D (algebraic_closure_Q_in_C γ)) := fun o γ => X γ o
  have hsplit : proper_analytic_action_data (pair_height_add (X x) Z) := equiv_preserves_valid_config hX (Equiv.piSplitAt x fun γ => uniform_ball w.D (algebraic_closure_Q_in_C γ))
  obtain ⟨exponent_bound_2, -, hind⟩ := indep_pair_iff_probabilistic_independence_bounds_3.1 hsplit
  let e : (∀ γ : {γ // γ ≠ x}, uniform_ball w.D (algebraic_closure_Q_in_C γ)) → uniform_ball w.D (algebraic_closure_Q_in_C x) ≃ uniform_ball w.D (algebraic_closure_Q_in_C x) := fun z =>
    Equiv.addRight (basis_repr_to_zmod (w.ext_galois_basis 1) (algebraic_closure_Q_in_C x) ((u : 𝓞 L) * inv_apply_2 (w.ext_galois_basis 1) (z ⟨y, hxy.symm⟩)))
  obtain ⟨g, hg1, hg2⟩ := exists_adjusted_element exponent_bound_2 hind e
  have hinv : ∀ o, (g⁻¹ : equiv_relabeling_as_monodromy_matrix).1.symm o = g.1 o := fun o => rfl
  refine ⟨g, by rw [hg1]; rfl, ?_, fun γ hγ => ⟨?_, ?_⟩⟩
  · funext o
    have h1 : X x o = X x (g.1 o) + basis_repr_to_zmod (w.ext_galois_basis 1) (algebraic_closure_Q_in_C x) ((u : 𝓞 L) * inv_apply_2 (w.ext_galois_basis 1) (X y (g.1 o))) := by
      have := congrFun hg1 (g.1 o)
      simpa [loc_action, Function.comp, e, Z] using this
    have h2 : X y o = X y (g.1 o) := by
      have := congrFun (congrFun hg2 (g.1 o)) ⟨y, hxy.symm⟩
      simpa [loc_action, Function.comp, Z] using this
    show X x ((g⁻¹ : equiv_relabeling_as_monodromy_matrix).1.symm o) = X x o + basis_repr_to_zmod (w.ext_galois_basis 1) (algebraic_closure_Q_in_C x) ((-u : 𝓞 L) * inv_apply_2 (w.ext_galois_basis 1) (X y o))
    rw [hinv, h1, h2, neg_mul, ← encode_hom_coe_apply, ← encode_hom_coe_apply, map_neg, add_neg_cancel_right]
  · funext o
    exact congrFun (congrFun hg2 o) ⟨γ, hγ⟩
  · funext o
    have := congrFun (congrFun hg2 (g.1 o)) ⟨γ, hγ⟩
    show X γ ((g⁻¹ : equiv_relabeling_as_monodromy_matrix).1.symm o) = X γ o
    rw [hinv]
    simpa [loc_action, Function.comp, Z] using this.symm

theorem m_smul_in_image {w : main_construction_data_additive_combinatorics_sieve L} {sc : sieve_parameter_context} {ν : Type} [Fintype ν] [DecidableEq ν] {algebraic_closure_Q_in_C : ν → ℕ}
    [∀ γ, NeZero (algebraic_closure_Q_in_C γ)] {a : ν × (L ≃ₐ[ℚ] L) → ℕ → ℝ → ℝ≥0} {delta_mul_preserves_relation : ℝ} (Λ : w.compatible_family_truncated_gauge_approximation sc ν algebraic_closure_Q_in_C a delta_mul_preserves_relation)
    (X X' : ∀ γ, saturation_set → uniform_ball w.D (algebraic_closure_Q_in_C γ)) (hX : ∀ γ, proper_analytic_action_data (X γ)) (g : equiv_relabeling_as_monodromy_matrix) (hg : ∀ γ, loc_action g (X γ) = X' γ) :
    g • Λ.scaled_y0 X = Λ.scaled_y0 X' := by
  show g • span_of_finset_pairwise Finset.univ (fun γ => Λ.part γ (X γ)) = span_of_finset_pairwise Finset.univ (fun γ => Λ.part γ (X' γ))
  rw [smul_finite_sum]
  congr 1
  funext γ
  rw [Λ.eqv γ g (X γ) (hX γ), hg γ]

theorem g_smul_eq (w : main_construction_data_additive_combinatorics_sieve L) (p : transcendental_witness L) {κ : Type} [Fintype κ] {kappa_to_nat : κ → ℕ} [∀ α, NeZero (kappa_to_nat α)]
    (is_bounded_element_bounded_integer_matrix_constructions : ∀ α, saturation_set → uniform_ball w.D (kappa_to_nat α)) (hXs : ∀ α, proper_analytic_action_data (is_bounded_element_bounded_integer_matrix_constructions α)) (t : κ → ℝ≥0) (g : equiv_relabeling_as_monodromy_matrix) :
    g • convex_combination_probabilistic_independence_bounds_3 w.W (fun α => compose_projection_inclusion p (is_bounded_element_bounded_integer_matrix_constructions α)) t = convex_combination_probabilistic_independence_bounds_3 w.W (fun α => compose_projection_inclusion p (loc_action g (is_bounded_element_bounded_integer_matrix_constructions α))) t := by
  unfold convex_combination_probabilistic_independence_bounds_3
  rw [smul_finite_sum]
  congr 1
  funext α
  have hloc : Loc (compose_projection_inclusion p (is_bounded_element_bounded_integer_matrix_constructions α)) := by
    obtain ⟨I, hI⟩ := (hXs α).1
    exact ⟨I, fun a b h => congrArg (fun z => p.1.ι (inv_apply_2 (w.ext_galois_basis 1) z)) (hI h)⟩
  rw [smul_comm, W_equivariance g hloc]
  rfl

theorem off_diagonal_bound (w : main_construction_data_additive_combinatorics_sieve L) {q q' : ℕ} [NeZero q] [NeZero q'] {X : saturation_set → uniform_ball w.D q}
    {Y : saturation_set → uniform_ball w.D q'} (hXY : proper_analytic_action_data (pair_height_add X Y)) (u : ℤ) :
    probability_x (fun o => w.twisted_module_map 1 (w.elementary_row_map 1 X (fun o => (u : 𝓞 L) * w.twisted_module_map 1 Y o)) o ≠ w.twisted_module_map 1 X o + (u : 𝓞 L) * w.twisted_module_map 1 Y o) ≤
      (Fintype.card w.D : ℝ) * u.natAbs * q' / q := by
  have hX : proper_analytic_action_data X := (indep_pair_iff_probabilistic_independence_bounds_3.1 hXY).1
  have ht : Indep X (fun o => (u : 𝓞 L) * inv_apply_2 (w.ext_galois_basis 1) (Y o)) :=
    (indep_pair_iff_probabilistic_independence_bounds_3.1 hXY).2.2.mono (Z_independent_of_itself X) (fun a b h => by simp only [h])
  have hB : ∀ o, basis_repr_max_nat_abs (w.ext_galois_basis 1) ((u : 𝓞 L) * inv_apply_2 (w.ext_galois_basis 1) (Y o)) ≤ u.natAbs * q' := by
    intro o
    refine Finset.sup_le fun j _ => ?_
    rw [← zsmul_eq_mul, map_zsmul, Finsupp.smul_apply, repr_component_eq_val, smul_eq_mul, Int.natAbs_mul]
    exact Nat.mul_le_mul_left _ ((Int.natAbs_natCast _).trans_le (ZMod.val_lt (Y o j)).le)
  refine (lift_carry_failure_bound (w.ext_galois_basis 1) hX ht hB).trans (le_of_eq ?_)
  push_cast
  ring

theorem range_ncard_bound (w : main_construction_data_additive_combinatorics_sieve L) (p : transcendental_witness L) (f : saturation_set → algebraic_closure_zmod p.1.P) (hf : ∀ o, f o ∈ Set.range p.1.ι) :
    (Set.range f).ncard ≤ prime_ideal_degree p ^ Fintype.card w.D := by
  haveI : NeZero (p.1.P : ℕ) := ⟨p.1.P.2.ne_zero⟩
  let F : (w.D → ZMod (p.1.P : ℕ)) → algebraic_closure_zmod p.1.P :=
    fun v => ∑ j, ZMod.castHom (dvd_refl _) (algebraic_closure_zmod p.1.P) (v j) * p.1.ι (w.ω j)
  have hsub : Set.range f ⊆ Set.range F := by
    rintro _ ⟨o, rfl⟩
    obtain ⟨a, ha⟩ := hf o
    refine ⟨fun j => ((w.ω.repr a j : ℤ) : ZMod (p.1.P : ℕ)), ?_⟩
    rw [← ha]
    conv_rhs => rw [← w.ω.sum_repr a]
    simp [F, map_sum, zsmul_eq_mul]
  calc (Set.range f).ncard ≤ (Set.range F).ncard := Set.ncard_le_ncard hsub (Set.finite_range F)
    _ ≤ (Set.univ : Set (w.D → ZMod (p.1.P : ℕ))).ncard := by
        rw [← Set.image_univ]; exact Set.ncard_image_le Set.finite_univ
    _ = prime_ideal_degree p ^ Fintype.card w.D := by
        rw [Set.ncard_univ, Nat.card_eq_fintype_card, Fintype.card_fun, ZMod.card]

end additive_combinatorics_sieve.Field.field_galois_approximation.main_existence_theorem.gluon_element_construction
