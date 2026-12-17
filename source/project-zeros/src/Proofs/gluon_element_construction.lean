module
public import Proofs.galois_twist_weighted
public import Proofs.sum_elimination_family
public import Proofs.measure_lift_carry_bounds
public import Proofs.field_encoding_injectivity
public import Proofs.renaming_dependent_functions
public import Proofs.independent_family_props
public import Proofs.convex_cone_partial_sums
public import Proofs.kernel_equivariance_local

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace additive_combinatorics_sieve.Field.field_galois_approximation.main_existence_theorem.gluon_element_construction
open entropy_decomposition_determinant entropy_decomposition_determinant.probabilistic_independence_bounds entropy_decomposition_determinant.probabilistic_independence_bounds.independent_family_measure normed_smul_metric_space additive_combinatorics_sieve additive_combinatorics_sieve.Field additive_combinatorics_sieve.Field.field_galois_approximation additive_combinatorics_sieve.Field.field_galois_approximation.main_existence_theorem

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

theorem exists_gluon_element (w : main_construction_data_additive_combinatorics_sieve L) {ν : Type} [Fintype ν] [DecidableEq ν] {reindexed_Q : ν → ℕ} [∀ γ, NeZero (reindexed_Q γ)]
    (X : ∀ γ, product_finite_type → vec_mod_q w.D (reindexed_Q γ)) (hX : uniform_random_variable fun o γ => X γ o) {x y : ν} (hxy : x ≠ y) (u : ℤ) :
    ∃ g : equiv_relabeling_as_monodromy_matrix, loc_action g (X x) = w.elementary_row_map 1 (X x) (fun o => (u : 𝓞 L) * w.twisted_module_map 1 (X y) o) ∧
      loc_action g⁻¹ (X x) = w.elementary_row_map 1 (X x) (fun o => (-u : 𝓞 L) * w.twisted_module_map 1 (X y) o) ∧
      ∀ γ, γ ≠ x → loc_action g (X γ) = X γ ∧ loc_action g⁻¹ (X γ) = X γ := by
  let Z : product_finite_type → (∀ γ : {γ // γ ≠ x}, vec_mod_q w.D (reindexed_Q γ)) := fun o γ => X γ o
  have hsplit : uniform_random_variable (shifted_pair (X x) Z) := indep_equiv_map hX (Equiv.piSplitAt x fun γ => vec_mod_q w.D (reindexed_Q γ))
  obtain ⟨exponent_bound_2, -, hind⟩ := indep_pair_iff_probabilistic_independence_bounds_3.1 hsplit
  let e : (∀ γ : {γ // γ ≠ x}, vec_mod_q w.D (reindexed_Q γ)) → vec_mod_q w.D (reindexed_Q x) ≃ vec_mod_q w.D (reindexed_Q x) := fun z =>
    Equiv.addRight (basis_repr_to_zmod (w.basis_poly_term 1) (reindexed_Q x) ((u : 𝓞 L) * lift_vec_to_O (w.basis_poly_term 1) (z ⟨y, hxy.symm⟩)))
  obtain ⟨g, hg1, hg2⟩ := exists_adjusted_element exponent_bound_2 hind e
  have hinv : ∀ o, (g⁻¹ : equiv_relabeling_as_monodromy_matrix).1.symm o = g.1 o := fun o => rfl
  refine ⟨g, by rw [hg1]; rfl, ?_, fun γ hγ => ⟨?_, ?_⟩⟩
  · funext o
    have h1 : X x o = X x (g.1 o) + basis_repr_to_zmod (w.basis_poly_term 1) (reindexed_Q x) ((u : 𝓞 L) * lift_vec_to_O (w.basis_poly_term 1) (X y (g.1 o))) := by
      have := congrFun hg1 (g.1 o)
      simpa [loc_action, Function.comp, e, Z] using this
    have h2 : X y o = X y (g.1 o) := by
      have := congrFun (congrFun hg2 (g.1 o)) ⟨y, hxy.symm⟩
      simpa [loc_action, Function.comp, Z] using this
    show X x ((g⁻¹ : equiv_relabeling_as_monodromy_matrix).1.symm o) = X x o + basis_repr_to_zmod (w.basis_poly_term 1) (reindexed_Q x) ((-u : 𝓞 L) * lift_vec_to_O (w.basis_poly_term 1) (X y o))
    rw [hinv, h1, h2, neg_mul, ← encode_hom_coe_apply, ← encode_hom_coe_apply, map_neg, add_neg_cancel_right]
  · funext o
    exact congrFun (congrFun hg2 o) ⟨γ, hγ⟩
  · funext o
    have := congrFun (congrFun hg2 (g.1 o)) ⟨γ, hγ⟩
    show X γ ((g⁻¹ : equiv_relabeling_as_monodromy_matrix).1.symm o) = X γ o
    rw [hinv]
    simpa [loc_action, Function.comp, Z] using this.symm

theorem equivariance_of_gluon_element_construction {w : main_construction_data_additive_combinatorics_sieve L} {sc : sieve_parameter_context} {ν : Type} [Fintype ν] [DecidableEq ν] {reindexed_Q : ν → ℕ}
    [∀ γ, NeZero (reindexed_Q γ)] {a : ν × (L ≃ₐ[ℚ] L) → ℕ → ℝ → ℝ≥0} {delta_mul_preserves_relation : ℝ} (Λ : w.approximation_data_field_sieve_construction sc ν reindexed_Q a delta_mul_preserves_relation)
    (X X' : ∀ γ, product_finite_type → vec_mod_q w.D (reindexed_Q γ)) (hX : ∀ γ, uniform_random_variable (X γ)) (g : equiv_relabeling_as_monodromy_matrix) (hg : ∀ γ, loc_action g (X γ) = X' γ) :
    g • Λ.def_height_bounds_and_constructions_3 X = Λ.def_height_bounds_and_constructions_3 X' := by
  show g • span_of_finset_pairwise Finset.univ (fun γ => Λ.part γ (X γ)) = span_of_finset_pairwise Finset.univ (fun γ => Λ.part γ (X' γ))
  rw [smul_finite_sum]
  congr 1
  funext γ
  rw [Λ.eqv γ g (X γ) (hX γ), hg γ]

theorem g_smul_eq (w : main_construction_data_additive_combinatorics_sieve L) (p : place_type_measure_minkowski_constructions L) {κ : Type} [Fintype κ] {kappa_to_nat : κ → ℕ} [∀ α, NeZero (kappa_to_nat α)]
    (is_bounded_element_bounded_integer_matrix_constructions : ∀ α, product_finite_type → vec_mod_q w.D (kappa_to_nat α)) (hXs : ∀ α, uniform_random_variable (is_bounded_element_bounded_integer_matrix_constructions α)) (t : κ → ℝ≥0) (g : equiv_relabeling_as_monodromy_matrix) :
    g • matrix_patch w.W (fun α => compose_projection_inclusion p (is_bounded_element_bounded_integer_matrix_constructions α)) t = matrix_patch w.W (fun α => compose_projection_inclusion p (loc_action g (is_bounded_element_bounded_integer_matrix_constructions α))) t := by
  unfold matrix_patch
  rw [smul_finite_sum]
  congr 1
  funext α
  have hloc : Loc (compose_projection_inclusion p (is_bounded_element_bounded_integer_matrix_constructions α)) := by
    obtain ⟨I, hI⟩ := (hXs α).1
    exact ⟨I, fun a b h => congrArg (fun z => p.1.ι (lift_vec_to_O (w.basis_poly_term 1) z)) (hI h)⟩
  rw [smul_comm, W_equivariance g hloc]
  rfl

theorem off_diagonal_bound (w : main_construction_data_additive_combinatorics_sieve L) {q q' : ℕ} [NeZero q] [NeZero q'] {X : product_finite_type → vec_mod_q w.D q}
    {Y : product_finite_type → vec_mod_q w.D q'} (hXY : uniform_random_variable (shifted_pair X Y)) (u : ℤ) :
    probability_x (fun o => w.twisted_module_map 1 (w.elementary_row_map 1 X (fun o => (u : 𝓞 L) * w.twisted_module_map 1 Y o)) o ≠ w.twisted_module_map 1 X o + (u : 𝓞 L) * w.twisted_module_map 1 Y o) ≤
      (Fintype.card w.D : ℝ) * u.natAbs * q' / q := by
  have hX : uniform_random_variable X := (indep_pair_iff_probabilistic_independence_bounds_3.1 hXY).1
  have ht : Indep X (fun o => (u : 𝓞 L) * lift_vec_to_O (w.basis_poly_term 1) (Y o)) :=
    (indep_pair_iff_probabilistic_independence_bounds_3.1 hXY).2.2.mono (indep_self X) (fun a b h => by simp only [h])
  have hB : ∀ o, basis_repr_max_nat_abs (w.basis_poly_term 1) ((u : 𝓞 L) * lift_vec_to_O (w.basis_poly_term 1) (Y o)) ≤ u.natAbs * q' := by
    intro o
    refine Finset.sup_le fun j _ => ?_
    rw [← zsmul_eq_mul, map_zsmul, Finsupp.smul_apply, basis_repr_rounding, smul_eq_mul, Int.natAbs_mul]
    exact Nat.mul_le_mul_left _ ((Int.natAbs_natCast _).trans_le (ZMod.val_lt (Y o j)).le)
  refine (lift_carry_failure_bound (w.basis_poly_term 1) hX ht hB).trans (le_of_eq ?_)
  push_cast
  ring

theorem range_ncard_bound (w : main_construction_data_additive_combinatorics_sieve L) (p : place_type_measure_minkowski_constructions L) (f : product_finite_type → algebraic_closure_zmod p.1.P) (hf : ∀ o, f o ∈ Set.range p.1.ι) :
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
