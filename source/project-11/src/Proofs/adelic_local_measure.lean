module

public import Proofs.continuous_lub_selection
public import Proofs.submodule_lattice_morphism
public import Proofs.empty_module_16
import Proofs.valuation_lattice_convexity

@[expose] public section

open MeasureTheory Filter Topology
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace entropy_decomposition_determinant
open normed_smul_metric_space katet_metric_space
set_option warn.classDefReducibility false
universe u

abbrev algebraic_closure_zmod (P : Nat.Primes) : Type := @AlgebraicClosure (ZMod P.1) (@ZMod.instField P.1 ⟨P.2⟩)
instance (P : Nat.Primes) : Field (algebraic_closure_zmod P) :=
  @AlgebraicClosure.instField (ZMod P.1) (@ZMod.instField P.1 ⟨P.2⟩)
instance (P : Nat.Primes) : Infinite (algebraic_closure_zmod P) := IsAlgClosed.instInfinite
instance (P : Nat.Primes) : CharP (algebraic_closure_zmod P) P.1 :=
  haveI : Fact P.1.Prime := ⟨P.2⟩
  (inferInstance : CharP (AlgebraicClosure (ZMod P.1)) P.1)

structure adelic_structure extends admissible_structure_entropy_decomposition_determinant ℚ where
  prod : product_multiplicativity_entropy_decomposition_determinant path_x.is_admissible_path_admissible_path_inner_product F
  dense : ∀ ι [Fintype ι] (S : M.Sub ι), ∀ ε > 0, ∃ S', toadmissible_structure_entropy_decomposition_determinant.sub_module_closure_inductive S' ∧ valued_lattice.join_meet_val_diff S S' < ε
  pl : Nat.Primes → theory_with_continuous_lub (M.Sub Unit)
  ball_univ : ∀ ℓ, (pl ℓ).B = Set.univ
  cross_rel : ∀ ℓ {ι} [Fintype ι] [DecidableEq ι], ∀ S ∈ (pl ℓ).T.C ι, ∀ q : ℤ, q ≠ 0 →
    matroid_structure_entropy_decomposition_determinant_2.Sub.map (q • (1 : Matrix ι ι ℤ)) S = (pl ℓ).T.power_2 (padicValInt ℓ q) S
  map_stab : ∀ ℓ {ι : Type} [Fintype ι], M.Sub ι →o (pl ℓ).T.tomatroid_structure_entropy_decomposition_determinant_2.Sub ι
  uniform_avg_eq : ∀ ℓ S, map_stab ℓ S = (pl ℓ).map_stab S
  approx_dual_basis : ∀ ℓ {ι} [Fintype ι] (S : M.Sub ι), (pl ℓ).T.is_admissible_sub (map_stab ℓ S) ∧ (pl ℓ).T.rank_in_subset (map_stab ℓ S) = finite_strict_complete_distance.log_cubed_bound S
  sub_module_cond : ∀ ℓ {ι κ} [Fintype ι] [Fintype κ] (S : M.Sub ι) (S' : M.Sub κ),
    map_stab ℓ (S.Sub_sum S' : M.Sub (ι ⊕ κ)) = (map_stab ℓ S).Sub_sum (map_stab ℓ S')
  index_map_matrix : ∀ ℓ {ι κ} [Fintype ι] [Fintype κ] (t : Matrix κ ι ℤ) (S : M.Sub ι) (S' : M.Sub κ),
    map_stab ℓ (S ⊓ S'.reindex_T (matrix_map_int_to_ring ℚ t)) = map_stab ℓ S ⊓ (map_stab ℓ S').reindex_T t
  base_change_map_commute : ∀ ℓ {ι κ} [Fintype ι] [Fintype κ] (t : Matrix κ ι ℤ) (S : M.Sub ι),
    (map_stab ℓ S).map t ≤ map_stab ℓ (S.map (matrix_map_int_to_ring ℚ t))
  universal_parametrization_main : ∀ ℓ, (pl ℓ).T.group_action_on_matroid (exists_renaming_subgroup pair_index_type_entropy_decomposition_determinant)
  param_eq_average : ∀ ℓ g ι [Fintype ι] (S : M.Sub ι), (universal_parametrization_main ℓ).app g (map_stab ℓ S) = map_stab ℓ ((act.hom g).app ι S)
  unit_sub_matrix : ∀ {ρ : Type} [Fintype ρ] [DecidableEq ρ] (n : ℕ) (U : ρ → M.Sub Unit) (v : Matrix ρ (Fin n) ℤ)
    (S : ℕ → M.Sub ρ), (∀ j, U j ∈ toadmissible_structure_entropy_decomposition_determinant.step_family) → S 0 = matrix_step_filtration_foundations.singletons_iInf U →
    (∀ i : Fin n, S (i + 1) = S i ⊔ matroid_structure_entropy_decomposition_determinant_2.Sub.Sub_scaled (fun j => (v j i : ℚ)) ⊤) → S n = ⊤ →
    ∃ w, doubly_stochastic_support (Matrix.fromCols (1 : Matrix ρ ρ ℤ) v)
        (Sum.elim (fun j => finite_strict_complete_distance.log_cubed_bound (U j)) fun i : Fin n => finite_strict_complete_distance.log_cubed_bound (S (i + 1)) - finite_strict_complete_distance.log_cubed_bound (S i)) w ∧
      ∑' ℓ : Nat.Primes, ENNReal.ofReal (Real.log ℓ) * ∑ i : Fin n, (pl ℓ).T.rel (map_stab ℓ (S (i + 1)))
        (map_stab ℓ (S i) ⊔ matroid_structure_entropy_decomposition_determinant_2.Sub.Sub_scaled (fun j => v j i) (pl ℓ).T.o) ≤
      ENNReal.ofReal (entropy_like_sum (Matrix.fromCols (1 : Matrix ρ ρ ℤ) v) w)
  res : ∀ P : Nat.Primes, admissible_structure_entropy_decomposition_determinant (algebraic_closure_zmod P)
  red : ∀ P {ι : Type} [Fintype ι], M.Sub ι →o (res P).M.Sub ι
  preserves_lattice_configuration_box_element : ∀ P {ι} [Fintype ι] (S : M.Sub ι), finite_strict_complete_distance.log_cubed_bound (M := (res P).M) (red P S) = finite_strict_complete_distance.log_cubed_bound S
  projection_commutes_with_F_embedding : ∀ P (x : path_x pair_index_type_entropy_decomposition_determinant) a, x.is_admissible_path_admissible_path_inner_product → red P ((F x).step a) = ((res P).F x).step a
  commutes_with_action_lattice_configuration_box_element : ∀ P g ι [Fintype ι] (S : M.Sub ι),
    red P ((act.hom g).app ι S) = ((res P).act.hom g).app ι (red P S)
  transfer_map_commutes_with_sup : ∀ P {ι κ} [Fintype ι] [Fintype κ] (S : M.Sub ι) (S' : M.Sub κ),
    red P (S.Sub_sum S' : M.Sub (ι ⊕ κ)) = (red P S).Sub_sum (red P S')
  transfer_map_matrix_compatibility : ∀ P {ι κ} [Fintype ι] [Fintype κ] (t : Matrix κ ι ℤ) (S : M.Sub ι),
    (red P S).map (matrix_map_int_to_ring _ t) ≤ red P (S.map (matrix_map_int_to_ring ℚ t)) ∧
    (res P).M.rel (red P (S.map (matrix_map_int_to_ring ℚ t))) ((red P S).map (matrix_map_int_to_ring _ t)) ≤
      (pl P).T.rel (map_stab P (S.map (matrix_map_int_to_ring ℚ t))) ((map_stab P S).map t)

namespace adelic_structure
variable (A : adelic_structure) {ι κ : Type} [Fintype ι] [Fintype κ]
def local_relative_measure (ℓ : Nat.Primes) (t : Matrix κ ι ℤ) (S : A.M.Sub ι) : ℝ :=
  ((A.pl ℓ).T.rel (A.map_stab ℓ (S.map (matrix_map_int_to_ring ℚ t))) ((A.map_stab ℓ S).map t)).toReal
def galois_action_hom (t : Matrix κ ι ℤ) (S : A.M.Sub ι) : ℝ := ∑' ℓ : Nat.Primes, Real.log ℓ * A.local_relative_measure ℓ t S
theorem red_preserves_top_submodule_elimination_and_entropy_2 (P : Nat.Primes) : A.red P (⊤ : A.M.Sub Unit) = ⊤ :=
  valued_complete_lattice.val_ge_diameter_eq_top (L := (A.res P).M.Sub Unit) (((A.preserves_lattice_configuration_box_element P ⊤).trans A.mass).trans (A.res P).mass.symm).ge
def res_functorial_map (P : Nat.Primes) (y : A.M.F) : (A.res P).M.F :=
  step_function_structure_entropy_decomposition_determinant.ball_map (L' := (A.res P).M.Sub Unit) (A.red P) (A.preserves_lattice_configuration_box_element P) (A.red_preserves_top_submodule_elimination_and_entropy_2 P) y
def finite_step_range_condition (y : A.M.F) : Prop := (Set.range y.step).Finite ∧ ∀ a, A.toadmissible_structure_entropy_decomposition_determinant.sub_module_closure_inductive (y.step a)
abbrev X (ℓ : Nat.Primes) := (A.pl ℓ).T.tonorm_structure_entropy_decomposition_determinant.X
instance (ℓ : Nat.Primes) : MulAction (exists_renaming_subgroup pair_index_type_entropy_decomposition_determinant) (A.X ℓ) := (A.universal_parametrization_main ℓ).mul_action_instance_group_action_on_points
instance (ℓ : Nat.Primes) : IsIsometricSMul (exists_renaming_subgroup pair_index_type_entropy_decomposition_determinant) (A.X ℓ) := ⟨(A.universal_parametrization_main ℓ).map_X_isometry⟩
theorem degree_scalar_mult (ℓ) (g : exists_renaming_subgroup pair_index_type_entropy_decomposition_determinant) (n : A.X ℓ) :
    (A.pl ℓ).atom_2 (g • n) = (A.pl ℓ).atom_2 n ∧ g • (chain_of_boxes.o : A.X ℓ) = chain_of_boxes.o :=
  ⟨(A.universal_parametrization_main ℓ).atom_2 g n.pt.2, (A.universal_parametrization_main ℓ).action_fixes_base_point_group_action_on_points g⟩
theorem action_is_finite (ℓ : Nat.Primes) : (A.pl ℓ).T.scalar_map_padic_val_property ℓ := A.cross_rel ℓ
theorem invariant_element_is_zero (y : A.M.F) (h : ∀ g : exists_renaming_subgroup pair_index_type_entropy_decomposition_determinant, A.toadmissible_structure_entropy_decomposition_determinant.map_scalar_mult g y = y) : y.shift_by_neg_mean = 0 :=
  A.toadmissible_structure_entropy_decomposition_determinant.invariant_element_is_zero A.prod (A.dense Unit) y h
def T_structure_bundle (ℓ : Nat.Primes) : sub_module_morphism_entropy_decomposition_determinant A.M (A.pl ℓ).T :=
  ⟨A.map_stab ℓ, A.approx_dual_basis ℓ, A.sub_module_cond ℓ, A.index_map_matrix ℓ, A.base_change_map_commute ℓ⟩
theorem res_map_compatibility (P : Nat.Primes) {x : path_x pair_index_type_entropy_decomposition_determinant} (h : x.is_admissible_path_admissible_path_inner_product) : A.res_functorial_map P (A.F x) = (A.res P).F x :=
  step_function_structure_entropy_decomposition_determinant.ext (funext fun a => A.projection_commutes_with_F_embedding P x a h)
private theorem group_action_commutes_with_integral (ℓ) (g : exists_renaming_subgroup pair_index_type_entropy_decomposition_determinant) {y : A.M.F} (hy : (Set.range y.step).Finite) :
    (A.pl ℓ).step_function_map (A.toadmissible_structure_entropy_decomposition_determinant.map_scalar_mult g y) = (A.universal_parametrization_main ℓ).map_X_group_action_on_points g ((A.pl ℓ).step_function_map y) := by
  have hy' : (Set.range (A.toadmissible_structure_entropy_decomposition_determinant.map_scalar_mult g y).step).Finite :=
    (hy.image ((A.act.hom g).app Unit)).subset (Set.range_subset_iff.2 fun a => ⟨_, ⟨a, rfl⟩, rfl⟩)
  have hC : ∀ S, (A.pl ℓ).map_stab S ∈ (A.pl ℓ).T.C Unit := fun S => ((A.pl ℓ).pure S).1
  refine chain_of_boxes.ext (Subtype.ext ((A.universal_parametrization_main ℓ).app_commutes_with_lub g (fun β => (A.pl ℓ).T.power_in_span _ _ (hC _))
    ((A.pl ℓ).T.pointwise_bound _ ((A.pl ℓ).step_function_map y).pt.2) ((A.pl ℓ).T.pointwise_bound _ ((A.pl ℓ).step_function_map _).pt.2) ((A.pl ℓ).range_finite_x y hy) ?_))
  simp only [(A.universal_parametrization_main ℓ).power_2 g _ _ (hC _)]
  simpa only [← A.uniform_avg_eq, A.param_eq_average, admissible_structure_entropy_decomposition_determinant.admissible_smul_step_commutes] using (A.pl ℓ).range_finite_x _ hy'
theorem embed_equivariant (ℓ) (g : exists_renaming_subgroup pair_index_type_entropy_decomposition_determinant) (y z : A.M.F) (n : A.X ℓ) :
    (A.pl ℓ).scale_selection (A.toadmissible_structure_entropy_decomposition_determinant.map_scalar_mult g y) = g • (A.pl ℓ).scale_selection y ∧
    (A.pl ℓ).b (A.toadmissible_structure_entropy_decomposition_determinant.map_scalar_mult g z) (g • n) = (A.pl ℓ).b z n := by
  have key := (A.pl ℓ).isometry_equivariance_of_bilinear_form _ ((A.universal_parametrization_main ℓ).map_X_isometry g) (A.toadmissible_structure_entropy_decomposition_determinant.map_scalar_mult g)
    (A.toadmissible_structure_entropy_decomposition_determinant.action_isometry_admissible_group_action g).continuous (A.toadmissible_structure_entropy_decomposition_determinant.action_commutes_with_smul g)
    (fun y => by rw [step_function_structure_entropy_decomposition_determinant.shift_by_neg_mean, step_function_structure_entropy_decomposition_determinant.shift_by_neg_mean, A.toadmissible_structure_entropy_decomposition_determinant.action_preserves_admissible_group_action, A.toadmissible_structure_entropy_decomposition_determinant.action_commutes_with_translation])
    fun _ hy => A.group_action_commutes_with_integral ℓ g hy
  exact ⟨(key y n).1, (key z n).2⟩
end adelic_structure

end entropy_decomposition_determinant
