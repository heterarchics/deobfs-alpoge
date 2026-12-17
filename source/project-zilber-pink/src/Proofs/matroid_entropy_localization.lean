module

public import Proofs.continuous_lub_selection
public import Proofs.submodule_lattice_homomorphism
public import Proofs.empty_module_17
import Proofs.filter_shift_convexity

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

structure matroid_structure_entropy_decomposition_determinant_3 extends admissible_structure_entropy_decomposition_determinant ℚ where
  prod : product_multiplicativity_entropy_decomposition_determinant path_x.exact_normal_structure F
  dense : ∀ ι [Fintype ι] (S : M.Sub ι), ∀ ε > 0, ∃ S', toadmissible_structure_entropy_decomposition_determinant.sub_module_closure_inductive S' ∧ valued_lattice.D1_lt_d S S' < ε
  pl : Nat.Primes → theory_with_continuous_lub (M.Sub Unit)
  ball_univ : ∀ ℓ, (pl ℓ).B = Set.univ
  cross_rel : ∀ ℓ {ι} [Fintype ι] [DecidableEq ι], ∀ S ∈ (pl ℓ).T.C ι, ∀ q : ℤ, q ≠ 0 →
    matroid_structure_entropy_decomposition_determinant_4.Sub.map (q • (1 : Matrix ι ι ℤ)) S = (pl ℓ).T.nat_poly_bound_growth_bound_predicates (padicValInt ℓ q) S
  conjugate_tau : ∀ ℓ {ι : Type} [Fintype ι], M.Sub ι →o (pl ℓ).T.tomatroid_structure_entropy_decomposition_determinant_4.Sub ι
  uniform_avg_eq : ∀ ℓ S, conjugate_tau ℓ S = (pl ℓ).conjugate_tau S
  approx_dual_basis : ∀ ℓ {ι} [Fintype ι] (S : M.Sub ι),
    (pl ℓ).T.is_admissible_sub (conjugate_tau ℓ S) ∧ (pl ℓ).T.rank_in_subset (conjugate_tau ℓ S) = finite_strict_complete_distance.theta_log_map S
  sub_module_cond : ∀ ℓ {ι κ} [Fintype ι] [Fintype κ] (S : M.Sub ι) (S' : M.Sub κ),
    conjugate_tau ℓ (S.sum_submodule S' : M.Sub (ι ⊕ κ)) = (conjugate_tau ℓ S).sum_submodule (conjugate_tau ℓ S')
  image_intersection : ∀ ℓ {ι κ} [Fintype ι] [Fintype κ] (t : Matrix κ ι ℤ) (S : M.Sub ι) (S' : M.Sub κ),
    conjugate_tau ℓ (S ⊓ S'.preimage_2 (matrix_map_int_to_ring ℚ t)) = conjugate_tau ℓ S ⊓ (conjugate_tau ℓ S').preimage_2 t
  op_commutes_with : ∀ ℓ {ι κ} [Fintype ι] [Fintype κ] (t : Matrix κ ι ℤ) (S : M.Sub ι),
    (conjugate_tau ℓ S).map t ≤ conjugate_tau ℓ (S.map (matrix_map_int_to_ring ℚ t))
  universal_parametrization_main : ∀ ℓ, (pl ℓ).T.group_action_on_matroid (exists_renaming_subgroup pair_index_type_entropy_decomposition_determinant)
  param_eq_average : ∀ ℓ g ι [Fintype ι] (S : M.Sub ι),
    (universal_parametrization_main ℓ).app g (conjugate_tau ℓ S) = conjugate_tau ℓ ((act.hom g).app ι S)
  unit_sub_matrix : ∀ {ρ : Type} [Fintype ρ] [DecidableEq ρ] (n : ℕ) (U : ρ → M.Sub Unit)
    (v : Matrix ρ (Fin n) ℤ)
    (S : ℕ → M.Sub ρ), (∀ j, U j ∈ toadmissible_structure_entropy_decomposition_determinant.step_family) → S 0 = matrix_step_filtration_foundations.singletons_iInf U →
    (∀ i : Fin n, S (i + 1) = S i ⊔ matroid_structure_entropy_decomposition_determinant_4.Sub.vec_single_of_vanishing (fun j => (v j i : ℚ)) ⊤) → S n = ⊤ →
    ∃ w, doubly_stochastic_support (Matrix.fromCols (1 : Matrix ρ ρ ℤ) v)
        (Sum.elim (fun j => finite_strict_complete_distance.theta_log_map (U j)) fun i : Fin n => finite_strict_complete_distance.theta_log_map (S (i + 1)) - finite_strict_complete_distance.theta_log_map (S i)) w ∧
      ∑' ℓ : Nat.Primes, ENNReal.ofReal (Real.log ℓ) * ∑ i : Fin n, (pl ℓ).T.rel (conjugate_tau ℓ (S (i + 1)))
        (conjugate_tau ℓ (S i) ⊔ matroid_structure_entropy_decomposition_determinant_4.Sub.vec_single_of_vanishing (fun j => v j i) (pl ℓ).T.o) ≤
      ENNReal.ofReal (entropy_like_sum (Matrix.fromCols (1 : Matrix ρ ρ ℤ) v) w)
  res : ∀ P : Nat.Primes, admissible_structure_entropy_decomposition_determinant (algebraic_closure_zmod P)
  red : ∀ P {ι : Type} [Fintype ι], M.Sub ι →o (res P).M.Sub ι
  preserves_lattice_configuration_box_element : ∀ P {ι} [Fintype ι] (S : M.Sub ι), finite_strict_complete_distance.theta_log_map (M := (res P).M) (red P S) = finite_strict_complete_distance.theta_log_map S
  projection_commutes_with_F_embedding : ∀ P (x : path_x pair_index_type_entropy_decomposition_determinant) a, x.exact_normal_structure → red P ((F x).step a) = ((res P).F x).step a
  commutes_with_action_lattice_configuration_box_element : ∀ P g ι [Fintype ι] (S : M.Sub ι),
    red P ((act.hom g).app ι S) = ((res P).act.hom g).app ι (red P S)
  dual_map_preserves_submodule_join : ∀ P {ι κ} [Fintype ι] [Fintype κ] (S : M.Sub ι) (S' : M.Sub κ),
    red P (S.sum_submodule S' : M.Sub (ι ⊕ κ)) = (red P S).sum_submodule (red P S')
  image_map_matrix_compatibility : ∀ P {ι κ} [Fintype ι] [Fintype κ] (t : Matrix κ ι ℤ) (S : M.Sub ι),
    (red P S).map (matrix_map_int_to_ring _ t) ≤ red P (S.map (matrix_map_int_to_ring ℚ t)) ∧
    (res P).M.rel (red P (S.map (matrix_map_int_to_ring ℚ t))) ((red P S).map (matrix_map_int_to_ring _ t)) ≤
      (pl P).T.rel (conjugate_tau P (S.map (matrix_map_int_to_ring ℚ t))) ((conjugate_tau P S).map t)

namespace matroid_structure_entropy_decomposition_determinant_3
variable (A : matroid_structure_entropy_decomposition_determinant_3) {ι κ : Type} [Fintype ι] [Fintype κ]
def local_relative_measure (ℓ : Nat.Primes) (t : Matrix κ ι ℤ) (S : A.M.Sub ι) : ℝ :=
  ((A.pl ℓ).T.rel (A.conjugate_tau ℓ (S.map (matrix_map_int_to_ring ℚ t))) ((A.conjugate_tau ℓ S).map t)).toReal
def delta_i (t : Matrix κ ι ℤ) (S : A.M.Sub ι) : ℝ := ∑' ℓ : Nat.Primes, Real.log ℓ * A.local_relative_measure ℓ t S
theorem top_is_top_lattice_configuration_box_element (P : Nat.Primes) : A.red P (⊤ : A.M.Sub Unit) = ⊤ :=
  valued_complete_lattice.val_ge_diameter_eq_top ((A.res P).mass.trans (A.mass.symm.trans (A.preserves_lattice_configuration_box_element P ⊤).symm)).le
def field_map (P : Nat.Primes) (y : A.M.F) : (A.res P).M.F :=
  step_function_structure_entropy_decomposition_determinant.map_step_function (L' := (A.res P).M.Sub Unit) (A.red P) (A.preserves_lattice_configuration_box_element P) (A.top_is_top_lattice_configuration_box_element P) y
def finite_step_range_condition (y : A.M.F) : Prop := (Set.range y.step).Finite ∧ ∀ a, A.toadmissible_structure_entropy_decomposition_determinant.sub_module_closure_inductive (y.step a)
abbrev X (ℓ : Nat.Primes) := (A.pl ℓ).T.toadmissible_lattice_structure_entropy_decomposition_determinant_3.X
instance (ℓ : Nat.Primes) : MulAction (exists_renaming_subgroup pair_index_type_entropy_decomposition_determinant) (A.X ℓ) := (A.universal_parametrization_main ℓ).mul_action_instance_group_action_on_points
instance (ℓ : Nat.Primes) : IsIsometricSMul (exists_renaming_subgroup pair_index_type_entropy_decomposition_determinant) (A.X ℓ) := ⟨(A.universal_parametrization_main ℓ).action_is_isometry_group_action_on_points⟩
theorem degree_scalar_mul_add_log (ℓ) (g : exists_renaming_subgroup pair_index_type_entropy_decomposition_determinant) (n : A.X ℓ) :
    (A.pl ℓ).atom_2 (g • n) = (A.pl ℓ).atom_2 n ∧ g • (chain_of_boxes.o : A.X ℓ) = chain_of_boxes.o :=
  ⟨(A.universal_parametrization_main ℓ).atom_2 g n.pt.2, (A.universal_parametrization_main ℓ).action_fixes_base_point_group_action_on_points g⟩
theorem val_is_valuation (ℓ : Nat.Primes) : (A.pl ℓ).T.scalar_map_padic_val_property ℓ :=
  A.cross_rel ℓ
theorem invariant_element_is_zero (y : A.M.F) (h : ∀ g : exists_renaming_subgroup pair_index_type_entropy_decomposition_determinant, A.toadmissible_structure_entropy_decomposition_determinant.map_submodule_by_linear g y = y) : y.is_rat_of = 0 :=
  A.toadmissible_structure_entropy_decomposition_determinant.invariant_element_is_zero A.prod (A.dense Unit) y h
def T_structure_bundle (ℓ : Nat.Primes) : sub_module_morphism_entropy_decomposition_determinant A.M (A.pl ℓ).T :=
  ⟨A.conjugate_tau ℓ, A.approx_dual_basis ℓ, A.sub_module_cond ℓ, A.image_intersection ℓ, A.op_commutes_with ℓ⟩
theorem res_map_compatibility (P : Nat.Primes) {x : path_x pair_index_type_entropy_decomposition_determinant} (h : x.exact_normal_structure) : A.field_map P (A.F x) = (A.res P).F x :=
  step_function_structure_entropy_decomposition_determinant.ext (funext fun a => A.projection_commutes_with_F_embedding P x a h)
private theorem commutes_with_tower_action (ℓ) (g : exists_renaming_subgroup pair_index_type_entropy_decomposition_determinant) {y : A.M.F} (hy : (Set.range y.step).Finite) :
    (A.pl ℓ).step_function_map (A.toadmissible_structure_entropy_decomposition_determinant.map_submodule_by_linear g y) = (A.universal_parametrization_main ℓ).eval_preserves_domain g ((A.pl ℓ).step_function_map y) := by
  have lub := (A.pl ℓ).range_finite_2 (A.toadmissible_structure_entropy_decomposition_determinant.map_submodule_by_linear g y)
    ((hy.image _).subset (Set.range_comp _ y.step).le)
  have conjugate_tau : ∀ S, (A.pl ℓ).conjugate_tau ((A.act.hom g).app Unit S) = (A.universal_parametrization_main ℓ).app g ((A.pl ℓ).conjugate_tau S) :=
    fun S => by rw [← A.uniform_avg_eq, ← A.uniform_avg_eq, A.param_eq_average]
  simp only [admissible_structure_entropy_decomposition_determinant.step_commutes_with_group_action_admissible_group_action, conjugate_tau] at lub
  have pure := fun S => ((A.pl ℓ).pure S).1
  refine chain_of_boxes.ext (Subtype.ext ((A.universal_parametrization_main ℓ).lub_preserved_under_group_action g
    (fun β => (A.pl ℓ).T.power_in_span _ _ (pure _)) ((A.pl ℓ).T.pointwise_bound _ ((A.pl ℓ).step_function_map y).pt.2)
    ((A.pl ℓ).T.pointwise_bound _ ((A.pl ℓ).step_function_map _).pt.2) ((A.pl ℓ).range_finite_2 y hy) ?_))
  simp only [(A.universal_parametrization_main ℓ).nat_poly_bound_growth_bound_predicates g _ _ (pure _)]
  exact lub
theorem and_b_equivariance (ℓ) (g : exists_renaming_subgroup pair_index_type_entropy_decomposition_determinant) (y z : A.M.F) (n : A.X ℓ) :
    (A.pl ℓ).nonunit_iff_valuation_lt_one (A.toadmissible_structure_entropy_decomposition_determinant.map_submodule_by_linear g y) = g • (A.pl ℓ).nonunit_iff_valuation_lt_one y ∧
    (A.pl ℓ).b (A.toadmissible_structure_entropy_decomposition_determinant.map_submodule_by_linear g z) (g • n) = (A.pl ℓ).b z n := by
  have h := (A.pl ℓ).isometry_preserves_projection_and_bilinear_form _ ((A.universal_parametrization_main ℓ).action_is_isometry_group_action_on_points g) _
    (A.toadmissible_structure_entropy_decomposition_determinant.action_isometry_admissible_group_action g).continuous (A.toadmissible_structure_entropy_decomposition_determinant.action_commutes_with_smul g)
    (fun y => by simp only [step_function_structure_entropy_decomposition_determinant.is_rat_of, admissible_structure_entropy_decomposition_determinant.commutes_with_group_action, admissible_structure_entropy_decomposition_determinant.invariant_under_group_action_admissible_group_action_2])
    fun _ => A.commutes_with_tower_action ℓ g
  exact ⟨(h y n).1, (h z n).2⟩
end matroid_structure_entropy_decomposition_determinant_3

end entropy_decomposition_determinant
