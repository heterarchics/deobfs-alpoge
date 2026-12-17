import Proofs.bilinear_form_invariance
import Proofs.witt_vector_reduction
import Proofs.minkowski_reduced_basis

open scoped NNReal ENNReal BigOperators
noncomputable section
namespace bounded_height_framework.algebraic_number_theory_minkowski
open entropy_decomposition_determinant normed_smul_metric_space NumberField Module height_bound_monomial_system

abbrev Pair (F : Type) [Field F] : Type := Σ P : Nat.Primes, 𝓞 F →+* witt_vector_over_Zp P

def Pair.lift_zmod_equidistribution_approximation {F : Type} [Field F] (π : Pair F) : 𝓞 F →+* algebraic_closure_zmod π.1 := WittVector.constantCoeff.comp π.2

def prime_splitting_finiteness : Prop := ∀ (F : Type) [Field F] [NumberField F],
  (∀ (P : Nat.Primes) (s : Finset (𝓞 F →+* witt_vector_over_Zp P)), s.card ≤ finrank ℚ F) ∧
  (∀ P : Nat.Primes, ∃ s : Finset (𝓞 F →+* witt_vector_over_Zp P), finrank ℚ F ≤ s.card + 2 * padicValInt P (discr F)) ∧
  ∀ (P : Nat.Primes) (a : 𝓞 F) (s : Finset (𝓞 F →+* witt_vector_over_Zp P)), a ≠ 0 → (∀ τ ∈ s, ¬ IsUnit (τ a)) →
    s.card ≤ padicValInt P (Algebra.norm ℤ a)

def frobenius_compatible (A : matroid_structure_entropy_decomposition_determinant_3) : Prop :=
  ∀ (P : Nat.Primes) {ι κ : Type} [Fintype ι] [Fintype κ] (t : Matrix κ ι (algebraic_closure_zmod P)) (S : A.M.Sub ι),
    finite_strict_complete_distance.theta_log_map (M := (A.res P).M) ((A.red P S).map (t.map fun x => x ^ (P : ℕ))) =
      finite_strict_complete_distance.theta_log_map (M := (A.res P).M) ((A.red P S).map t)

def exists_frobenius_map_preserves_rank_algebraic_number_theory_minkowski_2 : Prop := Nonempty matroid_structure_entropy_decomposition_determinant_3 → ∃ A : matroid_structure_entropy_decomposition_determinant_3, frobenius_compatible A

abbrev quotient_alg_hom_cyclotomic_quotient_ring_construction {F : Type} [Field F] {ι κ : Type} (t : Matrix κ ι (𝓞 F)) : Matrix κ ι F := t.map (algebraMap (𝓞 F) F)

structure structure_tate_data (A : matroid_structure_entropy_decomposition_determinant_3) (𝔽 : Type) [Field 𝔽] [NumberField 𝔽] extends admissible_structure_entropy_decomposition_determinant 𝔽 where
  pl : Nat.Primes → theory_with_continuous_lub (M.Sub Unit)
  ball_univ : ∀ ℓ, (pl ℓ).B = Set.univ
  cross_rel : ∀ ℓ {ι} [Fintype ι] [DecidableEq ι], ∀ S ∈ (pl ℓ).T.C ι, ∀ q : ℤ, q ≠ 0 →
    matroid_structure_entropy_decomposition_determinant_4.Sub.map (q • (1 : Matrix ι ι ℤ)) S = (pl ℓ).T.nat_poly_bound_growth_bound_predicates (padicValInt ℓ q) S
  conjugate_tau : ∀ ℓ {ι : Type} [Fintype ι], M.Sub ι →o (pl ℓ).T.tomatroid_structure_entropy_decomposition_determinant_4.Sub ι
  uniform_avg_eq : ∀ ℓ S, conjugate_tau ℓ S = (pl ℓ).conjugate_tau S
  approx_dual_basis : ∀ ℓ {ι} [Fintype ι] (S : M.Sub ι), (pl ℓ).T.is_admissible_sub (conjugate_tau ℓ S) ∧ (pl ℓ).T.rank_in_subset (conjugate_tau ℓ S) = finite_strict_complete_distance.theta_log_map S
  sub_module_cond : ∀ ℓ {ι κ} [Fintype ι] [Fintype κ] (S : M.Sub ι) (S' : M.Sub κ),
    conjugate_tau ℓ (S.sum_submodule S' : M.Sub (ι ⊕ κ)) = (conjugate_tau ℓ S).sum_submodule (conjugate_tau ℓ S')
  image_intersection : ∀ ℓ {ι κ} [Fintype ι] [Fintype κ] (t : Matrix κ ι ℤ) (S : M.Sub ι) (S' : M.Sub κ),
    conjugate_tau ℓ (S ⊓ S'.preimage_2 (matrix_map_int_to_ring 𝔽 t)) = conjugate_tau ℓ S ⊓ (conjugate_tau ℓ S').preimage_2 t
  universal_parametrization_main : ∀ ℓ, (pl ℓ).T.group_action_on_matroid (exists_renaming_subgroup pair_index_type_entropy_decomposition_determinant)
  param_eq_average : ∀ ℓ g ι [Fintype ι] (S : M.Sub ι), (universal_parametrization_main ℓ).app g (conjugate_tau ℓ S) = conjugate_tau ℓ ((act.hom g).app ι S)
  op : ∀ ℓ {ι κ : Type} [Fintype ι] [Fintype κ], Matrix κ ι (𝓞 𝔽) → (pl ℓ).T.tomatroid_structure_entropy_decomposition_determinant_4.Sub ι → (pl ℓ).T.tomatroid_structure_entropy_decomposition_determinant_4.Sub κ
  op_matrix_map_eq : ∀ ℓ {ι κ} [Fintype ι] [Fintype κ] (t : Matrix κ ι ℤ) S, op ℓ (matrix_map_int_to_ring (𝓞 𝔽) t) S = S.map t
  op_mul : ∀ ℓ {ι κ μ} [Fintype ι] [Fintype κ] [Fintype μ] (t : Matrix μ κ (𝓞 𝔽)) (s : Matrix κ ι (𝓞 𝔽)) S,
    op ℓ (t * s) S = op ℓ t (op ℓ s S)
  op_sup : ∀ ℓ {ι κ} [Fintype ι] [Fintype κ] (t : Matrix κ ι (𝓞 𝔽)) S S', op ℓ t (S ⊔ S') = op ℓ t S ⊔ op ℓ t S'
  op_add : ∀ ℓ {ι κ} [Fintype ι] [Fintype κ] (t t' : Matrix κ ι (𝓞 𝔽)) S, op ℓ (t + t') S ≤ op ℓ t S ⊔ op ℓ t' S
  tate_data : ∀ ℓ {ι κ} [Fintype ι] [Fintype κ] (t : Matrix κ ι (𝓞 𝔽)) (S : M.Sub ι),
    op ℓ t (conjugate_tau ℓ S) ≤ conjugate_tau ℓ (S.map (quotient_alg_hom_cyclotomic_quotient_ring_construction t))
  tate_bound : ∀ (ℓ : Nat.Primes) (a : 𝓞 𝔽) (S : M.Sub Unit), a ≠ 0 →
    (pl ℓ).T.rel (conjugate_tau ℓ S) (op ℓ (Matrix.of fun _ _ : Unit => a) (pl ℓ).T.o) =
      ENNReal.ofReal (padicValInt ℓ (Algebra.norm ℤ a) / finrank ℚ 𝔽 * finite_strict_complete_distance.theta_log_map S)
  red : ∀ (π : Pair 𝔽) {ι : Type} [Fintype ι], M.Sub ι →o (A.res π.1).M.Sub ι
  preserves_lattice_configuration_box_element : ∀ π {ι} [Fintype ι] (S : M.Sub ι), finite_strict_complete_distance.theta_log_map (M := (A.res π.1).M) (red π S) = finite_strict_complete_distance.theta_log_map S
  commutes_with_action_lattice_configuration_box_element : ∀ π g ι [Fintype ι] (S : M.Sub ι), red π ((act.hom g).app ι S) = ((A.res π.1).act.hom g).app ι (red π S)
  dual_map_preserves_submodule_join : ∀ π {ι κ} [Fintype ι] [Fintype κ] (S : M.Sub ι) (S' : M.Sub κ),
    red π (S.sum_submodule S' : M.Sub (ι ⊕ κ)) = (red π S).sum_submodule (red π S')
  tate_data_axiom : ∀ (π : Pair 𝔽) {ι κ} [Fintype ι] [Fintype κ] (t : Matrix κ ι (𝓞 𝔽)) (S : M.Sub ι),
    (red π S).map (t.map π.lift_zmod_equidistribution_approximation) ≤ red π (S.map (quotient_alg_hom_cyclotomic_quotient_ring_construction t))
  image_map_matrix_compatibility : ∀ (P : Nat.Primes) (s : Finset (𝓞 𝔽 →+* witt_vector_over_Zp P)) {ι κ} [Fintype ι] [Fintype κ] (t : Matrix κ ι ℤ) (S : M.Sub ι),
    ∑ τ ∈ s, (A.res P).M.rel (red ⟨P, τ⟩ (S.map (matrix_map_int_to_ring 𝔽 t))) ((red ⟨P, τ⟩ S).map (matrix_map_int_to_ring _ t)) ≤
      finrank ℚ 𝔽 * (pl P).T.rel (conjugate_tau P (S.map (matrix_map_int_to_ring 𝔽 t))) ((conjugate_tau P S).map t)
  ext : A.M.Sub Unit →o M.Sub Unit
  log_cubed_ext_eq : ∀ U, finite_strict_complete_distance.theta_log_map (ext U) = finite_strict_complete_distance.theta_log_map U
  ext_top : ext ⊤ = ⊤
  ext_preserves_closure : ∀ U, A.sub_module_closure_inductive U → toadmissible_structure_entropy_decomposition_determinant.sub_module_closure_inductive (ext U)
  red_ext_eq : ∀ π U, red π (ext U) = A.red π.1 U

namespace structure_tate_data
variable {A : matroid_structure_entropy_decomposition_determinant_3} {F : Type} [Field F] [NumberField F] (B : structure_tate_data A F) {ι κ : Type} [Fintype ι] [Fintype κ]
def local_relation_at_prime (ℓ : Nat.Primes) (t : Matrix κ ι ℤ) (S : B.M.Sub ι) : ℝ≥0∞ :=
  (B.pl ℓ).T.rel (B.conjugate_tau ℓ (S.map (matrix_map_int_to_ring F t))) ((B.conjugate_tau ℓ S).map t)
def global_relation_ennreal (t : Matrix κ ι ℤ) (S : B.M.Sub ι) : ℝ≥0∞ := ∑' ℓ : Nat.Primes, ENNReal.ofReal (Real.log ℓ) * B.local_relation_at_prime ℓ t S
def delta_i (t : Matrix κ ι ℤ) (S : B.M.Sub ι) : ℝ := ∑' ℓ : Nat.Primes, Real.log ℓ * (B.local_relation_at_prime ℓ t S).toReal
theorem top_is_top_lattice_configuration_box_element (π : Pair F) : B.red π (⊤ : B.M.Sub Unit) = ⊤ :=
  valued_complete_lattice.val_ge_diameter_eq_top (L := (A.res π.1).M.Sub Unit) (((B.preserves_lattice_configuration_box_element π ⊤).trans B.mass).trans (A.res π.1).mass.symm).ge
def field_map (π : Pair F) (y : B.M.F) : (A.res π.1).M.F :=
  step_function_structure_entropy_decomposition_determinant.map_step_function (L' := (A.res π.1).M.Sub Unit) (B.red π) (B.preserves_lattice_configuration_box_element π) (B.top_is_top_lattice_configuration_box_element π) y
def module_extension_map (y : A.M.F) : B.M.F := step_function_structure_entropy_decomposition_determinant.map_step_function (L' := B.M.Sub Unit) B.ext B.log_cubed_ext_eq B.ext_top y
def finite_step_range_condition (y : B.M.F) : Prop := (Set.range y.step).Finite ∧ ∀ a, B.toadmissible_structure_entropy_decomposition_determinant.sub_module_closure_inductive (y.step a)
abbrev X (ℓ : Nat.Primes) := (B.pl ℓ).T.toadmissible_lattice_structure_entropy_decomposition_determinant_3.X
instance (ℓ : Nat.Primes) : MulAction (exists_renaming_subgroup pair_index_type_entropy_decomposition_determinant) (B.X ℓ) := (B.universal_parametrization_main ℓ).mul_action_instance_group_action_on_points
instance (ℓ : Nat.Primes) : IsIsometricSMul (exists_renaming_subgroup pair_index_type_entropy_decomposition_determinant) (B.X ℓ) := ⟨(B.universal_parametrization_main ℓ).action_is_isometry_group_action_on_points⟩
abbrev act_on_subgroup (g : exists_renaming_subgroup pair_index_type_entropy_decomposition_determinant) (T : B.M.Sub Unit) : B.M.Sub Unit := (B.act.hom g).app Unit T
def prime_join_defect (ℓ : Nat.Primes) (S S' : B.M.Sub ι) : ℝ := ((B.pl ℓ).T.rel (B.conjugate_tau ℓ (S ⊔ S')) (B.conjugate_tau ℓ S ⊔ B.conjugate_tau ℓ S')).toReal
def exists_isometry_embedding_qbar_to_C (S S' : B.M.Sub Unit) : ℝ := ∑' ℓ : Nat.Primes, Real.log ℓ * B.prime_join_defect ℓ S S'
def prime_excluded_weighted_sum_group_action_invariance (q : Nat.Primes) (S S' : B.M.Sub Unit) : ℝ := B.exists_isometry_embedding_qbar_to_C S S' - Real.log q * B.prime_join_defect q S S'
def vec_single_of_vanishing (ℓ : Nat.Primes) (y z : B.M.F) : ℝ :=
  ∫ c, (⨅ s : Finset ℝ, (B.pl ℓ).T.rel (B.conjugate_tau ℓ ((y ⊞₂ z).step c))
    (s.sup fun a => B.conjugate_tau ℓ (y.step a ⊓ z.step (c - a)))).toReal
def prime_eval_at_point (ℓ : Nat.Primes) (S : B.M.Sub ι) (n : B.X ℓ) : ℝ := (B.pl ℓ).T.limit_under_at_top_def (B.conjugate_tau ℓ S) n.pt.1
def submodule_rel_value (ℓ : Nat.Primes) (a : 𝓞 F) (U U' : B.M.Sub Unit) : ℝ :=
  ((B.pl ℓ).T.rel (B.conjugate_tau ℓ U) (B.conjugate_tau ℓ U' ⊔ B.op ℓ (Matrix.of fun _ _ : Unit => a) (B.pl ℓ).T.o)).toReal
open Classical in
def prime_sum_log_relation (q : Nat.Primes) (a : 𝓞 F) (U U' : B.M.Sub Unit) : ℝ :=
  ∑ ℓ ∈ (measure_minkowski_constructions.mirror_pair_structure.support_function_set (Algebra.norm ℤ a).natAbs).erase q, Real.log ℓ * B.submodule_rel_value ℓ a U U'
def bilinear_form_difference_local_relation_admissible_filter (q : Nat.Primes) (z x : B.M.F) : ℝ := (B.pl q).b z ((B.pl q).nonunit_iff_valuation_lt_one x) - fin_sum_inclusion x.is_rat_of z.is_rat_of
structure bounded_matrix_family (k : ℕ) extends matrix_step_filtration_foundations.matrix_step_function_data_structure B.M k where
  parameterized_level_map : Fin k → Matrix (Fin 2) (Fin 2) ℤ
  cast : ∀ v, g v = matrix_map_int_to_ring F (parameterized_level_map v)
  one : ∀ v, (parameterized_level_map v).det = 1
  fin : ∀ v, B.finite_step_range_condition (z v)
  H : ℕ
  bound : ∀ v, matrix_max_abs_entry (parameterized_level_map v) ≤ H
def bounded_matrix_family.matrix_family_local_compat {B : structure_tate_data A F} {k} (E : B.bounded_matrix_family k) (π : Pair F) (E' : matrix_step_filtration_foundations.matrix_step_function_data_structure (A.res π.1).M k) : Prop :=
  (∀ v, E'.g v = matrix_map_int_to_ring _ (E.parameterized_level_map v)) ∧ (∀ v, E'.z v = B.field_map π (E.z v)) ∧ E'.R = E.R
end structure_tate_data

def adjusted_log_norm {F : Type} [Field F] [NumberField F] (q : Nat.Primes) (a : 𝓞 F) : ℝ :=
  local_height_weight a - padicValInt q (Algebra.norm ℤ a) / finrank ℚ F * Real.log q

def degree_dependent_constant (F : Type) [Field F] [NumberField F] : ℝ := 9 * (1 + Real.log (finrank ℚ F)) ^ 2 + normalized_log_discriminant_algebraic_number_theory_minkowski F

structure degree_function_axioms {A : matroid_structure_entropy_decomposition_determinant_3} (d : entropy_structure A) {F : Type} [Field F] [NumberField F] (B : structure_tate_data A F) where
  deg : ∀ {ι : Type} [Fintype ι], B.M.Sub ι → ℝ
  summable : ∀ {ι κ} [Fintype ι] [Fintype κ] (t : Matrix κ ι ℤ) (S : B.M.Sub ι), B.sub_module_closure_inductive S → B.global_relation_ennreal t S ≠ ∞
  nonpos : ∀ {ι} [Fintype ι] (S : B.M.Sub ι), B.sub_module_closure_inductive S → deg S ≤ 0
  sum_submodule : ∀ {ι κ} [Fintype ι] [Fintype κ] (S : B.M.Sub ι) (S' : B.M.Sub κ), B.sub_module_closure_inductive S → B.sub_module_closure_inductive S' →
    deg (S.sum_submodule S' : B.M.Sub (ι ⊕ κ)) = deg S + deg S'
  reindex : ∀ {ι κ} [Fintype ι] [Fintype κ] (e : ι ≃ κ) (S : B.M.Sub ι), B.sub_module_closure_inductive S →
    deg (S.map (equivalence_permutation_matrix F e) : B.M.Sub κ) = deg S
  act : ∀ g {ι} [Fintype ι] (S : B.M.Sub ι), B.sub_module_closure_inductive S → deg ((B.act.hom g).app ι S) = deg S
  g_S_bound : ∀ {ι κ} [Fintype ι] [Fintype κ] (g : Matrix κ ι ℤ) (S : B.M.Sub ι), B.sub_module_closure_inductive S → Function.Injective g.mulVec →
    deg S + B.delta_i g S - finite_strict_complete_distance.theta_log_map S * Real.log (matrix_max_abs_entry g) - row_support_log_sum g ≤ deg (S.map (matrix_map_int_to_ring F g) : B.M.Sub κ)
  cut : ∀ {ι κ} [Fintype ι] [Fintype κ] (S : B.M.Sub (ι ⊕ κ)), B.sub_module_closure_inductive S →
    deg S + B.delta_i (left_inclusion_matrix ι κ) S - Fintype.card (ι ⊕ κ) * Real.log 2 ≤
      deg (S.preimage_2 (matrix_map_int_to_ring F (right_inclusion_matrix ι κ)) : B.M.Sub κ) + deg (S.map (matrix_map_int_to_ring F (left_inclusion_matrix ι κ)) : B.M.Sub ι)
  h_injective_mul_vec : ∀ {ι} [Fintype ι] (g : Matrix ι ι (𝓞 F)) (S : B.M.Sub ι) (c : ℝ), B.sub_module_closure_inductive S → Function.Injective g.mulVec →
    (∀ k i, log_house (g k i) ≤ c) →
    deg S - Fintype.card ι * (c + degree_dependent_constant F + Real.log (1 + Fintype.card ι)) ≤ deg (S.map (quotient_alg_hom_cyclotomic_quotient_ring_construction g) : B.M.Sub ι)
  deg_ext_eq_deg : ∀ U, A.sub_module_closure_inductive U → deg (B.ext U) = d.deg U

def degree_function_existence : Prop := ∀ (A : matroid_structure_entropy_decomposition_determinant_3) (d : entropy_structure A) (F : Type) [Field F] [NumberField F], frobenius_compatible A →
  ∃ B : structure_tate_data A F, Nonempty (degree_function_axioms d B)

end bounded_height_framework.algebraic_number_theory_minkowski
