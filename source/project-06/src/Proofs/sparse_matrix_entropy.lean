import Proofs.lipschitz_encoding_bound
import Proofs.teichmuller_diagonal_matrix

open Filter
open scoped NNReal BigOperators
noncomputable section
namespace bounded_height_framework.algebraic_number_theory_minkowski.full_conditions_bundle.pair_nonvanishing_indexed_family
open entropy_decomposition_determinant entropy_decomposition_determinant.measure_minkowski_constructions normed_smul_metric_space bounded_height_framework.algebraic_number_theory_minkowski
open entropy_decomposition_determinant.module_map_teichmuller (sub_equiv_mapped_inductive witt_congruence_pair map_field_element)

namespace sparse_matrix_entropy_witt_vector

variable {p : ℕ} [Fact p.Prime]

theorem unit_scalar_preserves_distance_sparse_matrix_entropy_witt_vector {L : Type*} [valued_complete_lattice L] (e : entropy_decomposition_determinant.module_map_teichmuller.val_preserving_equiv_subgroup L) (x y : step_function_structure_entropy_decomposition_determinant L) :
    dist (e • x) (e • y) = dist x y :=
  step_function_structure_entropy_decomposition_determinant.norm_preserving_implies_dist_preserving _ _ _ (entropy_decomposition_determinant.module_map_teichmuller.val_preserving_equiv_subgroup.smul_distance_invariant e x y)

def integer_sign_vector {A B : Type} [DecidableEq A] [DecidableEq B] (b : B) (l : A) (d : ℤ) : Matrix Unit (A ⊕ B) ℤ :=
  Matrix.of fun _ x => (Pi.single (Sum.inr b) 1 : A ⊕ B → ℤ) x + d * (Pi.single (Sum.inl l) 1 : A ⊕ B → ℤ) x

theorem sparse_matrix_dot_product {A B : Type} [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B] {q : ℕ} (b : B) (l : A) (d : ℤ)
    (Y : A ⊕ B → ZMod q) (u : Unit) :
    ∑ x, ((integer_sign_vector b l d u x : ℤ) : ZMod q) * Y x = Y (Sum.inr b) + d * Y (Sum.inl l) := by
  simp [integer_sign_vector, add_mul, Finset.sum_add_distrib, Pi.single_apply]

theorem local_function_linear_combination {A B : Type} [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B] {q : ℕ} [NeZero q]
    {Y : A ⊕ B → product_finite_type → ZMod q} (hY : uniform_random_variable fun ω α => Y α ω) (b : B) (l : A) (d : ℤ) :
    uniform_random_variable fun ω => Y (Sum.inr b) ω + d * Y (Sum.inl l) ω := by
  let f : (A ⊕ B → ZMod q) →+ ZMod q :=
    { toFun := fun g => g (Sum.inr b) + d * g (Sum.inl l), map_zero' := by simp,
      map_add' := fun _ _ => by simp only [Pi.add_apply]; ring }
  have hf : Function.Surjective f := fun x => ⟨Pi.single (Sum.inr b) x, by simp [f]⟩
  exact hY.comp (probabilistic_independence_bounds.surj_hom_preserves_independence f hf)

theorem local_function_unit_trivial {q : ℕ} [NeZero q] {E : product_finite_type → ZMod q} (hE : uniform_random_variable E) : uniform_random_variable fun ω (_ : Unit) => E ω := by
  let f : ZMod q →+ (Unit → ZMod q) :=
    { toFun := fun x _ => x, map_zero' := rfl, map_add' := fun _ _ => rfl }
  have hf : Function.Surjective f := fun g => ⟨g (), funext fun _ => rfl⟩
  exact hE.comp (probabilistic_independence_bounds.surj_hom_preserves_independence f hf)

theorem nonzero_constant_coefficient_implies_unit {C : Type} (w : Matrix Unit C (witt_vector_over_Zp p)) (x : C) (h : (w () x).coeff 0 ≠ 0) : matrix_submodule_retraction w := by
  refine linearIndependent_unique_iff.2 fun e => h ?_
  exact congrFun e x

theorem rule_compatibility_sparse_matrix {W : probabilistic_independence_bounds.alg_closure_zmod_p_probabilistic_independence_bounds p} [NeZero p] {n : ℕ} {ζ : greedy_basis_inductive W n} {ξ : encoding_function_type W n} {κ : ℝ}
    (rule : encoding_properties ζ ξ κ) {A B : Type} [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B]
    {Y : A ⊕ B → product_finite_type → ZMod (p ^ n)} (hY : uniform_random_variable fun ω α => Y α ω) (b : B) (l : A) (d : ℤ) (a : Unit × Fin n → ℝ≥0) :
    ξ Y ((integer_sign_vector b l d).map (Int.cast : ℤ → witt_vector_over_Zp p)) a =
      ζ (fun _ : Unit => fun ω => Y (Sum.inr b) ω + d * Y (Sum.inl l) ω) a := by
  have hU := local_function_unit_trivial (local_function_linear_combination hY b l d)
  have e : (fun (u : Unit) ω => ∑ x, ((integer_sign_vector b l d u x : ℤ) : ZMod (p ^ n)) * Y x ω) =
      fun _ ω => Y (Sum.inr b) ω + d * Y (Sum.inl l) ω :=
    funext fun u => funext fun ω => sparse_matrix_dot_product b l d (fun x => Y x ω) u
  have pull := rule.pull Y (integer_sign_vector b l d) (1 : Matrix Unit Unit (witt_vector_over_Zp p)) a hY
    (by simpa only [sparse_matrix_dot_product] using hU)
    (nonzero_constant_coefficient_implies_unit _ () (by simp))
  rw [e, Matrix.one_mul, rule.base _ a hU] at pull
  exact pull.symm

theorem entropy_inequality_linear_combination {q : ℕ} {U X X' : product_finite_type → ZMod q} (hX : probabilistic_independence_bounds.Loc X) (hX' : probabilistic_independence_bounds.Loc X') (d : ℤ) :
    probabilistic_independence_bounds.H (fun ω => (U ω + d * X ω) - (U ω + d * X' ω)) ≤ probabilistic_independence_bounds.H fun ω => X ω - X' ω := by
  have e : (fun ω => (U ω + d * X ω) - (U ω + d * X' ω)) = fun ω => (d : ZMod q) * (X ω - X' ω) :=
    funext fun ω => by ring
  rw [e]
  exact probabilistic_independence_bounds.entropy_monotone_deterministic_map ((hX.shifted_pair hX').pair_is_dependent fun ω ω' h => congrArg (fun x => x.1 - x.2) h)
    fun ω ω' h => congrArg (fun x => (d : ZMod q) * x) h

theorem distance_bound_via_entropy {W : probabilistic_independence_bounds.alg_closure_zmod_p_probabilistic_independence_bounds p} [NeZero p] {n : ℕ} {ζ : greedy_basis_inductive W n} {ξ : encoding_function_type W n} {κ κ₁ : ℝ}
    {l : ℝ≥0} (rule : encoding_properties ζ ξ κ) (hz : minkowski_functional_axioms ζ κ κ₁ l) {A B : Type} [Fintype A] [DecidableEq A] [Fintype B]
    [DecidableEq B] {Z Z' : A → product_finite_type → ZMod (p ^ n)} {V : B → product_finite_type → ZMod (p ^ n)}
    (hY : uniform_random_variable fun ω α => Sum.elim Z V α ω) (hY' : uniform_random_variable fun ω α => Sum.elim Z' V α ω) (b : B) (k : A) (d : ℤ)
    (j : Fin n) :
    dist (ξ (Sum.elim Z V) ((integer_sign_vector b k d).map (Int.cast : ℤ → witt_vector_over_Zp p)) (Pi.single ((), j) 1))
        (ξ (Sum.elim Z' V) ((integer_sign_vector b k d).map (Int.cast : ℤ → witt_vector_over_Zp p)) (Pi.single ((), j) 1)) ≤
      4 * l * √(probabilistic_independence_bounds.H fun ω => Z k ω - Z' k ω) := by
  rw [rule_compatibility_sparse_matrix rule hY, rule_compatibility_sparse_matrix rule hY']
  refine (hz.mod _ _ _ (local_function_linear_combination hY b k d) (local_function_linear_combination hY' b k d)).trans ?_
  have morphism_evaluation_at_points : probabilistic_independence_bounds.Loc fun ω => Z k ω := hY.1.pair_is_dependent fun ω ω' e => congrFun e (Sum.inl k)
  have hZ' : probabilistic_independence_bounds.Loc fun ω => Z' k ω := hY'.1.pair_is_dependent fun ω ω' e => congrFun e (Sum.inl k)
  have hH := entropy_inequality_linear_combination (U := V b) morphism_evaluation_at_points hZ' d
  have hs : ∑ i, (Pi.single ((), j) 1 : Unit × Fin n → ℝ≥0) ((), i) = 1 := by simp [Pi.single_apply]
  simp only [Sum.elim_inr, Sum.elim_inl, hs, NNReal.coe_one, mul_one]
  exact mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hH) (by positivity)

theorem zero_coefficient_indicator_equals_sparse_sign_vector {A B : Type} [DecidableEq A] [DecidableEq B] (b : B) (k : A) (c : ℕ) :
    teichmuller_matrix b k c (0 : probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) = (integer_sign_vector b k 0).map (Int.cast : ℤ → witt_vector_over_Zp p) := by
  ext u x
  rcases x with x | x <;> simp [teichmuller_matrix, integer_sign_vector, Pi.single_apply]

theorem witt_vector_frobenius_inr {A B : Type} [DecidableEq A] [DecidableEq B] (b : B) (k : A) (c : ℕ)
    (t : (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p)ˣ) :
    teichmuller_column_update_algebraic_number_theory_minkowski_2 (Sum.inr b) t (teichmuller_matrix b k c (t : probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p)) = Matrix.of fun u x =>
      WittVector.teichmuller p (t : probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) * (integer_sign_vector b k ((p : ℤ) ^ c)).map (Int.cast : ℤ → witt_vector_over_Zp p) u x := by
  ext u x
  rcases x with x | x <;> simp [teichmuller_matrix, integer_sign_vector, teichmuller_column_update_algebraic_number_theory_minkowski_2, Pi.single_apply] <;> split_ifs <;> simp [mul_comm]

end sparse_matrix_entropy_witt_vector

open sparse_matrix_entropy_witt_vector preserves_diagonal_teichmuller in
theorem witt_vector_frobenius_inr_corollary : sparse_matrix_entropy_witt_vector := by
  intro h_intro_11 p _ _ W n ζ ξ κ _ _ _ _ rule κ₁ l hz A B _ _ _ _ Z Z' V hY hY' h_g_d_c b k c t j
  by_cases ht : t = 0
  · subst ht
    rw [zero_coefficient_indicator_equals_sparse_sign_vector]
    exact distance_bound_via_entropy rule hz hY hY' b k 0 j
  set unit_type_decidable : (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p)ˣ := Units.mk0 t ht
  set r := (integer_sign_vector b k ((p : ℤ) ^ c)).map (Int.cast : ℤ → witt_vector_over_Zp p)
  set a : Unit × Fin n → ℝ≥0 := Pi.single ((), j) 1
  obtain ⟨N, hN, hN'⟩ := h_g_d_c b
  have h_extra_27 : matrix_submodule_retraction (teichmuller_matrix b k c t) := nonzero_constant_coefficient_implies_unit _ (Sum.inr b) (by simp [teichmuller_matrix])
  have height_bound_bilinear : matrix_submodule_retraction r := nonzero_constant_coefficient_implies_unit _ (Sum.inr b) (by simp [r, integer_sign_vector])
  have hu : ∀ _ : Unit, IsUnit (WittVector.teichmuller p t) := fun _ => unit_type_decidable.isUnit.map (WittVector.teichmuller p)
  have scale : ∀ {Y : A ⊕ B → product_finite_type → ZMod (p ^ n)}, (uniform_random_variable fun ω α => Y α ω) →
      ξ Y (teichmuller_column_update_algebraic_number_theory_minkowski_2 (Sum.inr b) unit_type_decidable (teichmuller_matrix b k c t)) a = ξ Y r a := fun hY => by
    rw [show t = (unit_type_decidable : probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) from rfl, witt_vector_frobenius_inr]
    exact rule.unit _ _ _ _ hY height_bound_bilinear hu
  set T := fun D => entropy_decomposition_determinant.module_map_teichmuller.units_to_order_iso (N.tor p D (inverse_iterate_frobenius_units_algebraic_number_theory_minkowski_2 D unit_type_decidable))
  have eventual_property_implies_finite_dim_extension : ∀ {Y : A ⊕ B → product_finite_type → ZMod (p ^ n)}, (uniform_random_variable fun ω α => Y α ω) →
      norm_compatibility_condition ζ ξ Y (Sum.inr b) N →
        ∃ e : ℝ, ∀ᶠ D in atTop, witt_congruence_pair (T D • ξ Y (teichmuller_matrix b k c t) a) (ξ Y r a) (e / (p : ℝ) ^ D) :=
    fun hY hN => by
      rw [← scale hY]
      exact hN.2 (teichmuller_matrix b k c t) a unit_type_decidable h_extra_27
  obtain ⟨c₁, h₁⟩ := eventual_property_implies_finite_dim_extension hY hN
  obtain ⟨c₂, h₂⟩ := eventual_property_implies_finite_dim_extension hY' hN'
  have h_dist_bound_8 : ∀ (y y' : W.M.F) (e : ℝ), 0 ≤ e → witt_congruence_pair y y' e → dist y y' ≤ e :=
    fun y y' e he h => (h_intro_11 p W.M fun _ => y).2.2 y y' e W.mass he h
  refine le_of_forall_pos_le_add fun ε hε => ?_
  obtain ⟨D, obtain_extra, d_bound, h_cardinality_bound, closure_bound_2⟩ := (h₁.and (h₂.and ((pow_decay_eventually_small (p := p) c₁ (half_pos hε)).and
    (pow_decay_eventually_small (p := p) c₂ (half_pos hε))))).exists
  have d₁ := h_dist_bound_8 _ _ _ (half_pos hε).le (obtain_extra.mono h_cardinality_bound)
  have d₂ := h_dist_bound_8 _ _ _ (half_pos hε).le (d_bound.mono closure_bound_2)
  have bound := distance_bound_via_entropy rule hz hY hY' b k ((p : ℤ) ^ c) j
  rw [← unit_scalar_preserves_distance_sparse_matrix_entropy_witt_vector (T D)]
  rw [dist_comm] at d₂
  linarith [dist_triangle4 (T D • ξ (Sum.elim Z V) (teichmuller_matrix b k c t) a) (ξ (Sum.elim Z V) r a) (ξ (Sum.elim Z' V) r a)
    (T D • ξ (Sum.elim Z' V) (teichmuller_matrix b k c t) a)]

end bounded_height_framework.algebraic_number_theory_minkowski.full_conditions_bundle.pair_nonvanishing_indexed_family
