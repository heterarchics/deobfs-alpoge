module

public import Proofs.diophantine_approximation_stability
public import Proofs.diophantine_approximation_data
public import Proofs.option_finset_decomposition
public import Proofs.independence_option_split
public import Proofs.probabilistic_independence_bounds_4

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace spectral_character_approximation.main_structure_spectral_character_approximation.index_cast_equidistribution
open entropy_decomposition_determinant entropy_decomposition_determinant.probabilistic_independence_bounds normed_smul_metric_space katet_metric_space additive_combinatorics_sieve additive_combinatorics_sieve.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

def cast_family_by_index_equality {D : Type} {n n' : ℕ} (h : n = n') (X : product_finite_type → vec_mod_q D n) : product_finite_type → vec_mod_q D n' :=
  fun ω => cast (congrArg (vec_mod_q D) h) (X ω)

theorem operator_respects_index_cast (E : main_structure_spectral_character_approximation L) {n n' : ℕ} [NeZero n] [NeZero n'] (h : n = n') (a : bounded_measurable_function L)
    (X : product_finite_type → vec_mod_q E.w.D n) : E.ℛ.sieve_map_definition a n X = E.ℛ.sieve_map_definition a n' (cast_family_by_index_equality h X) := by
  subst h
  rfl

theorem section_respects_index_cast (E : main_structure_spectral_character_approximation L) {n n' : ℕ} (h : n = n') (X : product_finite_type → vec_mod_q E.w.D n) :
    E.S.field_access X = E.S.field_access (cast_family_by_index_equality h X) := by
  subst h
  rfl

theorem bilinear_op_commutes_with_cast (E : main_structure_spectral_character_approximation L) {n n' k k' : ℕ} (h : n = n') (h' : k = k') (X : product_finite_type → vec_mod_q E.w.D n)
    (Y : product_finite_type → vec_mod_q E.w.D k) : E.add_mod_q (cast_family_by_index_equality h X) (cast_family_by_index_equality h' Y) = cast_family_by_index_equality h (E.add_mod_q X Y) := by
  subst h
  subst h'
  rfl

theorem bilinear_via_tensor_identity (E : main_structure_spectral_character_approximation L) {q q' : ℕ} (X : product_finite_type → vec_mod_q E.w.D q) (Y : product_finite_type → vec_mod_q E.w.D q') :
    E.w.elementary_row_map 1 X (fun o => (1 : 𝓞 L) * E.w.twisted_module_map 1 Y o) = E.add_mod_q X Y := by
  funext o j
  simp only [additive_combinatorics_sieve.Field.field_galois_approximation.main_construction_data_additive_combinatorics_sieve.elementary_row_map, additive_combinatorics_sieve.Field.field_galois_approximation.main_construction_data_additive_combinatorics_sieve.twisted_module_map, main_structure_spectral_character_approximation.add_mod_q, add_basis_repr_to_zmod, basis_repr_to_zmod, additive_combinatorics_sieve.Field.lift_vec_to_O, one_mul,
    Pi.add_apply]
  congr 1
  rw [Module.Basis.repr_sum_self]
  simp

def lift_to_sum_zmod {ι : Type} [DecidableEq ι] {x y : ι} (hxy : x ≠ y) : Option (Option (subtype_ne_two_elements_diophantine_approximation_main_10 x y)) ≃ ι where
  toFun o := match o with
    | none => x
    | some none => y
    | some (some z) => z.1
  invFun i := if h : i = x then none else if h' : i = y then some none else some (some ⟨i, h, h'⟩)
  left_inv o := by
    rcases o with _ | _ | z
    · simp
    · simp [hxy.symm]
    · simp [z.2.1, z.2.2]
  right_inv i := by
    by_cases h : i = x
    · subst h
      simp
    · by_cases h' : i = y
      · subst h'
        simp [h]
      · simp [h, h']

def family_split_equiv (D : Type) {ι : Type} [DecidableEq ι] (q : ι → ℕ) {x y : ι} (hxy : x ≠ y) {n₁ n₂ : ℕ}
    (hx : q x = n₁) (hz : ∀ z, z ≠ x → q z = n₂) :
    (∀ i, vec_mod_q D (q i)) ≃ vec_mod_q D n₁ × vec_mod_q D n₂ × (subtype_ne_two_elements_diophantine_approximation_main_10 x y → vec_mod_q D n₂) where
  toFun c := (cast (congrArg (vec_mod_q D) hx) (c x), cast (congrArg (vec_mod_q D) (hz y hxy.symm)) (c y),
    fun z => cast (congrArg (vec_mod_q D) (hz z.1 z.2.1)) (c z.1))
  invFun p i := if h : i = x then cast (congrArg (vec_mod_q D) ((congrArg q h).trans hx)).symm p.1
    else if h' : i = y then cast (congrArg (vec_mod_q D) (hz i h)).symm p.2.1
    else cast (congrArg (vec_mod_q D) (hz i h)).symm (p.2.2 ⟨i, h, h'⟩)
  left_inv c := by
    funext i
    by_cases h : i = x
    · subst h
      simp
    · by_cases h' : i = y
      · subst h'
        simp [h]
      · simp [h, h']
  right_inv p := by
    obtain ⟨a, b, f⟩ := p
    refine Prod.ext ?_ (Prod.ext ?_ ?_)
    · simp
    · simp [hxy.symm]
    · funext z
      simp [z.2.1, z.2.2]

theorem split_preserves_property (E : main_structure_spectral_character_approximation L) {ι : Type} [Fintype ι] [DecidableEq ι] {x y : ι} (hxy : x ≠ y) (q : ι → ℕ)
    [∀ z, NeZero (q z)] {n₁ n₂ : ℕ} [NeZero n₁] [NeZero n₂] (X : ∀ z, product_finite_type → vec_mod_q E.w.D (q z)) (hx : q x = n₁)
    (hz : ∀ z, z ≠ x → q z = n₂) (left_kernel_of_one_minus_eps : E.family_independence X) :
    uniform_random_variable fun ω => (cast_family_by_index_equality hx (X x) ω, cast_family_by_index_equality (hz y hxy.symm) (X y) ω,
      fun z : subtype_ne_two_elements_diophantine_approximation_main_10 x y => cast_family_by_index_equality (hz z.1 z.2.1) (X z.1) ω) :=
  independent_family_measure.indep_equiv_map left_kernel_of_one_minus_eps (family_split_equiv E.w.D q hxy hx hz)

theorem independence_of_bilinear_component (E : main_structure_spectral_character_approximation L) {ν : Type} [Fintype ν] [DecidableEq ν] {n n' : ℕ} [NeZero n] [NeZero n']
    (X : product_finite_type → vec_mod_q E.w.D n) (Y : product_finite_type → vec_mod_q E.w.D n') (T : ν → product_finite_type → vec_mod_q E.w.D n')
    (h : uniform_random_variable fun ω => (X ω, Y ω, fun z => T z ω)) : uniform_random_variable fun ω => (E.add_mod_q X Y ω, Y ω, fun z => T z ω) :=
  independent_family_measure.indep_equiv_map h
    { toFun := fun p => (fun j => p.1 j + (((p.2.1 j).val : ℕ) : ZMod n), p.2.1, p.2.2)
      invFun := fun p => (fun j => p.1 j - (((p.2.1 j).val : ℕ) : ZMod n), p.2.1, p.2.2)
      left_inv := fun p => by simp
      right_inv := fun p => by simp }

theorem ultraproduct_monotone (E : main_structure_spectral_character_approximation L) {f f' : main_structure_spectral_character_approximation.quotient_valid_sections L} (h : ∀ τ j, f τ j ≤ f' τ j) (τ : L ≃ₐ[ℚ] L) (k : ℕ)
    (μ : ℝ) : E.mk_word f τ k μ ≤ E.mk_word f' τ k μ := by
  unfold main_structure_spectral_character_approximation.mk_word
  apply Finset.sum_le_sum
  intro j _
  have := h τ j
  split_ifs <;> first | exact le_rfl | positivity | (exfalso; omega)

theorem height_decomposition_two_indices (E : main_structure_spectral_character_approximation L) {ι : Type} [Fintype ι] [DecidableEq ι] {x y : ι} (hxy : x ≠ y)
    (a : ι → bounded_measurable_function L) (m : ℕ) {n₁ n₂ : ℕ} [NeZero n₁] [NeZero n₂] (q : ι → ℕ) [∀ z, NeZero (q z)]
    (X X' : ∀ z, product_finite_type → vec_mod_q E.w.D (q z)) (hx : q x = n₁) (hz : ∀ z, z ≠ x → q z = n₂) (left_kernel_of_one_minus_eps : E.family_independence X)
    (hF : ∀ z, E.parameter_size_constraints_complexity_degree_bounds m (a z) (q z)) (h_prime_ctrl : X' x = E.add_mod_q (X x) (X y)) (h_agrees_off_x : ∀ z, z ≠ x → X' z = X z) :
    E.product_construction_diophantine_approximation_main_10 a q X' = E.ℛ.sieve_map_definition (a x) n₁ (E.add_mod_q (cast_family_by_index_equality hx (X x)) (cast_family_by_index_equality (hz y hxy.symm) (X y))) ⊞₂
      E.ℛ.sieve_map_definition (a y) n₂ (cast_family_by_index_equality (hz y hxy.symm) (X y)) ⊞₂
      E.product_construction_diophantine_approximation_main_10 (fun z : subtype_ne_two_elements_diophantine_approximation_main_10 x y => a z.1) (fun _ => n₂) (fun z => cast_family_by_index_equality (hz z.1 z.2.1) (X z.1)) := by
  let U := E.add_mod_q (cast_family_by_index_equality hx (X x)) (cast_family_by_index_equality (hz y hxy.symm) (X y))
  let Y₀ := cast_family_by_index_equality (hz y hxy.symm) (X y)
  let T₀ : subtype_ne_two_elements_diophantine_approximation_main_10 x y → product_finite_type → vec_mod_q E.w.D n₂ := fun z => cast_family_by_index_equality (hz z.1 z.2.1) (X z.1)
  let a' : Option (Option (subtype_ne_two_elements_diophantine_approximation_main_10 x y)) → bounded_measurable_function L := fun o => match o with
    | none => a x
    | some none => a y
    | some (some z) => a z.1
  let qq := option_independence.option_triple_case_map (ι := subtype_ne_two_elements_diophantine_approximation_main_10 x y) n₁ n₂ n₂
  let shifted_basis_vector : ∀ o, product_finite_type → vec_mod_q E.w.D (qq o) := option_independence.option_option_case_split U Y₀ T₀
  have modular_estimates : uniform_random_variable fun ω => (U ω, Y₀ ω, fun z => T₀ z ω) := independence_of_bilinear_component E _ _ _ (split_preserves_property E hxy q X hx hz left_kernel_of_one_minus_eps)
  have hJX : E.family_independence shifted_basis_vector := option_independence.indep_preserved_under_option_option_split _ _ _ modular_estimates
  have h_good_regime : ∀ o, E.parameter_size_constraints_complexity_degree_bounds m (a' o) (qq o) := by
    intro o
    rcases o with _ | _ | z
    · show E.parameter_size_constraints_complexity_degree_bounds m (a x) n₁
      rw [← hx]
      exact hF x
    · show E.parameter_size_constraints_complexity_degree_bounds m (a y) n₂
      rw [← hz y hxy.symm]
      exact hF y
    · show E.parameter_size_constraints_complexity_degree_bounds m (a z.1) n₂
      rw [← hz z.1 z.2.1]
      exact hF z.1
  have hX' := indep_pi_iff.1 hJX
  have hxo : ∀ o, is_nonpositive_on_special_set (E.ℛ.sieve_map_definition (a' o) (qq o) (shifted_basis_vector o)) ∧ stabilizer_of_coloring (shifted_basis_vector o) (E.ℛ.sieve_map_definition (a' o) (qq o) (shifted_basis_vector o)) := by
    intro o
    have hT : chain_and_tails_property E.w E.sc E.nat_matrix_to_real E.B m (a' o) :=
      ⟨(h_good_regime o).1, (h_good_regime o).2.1, E.g, E.beta_T_bounds, E.beta_times_t_le_b_2, (h_good_regime o).2.2.2.1⟩
    exact ⟨E.ℛ.apply_satisfies (shifted_basis_vector o) hT (h_good_regime o).2.2.2.2 (hX'.1 o), E.ℛ.fix (shifted_basis_vector o) hT (h_good_regime o).2.2.2.2 (hX'.1 o)⟩
  have hD : E.w.W.IsDense := E.w.tomasking_structure.is_dense_field_ext
  obtain ⟨𝒦, cone_indep_bounds, hmem, -⟩ := exists_normed_set_containing_family hX'.2 hxo
  let e : Option (Option (subtype_ne_two_elements_diophantine_approximation_main_10 x y)) ≃ ι := lift_to_sum_zmod hxy
  have existence_special_eigenvector : ∀ o, E.ℛ.sieve_map_definition (a (e o)) (q (e o)) (X' (e o)) = E.ℛ.sieve_map_definition (a' o) (qq o) (shifted_basis_vector o) := by
    intro o
    rcases o with _ | _ | z
    · show E.ℛ.sieve_map_definition (a x) (q x) (X' x) = E.ℛ.sieve_map_definition (a x) n₁ (E.add_mod_q (cast_family_by_index_equality hx (X x)) (cast_family_by_index_equality (hz y hxy.symm) (X y)))
      rw [h_prime_ctrl, bilinear_op_commutes_with_cast]
      exact operator_respects_index_cast E hx (a x) _
    · show E.ℛ.sieve_map_definition (a y) (q y) (X' y) = E.ℛ.sieve_map_definition (a y) n₂ Y₀
      rw [h_agrees_off_x y hxy.symm]
      exact operator_respects_index_cast E _ (a y) _
    · show E.ℛ.sieve_map_definition (a z.1) (q z.1) (X' z.1) = E.ℛ.sieve_map_definition (a z.1) n₂ (T₀ z)
      rw [h_agrees_off_x z.1 z.2.1]
      exact operator_respects_index_cast E _ (a z.1) _
  calc E.product_construction_diophantine_approximation_main_10 a q X' = span_of_finset_pairwise Finset.univ (fun i => E.ℛ.sieve_map_definition (a i) (q i) (X' i)) := rfl
    _ = span_of_finset_pairwise (Finset.univ.map e.toEmbedding) (fun i => E.ℛ.sieve_map_definition (a i) (q i) (X' i)) := by
      rw [Finset.map_univ_equiv]
    _ = span_of_finset_pairwise Finset.univ (fun o => E.ℛ.sieve_map_definition (a (e o)) (q (e o)) (X' (e o))) :=
      convex_finset_sum_and_digit_independence.sum_embedding_map cone_indep_bounds e.toEmbedding (fun o _ => by
        show E.ℛ.sieve_map_definition (a (e o)) (q (e o)) (X' (e o)) ∈ 𝒦
        rw [existence_special_eigenvector o]
        exact hmem o)
    _ = span_of_finset_pairwise Finset.univ (fun o => E.ℛ.sieve_map_definition (a' o) (qq o) (shifted_basis_vector o)) := by
      congr 1
      funext o
      exact existence_special_eigenvector o
    _ = _ := option_independence.double_option_univ_decomposition cone_indep_bounds _ hmem

end spectral_character_approximation.main_structure_spectral_character_approximation.index_cast_equidistribution

end
