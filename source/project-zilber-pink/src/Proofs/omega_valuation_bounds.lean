module
public import Proofs.matrix_subobject_actions

@[expose] public section

noncomputable section
open scoped BigOperators ENNReal
namespace additive_combinatorics_sieve.Field
open entropy_decomposition_determinant

variable {O : Type} [CommRing O] {D : Type} [Fintype D] (T : ring_like_structure_on_relation) (ω : Module.Basis D ℤ O)
  {κ κ' : Type} [Fintype κ] [Fintype κ'] [DecidableEq κ] [DecidableEq κ']

omit [Fintype D] in
theorem map_additive_field_valuation_galois {ι μ : Type} (t s : Matrix μ ι O) : at_4 ω (t + s) = at_4 ω t + at_4 ω s := by
  ext p q
  simp [at_4, add_mul]

omit [Fintype D] in
theorem map_int_smul {ι μ : Type} (m : ℤ) (t : Matrix μ ι O) :
    at_4 ω ((m : O) • t) = m • at_4 ω t := by
  ext p q
  simp only [at_4, Matrix.smul_apply, smul_eq_mul, mul_assoc]
  rw [← zsmul_eq_mul, map_zsmul]
  rfl

theorem map_add_le_sup_field_valuation_galois {R : Type} [CommRing R] {M : matroid_structure_entropy_decomposition_determinant_4 R} {ι μ : Type} [Fintype ι] [Fintype μ]
    (t s : Matrix μ ι R) (S : M.Sub ι) : S.map (t + s) ≤ S.map t ⊔ S.map s := by
  rw [matroid_structure_entropy_decomposition_determinant_4.Sub.le_iff_forall_b_le, matroid_structure_entropy_decomposition_determinant_4.Sub.submodule_sup_carrier, matroid_structure_entropy_decomposition_determinant_4.Sub.sub_map_coe, matroid_structure_entropy_decomposition_determinant_4.Sub.sub_map_coe, matroid_structure_entropy_decomposition_determinant_4.Sub.sub_map_coe]
  rintro y ⟨x, hx, rfl⟩
  rw [matrix_to_linear_map_add, LinearMap.add_apply]
  exact Submodule.add_mem_sup (Submodule.mem_map_of_mem hx) (Submodule.mem_map_of_mem hx)

theorem map_le_pow_of_le_pow {R : Type} [CommRing R] {M : matroid_structure_entropy_decomposition_determinant_4 R} {ι μ : Type} [Fintype ι] [Fintype μ]
    (g : Matrix μ ι R) {U : M.Sub Unit} {S : M.Sub ι} (h : S ≤ U.pow ι) : S.map g ≤ U.pow μ := by
  rw [matroid_structure_entropy_decomposition_determinant_4.Sub.le_iff_forall_b_le] at h ⊢
  rw [matroid_structure_entropy_decomposition_determinant_4.Sub.sub_map_coe]
  rintro y ⟨x, hx, rfl⟩
  have hx' := matroid_structure_entropy_decomposition_determinant_4.Sub.mem_sub_pow.1 (h hx)
  refine matroid_structure_entropy_decomposition_determinant_4.Sub.mem_sub_pow.2 fun k => ?_
  have hsum : (fun _ : Unit => multiplicative_action_instance M.W g x k) = ∑ i, g k i • (fun _ : Unit => x i) := by
    funext u
    simp [mulVec_apply_x, Finset.sum_apply]
  rw [hsum]
  exact Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ (hx' i)

theorem val_le_val_of_pow (a : O) : scalar_matrix_subobject_map T ω a (T.o.pow (κ × D)) ≤ T.o.pow (κ × D) :=
  map_le_pow_of_le_pow _ le_rfl

theorem val_mem_centralizer (a : O) : scalar_matrix_subobject_map T ω a (T.o.pow (κ × D)) ∈ T.C (κ × D) :=
  T.map_preserves _ _ ring_like_structure_on_relation.pow_in_class

theorem val_add_prime_pow_bound {P : Nat.Primes} (hT : T.scalar_map_padic_val_property P) (N : ℕ) (a c : O) :
    scalar_matrix_subobject_map T ω (a + (((P : ℕ) : ℤ) ^ N : ℤ) * c) (T.o.pow (κ × D)) ≤
      scalar_matrix_subobject_map T ω a (T.o.pow (κ × D)) ⊔ T.nat_poly_bound_growth_bound_predicates (N : ℝ) (T.o.pow (κ × D)) := by
  classical
  have hsum : scalar_matrix_subobject_map T ω (a + (((P : ℕ) : ℤ) ^ N : ℤ) * c) (T.o.pow (κ × D)) ≤
      scalar_matrix_subobject_map T ω a (T.o.pow (κ × D)) ⊔ scalar_matrix_subobject_map T ω ((((P : ℕ) : ℤ) ^ N : ℤ) * c) (T.o.pow (κ × D)) := by
    unfold scalar_matrix_subobject_map subobject_map_matrix
    rw [add_smul, map_additive_field_valuation_galois]
    exact map_add_le_sup_field_valuation_galois _ _ _
  refine hsum.trans (sup_le_sup_left ?_ _)
  have hm : ((P : ℕ) : ℤ) ^ N ≠ 0 := pow_ne_zero _ (by exact_mod_cast P.2.ne_zero)
  have h_matrix_def : scalar_matrix_subobject_map T ω ((((P : ℕ) : ℤ) ^ N : ℤ) * c) (T.o.pow (κ × D)) =
      matroid_structure_entropy_decomposition_determinant_4.Sub.map ((((P : ℕ) : ℤ) ^ N) • (1 : Matrix (κ × D) (κ × D) ℤ)) (scalar_matrix_subobject_map T ω c (T.o.pow (κ × D))) := by
    unfold scalar_matrix_subobject_map subobject_map_matrix
    rw [matroid_structure_entropy_decomposition_determinant_4.Sub.sub_map_map_comp, mul_smul, map_int_smul, Matrix.smul_mul, Matrix.one_mul]
  have complex_sign_to_zmod2 : padicValInt P (((P : ℕ) : ℤ) ^ N) = N := by
    have : Fact (P : ℕ).Prime := ⟨P.2⟩
    simp [padicValInt, Int.natAbs_pow]
  rw [h_matrix_def, hT _ (val_mem_centralizer T ω c) _ hm, complex_sign_to_zmod2]
  exact (ring_like_structure_on_relation.strict_mono_iff _ (val_mem_centralizer T ω c) ring_like_structure_on_relation.pow_in_class).2 (val_le_val_of_pow T ω c)

theorem exists_stable_valuation {P : Nat.Primes} (hT : T.scalar_map_padic_val_property P) {ε : ℕ → O} (hε : telescoping_sequence P ε) :
    ∃ U ∈ T.C (κ × D), ∀ N : ℕ, U ⊔ T.nat_poly_bound_growth_bound_predicates (N : ℝ) (T.o.pow (κ × D)) =
      scalar_matrix_subobject_map T ω (ε N) (T.o.pow (κ × D)) ⊔ T.nat_poly_bound_growth_bound_predicates (N : ℝ) (T.o.pow (κ × D)) := by
  set o := T.o.pow (κ × D) with ho
  have reduce_polynomial_identity_to_S : ∀ N : ℕ, scalar_matrix_subobject_map T ω (ε (N + 1)) o ⊔ T.nat_poly_bound_growth_bound_predicates (N : ℝ) o = scalar_matrix_subobject_map T ω (ε N) o ⊔ T.nat_poly_bound_growth_bound_predicates (N : ℝ) o := by
    intro N
    obtain ⟨c, hc⟩ := Ideal.mem_span_singleton'.1 (hε N).2
    have h1 : ε (N + 1) = ε N + (((P : ℕ) : ℤ) ^ N : ℤ) * c := by
      push_cast; rw [mul_comm, hc]; ring
    have h2 : ε N = ε (N + 1) + (((P : ℕ) : ℤ) ^ N : ℤ) * (-c) := by
      push_cast; rw [mul_neg, mul_comm, hc]; ring
    apply le_antisymm
    · exact sup_le (h1 ▸ val_add_prime_pow_bound T ω hT N _ _) le_sup_right
    · refine sup_le ?_ le_sup_right
      rw [h2]
      exact val_add_prime_pow_bound T ω hT N _ _
  obtain ⟨U, hU, hlim⟩ := T.limit (fun N : ℕ => scalar_matrix_subobject_map T ω (ε N) o ⊔ T.nat_poly_bound_growth_bound_predicates (N : ℝ) o)
    (fun N => T.sup_power_mem _ _ (val_mem_centralizer T ω (ε N)))
    (fun N => by
      have hle : T.nat_poly_bound_growth_bound_predicates ((N + 1 : ℕ) : ℝ) o ≤ T.nat_poly_bound_growth_bound_predicates (N : ℝ) o :=
        ring_like_structure_on_relation.antitone_in_time (by push_cast; linarith) ring_like_structure_on_relation.pow_in_class
      show _ = scalar_matrix_subobject_map T ω (ε (N + 1)) o ⊔ T.nat_poly_bound_growth_bound_predicates ((N + 1 : ℕ) : ℝ) o ⊔ T.nat_poly_bound_growth_bound_predicates (N : ℝ) o
      rw [sup_assoc, sup_eq_right.2 hle, reduce_polynomial_identity_to_S])
  exact ⟨U, hU, hlim⟩

theorem exists_convergent_subsequence {P : Nat.Primes} (hT : T.scalar_map_padic_val_property P) {ε : ℕ → O} (hε : telescoping_sequence P ε) :
    ∃ u, coherent_subobject_family T ω ε u := by
  refine ⟨fun κ _ => Classical.choose
    (@exists_stable_valuation O _ D _ T ω κ _ (Classical.decEq κ) P hT ε hε), ?_⟩
  intro κ _ inst
  have exists_integer_valued_element_sharing_kernel := Classical.choose_spec (@exists_stable_valuation O _ D _ T ω κ _ (Classical.decEq κ) P hT ε hε)
  obtain rfl : inst = Classical.decEq κ := Subsingleton.elim _ _
  exact ⟨exists_integer_valued_element_sharing_kernel.1, exists_integer_valued_element_sharing_kernel.2⟩

end additive_combinatorics_sieve.Field
