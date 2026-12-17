module
public import Proofs.matrix_subobject_actions
public import Proofs.basis_matrix_lift_properties

@[expose] public section

noncomputable section
open scoped BigOperators ENNReal
namespace additive_combinatorics_sieve.Field
open entropy_decomposition_determinant

variable {O : Type} [CommRing O] {D : Type} [Fintype D] (T : ring_like_structure_on_relation) (ω : Module.Basis D ℤ O)
  {κ κ' : Type} [Fintype κ] [Fintype κ'] [DecidableEq κ] [DecidableEq κ']

theorem matrix_pow_map_le {ι μ : Type} [Fintype ι] [Fintype μ] (g : Matrix μ ι ℤ) :
    (T.o.pow ι).map g ≤ T.o.pow μ := by
  rw [matroid_structure_entropy_decomposition_determinant_4.Sub.le_iff_forall_b_le]
  intro y hy
  obtain ⟨x, hx, rfl⟩ := matroid_structure_entropy_decomposition_determinant_4.Sub.mem_map_iff_exists.1 hy
  rw [matroid_structure_entropy_decomposition_determinant_4.Sub.mem_sub_pow] at hx ⊢
  intro k
  convert Submodule.sum_mem _ fun i (_ : i ∈ Finset.univ) => Submodule.smul_mem _ (g k i) (hx i) using 1
  funext v
  simp [mulVec_apply_x, Finset.sum_apply]

theorem valuation_one_is_identity_field_valuation_galois_3 (S : T.Sub (κ × D)) : scalar_matrix_subobject_map T ω 1 S = S := by
  classical
  show matroid_structure_entropy_decomposition_determinant_4.Sub.map _ _ = _
  rw [one_smul, map_preserves_identity_field_valuation_galois, matroid_structure_entropy_decomposition_determinant_4.Sub.map_one_eq_self]

theorem map_sum_le_sup {R : Type} [CommRing R] {M : matroid_structure_entropy_decomposition_determinant_4 R} {ι μ : Type} [Fintype ι] [Fintype μ]
    (s t : Matrix μ ι R) (A : M.Sub ι) : A.map (s + t) ≤ A.map s ⊔ A.map t := by
  rw [matroid_structure_entropy_decomposition_determinant_4.Sub.le_iff_forall_b_le, matroid_structure_entropy_decomposition_determinant_4.Sub.submodule_sup_carrier]
  intro y hy
  obtain ⟨x, hx, rfl⟩ := matroid_structure_entropy_decomposition_determinant_4.Sub.mem_map_iff_exists.1 hy
  rw [matrix_vec_mul_add]
  exact Submodule.add_mem_sup (matroid_structure_entropy_decomposition_determinant_4.Sub.mem_map_iff_exists.2 ⟨x, hx, rfl⟩) (matroid_structure_entropy_decomposition_determinant_4.Sub.mem_map_iff_exists.2 ⟨x, hx, rfl⟩)

theorem valuation_sum_le_sup_field_valuation_galois (a b : O) (S : T.Sub (κ × D)) :
    scalar_matrix_subobject_map T ω (a + b) S ≤ scalar_matrix_subobject_map T ω a S ⊔ scalar_matrix_subobject_map T ω b S := by
  classical
  show matroid_structure_entropy_decomposition_determinant_4.Sub.map _ _ ≤ matroid_structure_entropy_decomposition_determinant_4.Sub.map _ _ ⊔ matroid_structure_entropy_decomposition_determinant_4.Sub.map _ _
  rw [add_smul, map_additive_on_matrix_sum]
  exact map_sum_le_sup _ _ S

theorem valuation_mul_composition_field_valuation_galois_3 (a b : O) (S : T.Sub (κ × D)) :
    scalar_matrix_subobject_map T ω a (scalar_matrix_subobject_map T ω b S) = scalar_matrix_subobject_map T ω (a * b) S := by
  classical
  show matroid_structure_entropy_decomposition_determinant_4.Sub.map _ (matroid_structure_entropy_decomposition_determinant_4.Sub.map _ _) = matroid_structure_entropy_decomposition_determinant_4.Sub.map _ _
  rw [matroid_structure_entropy_decomposition_determinant_4.Sub.sub_map_map_comp, ← map_multiplicative_on_matrix_product]
  congr 2
  rw [Matrix.smul_mul, Matrix.mul_smul, Matrix.one_mul, smul_smul]

omit [Fintype κ] in
theorem valuation_integer_scalar_identity [DecidableEq D] (q : ℤ) :
    at_4 ω ((q : O) • (1 : Matrix κ κ O)) = q • (1 : Matrix (κ × D) (κ × D) ℤ) := by
  have h : ((q : O) • (1 : Matrix κ κ O)) = q • (1 : Matrix κ κ O) := Int.cast_smul_eq_zsmul O q 1
  rw [h, ← map_preserves_identity_field_valuation_galois ω]
  exact map_zsmul (AddMonoidHom.mk' (at_4 ω (ι := κ) (κ := κ)) (map_additive_on_matrix_sum ω)) q 1

theorem valuation_le_scaled_lattice (a : O) (r : ℝ) :
    scalar_matrix_subobject_map T ω a (T.nat_poly_bound_growth_bound_predicates r (T.o.pow (κ × D))) ≤ T.nat_poly_bound_growth_bound_predicates r (T.o.pow (κ × D)) := by
  have h_valuation_eq : T.o.pow (κ × D) ∈ T.C (κ × D) := ring_like_structure_on_relation.pow_in_class
  show matroid_structure_entropy_decomposition_determinant_4.Sub.map _ _ ≤ _
  rw [← ring_like_structure_on_relation.phi_map_matrix_commutes r _ h_valuation_eq]
  exact (ring_like_structure_on_relation.strict_mono_iff r (T.map_preserves _ _ h_valuation_eq) h_valuation_eq).2 (matrix_pow_map_le T _)

theorem valuation_ideal_power_bound_field_valuation_galois_3 {p : ℕ} (hp : p.Prime) (hT : T.scalar_map_padic_val_property p) (N : ℕ) {c : O}
    (hc : c ∈ Ideal.span {((p : ℕ) : O) ^ N}) :
    scalar_matrix_subobject_map T ω c (T.o.pow (κ × D)) ≤ T.nat_poly_bound_growth_bound_predicates (N : ℝ) (T.o.pow (κ × D)) := by
  classical
  obtain ⟨d, rfl⟩ := Ideal.mem_span_singleton'.1 hc
  have h_valuation_eq : T.o.pow (κ × D) ∈ T.C (κ × D) := ring_like_structure_on_relation.pow_in_class
  have h_bound_53 : scalar_matrix_subobject_map T ω d (T.o.pow (κ × D)) ∈ T.C (κ × D) := T.map_preserves _ _ h_valuation_eq
  have hq : ((p : ℤ) ^ N) ≠ 0 := pow_ne_zero _ (by exact_mod_cast hp.ne_zero)
  have key := hT _ h_bound_53 _ hq
  have boolean_component_weight : padicValInt p ((p : ℤ) ^ N) = N := by
    have : Fact p.Prime := ⟨hp⟩
    have h2 : padicValInt p ((p : ℤ) ^ N) = padicValNat p (p ^ N) := by
      simp [padicValInt, Int.natAbs_pow]
    rw [h2, padicValNat.prime_pow]
  have hP : ((p : ℕ) : O) ^ N = (((p : ℤ) ^ N : ℤ) : O) := by push_cast; rfl
  have e1 : scalar_matrix_subobject_map T ω (((p : ℤ) ^ N : ℤ) : O) (scalar_matrix_subobject_map T ω d (T.o.pow (κ × D))) =
      T.nat_poly_bound_growth_bound_predicates (N : ℝ) (scalar_matrix_subobject_map T ω d (T.o.pow (κ × D))) := by
    show matroid_structure_entropy_decomposition_determinant_4.Sub.map _ _ = _
    rw [valuation_integer_scalar_identity, key, boolean_component_weight]
  rw [mul_comm, ← valuation_mul_composition_field_valuation_galois_3, hP, e1]
  exact (ring_like_structure_on_relation.strict_mono_iff _ h_bound_53 h_valuation_eq).2 (matrix_pow_map_le T _)

theorem valuation_product_ideal_bound {P : Nat.Primes} (hT : T.scalar_map_padic_val_property P) (N : ℕ) {a b : O}
    (hab : a * b ∈ Ideal.span {((P : ℕ) : O) ^ N}) :
    scalar_matrix_subobject_map T ω a (scalar_matrix_subobject_map T ω b (T.o.pow (κ × D)) ⊔ T.nat_poly_bound_growth_bound_predicates (N : ℝ) (T.o.pow (κ × D))) ≤
      T.nat_poly_bound_growth_bound_predicates (N : ℝ) (T.o.pow (κ × D)) := by
  have hsup : scalar_matrix_subobject_map T ω a (scalar_matrix_subobject_map T ω b (T.o.pow (κ × D)) ⊔ T.nat_poly_bound_growth_bound_predicates (N : ℝ) (T.o.pow (κ × D))) =
      scalar_matrix_subobject_map T ω a (scalar_matrix_subobject_map T ω b (T.o.pow (κ × D))) ⊔ scalar_matrix_subobject_map T ω a (T.nat_poly_bound_growth_bound_predicates (N : ℝ) (T.o.pow (κ × D))) :=
    matroid_structure_entropy_decomposition_determinant_4.Sub.l_modular_identity _ _ _
  rw [hsup, valuation_mul_composition_field_valuation_galois_3]
  exact sup_le (valuation_ideal_power_bound_field_valuation_galois_3 T ω P.prop hT N hab) (valuation_le_scaled_lattice T ω a _)

theorem field_complementary_decomposition {P : Nat.Primes} (hT : T.scalar_map_padic_val_property P) {ε : ℕ → O} (hε : telescoping_sequence P ε)
    {u u' : ∀ (κ : Type) [Fintype κ], T.Sub (κ × D)} (hu : coherent_subobject_family T ω ε u)
    (hu' : coherent_subobject_family T ω (fun N => 1 - ε N) u') :
    u κ ⊔ u' κ = T.o.pow (κ × D) ∧ u κ ⊓ u' κ = ⊥ := by
  have h_valuation_eq : T.o.pow (κ × D) ∈ T.C (κ × D) := ring_like_structure_on_relation.pow_in_class
  obtain ⟨h_cont_diff_6, huw⟩ := hu κ
  obtain ⟨hu_result, hu_witness⟩ := hu' κ
  have h_shift_degree_eq : ∀ N : ℕ, ε N * (1 - ε N) ∈ Ideal.span {((P : ℕ) : O) ^ N} := by
    intro N
    have h : ε N * (1 - ε N) = -(ε N * ε N - ε N) := by ring
    rw [h]
    exact neg_mem (hε N).1
  have h_span_mem : ∀ N : ℕ, (1 - ε N) * ε N ∈ Ideal.span {((P : ℕ) : O) ^ N} := fun N => by
    rw [mul_comm]; exact h_shift_degree_eq N
  have hwu : ∀ N : ℕ, u κ ≤ scalar_matrix_subobject_map T ω (ε N) (T.o.pow (κ × D)) ⊔ T.nat_poly_bound_growth_bound_predicates (N : ℝ) (T.o.pow (κ × D)) :=
    fun N => le_sup_left.trans (huw N).le
  have h_u_prime_prop : ∀ N : ℕ, u' κ ≤ scalar_matrix_subobject_map T ω (1 - ε N) (T.o.pow (κ × D)) ⊔ T.nat_poly_bound_growth_bound_predicates (N : ℝ) (T.o.pow (κ × D)) :=
    fun N => le_sup_left.trans (hu_witness N).le
  have h_obtained_9 : T.nat_poly_bound_growth_bound_predicates ((0 : ℕ) : ℝ) (T.o.pow (κ × D)) = T.o.pow (κ × D) := by
    rw [Nat.cast_zero]; exact ring_like_structure_on_relation.shift_zero_eq_id_shift_lift_convexity h_valuation_eq
  have w_u_le_one : u κ ≤ T.o.pow (κ × D) :=
    (hwu 0).trans (sup_le (matrix_pow_map_le T _) h_obtained_9.le)
  have h_u_bound_2 : u' κ ≤ T.o.pow (κ × D) :=
    (h_u_prime_prop 0).trans (sup_le (matrix_pow_map_le T _) h_obtained_9.le)
  have hsplit : ∀ (N : ℕ) (S : T.Sub (κ × D)),
      S ≤ scalar_matrix_subobject_map T ω (ε N) S ⊔ scalar_matrix_subobject_map T ω (1 - ε N) S := by
    intro N S
    have h1 : ε N + (1 - ε N) = 1 := by ring
    calc S = scalar_matrix_subobject_map T ω (ε N + (1 - ε N)) S := by rw [h1, valuation_one_is_identity_field_valuation_galois_3]
      _ ≤ _ := valuation_sum_le_sup_field_valuation_galois T ω _ _ S
  refine ⟨le_antisymm (sup_le w_u_le_one h_u_bound_2) ?_, ?_⟩
  · refine ring_like_structure_on_relation.le_of_shift_le h_valuation_eq ((T.C (κ × D)).supClosed h_cont_diff_6 hu_result) fun n => ?_
    show _ ≤ (u κ ⊔ u' κ) ⊔ T.nat_poly_bound_growth_bound_predicates (n : ℝ) (T.o.pow (κ × D))
    refine (hsplit n _).trans (sup_le ?_ ?_)
    · exact le_sup_left.trans ((huw n).symm.le.trans (sup_le_sup_right le_sup_left _))
    · exact le_sup_left.trans ((hu_witness n).symm.le.trans (sup_le_sup_right le_sup_right _))
  · have hXC : u κ ⊓ u' κ ∈ T.C (κ × D) := (T.C (κ × D)).infClosed h_cont_diff_6 hu_result
    refine le_antisymm (ring_like_structure_on_relation.le_of_shift_le hXC (T.bot_mem' (κ × D)) fun n => ?_) bot_le
    show _ ≤ ⊥ ⊔ T.nat_poly_bound_growth_bound_predicates (n : ℝ) (T.o.pow (κ × D))
    rw [bot_sup_eq]
    refine (hsplit n _).trans (sup_le ?_ ?_)
    · exact (matroid_structure_entropy_decomposition_determinant_4.Sub.sub_map_mono _ (inf_le_right.trans (h_u_prime_prop n))).trans
        (valuation_product_ideal_bound T ω hT n (h_shift_degree_eq n))
    · exact (matroid_structure_entropy_decomposition_determinant_4.Sub.sub_map_mono _ (inf_le_left.trans (hwu n))).trans
        (valuation_product_ideal_bound T ω hT n (h_span_mem n))

end additive_combinatorics_sieve.Field
