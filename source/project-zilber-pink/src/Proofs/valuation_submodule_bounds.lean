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

theorem matrix_map_pow_inequality {ι μ : Type} [Fintype ι] [Fintype μ] (g : Matrix μ ι ℤ) :
    (T.o.pow ι).map g ≤ T.o.pow μ := by
  rw [matroid_structure_entropy_decomposition_determinant_4.Sub.le_iff_forall_b_le]
  intro y hy
  obtain ⟨x, hx, rfl⟩ := matroid_structure_entropy_decomposition_determinant_4.Sub.mem_map_iff_exists.1 hy
  rw [matroid_structure_entropy_decomposition_determinant_4.Sub.mem_sub_pow] at hx ⊢
  intro k
  convert Submodule.sum_mem _ fun i (_ : i ∈ Finset.univ) => Submodule.smul_mem _ (g k i) (hx i) using 1
  funext v
  simp [mulVec_apply_x, Finset.sum_apply]

theorem valuation_one_is_identity_field_valuation_galois_2 (S : T.Sub (κ × D)) : scalar_matrix_subobject_map T ω 1 S = S := by
  classical
  show matroid_structure_entropy_decomposition_determinant_4.Sub.map _ _ = _
  rw [one_smul, map_preserves_identity_field_valuation_galois, matroid_structure_entropy_decomposition_determinant_4.Sub.map_one_eq_self]

theorem submodule_map_add_le_sup {R : Type} [CommRing R] {M : matroid_structure_entropy_decomposition_determinant_4 R} {ι μ : Type} [Fintype ι] [Fintype μ]
    (s t : Matrix μ ι R) (A : M.Sub ι) : A.map (s + t) ≤ A.map s ⊔ A.map t := by
  rw [matroid_structure_entropy_decomposition_determinant_4.Sub.le_iff_forall_b_le, matroid_structure_entropy_decomposition_determinant_4.Sub.submodule_sup_carrier]
  intro y hy
  obtain ⟨x, hx, rfl⟩ := matroid_structure_entropy_decomposition_determinant_4.Sub.mem_map_iff_exists.1 hy
  rw [matrix_vec_mul_add]
  exact Submodule.add_mem_sup (matroid_structure_entropy_decomposition_determinant_4.Sub.mem_map_iff_exists.2 ⟨x, hx, rfl⟩) (matroid_structure_entropy_decomposition_determinant_4.Sub.mem_map_iff_exists.2 ⟨x, hx, rfl⟩)

theorem valuation_add_le_sup (a b : O) (S : T.Sub (κ × D)) :
    scalar_matrix_subobject_map T ω (a + b) S ≤ scalar_matrix_subobject_map T ω a S ⊔ scalar_matrix_subobject_map T ω b S := by
  classical
  show matroid_structure_entropy_decomposition_determinant_4.Sub.map _ _ ≤ matroid_structure_entropy_decomposition_determinant_4.Sub.map _ _ ⊔ matroid_structure_entropy_decomposition_determinant_4.Sub.map _ _
  rw [add_smul, map_additive_on_matrix_sum]
  exact submodule_map_add_le_sup _ _ S

theorem valuation_mul_composition_field_valuation_galois_2 (a b : O) (S : T.Sub (κ × D)) :
    scalar_matrix_subobject_map T ω a (scalar_matrix_subobject_map T ω b S) = scalar_matrix_subobject_map T ω (a * b) S := by
  classical
  show matroid_structure_entropy_decomposition_determinant_4.Sub.map _ (matroid_structure_entropy_decomposition_determinant_4.Sub.map _ _) = matroid_structure_entropy_decomposition_determinant_4.Sub.map _ _
  rw [matroid_structure_entropy_decomposition_determinant_4.Sub.sub_map_map_comp, ← map_multiplicative_on_matrix_product]
  congr 2
  rw [Matrix.smul_mul, Matrix.mul_smul, Matrix.one_mul, smul_smul]

omit [Fintype κ] in
theorem valuation_int_scalar_identity [DecidableEq D] (q : ℤ) :
    at_4 ω ((q : O) • (1 : Matrix κ κ O)) = q • (1 : Matrix (κ × D) (κ × D) ℤ) := by
  have h : ((q : O) • (1 : Matrix κ κ O)) = q • (1 : Matrix κ κ O) := Int.cast_smul_eq_zsmul O q 1
  rw [h, ← map_preserves_identity_field_valuation_galois ω]
  exact map_zsmul (AddMonoidHom.mk' (at_4 ω (ι := κ) (κ := κ)) (map_additive_on_matrix_sum ω)) q 1

theorem valuation_scalar_monotone (a : O) (r : ℝ) :
    scalar_matrix_subobject_map T ω a (T.nat_poly_bound_growth_bound_predicates r (T.o.pow (κ × D))) ≤ T.nat_poly_bound_growth_bound_predicates r (T.o.pow (κ × D)) := by
  have h_valuation_eq : T.o.pow (κ × D) ∈ T.C (κ × D) := ring_like_structure_on_relation.pow_in_class
  show matroid_structure_entropy_decomposition_determinant_4.Sub.map _ _ ≤ _
  rw [← ring_like_structure_on_relation.phi_map_matrix_commutes r _ h_valuation_eq]
  exact (ring_like_structure_on_relation.strict_mono_iff r (T.map_preserves _ _ h_valuation_eq) h_valuation_eq).2 (matrix_map_pow_inequality T _)

theorem valuation_ideal_power_bound_field_valuation_galois_2 {p : ℕ} (hp : p.Prime) (hT : T.scalar_map_padic_val_property p) (N : ℕ) {c : O}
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
    rw [valuation_int_scalar_identity, key, boolean_component_weight]
  rw [mul_comm, ← valuation_mul_composition_field_valuation_galois_2, hP, e1]
  exact (ring_like_structure_on_relation.strict_mono_iff _ h_bound_53 h_valuation_eq).2 (matrix_map_pow_inequality T _)

theorem filtration_bound_by_valuation {ε : ℕ → O} {u : ∀ (κ : Type) [Fintype κ], T.Sub (κ × D)}
    (hu : coherent_subobject_family T ω ε u) (N : ℕ) :
    u κ ≤ scalar_matrix_subobject_map T ω (ε N) (T.o.pow (κ × D)) ⊔ T.nat_poly_bound_growth_bound_predicates (N : ℝ) (T.o.pow (κ × D)) :=
  le_sup_left.trans ((hu κ).2 N).le

theorem filtration_bound_by_full_space {ε : ℕ → O} {u : ∀ (κ : Type) [Fintype κ], T.Sub (κ × D)} (hu : coherent_subobject_family T ω ε u) :
    u κ ≤ T.o.pow (κ × D) := by
  have h_valuation_eq : T.o.pow (κ × D) ∈ T.C (κ × D) := ring_like_structure_on_relation.pow_in_class
  have h_obtained_9 : T.nat_poly_bound_growth_bound_predicates ((0 : ℕ) : ℝ) (T.o.pow (κ × D)) = T.o.pow (κ × D) := by
    rw [Nat.cast_zero]; exact ring_like_structure_on_relation.shift_zero_eq_id_shift_lift_convexity h_valuation_eq
  exact (filtration_bound_by_valuation T ω hu 0).trans (sup_le (matrix_map_pow_inequality T _) h_obtained_9.le)

theorem field_tower_property_implies_main_property {ε : ℕ → O} {u : ∀ (κ : Type) [Fintype κ], T.Sub (κ × D)}
    (hu : coherent_subobject_family T ω ε u) : stable_under_scalars T ω (u κ) := by
  intro a
  have h_cont_diff_6 : u κ ∈ T.C (κ × D) := (hu κ).1
  refine ring_like_structure_on_relation.le_of_shift_le (T.map_preserves _ _ h_cont_diff_6) h_cont_diff_6 fun n => ?_
  show _ ≤ u κ ⊔ T.nat_poly_bound_growth_bound_predicates (n : ℝ) (T.o.pow (κ × D))
  rw [(hu κ).2 n]
  have h1 : scalar_matrix_subobject_map T ω a (u κ) ≤ scalar_matrix_subobject_map T ω a (scalar_matrix_subobject_map T ω (ε n) (T.o.pow (κ × D))) ⊔
      scalar_matrix_subobject_map T ω a (T.nat_poly_bound_growth_bound_predicates (n : ℝ) (T.o.pow (κ × D))) :=
    (matroid_structure_entropy_decomposition_determinant_4.Sub.sub_map_mono _ (filtration_bound_by_valuation T ω hu n)).trans (matroid_structure_entropy_decomposition_determinant_4.Sub.l_modular_identity _ _ _).le
  refine h1.trans (sup_le_sup ?_ (valuation_scalar_monotone T ω a _))
  rw [valuation_mul_composition_field_valuation_galois_2, mul_comm, ← valuation_mul_composition_field_valuation_galois_2]
  exact matroid_structure_entropy_decomposition_determinant_4.Sub.sub_map_mono _ (matrix_map_pow_inequality T _)

theorem field_tower_property_implies_conjunction {P : Nat.Primes} (hT : T.scalar_map_padic_val_property P) {ε : ℕ → O} (hε : telescoping_sequence P ε)
    {u : ∀ (κ : Type) [Fintype κ], T.Sub (κ × D)} (hu : coherent_subobject_family T ω ε u) :
    T.is_admissible_sub (u κ) ∧ stable_under_scalars T ω (u κ) := by
  have h_valuation_eq : T.o.pow (κ × D) ∈ T.C (κ × D) := ring_like_structure_on_relation.pow_in_class
  have h_cont_diff_6 : u κ ∈ T.C (κ × D) := (hu κ).1
  have huo : u κ ≤ T.o.pow (κ × D) := filtration_bound_by_full_space T ω hu
  refine ⟨⟨h_cont_diff_6, huo, fun t ht => ?_⟩, field_tower_property_implies_main_property T ω hu⟩
  have h_trdeg_bound_3 : T.nat_poly_bound_growth_bound_predicates t (T.o.pow (κ × D)) ∈ T.C (κ × D) := T.power_in_span t _ h_valuation_eq
  have hSC : u κ ⊓ T.nat_poly_bound_growth_bound_predicates t (T.o.pow (κ × D)) ∈ T.C (κ × D) := (T.C (κ × D)).infClosed h_cont_diff_6 h_trdeg_bound_3
  have main_result_ref_2 : T.nat_poly_bound_growth_bound_predicates t (u κ) ∈ T.C (κ × D) := T.power_in_span t _ h_cont_diff_6
  refine le_antisymm ?_ (le_inf (T.infl_bound_via t ht _ h_cont_diff_6) ((ring_like_structure_on_relation.strict_mono_iff t h_cont_diff_6 h_valuation_eq).2 huo))
  refine ring_like_structure_on_relation.le_of_shift_le hSC main_result_ref_2 fun n => ?_
  show _ ≤ T.nat_poly_bound_growth_bound_predicates t (u κ) ⊔ T.nat_poly_bound_growth_bound_predicates (n : ℝ) (T.o.pow (κ × D))
  set S := u κ ⊓ T.nat_poly_bound_growth_bound_predicates t (T.o.pow (κ × D)) with hS
  have cost_bound_scaled : T.nat_poly_bound_growth_bound_predicates (n : ℝ) (T.o.pow (κ × D)) ∈ T.C (κ × D) := T.power_in_span _ _ h_valuation_eq
  have e_le_c : scalar_matrix_subobject_map T ω (ε n) (T.o.pow (κ × D)) ∈ T.C (κ × D) := T.map_preserves _ _ h_valuation_eq
  have h_shift_degree_eq : ε n * (1 - ε n) ∈ Ideal.span {((P : ℕ) : O) ^ n} := by
    rw [show ε n * (1 - ε n) = -(ε n * ε n - ε n) by ring]
    exact neg_mem (hε n).1
  have hB : scalar_matrix_subobject_map T ω (1 - ε n) S ≤ T.nat_poly_bound_growth_bound_predicates (n : ℝ) (T.o.pow (κ × D)) := by
    refine (matroid_structure_entropy_decomposition_determinant_4.Sub.sub_map_mono _ (inf_le_left.trans (filtration_bound_by_valuation T ω hu n))).trans ?_
    refine (matroid_structure_entropy_decomposition_determinant_4.Sub.l_modular_identity _ _ _).le.trans (sup_le ?_ (valuation_scalar_monotone T ω _ _))
    show scalar_matrix_subobject_map T ω (1 - ε n) (scalar_matrix_subobject_map T ω (ε n) (T.o.pow (κ × D))) ≤ _
    rw [valuation_mul_composition_field_valuation_galois_2, mul_comm]
    exact valuation_ideal_power_bound_field_valuation_galois_2 T ω P.prop hT n h_shift_degree_eq
  have hA : scalar_matrix_subobject_map T ω (ε n) S ≤ T.nat_poly_bound_growth_bound_predicates t (u κ) ⊔ T.nat_poly_bound_growth_bound_predicates (n : ℝ) (T.o.pow (κ × D)) := by
    have h1 : scalar_matrix_subobject_map T ω (ε n) S ≤ T.nat_poly_bound_growth_bound_predicates t (scalar_matrix_subobject_map T ω (ε n) (T.o.pow (κ × D))) := by
      refine (matroid_structure_entropy_decomposition_determinant_4.Sub.sub_map_mono _ inf_le_right).trans (le_of_eq ?_)
      exact (ring_like_structure_on_relation.phi_map_matrix_commutes t _ h_valuation_eq).symm
    have h2 : T.nat_poly_bound_growth_bound_predicates t (scalar_matrix_subobject_map T ω (ε n) (T.o.pow (κ × D))) ≤
        T.nat_poly_bound_growth_bound_predicates t (u κ ⊔ T.nat_poly_bound_growth_bound_predicates (n : ℝ) (T.o.pow (κ × D))) :=
      (ring_like_structure_on_relation.strict_mono_iff t e_le_c ((T.C (κ × D)).supClosed h_cont_diff_6 cost_bound_scaled)).2
        (le_sup_left.trans ((hu κ).2 n).symm.le)
    have h3 : T.nat_poly_bound_growth_bound_predicates t (u κ ⊔ T.nat_poly_bound_growth_bound_predicates (n : ℝ) (T.o.pow (κ × D))) ≤
        T.nat_poly_bound_growth_bound_predicates t (u κ) ⊔ T.nat_poly_bound_growth_bound_predicates (n : ℝ) (T.o.pow (κ × D)) := by
      rw [ring_like_structure_on_relation.sup_shift_lift_convexity t h_cont_diff_6 cost_bound_scaled, ← ring_like_structure_on_relation.add_apply_2 t _ h_valuation_eq]
      exact sup_le_sup_left (ring_like_structure_on_relation.antitone_in_time (by linarith) h_valuation_eq) _
    exact h1.trans (h2.trans h3)
  have hsplit : S ≤ scalar_matrix_subobject_map T ω (ε n) S ⊔ scalar_matrix_subobject_map T ω (1 - ε n) S := by
    have h1 : ε n + (1 - ε n) = 1 := by ring
    calc S = scalar_matrix_subobject_map T ω (ε n + (1 - ε n)) S := by rw [h1, valuation_one_is_identity_field_valuation_galois_2]
      _ ≤ _ := valuation_add_le_sup T ω _ _ S
  exact hsplit.trans (sup_le hA (hB.trans le_sup_right))

end additive_combinatorics_sieve.Field
