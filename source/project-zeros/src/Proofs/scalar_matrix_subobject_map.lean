module
public import Proofs.subobject_valuation_galois
public import Proofs.shift_monotone_convexity
public import Proofs.lattice_shift_flow
public import Proofs.padic_relative_measure
public import Proofs.indicator_matrix_lattice
public import Proofs.basis_matrix_lift_properties
public import Proofs.submodule_relation_lattice

@[expose] public section

noncomputable section
open scoped BigOperators ENNReal
namespace additive_combinatorics_sieve.Field
open entropy_decomposition_determinant

variable {O : Type} [CommRing O] {D : Type} [Fintype D] (T : ring_like_structure_on_relation) (ω : Module.Basis D ℤ O)
  {κ κ' : Type} [Fintype κ] [Fintype κ'] [DecidableEq κ] [DecidableEq κ']

theorem matrix_entry_divisibility_field_valuation_galois {P N : ℕ} {a b : O} (h : a - b ∈ Ideal.span {(P : O) ^ N}) (k i : κ × D) :
    ((P : ℤ) ^ N) ∣ basis_matrix_lift ω (a • (1 : Matrix κ κ O)) k i - basis_matrix_lift ω (b • (1 : Matrix κ κ O)) k i := by
  obtain ⟨d, hd⟩ := Ideal.mem_span_singleton'.mp h
  refine ⟨ω.repr (d * (1 : Matrix κ κ O) k.1 i.1 * ω i.2) k.2, ?_⟩
  simp only [basis_matrix_lift, Matrix.smul_apply, smul_eq_mul]
  rw [← Finsupp.sub_apply, ← map_sub, ← sub_mul, ← sub_mul, ← hd]
  have e : d * (P : O) ^ N * (1 : Matrix κ κ O) k.1 i.1 * ω i.2
      = ((P : ℤ) ^ N) • (d * (1 : Matrix κ κ O) k.1 i.1 * ω i.2) := by
    rw [zsmul_eq_mul]; push_cast; ring
  rw [e, map_zsmul, Finsupp.smul_apply, smul_eq_mul]

theorem basis_map_monotone (a : O) {S S' : T.Sub (κ × D)} (h : S ≤ S') : scalar_matrix_subobject_map T ω a S ≤ scalar_matrix_subobject_map T ω a S' :=
  matroid_structure_entropy_decomposition_determinant_4.Sub.sub_map_mono _ h

theorem basis_map_sup_distributes (a : O) (S S' : T.Sub (κ × D)) :
    scalar_matrix_subobject_map T ω a (S ⊔ S') = scalar_matrix_subobject_map T ω a S ⊔ scalar_matrix_subobject_map T ω a S' :=
  matroid_structure_entropy_decomposition_determinant_4.Sub.l_modular_identity _ _ _

theorem scalar_action_zero_gives_bot (S : T.Sub (κ × D)) : scalar_matrix_subobject_map T ω (0 : O) S = ⊥ := by
  have e : basis_matrix_lift ω ((0 : O) • (1 : Matrix κ κ O)) = 0 := by
    ext p q; simp [basis_matrix_lift]
  simp only [scalar_matrix_subobject_map, subobject_map_matrix, e, matroid_structure_entropy_decomposition_determinant_4.Sub.sub_map_zero_eq_bot]

theorem scalar_action_composition_field_valuation_galois (a b : O) (S : T.Sub (κ × D)) :
    scalar_matrix_subobject_map T ω a (scalar_matrix_subobject_map T ω b S) = scalar_matrix_subobject_map T ω (a * b) S := by
  classical
  have e : basis_matrix_lift ω (a • (1 : Matrix κ κ O)) * basis_matrix_lift ω (b • (1 : Matrix κ κ O)) = basis_matrix_lift ω ((a * b) • (1 : Matrix κ κ O)) := by
    rw [← map_multiplicative_on_matrix_product, Matrix.smul_mul, Matrix.one_mul, smul_smul]
  simp only [scalar_matrix_subobject_map, subobject_map_matrix, matroid_structure_entropy_decomposition_determinant_4.Sub.sub_map_map_comp, e]

theorem comaximal_decomposition (a b : O) (hab : a + b = 1) (X : T.Sub (κ × D)) :
    X ≤ scalar_matrix_subobject_map T ω a X ⊔ scalar_matrix_subobject_map T ω b X := by
  classical
  have h1 : basis_matrix_lift ω (a • (1 : Matrix κ κ O)) + basis_matrix_lift ω (b • (1 : Matrix κ κ O)) = 1 := by
    rw [← map_additive_on_matrix_sum, ← add_smul, hab, one_smul, map_preserves_identity_field_valuation_galois]
  rw [matroid_structure_entropy_decomposition_determinant_4.Sub.sub_le_iff_mem]
  intro x hx
  refine matroid_structure_entropy_decomposition_determinant_4.Sub.sub_sup_mem_iff.mpr ⟨_, matroid_structure_entropy_decomposition_determinant_4.Sub.mem_map_iff_exists.mpr ⟨x, hx, rfl⟩, _, matroid_structure_entropy_decomposition_determinant_4.Sub.mem_map_iff_exists.mpr ⟨x, hx, rfl⟩, ?_⟩
  letI : Module ℤ T.W := T.mod
  rw [← matrix_vec_mul_add, h1, matrix_vec_mul_one]

theorem padic_val_prime_pow_field_valuation_galois (P : Nat.Primes) (N : ℕ) :
    padicValInt (P : ℕ) (((P : ℕ) : ℤ) ^ N) = N := by
  haveI := Fact.mk P.2
  simp [padicValInt, Int.natAbs_pow, padicValNat.prime_pow]

theorem complement_idempotent {P : ℕ} {ε : ℕ → O} (hε : telescoping_sequence P ε) : telescoping_sequence P (fun N => 1 - ε N) := by
  intro N
  refine ⟨?_, ?_⟩
  · convert (hε N).1 using 1; ring
  · convert neg_mem (hε N).2 using 1; ring

theorem sublattice_modular_law {ι : Type} [Fintype ι] {X Z : T.Sub ι} (Y : T.Sub ι) (h : X ≤ Z) :
    (X ⊔ Y) ⊓ Z = X ⊔ (Y ⊓ Z) := by
  refine le_antisymm ?_ (le_inf (sup_le_sup_left inf_le_left _) (sup_le h inf_le_right))
  rw [matroid_structure_entropy_decomposition_determinant_4.Sub.sub_le_iff_mem]
  intro x hx
  obtain ⟨hxy, hz⟩ := matroid_structure_entropy_decomposition_determinant_4.Sub.submodule_inf_membership.mp hx
  obtain ⟨a, ha, b, hb, rfl⟩ := matroid_structure_entropy_decomposition_determinant_4.Sub.sub_sup_mem_iff.mp hxy
  have h_in_span_3 : b ∈ Z.1 := by
    have := sub_mem hz ((matroid_structure_entropy_decomposition_determinant_4.Sub.sub_le_iff_mem.mp h) a ha)
    rwa [add_sub_cancel_left] at this
  exact matroid_structure_entropy_decomposition_determinant_4.Sub.sub_sup_mem_iff.mpr ⟨a, ha, b, matroid_structure_entropy_decomposition_determinant_4.Sub.submodule_inf_membership.mpr ⟨hb, h_in_span_3⟩, rfl⟩

theorem basis_map_approx_bound {P : Nat.Primes} (hT : T.scalar_map_padic_val_property P) {η : ℕ → O}
    {v : ∀ (κ : Type) [Fintype κ], T.Sub (κ × D)} (boolean_component_weight : coherent_subobject_family T ω η v) (a : O) (N : ℕ)
    (h : a * η N ∈ Ideal.span {((P : ℕ) : O) ^ N}) :
    scalar_matrix_subobject_map T ω a (v κ) ≤ T.power_2 N (T.o.pow (κ × D)) := by
  have h1 : v κ ≤ scalar_matrix_subobject_map T ω (η N) (T.o.pow (κ × D)) ⊔ T.power_2 N (T.o.pow (κ × D)) := by
    rw [← ((boolean_component_weight κ).2 N)]; exact le_sup_left
  refine (basis_map_monotone T ω a h1).trans ?_
  rw [basis_map_sup_distributes, scalar_action_composition_field_valuation_galois]
  refine sup_le ?_ (flow_shift_convergence.shift_power_map_bound (T := T) (N : ℝ) (basis_matrix_lift ω (a • (1 : Matrix κ κ O))))
  have h2 := padic_matrix_height_bounds.sub_module_map_congruence_bound_padic_matrix_height_bounds_3 (T := T) hT (c := ((P : ℕ) : ℤ) ^ N)
    (pow_ne_zero _ (by exact_mod_cast P.2.ne_zero))
    (t := basis_matrix_lift ω ((a * η N) • (1 : Matrix κ κ O))) (t' := basis_matrix_lift ω ((0 : O) • (1 : Matrix κ κ O)))
    (fun k i => matrix_entry_divisibility_field_valuation_galois ω (by rwa [sub_zero]) k i) (le_refl (T.o.pow (κ × D)))
  rw [padic_val_prime_pow_field_valuation_galois] at h2
  refine h2.trans (sup_le ?_ le_rfl)
  have h3 := scalar_action_zero_gives_bot T ω (T.o.pow (κ × D))
  simp only [scalar_matrix_subobject_map, subobject_map_matrix] at h3
  rw [h3]
  exact bot_le

theorem meet_join_inequality {P : Nat.Primes} (hT : T.scalar_map_padic_val_property P) {η η' : ℕ → O}
    (hsum : ∀ N, η N + η' N = 1) (H_product_rule : ∀ N, η N * η' N ∈ Ideal.span {((P : ℕ) : O) ^ N})
    {v v' : ∀ (κ : Type) [Fintype κ], T.Sub (κ × D)} (boolean_component_weight : coherent_subobject_family T ω η v)
    (hv' : coherent_subobject_family T ω η' v') (S : T.Sub (κ × D)) (hS : S ∈ T.C (κ × D)) (h_s_exists : stable_under_scalars T ω S) :
    (S ⊔ v' κ) ⊓ v κ ≤ S := by
  have hmem : (S ⊔ v' κ) ⊓ v κ ∈ T.C (κ × D) :=
    (T.C _).inf_mem ((T.C _).sup_mem hS (hv' κ).1) (boolean_component_weight κ).1
  refine ring_like_structure_on_relation.le_of_shift_le hmem hS fun N => ?_
  refine (comaximal_decomposition T ω (η N) (η' N) (hsum N) _).trans (sup_le ?_ ?_)
  · refine (basis_map_monotone T ω _ inf_le_left).trans ?_
    rw [basis_map_sup_distributes]
    exact sup_le_sup (h_s_exists _) (basis_map_approx_bound T ω hT hv' _ N (H_product_rule N))
  · exact ((basis_map_monotone T ω _ inf_le_right).trans
      (basis_map_approx_bound T ω hT boolean_component_weight _ N (by rw [mul_comm]; exact H_product_rule N))).trans le_sup_right

theorem decomposition_via_complementary {P : Nat.Primes} (hT : T.scalar_map_padic_val_property P) {ε : ℕ → O} (hε : telescoping_sequence P ε)
    {u u' : ∀ (κ : Type) [Fintype κ], T.Sub (κ × D)} (hu : coherent_subobject_family T ω ε u)
    (hu' : coherent_subobject_family T ω (fun N => 1 - ε N) u')
    (S : T.Sub (κ × D)) (hS : S ∈ T.C (κ × D)) (h_s_exists : stable_under_scalars T ω S) (hSo : S ≤ T.o.pow (κ × D)) :
    S = (S ⊓ u κ) ⊔ (S ⊓ u' κ) := by
  have p1 : ∀ N, ε N * (1 - ε N) ∈ Ideal.span {((P : ℕ) : O) ^ N} := fun N => by
    convert neg_mem (hε N).1 using 1; ring
  have hA := meet_join_inequality T ω hT (η := ε) (η' := fun N => 1 - ε N)
    (fun N => add_sub_cancel _ _) p1 hu hu' S hS h_s_exists
  have hB := meet_join_inequality T ω hT (η := fun N => 1 - ε N) (η' := ε)
    (fun N => sub_add_cancel _ _) (fun N => by rw [mul_comm]; exact p1 N) hu' hu S hS h_s_exists
  have hc : (u κ ⊔ u' κ).1 = (T.o.pow (κ × D)).1 :=
    congrArg Subtype.val (sup_inf_complement_decomposition T ω hT hε hu hu' (κ := κ)).1
  refine le_antisymm ?_ (sup_le inf_le_left inf_le_left)
  rw [matroid_structure_entropy_decomposition_determinant_4.Sub.sub_le_iff_mem]
  intro x hx
  have hxo : x ∈ (u κ ⊔ u' κ).1 := by
    rw [hc]; exact hSo hx
  obtain ⟨y, hy, z, hz, rfl⟩ := matroid_structure_entropy_decomposition_determinant_4.Sub.sub_sup_mem_iff.mp hxo
  have hyS : y ∈ S.1 := hA (matroid_structure_entropy_decomposition_determinant_4.Sub.submodule_inf_membership.mpr
    ⟨matroid_structure_entropy_decomposition_determinant_4.Sub.sub_sup_mem_iff.mpr ⟨y + z, hx, -z, neg_mem hz, by abel⟩, hy⟩)
  have h_witness_3 : z ∈ S.1 := hB (matroid_structure_entropy_decomposition_determinant_4.Sub.submodule_inf_membership.mpr
    ⟨matroid_structure_entropy_decomposition_determinant_4.Sub.sub_sup_mem_iff.mpr ⟨y + z, hx, -y, neg_mem hy, by abel⟩, hz⟩)
  exact matroid_structure_entropy_decomposition_determinant_4.Sub.sub_sup_mem_iff.mpr ⟨y, matroid_structure_entropy_decomposition_determinant_4.Sub.submodule_inf_membership.mpr ⟨hyS, hy⟩, z, matroid_structure_entropy_decomposition_determinant_4.Sub.submodule_inf_membership.mpr ⟨h_witness_3, hz⟩, rfl⟩

theorem lattice_absorption_join {P : Nat.Primes} (hT : T.scalar_map_padic_val_property P) {ε : ℕ → O} (hε : telescoping_sequence P ε)
    {u u' : ∀ (κ : Type) [Fintype κ], T.Sub (κ × D)} (hu : coherent_subobject_family T ω ε u)
    (hu' : coherent_subobject_family T ω (fun N => 1 - ε N) u')
    (S S' : T.Sub (κ × D)) (hS : S ∈ T.C (κ × D)) (h_s_exists : stable_under_scalars T ω S) (hSo : S ≤ T.o.pow (κ × D))
    (hS' : S' ∈ T.C (κ × D)) (scalar_stability : stable_under_scalars T ω S') (power_bound_5 : S' ≤ T.o.pow (κ × D)) :
    (S ⊔ S') ⊓ u κ = (S ⊓ u κ) ⊔ (S' ⊓ u κ) := by
  have hc := sup_inf_complement_decomposition T ω hT hε hu hu' (κ := κ)
  have e1 := decomposition_via_complementary T ω hT hε hu hu' S hS h_s_exists hSo
  have e2 := decomposition_via_complementary T ω hT hε hu hu' S' hS' scalar_stability power_bound_5
  have hX : (S ⊓ u κ) ⊔ (S' ⊓ u κ) ≤ u κ := sup_le inf_le_right inf_le_right
  have hY : ((S ⊓ u' κ) ⊔ (S' ⊓ u' κ)) ⊓ u κ = ⊥ :=
    eq_bot_iff.mpr ((inf_le_inf_right _ (sup_le inf_le_right inf_le_right)).trans
      (le_of_eq (by rw [inf_comm, hc.2])))
  have eval_rename_sum_inr_eq_aeval_map : S ⊔ S' = ((S ⊓ u κ) ⊔ (S' ⊓ u κ)) ⊔ ((S ⊓ u' κ) ⊔ (S' ⊓ u' κ)) := by
    conv_lhs => rw [e1, e2]
    exact sup_sup_sup_comm _ _ _ _
  rw [eval_rename_sum_inr_eq_aeval_map, sublattice_modular_law T _ hX, hY, sup_bot_eq]

theorem matrix_map_commutes_with_meet {P : Nat.Primes} (hT : T.scalar_map_padic_val_property P) {ε : ℕ → O} (hε : telescoping_sequence P ε)
    {u u' : ∀ (κ : Type) [Fintype κ], T.Sub (κ × D)} (hu : coherent_subobject_family T ω ε u)
    (hu' : coherent_subobject_family T ω (fun N => 1 - ε N) u')
    (t : Matrix κ' κ O) (S : T.Sub (κ × D)) (hS : S ∈ T.C (κ × D)) (h_s_exists : stable_under_scalars T ω S) (hSo : S ≤ T.o.pow (κ × D)) :
    subobject_map_matrix T ω t S ⊓ u κ' = subobject_map_matrix T ω t (S ⊓ u κ) := by
  have hc := sup_inf_complement_decomposition T ω hT hε hu hu' (κ := κ')
  have e1 := decomposition_via_complementary T ω hT hε hu hu' S hS h_s_exists hSo
  have hX : subobject_map_matrix T ω t (S ⊓ u κ) ≤ u κ' :=
    (matroid_structure_entropy_decomposition_determinant_4.Sub.sub_map_mono _ inf_le_right).trans (matrix_action_le_sub T ω hT hε hu t)
  have hY : subobject_map_matrix T ω t (S ⊓ u' κ) ≤ u' κ' :=
    (matroid_structure_entropy_decomposition_determinant_4.Sub.sub_map_mono _ inf_le_right).trans (matrix_action_le_sub T ω hT (complement_idempotent hε) hu' t)
  have e2 : subobject_map_matrix T ω t S = subobject_map_matrix T ω t (S ⊓ u κ) ⊔ subobject_map_matrix T ω t (S ⊓ u' κ) := by
    conv_lhs => rw [e1]
    exact matroid_structure_entropy_decomposition_determinant_4.Sub.l_modular_identity _ _ _
  have eval_rename_sum_inr_eq_aeval_map : subobject_map_matrix T ω t (S ⊓ u' κ) ⊓ u κ' = ⊥ :=
    eq_bot_iff.mpr ((inf_le_inf_right _ hY).trans (le_of_eq (by rw [inf_comm, hc.2])))
  rw [e2, sublattice_modular_law T _ hX, eval_rename_sum_inr_eq_aeval_map, sup_bot_eq]

theorem rel_additive_decomposition_le {P : Nat.Primes} (hT : T.scalar_map_padic_val_property P) {ε : ℕ → O} (hε : telescoping_sequence P ε)
    {u u' : ∀ (κ : Type) [Fintype κ], T.Sub (κ × D)} (hu : coherent_subobject_family T ω ε u)
    (hu' : coherent_subobject_family T ω (fun N => 1 - ε N) u')
    (S S' : T.Sub (κ × D)) (hS : S ∈ T.C (κ × D)) (h_s_exists : stable_under_scalars T ω S) (hSo : S ≤ T.o.pow (κ × D))
    (hS' : S' ∈ T.C (κ × D)) (scalar_stability : stable_under_scalars T ω S') (power_bound_5 : S' ≤ T.o.pow (κ × D)) (hle : S' ≤ S) :
    T.rel S S' = T.rel (S ⊓ u κ) (S' ⊓ u κ) + T.rel (S ⊓ u' κ) (S' ⊓ u' κ) := by
  have hc := (sup_inf_complement_decomposition T ω hT hε hu hu' (κ := κ)).2
  have derivation_compose_embedding : ∀ {A B : T.Sub (κ × D)}, A ≤ u κ → B ≤ u' κ → A ⊓ B = ⊥ := fun hA hB =>
    eq_bot_iff.mpr ((inf_le_inf hA hB).trans (le_of_eq hc))
  have h_idempotent_eq : S' ⊓ u κ ≤ S ⊓ u κ := inf_le_inf_right _ hle
  have h_le_y_prime : S' ⊓ u' κ ≤ S ⊓ u' κ := inf_le_inf_right _ hle
  have h_inf_eq_bot_2 : (S ⊓ u' κ) ⊓ (S ⊓ u κ) = ⊥ := by rw [inf_comm]; exact derivation_compose_embedding inf_le_right inf_le_right
  have h_inf_eq_bot : (S' ⊓ u κ) ⊓ (S ⊓ u' κ) = ⊥ := derivation_compose_embedding inf_le_right inf_le_right
  have e1 := decomposition_via_complementary T ω hT hε hu hu' S hS h_s_exists hSo
  have e2 := decomposition_via_complementary T ω hT hε hu hu' S' hS' scalar_stability power_bound_5
  have a1 : (S ⊓ u κ) ⊔ (S ⊓ u' κ) = (S ⊓ u κ) ⊔ ((S' ⊓ u κ) ⊔ (S ⊓ u' κ)) := by
    rw [← sup_assoc, sup_eq_left.mpr h_idempotent_eq]
  have a2 : (S' ⊓ u κ) ⊔ (S ⊓ u' κ) = (S ⊓ u' κ) ⊔ ((S' ⊓ u κ) ⊔ (S' ⊓ u' κ)) := by
    rw [sup_left_comm, sup_eq_left.mpr h_le_y_prime]
  have c1 : T.rel ((S ⊓ u κ) ⊔ (S ⊓ u' κ)) ((S' ⊓ u κ) ⊔ (S ⊓ u' κ)) = T.rel (S ⊓ u κ) (S' ⊓ u κ) := by
    rw [a1, ultrafilter_limit_completeness.rel_sup_right_eq_submodule_relation_properties]
    refine ultrafilter_limit_completeness.rel_meet_congr _ ?_
    rw [inf_comm, sublattice_modular_law T _ h_idempotent_eq, h_inf_eq_bot_2, sup_bot_eq, inf_eq_right.mpr h_idempotent_eq]
  have c2 : T.rel ((S' ⊓ u κ) ⊔ (S ⊓ u' κ)) ((S' ⊓ u κ) ⊔ (S' ⊓ u' κ)) =
      T.rel (S ⊓ u' κ) (S' ⊓ u' κ) := by
    rw [a2, ultrafilter_limit_completeness.rel_sup_right_eq_submodule_relation_properties]
    refine ultrafilter_limit_completeness.rel_meet_congr _ ?_
    rw [inf_comm, sup_comm, sublattice_modular_law T _ h_le_y_prime, h_inf_eq_bot, sup_bot_eq, inf_eq_right.mpr h_le_y_prime]
  calc T.rel S S' = T.rel ((S ⊓ u κ) ⊔ (S ⊓ u' κ)) ((S' ⊓ u κ) ⊔ (S' ⊓ u' κ)) := by
        rw [← e1, ← e2]
    _ = _ := T.rel_add (sup_le_sup_left h_le_y_prime _) (sup_le_sup_right h_idempotent_eq _)
    _ = _ := by rw [c1, c2]

theorem rel_additive_decomposition_field_valuation_galois {P : Nat.Primes} (hT : T.scalar_map_padic_val_property P) {ε : ℕ → O} (hε : telescoping_sequence P ε)
    {u u' : ∀ (κ : Type) [Fintype κ], T.Sub (κ × D)} (hu : coherent_subobject_family T ω ε u)
    (hu' : coherent_subobject_family T ω (fun N => 1 - ε N) u')
    (S S' : T.Sub (κ × D)) (hS : S ∈ T.C (κ × D)) (h_s_exists : stable_under_scalars T ω S) (hSo : S ≤ T.o.pow (κ × D))
    (hS' : S' ∈ T.C (κ × D)) (scalar_stability : stable_under_scalars T ω S') (power_bound_5 : S' ≤ T.o.pow (κ × D)) :
    T.rel S S' = T.rel (S ⊓ u κ) (S' ⊓ u κ) + T.rel (S ⊓ u' κ) (S' ⊓ u' κ) := by
  have hI : S ⊓ S' ∈ T.C (κ × D) := (T.C _).inf_mem hS hS'
  have hIs : stable_under_scalars T ω (S ⊓ S') := fun a =>
    (matroid_structure_entropy_decomposition_determinant_4.Sub.sub_map_inf_le _ S S').trans (inf_le_inf (h_s_exists a) (scalar_stability a))
  have poly_f : T.rel S S' = T.rel S (S ⊓ S') := ultrafilter_limit_completeness.rel_meet_congr _ (by rw [← inf_assoc, inf_idem])
  have r1 : ∀ v : T.Sub (κ × D), T.rel (S ⊓ v) (S' ⊓ v) = T.rel (S ⊓ v) ((S ⊓ S') ⊓ v) := fun v =>
    ultrafilter_limit_completeness.rel_meet_congr _ (by rw [inf_assoc S S' v, ← inf_assoc (S ⊓ v) S, inf_right_comm S v S, inf_idem])
  rw [poly_f, r1 (u κ), r1 (u' κ)]
  exact rel_additive_decomposition_le T ω hT hε hu hu' S (S ⊓ S') hS h_s_exists hSo hI hIs (inf_le_left.trans hSo) inf_le_left

end additive_combinatorics_sieve.Field
