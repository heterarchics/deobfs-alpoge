module
public import Proofs.torsion_subgroup_construction
public import Proofs.scalar_matrix_trace_identities
public import Proofs.lattice_map_properties
public import Proofs.good_submodule_lattice
public import Proofs.scalar_matrix_subobject_map
public import Proofs.basis_matrix_lift_properties
public import Proofs.shift_monotone_convexity
public import Proofs.lattice_shift_flow
public import Proofs.padic_relative_measure
public import Proofs.submodule_relation_lattice

namespace entropy_decomposition_determinant.structure_equiv_lift
end entropy_decomposition_determinant.structure_equiv_lift
open entropy_decomposition_determinant.structure_equiv_lift

@[expose] public section

noncomputable section
open scoped BigOperators NumberField ENNReal
namespace additive_combinatorics_sieve.Field.scalar_matrix_subobject_padic
open entropy_decomposition_determinant additive_combinatorics_sieve.Field

section Closed
variable {O : Type} [CommRing O] {D : Type} [Fintype D] (T : ring_like_structure_on_relation) (ω : Module.Basis D ℤ O)

theorem congruence_mod_P_pow_N_implies_entry_congruence {κ : Type} [Fintype κ] [DecidableEq κ] {P N : ℕ} {a b : O}
    (h : a - b ∈ Ideal.span {(P : O) ^ N}) (k i : κ × D) :
    ((P : ℤ) ^ N) ∣ at_4 ω (a • (1 : Matrix κ κ O)) k i - at_4 ω (b • (1 : Matrix κ κ O)) k i := by
  obtain ⟨d, hd⟩ := Ideal.mem_span_singleton'.mp h
  refine ⟨ω.repr (d * (1 : Matrix κ κ O) k.1 i.1 * ω i.2) k.2, ?_⟩
  simp only [at_4, Matrix.smul_apply, smul_eq_mul]
  rw [← Finsupp.sub_apply, ← map_sub, ← sub_mul, ← sub_mul, ← hd]
  have e : d * (P : O) ^ N * (1 : Matrix κ κ O) k.1 i.1 * ω i.2
      = ((P : ℤ) ^ N) • (d * (1 : Matrix κ κ O) k.1 i.1 * ω i.2) := by
    rw [zsmul_eq_mul]; push_cast; ring
  rw [e, map_zsmul, Finsupp.smul_apply, smul_eq_mul]

theorem zero_is_bot_scalar_matrix_subobject_padic {κ : Type} [Fintype κ] [DecidableEq κ] (S : T.Sub (κ × D)) :
    scalar_matrix_subobject_map T ω (0 : O) S = ⊥ := by
  have e : at_4 ω ((0 : O) • (1 : Matrix κ κ O)) = 0 := by
    ext p q; simp [at_4]
  simp only [scalar_matrix_subobject_map, subobject_map_matrix, e, matroid_structure_entropy_decomposition_determinant_4.Sub.sub_map_zero_eq_bot]

theorem multiplicative_composition_scalar_matrix_subobject_padic {κ : Type} [Fintype κ] [DecidableEq κ] (a b : O) (S : T.Sub (κ × D)) :
    scalar_matrix_subobject_map T ω a (scalar_matrix_subobject_map T ω b S) = scalar_matrix_subobject_map T ω (a * b) S := by
  classical
  have e : at_4 ω (a • (1 : Matrix κ κ O)) * at_4 ω (b • (1 : Matrix κ κ O)) =
      at_4 ω ((a * b) • (1 : Matrix κ κ O)) := by
    rw [← map_multiplicative_on_matrix_product, Matrix.smul_mul, Matrix.one_mul, smul_smul]
  simp only [scalar_matrix_subobject_map, subobject_map_matrix, matroid_structure_entropy_decomposition_determinant_4.Sub.sub_map_map_comp, e]

theorem padic_val_of_prime_pow (P : Nat.Primes) (N : ℕ) :
    padicValInt (P : ℕ) (((P : ℕ) : ℤ) ^ N) = N := by
  haveI := Fact.mk P.2
  simp [padicValInt, Int.natAbs_pow, padicValNat.prime_pow]

theorem ideal_membership_subobject_bound {κ : Type} [Fintype κ] [DecidableEq κ] {P : Nat.Primes} (hT : T.scalar_map_padic_val_property P)
    {η : ℕ → O} {v : ∀ (κ : Type) [Fintype κ], T.Sub (κ × D)} (boolean_component_weight : coherent_subobject_family T ω η v) (a : O) (N : ℕ)
    (h : a * η N ∈ Ideal.span {((P : ℕ) : O) ^ N}) :
    scalar_matrix_subobject_map T ω a (v κ) ≤ T.nat_poly_bound_growth_bound_predicates N (T.o.pow (κ × D)) := by
  have h1 : v κ ≤ scalar_matrix_subobject_map T ω (η N) (T.o.pow (κ × D)) ⊔ T.nat_poly_bound_growth_bound_predicates N (T.o.pow (κ × D)) := by
    rw [← ((boolean_component_weight κ).2 N)]; exact le_sup_left
  refine (matroid_structure_entropy_decomposition_determinant_4.Sub.sub_map_mono _ h1).trans ?_
  rw [matroid_structure_entropy_decomposition_determinant_4.Sub.l_modular_identity]
  change scalar_matrix_subobject_map T ω a (scalar_matrix_subobject_map T ω (η N) (T.o.pow (κ × D))) ⊔ _ ≤ _
  rw [multiplicative_composition_scalar_matrix_subobject_padic]
  refine sup_le ?_ (flow_shift_convergence.shift_power_map_bound (T := T) (N : ℝ) (at_4 ω (a • (1 : Matrix κ κ O))))
  have h2 := padic_matrix_height_bounds.sub_module_map_congruence_bound_padic_matrix_height_bounds_3 (T := T) hT (c := ((P : ℕ) : ℤ) ^ N)
    (pow_ne_zero _ (by exact_mod_cast P.2.ne_zero))
    (t := at_4 ω ((a * η N) • (1 : Matrix κ κ O))) (t' := at_4 ω ((0 : O) • (1 : Matrix κ κ O)))
    (fun k i => congruence_mod_P_pow_N_implies_entry_congruence ω (by rwa [sub_zero]) k i) (le_refl (T.o.pow (κ × D)))
  rw [padic_val_of_prime_pow] at h2
  refine h2.trans (sup_le ?_ le_rfl)
  have h3 := zero_is_bot_scalar_matrix_subobject_padic T ω (T.o.pow (κ × D))
  simp only [scalar_matrix_subobject_map, subobject_map_matrix] at h3
  rw [h3]
  exact bot_le

theorem relation_equality_via_telescoping_epsilon [IsDedekindDomain O] {P : Nat.Primes} (hT : T.scalar_map_padic_val_property P) {ε : ℕ → O}
    (hε : telescoping_sequence P ε) (𝔓 : Ideal O) [𝔓.IsPrime] (val : O → ℕ)
    (complex_sign_to_zmod2 : ∀ a : O, a ≠ 0 → ∀ n : ℕ, a ∈ 𝔓 ^ n ↔ n ≤ val a) (hP : val ((P : ℕ) : O) = 1)
    (epsilon_minus_one_mem : ∀ N : ℕ, ε N - 1 ∈ 𝔓 ^ N)
    (hε0 : ∀ (N : ℕ) (h_prime_ideal_2 : Ideal O), h_prime_ideal_2.IsPrime → ((P : ℕ) : O) ∈ h_prime_ideal_2 → h_prime_ideal_2 ≠ 𝔓 → ε N ∈ h_prime_ideal_2 ^ N)
    {u u' : ∀ (κ : Type) [Fintype κ], T.Sub (κ × D)} (hu : coherent_subobject_family T ω ε u)
    (hu' : coherent_subobject_family T ω (fun N => 1 - ε N) u') {κ κ' : Type} [Fintype κ] [Fintype κ'] [DecidableEq κ]
    [DecidableEq κ'] (t : Matrix κ' κ O) (B : T.Sub (κ × D)) (hB : B ∈ T.C (κ × D)) (hBs : stable_under_scalars T ω B)
    (h_ball_open : B ≤ T.o.pow (κ × D)) :
    T.rel (B.map (at_4 ω (ε 1 • t))) (T.nat_poly_bound_growth_bound_predicates 1 (T.o.pow (κ' × D))) =
      T.rel (subobject_map_matrix T ω t (B ⊓ u κ)) (T.nat_poly_bound_growth_bound_predicates 1 (u κ')) := by
  classical
  have hε' : telescoping_sequence (P : ℕ) (fun N => 1 - ε N) := by
    intro N
    refine ⟨?_, ?_⟩
    · convert (hε N).1 using 1; ring
    · convert neg_mem (hε N).2 using 1; ring
  have kernel_nonzero : (1 : O) ∉ 𝔓 := fun h1 => (inferInstance : 𝔓.IsPrime).ne_top ((Ideal.eq_top_iff_one _).2 h1)
  have he1 : ε 1 - 1 ∈ 𝔓 := by simpa using epsilon_minus_one_mem 1
  have h_epsilon_bound_3 : ε 1 ∉ 𝔓 := fun hm => kernel_nonzero (by have := 𝔓.sub_mem hm he1; rwa [sub_sub_cancel] at this)
  have h_eps_zero : ε 1 ≠ 0 := fun h0 => h_epsilon_bound_3 (h0 ▸ 𝔓.zero_mem)
  have cons_le_sum_pairs : val (ε 1) = 0 := by
    by_contra boolean_component_weight
    exact h_epsilon_bound_3 (by simpa using (complex_sign_to_zmod2 _ h_eps_zero 1).2 (Nat.one_le_iff_ne_zero.2 boolean_component_weight))
  have bound_monotone_exponent := sub_satisfies_two_properties T ω hT hε hu (κ := κ)
  have hvp := sub_satisfies_two_properties T ω hT hε hu (κ := κ')
  have hcompl := sup_inf_complement_decomposition T ω hT hε hu hu' (κ := κ')
  have h_bounded_2 : B ⊓ u κ ∈ T.C (κ × D) := Sublattice.inf_mem hB bound_monotone_exponent.1.1
  have hs : scalar_matrix_subobject_map T ω (ε 1) (B ⊓ u κ) = B ⊓ u κ := by
    rw [valuation_identity_at_prime T ω hT hε 𝔓 val complex_sign_to_zmod2 hP epsilon_minus_one_mem hε0 hu (B ⊓ u κ) h_bounded_2 (is_good_submodule_inf hBs bound_monotone_exponent.2) 0
      (by rw [neg_zero, ring_like_structure_on_relation.shift_zero_eq_id_shift_lift_convexity bound_monotone_exponent.1.1]; exact inf_le_right) (ε 1) h_eps_zero, cons_le_sum_pairs, Nat.cast_zero,
      ring_like_structure_on_relation.shift_zero_eq_id_shift_lift_convexity h_bounded_2]
  have hX1 : (B ⊓ u κ).map (at_4 ω (ε 1 • t)) = subobject_map_matrix T ω t (B ⊓ u κ) := by
    have e1 : ε 1 • t = t * (ε 1 • (1 : Matrix κ κ O)) := by rw [Matrix.mul_smul, Matrix.mul_one]
    rw [e1, map_multiplicative_on_matrix_product, ← matroid_structure_entropy_decomposition_determinant_4.Sub.sub_map_map_comp]
    change subobject_map_matrix T ω t (scalar_matrix_subobject_map T ω (ε 1) (B ⊓ u κ)) = _
    rw [hs]
  have h_subobject_map_le : subobject_map_matrix T ω t (B ⊓ u κ) ≤ u κ' :=
    (matroid_structure_entropy_decomposition_determinant_4.Sub.sub_map_mono _ inf_le_right).trans (matrix_action_le_sub T ω hT hε hu t)
  have h_map_le_u_prime : (B ⊓ u' κ).map (at_4 ω (ε 1 • t)) ≤ u' κ' :=
    (matroid_structure_entropy_decomposition_determinant_4.Sub.sub_map_mono _ inf_le_right).trans (matrix_action_le_sub T ω hT hε' hu' (ε 1 • t))
  have h_map_le_power : (B ⊓ u' κ).map (at_4 ω (ε 1 • t)) ≤ T.nat_poly_bound_growth_bound_predicates 1 (T.o.pow (κ' × D)) := by
    have e2 : ε 1 • t = (ε 1 • (1 : Matrix κ' κ' O)) * t := by rw [Matrix.smul_mul, Matrix.one_mul]
    rw [e2, map_multiplicative_on_matrix_product, ← matroid_structure_entropy_decomposition_determinant_4.Sub.sub_map_map_comp]
    refine (matroid_structure_entropy_decomposition_determinant_4.Sub.sub_map_mono _ ((matroid_structure_entropy_decomposition_determinant_4.Sub.sub_map_mono _ inf_le_right).trans
      (matrix_action_le_sub T ω hT hε' hu' t))).trans ?_
    have H_product_rule : ε 1 * (1 - ε 1) ∈ Ideal.span {((P : ℕ) : O) ^ 1} := by
      convert neg_mem (hε 1).1 using 1; ring
    have := ideal_membership_subobject_bound T ω (κ := κ') hT hu' (ε 1) 1 H_product_rule
    rw [Nat.cast_one] at this
    exact this
  have hX : B.map (at_4 ω (ε 1 • t)) = subobject_map_matrix T ω t (B ⊓ u κ) ⊔ (B ⊓ u' κ).map (at_4 ω (ε 1 • t)) := by
    conv_lhs => rw [decomposition_via_complementary T ω hT hε hu hu' B hB hBs h_ball_open]
    rw [matroid_structure_entropy_decomposition_determinant_4.Sub.l_modular_identity, hX1]
  have intro_arg : B.map (at_4 ω (ε 1 • t)) ∈ T.C (κ' × D) := T.map_preserves _ B hB
  have hXs : stable_under_scalars T ω (B.map (at_4 ω (ε 1 • t))) := is_good_submodule_matrix_map (ε 1 • t) hBs
  have h_subset_orbit : B.map (at_4 ω (ε 1 • t)) ≤ T.o.pow (κ' × D) :=
    (matroid_structure_entropy_decomposition_determinant_4.Sub.sub_map_mono _ h_ball_open).trans (pow_map_matrix_bound _)
  have p_mem_prime : T.nat_poly_bound_growth_bound_predicates 1 (T.o.pow (κ' × D)) ∈ T.C (κ' × D) := T.power_in_span 1 _ ring_like_structure_on_relation.pow_in_class
  have hPs : stable_under_scalars T ω (T.nat_poly_bound_growth_bound_predicates 1 (T.o.pow (κ' × D))) := fun a =>
    flow_shift_convergence.shift_power_map_bound (T := T) 1 _
  have h_proj_orth : T.nat_poly_bound_growth_bound_predicates 1 (T.o.pow (κ' × D)) ≤ T.o.pow (κ' × D) := T.infl_bound_via 1 zero_le_one _ ring_like_structure_on_relation.pow_in_class
  have hm1 : (subobject_map_matrix T ω t (B ⊓ u κ) ⊔ (B ⊓ u' κ).map (at_4 ω (ε 1 • t))) ⊓ u κ' = subobject_map_matrix T ω t (B ⊓ u κ) := by
    rw [sup_inf_assoc_of_le _ h_subobject_map_le]
    have e : (B ⊓ u' κ).map (at_4 ω (ε 1 • t)) ⊓ u κ' = ⊥ := by
      rw [eq_bot_iff, ← hcompl.2]
      exact le_inf inf_le_right (inf_le_left.trans h_map_le_u_prime)
    rw [e, sup_bot_eq]
  have exponential_inverse_for_level_two : (subobject_map_matrix T ω t (B ⊓ u κ) ⊔ (B ⊓ u' κ).map (at_4 ω (ε 1 • t))) ⊓ u' κ' =
      (B ⊓ u' κ).map (at_4 ω (ε 1 • t)) := by
    rw [sup_comm, sup_inf_assoc_of_le _ h_map_le_u_prime]
    have e : subobject_map_matrix T ω t (B ⊓ u κ) ⊓ u' κ' = ⊥ := by
      rw [eq_bot_iff, ← hcompl.2]
      exact le_inf (inf_le_left.trans h_subobject_map_le) inf_le_right
    rw [e, sup_bot_eq]
  have hp1 : T.nat_poly_bound_growth_bound_predicates 1 (T.o.pow (κ' × D)) ⊓ u κ' = T.nat_poly_bound_growth_bound_predicates 1 (u κ') := by
    rw [inf_comm]; exact hvp.1.2.2 1 zero_le_one
  have house_zero_eq_zero_house_function_and_theta_polynomials : T.rel ((B ⊓ u' κ).map (at_4 ω (ε 1 • t))) (T.nat_poly_bound_growth_bound_predicates 1 (T.o.pow (κ' × D)) ⊓ u' κ') = 0 := by
    have hle : (B ⊓ u' κ).map (at_4 ω (ε 1 • t)) ≤ T.nat_poly_bound_growth_bound_predicates 1 (T.o.pow (κ' × D)) ⊓ u' κ' := le_inf h_map_le_power h_map_le_u_prime
    rw [ultrafilter_limit_completeness.rel_meet_congr _ (show (B ⊓ u' κ).map (at_4 ω (ε 1 • t)) ⊓ (T.nat_poly_bound_growth_bound_predicates 1 (T.o.pow (κ' × D)) ⊓ u' κ') =
      (B ⊓ u' κ).map (at_4 ω (ε 1 • t)) ⊓ (B ⊓ u' κ).map (at_4 ω (ε 1 • t)) by rw [inf_idem, inf_eq_left.2 hle]),
      ultrafilter_limit_completeness.rel_self_zero_ultrafilter_limit_completeness]
  rw [rel_additive_decomposition_field_valuation_galois T ω hT hε hu hu' _ _ intro_arg hXs h_subset_orbit p_mem_prime hPs h_proj_orth, hX, hm1, exponential_inverse_for_level_two, hp1, house_zero_eq_zero_house_function_and_theta_polynomials, add_zero]

end Closed

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] (h : Ext L) (p : transcendental_witness L)
  {u u' : ∀ (κ : Type) [Fintype κ], (h.A.pl p.1.P).T.Sub (κ × h.D)} {f : ℕ}
  (reduction_data : field_reduction_structure (h.A.pl p.1.P).T h.ω p.1.P p.1.ker_2 u f)

theorem volume_scaling_by_degree (ε : ℕ → 𝓞 L) (hε : telescoping_sequence p.1.P ε) (epsilon_minus_one_mem : ∀ N : ℕ, ε N - 1 ∈ p.1.ker_2 ^ N)
    (hε0 : ∀ (N : ℕ) (h_prime_ideal_2 : Ideal (𝓞 L)), h_prime_ideal_2.IsPrime → ((p.1.P : ℕ) : 𝓞 L) ∈ h_prime_ideal_2 → h_prime_ideal_2 ≠ p.1.ker_2 →
      ε N ∈ h_prime_ideal_2 ^ N)
    (hu : coherent_subobject_family (h.A.pl p.1.P).T h.ω ε u) (hu' : coherent_subobject_family (h.A.pl p.1.P).T h.ω (fun N => 1 - ε N) u')
    (hcard : Nat.card (𝓞 L ⧸ p.1.ker_2) = (p.1.P : ℕ) ^ f) {κ κ' : Type} [Fintype κ] [Fintype κ'] [DecidableEq κ] [DecidableEq κ'] (t : Matrix κ' κ (𝓞 L)) (S : h.W.M.Sub κ) :
    (h.A.pl p.1.P).T.rank_in_subset ((h.A.conjugate_tau p.1.P (h.e κ S)).map (at_4 h.ω (ε 1 • t))) =
      (f : ℝ) * reduction_data.T'.rank_in_subset (reduction_data.iso κ' (((reduction_data.iso κ).symm (h.def_torsion_subgroup p reduction_data S)).map t)) := by
  classical
  haveI : p.1.ker_2.IsPrime := RingHom.ker_isPrime p.1.ι
  have hT : (h.A.pl p.1.P).T.scalar_map_padic_val_property p.1.P := h.pl_prime_property p.1.P
  have left_kernel_of_one_minus_eps := Ext.torsion_subgroup_J_invariant h p reduction_data ε hε epsilon_minus_one_mem hε0 hu hu' hcard S
  have d_pow_d_pos := (h.A.approx_dual_basis p.1.P (h.e κ S)).1
  have hBs := h.localized_e_is_good p.1.P S
  have h_algebra_map_eq_2 : (f : ℝ) * reduction_data.T'.rank_in_subset (reduction_data.iso κ' (((reduction_data.iso κ).symm (h.def_torsion_subgroup p reduction_data S)).map t)) =
      ((h.A.pl p.1.P).T.rel (subobject_map_matrix (h.A.pl p.1.P).T h.ω t (h.A.conjugate_tau p.1.P (h.e κ S) ⊓ u κ))
        ((h.A.pl p.1.P).T.nat_poly_bound_growth_bound_predicates 1 (u κ'))).toReal := by
    rw [ring_like_structure_on_relation.rank_in_subset, ← left_kernel_of_one_minus_eps, ← reduction_data.matrix_sub_property, ← reduction_data.j_kappa_eq_u κ', ← reduction_data.p_power_in_j_filtration 1 (reduction_data.T'.o.pow κ') ring_like_structure_on_relation.pow_in_class, reduction_data.rel_scaling,
      ENNReal.toReal_mul, ENNReal.toReal_natCast]
  rw [h_algebra_map_eq_2, ring_like_structure_on_relation.rank_in_subset]
  congr 1
  exact relation_equality_via_telescoping_epsilon (h.A.pl p.1.P).T h.ω hT hε p.1.ker_2 reduction_data.val reduction_data.val_residue_exists reduction_data.val_eq_one_4 epsilon_minus_one_mem hε0 hu hu' t _
    d_pow_d_pos.1 hBs d_pow_d_pos.2.1

end additive_combinatorics_sieve.Field.scalar_matrix_subobject_padic
