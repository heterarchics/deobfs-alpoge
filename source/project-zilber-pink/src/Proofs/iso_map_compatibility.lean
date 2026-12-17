module
public import Proofs.jacobian_semimodule_laws
public import Proofs.closure_under_limits
public import Proofs.relation_sup_tendsto
public import Proofs.product_subobject_decomp
public import Proofs.valuation_scaling_identity
public import Proofs.submodule_cardinality_formula

@[expose] public section

noncomputable section
open scoped BigOperators ENNReal
open Filter Topology
namespace additive_combinatorics_sieve.Field
open entropy_decomposition_determinant

variable {O : Type} [CommRing O] {D : Type} [Fintype D]

namespace jacobian_semimodule_scaling
variable {T : ring_like_structure_on_relation} {ω : Module.Basis D ℤ O} {f : ℕ}

def field_instance_construction (hf : 0 < f) (p_ne_o : measure_preserving_embedding_structure T ω f) (B : field_structure_field_valuation_galois T ω f) : ring_like_structure_on_relation where
  tostrict_complete_distance := p_ne_o.Q
  o := p_ne_o.unit_of_not_dvd_O B
  L := finite_rel_sublattice p_ne_o B
  o_in_C_unit := pow_in_finite_rel
  fin := rel_pow_finite_jacobian_semimodule_scaling hf
  Q_preserved_under_inf_preimage := inf_mul_mem_cone
  map_sup_mem_2 := map_sup_mem_cone
  map_mem' t s h := by classical exact map_and_mul_mem_cone t s h
  sum_submodule_mem := product_set_closed_under_disjoint_union
  closed A A' hA h := membership_in_via_limit hf A A' hA h
  shift := shift_conjugated_by_iso p_ne_o B
  shift_add s t κ _ A := scaling_additive_composition_jacobian_semimodule_scaling s t κ A
  rel_shift_invariant s κ _ A A' := scaling_preserves_relation_jacobian_semimodule_scaling hf s κ A A'
  shift_bound s κ _ hs := scaling_pow_bound_and_relation_value hf s κ hs
  shift_commutes_with_ring_map s {ι κ} _ _ t A A' := by
    change scale_submodule p_ne_o (-s) (A.1.map t ⊔ A'.1) = (scale_submodule p_ne_o (-s) A.1).map t ⊔ scale_submodule p_ne_o (-s) A'.1
    rw [scalar_sup_additive _ (map_mem_semimodule t _ A.2.1) A'.2.1, scalar_map_commute _ t A.2.1]
  norm_bound s {ι κ} _ _ t A A' := by
    change scale_submodule p_ne_o (-s) (A.1 ⊓ A'.1.preimage_2 t) = scale_submodule p_ne_o (-s) A.1 ⊓ (scale_submodule p_ne_o (-s) A'.1).preimage_2 t
    exact scalar_inf_mul_commute _ t A.2.1 A'.2.1
  det_mul_swap r {ι κ} _ _ _ t s h A := by
    classical
    exact ⟨scalar_map_commute _ t A.2.1, scalar_mul_commute_jacobian_semimodule_scaling _ h A.2.1⟩
  norm_mul_2 r {ι κ} _ _ A A' := by
    change scale_submodule p_ne_o (-r) (A.1.sum_submodule A'.1) = (scale_submodule p_ne_o (-r) A.1).sum_submodule (scale_submodule p_ne_o (-r) A'.1)
    exact scaling_commutes_with_subtraction _ A.2.1 A'.2.1
  C := all_germs_degenerate p_ne_o B
  pointwise_bound := cone_le_semimodule
  bot_mem' _ _ := bot_mem_semimodule
  map_preserves := map_mem_semimodule
  inf_map_2 := inf_mul_mem_semimodule
  sum_submodule_mem_2 := sum_set_closed_under_disjoint_union
  nat_poly_bound_growth_bound_predicates r := fun A => scale_submodule p_ne_o r A
  power_in_span r := fun S hS => scale_preserves_admissible hS r
  h_power_shift t := fun A => by
    change scale_submodule p_ne_o t A.1 = scale_submodule p_ne_o (-(-t)) A.1
    rw [neg_neg]
  infl_bound_via t ht := fun S hS => scalar_le_id_semimodule t ht S hS
  join_shift t φ := fun S hS => scalar_sup_distributivity t φ S hS
  sup_power_mem φ := fun S hS => sup_scalar_pow_mem_cone φ S hS
  rel_pow_join_formula := rel_sup_formula hf
  limit S hS h := existence_of_sup_decomposition hf S hS h
  tails := rel_tendsto_zero_jacobian_semimodule_scaling hf

variable {p_ne_o : measure_preserving_embedding_structure T ω f} {B : field_structure_field_valuation_galois T ω f} {κ κ' : Type} [Fintype κ] [Fintype κ']

theorem J_map_iso_compat (t : Matrix κ' κ O) (S : p_ne_o.Q.tomatroid_structure_entropy_decomposition_determinant_4.Sub κ) :
    p_ne_o.J κ' (p_ne_o.iso κ' (((p_ne_o.iso κ).symm S).map t)) = subobject_map_matrix T ω t (p_ne_o.J κ S) := by
  have h := p_ne_o.matrix_sub_property t ((p_ne_o.iso κ).symm S)
  rwa [OrderIso.apply_symm_apply] at h

theorem J_comap_iso_compat (t : Matrix κ' κ O) (S : p_ne_o.Q.tomatroid_structure_entropy_decomposition_determinant_4.Sub κ') :
    p_ne_o.J κ (p_ne_o.iso κ (((p_ne_o.iso κ').symm S).preimage_2 t)) = subobject_comap_matrix T ω t (p_ne_o.J κ' S) := by
  have h := p_ne_o.field_reduction_2 t ((p_ne_o.iso κ').symm S)
  rwa [OrderIso.apply_symm_apply] at h

theorem iso_preserves_C_members (t : Matrix κ' κ O) : ∀ S ∈ all_germs_degenerate p_ne_o B κ, p_ne_o.iso κ' (((p_ne_o.iso κ).symm S).map t) ∈ all_germs_degenerate p_ne_o B κ' := by
  intro S hS
  refine ⟨?_, ?_⟩ <;> rw [J_map_iso_compat]
  exacts [T.map_preserves _ _ hS.1, field_structure_field_valuation_galois.monotone_predicate_le.graph_is_open B hS.2 t]

theorem inf_iso_mem_C (t : Matrix κ' κ O) : ∀ S ∈ all_germs_degenerate p_ne_o B κ, ∀ S' ∈ all_germs_degenerate p_ne_o B κ',
    S ⊓ p_ne_o.iso κ (((p_ne_o.iso κ').symm S').preimage_2 t) ∈ all_germs_degenerate p_ne_o B κ := by
  intro S hS S' hS'
  refine ⟨?_, ?_⟩ <;> rw [p_ne_o.embedding_preserves_inf, J_comap_iso_compat]
  exacts [T.inf_map_2 _ _ hS.1 _ hS'.1, field_structure_field_valuation_galois.monotone_predicate_le.mono B hS.2 inf_le_left]

theorem shift_commutes_with_iso_map (r : ℝ) (t : Matrix κ' κ O) {S : p_ne_o.Q.tomatroid_structure_entropy_decomposition_determinant_4.Sub κ} (hS : S ∈ all_germs_degenerate p_ne_o B κ) :
    scale_submodule p_ne_o r (p_ne_o.iso κ' (((p_ne_o.iso κ).symm S).map t)) = p_ne_o.iso κ' (((p_ne_o.iso κ).symm (scale_submodule p_ne_o r S)).map t) := by
  apply (p_ne_o.J κ').injective
  rw [scale_J_commutes (iso_preserves_C_members t S hS), J_map_iso_compat, J_map_iso_compat, scale_J_commutes hS]
  exact ring_like_structure_on_relation.phi_map_matrix_commutes _ _ hS.1

theorem shift_commutes_with_iso_comap_inf (r : ℝ) (t : Matrix κ' κ O) {S : p_ne_o.Q.tomatroid_structure_entropy_decomposition_determinant_4.Sub κ} (hS : S ∈ all_germs_degenerate p_ne_o B κ)
    {S' : p_ne_o.Q.tomatroid_structure_entropy_decomposition_determinant_4.Sub κ'} (hS' : S' ∈ all_germs_degenerate p_ne_o B κ') :
    scale_submodule p_ne_o r (S ⊓ p_ne_o.iso κ (((p_ne_o.iso κ').symm S').preimage_2 t)) =
      scale_submodule p_ne_o r S ⊓ p_ne_o.iso κ (((p_ne_o.iso κ').symm (scale_submodule p_ne_o r S')).preimage_2 t) := by
  apply (p_ne_o.J κ).injective
  rw [scale_J_commutes (inf_iso_mem_C t S hS S' hS'), p_ne_o.embedding_preserves_inf, p_ne_o.embedding_preserves_inf, J_comap_iso_compat, J_comap_iso_compat, scale_J_commutes hS, scale_J_commutes hS']
  exact ring_like_structure_on_relation.translate_inf_matrix_action _ _ hS.1 hS'.1

theorem op_const_le_top (t : Matrix κ' κ O) :
    p_ne_o.iso κ' (((p_ne_o.iso κ).symm ((p_ne_o.unit_of_not_dvd_O B).pow κ)).map t) ≤ (p_ne_o.unit_of_not_dvd_O B).pow κ' := by
  rw [← (p_ne_o.J κ').le_iff_le, J_map_iso_compat, jacobian_of_power_is_unit, jacobian_of_power_is_unit]
  exact B.op t

end jacobian_semimodule_scaling

theorem dedekind_basis_existence [IsDedekindDomain O] {T : ring_like_structure_on_relation} {ω : Module.Basis D ℤ O} {P : Nat.Primes}
    (hT : T.scalar_map_padic_val_property P) {ε : ℕ → O} (hε : telescoping_sequence P ε) (𝔓 : Ideal O) [𝔓.IsPrime] (val : O → ℕ)
    (complex_sign_to_zmod2 : ∀ a : O, a ≠ 0 → ∀ n : ℕ, a ∈ 𝔓 ^ n ↔ n ≤ val a) (hP : val ((P : ℕ) : O) = 1)
    (epsilon_minus_one_mem : ∀ N : ℕ, ε N - 1 ∈ 𝔓 ^ N)
    (hε0 : ∀ (N : ℕ) (h_prime_ideal_2 : Ideal O), h_prime_ideal_2.IsPrime → ((P : ℕ) : O) ∈ h_prime_ideal_2 → h_prime_ideal_2 ≠ 𝔓 → ε N ∈ h_prime_ideal_2 ^ N)
    {u : ∀ (κ : Type) [Fintype κ], T.Sub (κ × D)} (hu : coherent_subobject_family T ω ε u) (f : ℕ) (hf : 0 < f)
    (hcard : Nat.card (O ⧸ 𝔓) = (P : ℕ) ^ f)
    (differentiability_of_matrix_determinant : ∀ {ι : Type} [Fintype ι] [DecidableEq ι] (p : Matrix ι ι ℤ), p.det ≠ 0 →
      T.rel (T.o.pow ι) ((T.o.pow ι).map p) = (padicValInt P p.det : ℕ)) :
    ∃ B : field_structure_field_valuation_galois T ω f, B.u = u := by
  classical
  have hε' : telescoping_sequence P (fun N => 1 - ε N) := by
    intro N
    obtain ⟨h1, h2⟩ := hε N
    refine ⟨?_, ?_⟩
    · have e : (1 - ε N) * (1 - ε N) - (1 - ε N) = ε N * ε N - ε N := by ring
      rw [e]
      exact h1
    · have e : (1 - ε (N + 1)) - (1 - ε N) = -(ε (N + 1) - ε N) := by ring
      rw [e]
      exact neg_mem_iff.mpr h2
  obtain ⟨u', hu'⟩ := exists_sub_with_property T ω hT hε'
  exact ⟨{ u := u, u' := u'
           pure := fun κ _ => (sub_satisfies_two_properties T ω hT hε hu).1
           pure' := fun κ _ => (sub_satisfies_two_properties T ω hT hε' hu').1
           u_range_countable := fun κ _ _ => (sub_satisfies_two_properties T ω hT hε hu).2
           stable_under_scalars_2 := fun κ _ _ => (sub_satisfies_two_properties T ω hT hε' hu').2
           op := fun t => matrix_action_le_sub T ω hT hε hu t
           sup := fun κ _ => (sup_inf_complement_decomposition T ω hT hε hu hu').1
           inf := fun κ _ => (sup_inf_complement_decomposition T ω hT hε hu hu').2
           rk := fun κ _ => sub_module_card_formula hT hε 𝔓 val complex_sign_to_zmod2 hP epsilon_minus_one_mem hε0 hu f hf hcard differentiability_of_matrix_determinant κ }, rfl⟩

end additive_combinatorics_sieve.Field
