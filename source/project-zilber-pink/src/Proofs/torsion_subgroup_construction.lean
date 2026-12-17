module
public import Proofs.good_submodule_lattice
public import Proofs.padic_ideal_norm_measure
public import Proofs.padic_norm_matrix_identity

namespace entropy_decomposition_determinant.structure_equiv_lift
end entropy_decomposition_determinant.structure_equiv_lift
open entropy_decomposition_determinant.structure_equiv_lift

@[expose] public section

noncomputable section
open scoped BigOperators NumberField ENNReal
namespace additive_combinatorics_sieve.Field
open entropy_decomposition_determinant

namespace Ext
variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] (h : Ext L)

variable (p : transcendental_witness L) {u u' : ∀ (κ : Type) [Fintype κ], (h.A.pl p.1.P).T.Sub (κ × h.D)} {f : ℕ}
  (reduction_data : field_reduction_structure (h.A.pl p.1.P).T h.ω p.1.P p.1.ker_2 u f)

def def_torsion_subgroup {κ : Type} [Fintype κ] (S : h.W.M.Sub κ) : reduction_data.T'.Sub κ :=
  reduction_data.J_inverse_jacobian_operator ((h.A.conjugate_tau p.1.P (h.e κ S)) ⊓ u κ)

theorem torsion_subgroup_characterization {ε : ℕ → 𝓞 L} (hε : telescoping_sequence p.1.P ε) (hu : coherent_subobject_family (h.A.pl p.1.P).T h.ω ε u)
    {κ : Type} [Fintype κ] [DecidableEq κ] (S : h.W.M.Sub κ) :
    reduction_data.J κ (h.def_torsion_subgroup p reduction_data S) = h.A.conjugate_tau p.1.P (h.e κ S) ⊓ u κ :=
  reduction_data.J_left_inverse_on_good (is_good_submodule_inf (h.localized_e_is_good _ S) (sub_satisfies_two_properties _ _ (h.pl_prime_property _) hε hu).2)

theorem torsion_subgroup_membership {ε : ℕ → 𝓞 L} (hε : telescoping_sequence p.1.P ε) (hu : coherent_subobject_family (h.A.pl p.1.P).T h.ω ε u)
    {κ : Type} [Fintype κ] [DecidableEq κ] (S : h.W.M.Sub κ) : h.def_torsion_subgroup p reduction_data S ∈ reduction_data.T'.C κ := by
  rw [reduction_data.J_int_cast_eq_J_complex, h.torsion_subgroup_characterization p reduction_data hε hu S]
  refine ⟨((h.A.pl p.1.P).T.C (κ × h.D)).inf_mem (h.A.approx_dual_basis _ _).1.1 (hu κ).1, ?_⟩
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [Filter.eventually_ge_atTop (0 : ℝ)] with φ hφ
  refine ((h.A.pl p.1.P).T.rel_zero_of_le ?_).symm
  calc h.A.conjugate_tau p.1.P (h.e κ S) ⊓ u κ ≤ u κ := inf_le_right
    _ = (h.A.pl p.1.P).T.nat_poly_bound_growth_bound_predicates 0 (u κ) := (ring_like_structure_on_relation.shift_zero_eq_id_shift_lift_convexity (T := (h.A.pl p.1.P).T) (hu κ).1).symm
    _ ≤ (h.A.pl p.1.P).T.nat_poly_bound_growth_bound_predicates (-φ) (u κ) := ring_like_structure_on_relation.antitone_in_time (T := (h.A.pl p.1.P).T) (by linarith) (hu κ).1

theorem torsion_subgroup_J_invariant (ε : ℕ → 𝓞 L) (hε : telescoping_sequence p.1.P ε) (epsilon_minus_one_mem : ∀ N : ℕ, ε N - 1 ∈ p.1.ker_2 ^ N)
    (hε0 : ∀ (N : ℕ) (h_prime_ideal_2 : Ideal (𝓞 L)), h_prime_ideal_2.IsPrime → ((p.1.P : ℕ) : 𝓞 L) ∈ h_prime_ideal_2 → h_prime_ideal_2 ≠ p.1.ker_2 →
      ε N ∈ h_prime_ideal_2 ^ N)
    (hu : coherent_subobject_family (h.A.pl p.1.P).T h.ω ε u) (hu' : coherent_subobject_family (h.A.pl p.1.P).T h.ω (fun N => 1 - ε N) u')
    (hcard : Nat.card (𝓞 L ⧸ p.1.ker_2) = (p.1.P : ℕ) ^ f) {κ : Type} [Fintype κ] (S : h.W.M.Sub κ) :
    reduction_data.J κ (h.def_torsion_subgroup p reduction_data S) = h.A.conjugate_tau p.1.P (h.e κ S) ⊓ u κ := by
  classical
  exact h.torsion_subgroup_characterization p reduction_data hε hu S

theorem torsion_subgroup_monotone_field_ext_galois_submodule (ε : ℕ → 𝓞 L) (hε : telescoping_sequence p.1.P ε) (epsilon_minus_one_mem : ∀ N : ℕ, ε N - 1 ∈ p.1.ker_2 ^ N)
    (hε0 : ∀ (N : ℕ) (h_prime_ideal_2 : Ideal (𝓞 L)), h_prime_ideal_2.IsPrime → ((p.1.P : ℕ) : 𝓞 L) ∈ h_prime_ideal_2 → h_prime_ideal_2 ≠ p.1.ker_2 →
      ε N ∈ h_prime_ideal_2 ^ N)
    (hu : coherent_subobject_family (h.A.pl p.1.P).T h.ω ε u) (hu' : coherent_subobject_family (h.A.pl p.1.P).T h.ω (fun N => 1 - ε N) u')
    (hcard : Nat.card (𝓞 L ⧸ p.1.ker_2) = (p.1.P : ℕ) ^ f) {κ : Type} [Fintype κ] : Monotone (h.def_torsion_subgroup p reduction_data (κ := κ)) := by
  classical
  intro S S' h_eq_6
  apply (reduction_data.J κ).le_iff_le.1
  rw [h.torsion_subgroup_characterization p reduction_data hε hu, h.torsion_subgroup_characterization p reduction_data hε hu]
  exact inf_le_inf_right _ ((h.A.conjugate_tau _).monotone (OrderHomClass.mono _ h_eq_6))

theorem torsion_subgroup_properties (ε : ℕ → 𝓞 L) (hε : telescoping_sequence p.1.P ε) (epsilon_minus_one_mem : ∀ N : ℕ, ε N - 1 ∈ p.1.ker_2 ^ N)
    (hε0 : ∀ (N : ℕ) (h_prime_ideal_2 : Ideal (𝓞 L)), h_prime_ideal_2.IsPrime → ((p.1.P : ℕ) : 𝓞 L) ∈ h_prime_ideal_2 → h_prime_ideal_2 ≠ p.1.ker_2 →
      ε N ∈ h_prime_ideal_2 ^ N)
    (hu : coherent_subobject_family (h.A.pl p.1.P).T h.ω ε u) (hu' : coherent_subobject_family (h.A.pl p.1.P).T h.ω (fun N => 1 - ε N) u')
    (hcard : Nat.card (𝓞 L ⧸ p.1.ker_2) = (p.1.P : ℕ) ^ f) {κ : Type} [Fintype κ] (S : h.W.M.Sub κ) :
    reduction_data.T'.is_admissible_sub (h.def_torsion_subgroup p reduction_data S) ∧ reduction_data.T'.rank_in_subset (h.def_torsion_subgroup p reduction_data S) = finite_strict_complete_distance.theta_log_map S := by
  classical
  have hT : (h.A.pl p.1.P).T.scalar_map_padic_val_property p.1.P := h.pl_prime_property p.1.P
  have hm := h.torsion_subgroup_membership p reduction_data hε hu S
  have bound_monotone_exponent : (h.A.pl p.1.P).T.is_admissible_sub (u κ) := (sub_satisfies_two_properties (h.A.pl p.1.P).T h.ω hT hε hu).1
  have hB := (h.A.approx_dual_basis p.1.P (h.e κ S)).1
  have h_bounded_2 : (h.A.pl p.1.P).T.is_admissible_sub (h.A.conjugate_tau p.1.P (h.e κ S) ⊓ u κ) := hB.good_map_inter bound_monotone_exponent
  have hY : reduction_data.T'.is_admissible_sub (h.def_torsion_subgroup p reduction_data S) := by
    refine ⟨hm, ?_, fun r hr => ?_⟩
    · apply (reduction_data.J κ).le_iff_le.1
      rw [h.torsion_subgroup_characterization p reduction_data hε hu, reduction_data.j_kappa_eq_u]
      exact inf_le_right
    · apply (reduction_data.J κ).injective
      rw [reduction_data.J_preserves_inf_submodule_embedding_lattice_preservation, reduction_data.p_power_in_j_filtration r _ hm, reduction_data.p_power_in_j_filtration r _ (ring_like_structure_on_relation.pow_in_class (T := reduction_data.T') (ι := κ)), reduction_data.j_kappa_eq_u,
        h.torsion_subgroup_characterization p reduction_data hε hu, ← bound_monotone_exponent.2.2 r hr, ← inf_assoc, inf_right_idem, h_bounded_2.2.2 r hr]
  refine ⟨hY, ?_⟩
  have hf : f ≠ 0 := by
    rintro rfl
    rw [pow_zero] at hcard
    have hsub : Subsingleton (𝓞 L ⧸ p.1.ker_2) := (Nat.card_eq_one_iff_unique.1 hcard).1
    have h1 : (1 : 𝓞 L) ∈ p.1.ker_2 := (Ideal.Quotient.subsingleton_iff.1 hsub) ▸ Submodule.mem_top
    change (1 : 𝓞 L) ∈ RingHom.ker p.1.ι at h1
    exact one_ne_zero ((map_one p.1.ι).symm.trans (RingHom.mem_ker.1 h1))
  have hlg : 0 ≤ finite_strict_complete_distance.theta_log_map S := by
    have := finite_strict_complete_distance.val_strictMono_x.monotone (bot_le : (⊥ : h.W.M.Sub κ) ≤ S)
    rwa [finite_strict_complete_distance.rank_bot_zero] at this
  have hrel := reduction_data.rel_scaling (h.def_torsion_subgroup p reduction_data S) (reduction_data.T'.nat_poly_bound_growth_bound_predicates 1 (reduction_data.T'.o.pow κ))
  rw [h.torsion_subgroup_characterization p reduction_data hε hu, reduction_data.p_power_in_j_filtration 1 _ (ring_like_structure_on_relation.pow_in_class (T := reduction_data.T') (ι := κ)), reduction_data.j_kappa_eq_u,
    padic_valuation_norm_relation.measure_relation_f_times_m h p reduction_data ε hε epsilon_minus_one_mem hε0 hu hu' hcard S,
    ENNReal.ofReal_mul (Nat.cast_nonneg f), ENNReal.ofReal_natCast] at hrel
  have rational_in_zmultiples_implies_zero : (f : ℝ≥0∞) ≠ 0 := by exact_mod_cast hf
  have hY' := (ENNReal.mul_right_inj rational_in_zmultiples_implies_zero (ENNReal.natCast_ne_top f)).1 hrel
  show (reduction_data.T'.rel (h.def_torsion_subgroup p reduction_data S) (reduction_data.T'.nat_poly_bound_growth_bound_predicates 1 (reduction_data.T'.o.pow κ))).toReal = finite_strict_complete_distance.theta_log_map S
  rw [← hY', ENNReal.toReal_ofReal hlg]

theorem torsion_subgroup_meet_matrix (ε : ℕ → 𝓞 L) (hε : telescoping_sequence p.1.P ε) (epsilon_minus_one_mem : ∀ N : ℕ, ε N - 1 ∈ p.1.ker_2 ^ N)
    (hε0 : ∀ (N : ℕ) (h_prime_ideal_2 : Ideal (𝓞 L)), h_prime_ideal_2.IsPrime → ((p.1.P : ℕ) : 𝓞 L) ∈ h_prime_ideal_2 → h_prime_ideal_2 ≠ p.1.ker_2 →
      ε N ∈ h_prime_ideal_2 ^ N)
    (hu : coherent_subobject_family (h.A.pl p.1.P).T h.ω ε u) (hu' : coherent_subobject_family (h.A.pl p.1.P).T h.ω (fun N => 1 - ε N) u')
    (hcard : Nat.card (𝓞 L ⧸ p.1.ker_2) = (p.1.P : ℕ) ^ f) {κ κ' : Type} [Fintype κ] [Fintype κ'] (t : Matrix κ' κ (𝓞 L)) (S : h.W.M.Sub κ)
    (S' : h.W.M.Sub κ') :
    h.def_torsion_subgroup p reduction_data (S ⊓ S'.preimage_2 (toF t)) =
      h.def_torsion_subgroup p reduction_data S ⊓ reduction_data.iso κ (((reduction_data.iso κ').symm (h.def_torsion_subgroup p reduction_data S')).preimage_2 t) := by
  classical
  apply (reduction_data.J κ).injective
  rw [reduction_data.J_preserves_inf_submodule_embedding_lattice_preservation, reduction_data.field_reduction_2, h.torsion_subgroup_characterization p reduction_data hε hu, h.torsion_subgroup_characterization p reduction_data hε hu, h.torsion_subgroup_characterization p reduction_data hε hu,
    map_inf, h.e_commutes_with_preimage, h.A.image_intersection]
  unfold subobject_comap_matrix
  rw [matroid_structure_entropy_decomposition_determinant_4.Sub.sub_comap_inf]
  have huc : u κ ≤ (u κ').preimage_2 (at_4 h.ω t) :=
    matroid_structure_entropy_decomposition_determinant_4.Sub.map_le_iff_le_comap_2.1 (matrix_action_le_sub _ _ (h.pl_prime_property _) hε hu t)
  exact le_antisymm
    (le_inf (le_inf (inf_le_left.trans inf_le_left) inf_le_right)
      (le_inf (inf_le_left.trans inf_le_right) (inf_le_right.trans huc)))
    (le_inf (le_inf (inf_le_left.trans inf_le_left) (inf_le_right.trans inf_le_left))
      (inf_le_left.trans inf_le_right))

theorem torsion_subgroup_sum_decomposition (ε : ℕ → 𝓞 L) (hε : telescoping_sequence p.1.P ε) (epsilon_minus_one_mem : ∀ N : ℕ, ε N - 1 ∈ p.1.ker_2 ^ N)
    (hε0 : ∀ (N : ℕ) (h_prime_ideal_2 : Ideal (𝓞 L)), h_prime_ideal_2.IsPrime → ((p.1.P : ℕ) : 𝓞 L) ∈ h_prime_ideal_2 → h_prime_ideal_2 ≠ p.1.ker_2 →
      ε N ∈ h_prime_ideal_2 ^ N)
    (hu : coherent_subobject_family (h.A.pl p.1.P).T h.ω ε u) (hu' : coherent_subobject_family (h.A.pl p.1.P).T h.ω (fun N => 1 - ε N) u')
    (hcard : Nat.card (𝓞 L ⧸ p.1.ker_2) = (p.1.P : ℕ) ^ f) {κ κ' : Type} [Fintype κ] [Fintype κ'] (S : h.W.M.Sub κ) (S' : h.W.M.Sub κ') :
    h.def_torsion_subgroup p reduction_data (S.sum_submodule S' : h.W.M.Sub (κ ⊕ κ')) = (h.def_torsion_subgroup p reduction_data S).sum_submodule (h.def_torsion_subgroup p reduction_data S') := by
  classical
  have htop : h.def_torsion_subgroup p reduction_data (⊤ : h.W.M.Sub (κ ⊕ κ')) = reduction_data.T'.o.pow (κ ⊕ κ') := by
    apply (reduction_data.J _).injective
    rw [h.torsion_subgroup_characterization p reduction_data hε hu, reduction_data.j_kappa_eq_u, map_top, h.A.matrix_sub_top_eq_pow]
    exact inf_eq_right.2 (sub_satisfies_two_properties (h.A.pl p.1.P).T h.ω (h.pl_prime_property p.1.P) hε hu).1.2.1
  have hsplit : (S.sum_submodule S' : h.W.M.Sub (κ ⊕ κ')) =
      ⊤ ⊓ S.preimage_2 (toF (ite_choice (𝓞 L) (Sum.inl : κ → κ ⊕ κ'))) ⊓
        S'.preimage_2 (toF (ite_choice (𝓞 L) (Sum.inr : κ' → κ ⊕ κ'))) := by
    rw [top_inf_eq, matroid_structure_entropy_decomposition_determinant_4.Sub.sub_sup_eq_inf_comap_inl_inr, toF, toF, diagonal_matrix_map, diagonal_matrix_map]
  have hc1 : reduction_data.iso (κ ⊕ κ') (((reduction_data.iso κ).symm (h.def_torsion_subgroup p reduction_data S)).preimage_2 (ite_choice (𝓞 L) (Sum.inl : κ → κ ⊕ κ'))) =
      (h.def_torsion_subgroup p reduction_data S).preimage_2 (ite_choice ℤ (Sum.inl : κ → κ ⊕ κ')) := by
    rw [← diagonal_matrix_map (Int.castRingHom (𝓞 L)), ← tomain_hypotheses_bundle_automorphic_transfer_framework_2, reduction_data.matrix_sub_bound, OrderIso.apply_symm_apply]
  have norm_inv_two_complex_le_one : reduction_data.iso (κ ⊕ κ') (((reduction_data.iso κ').symm (h.def_torsion_subgroup p reduction_data S')).preimage_2 (ite_choice (𝓞 L) (Sum.inr : κ' → κ ⊕ κ'))) =
      (h.def_torsion_subgroup p reduction_data S').preimage_2 (ite_choice ℤ (Sum.inr : κ' → κ ⊕ κ')) := by
    rw [← diagonal_matrix_map (Int.castRingHom (𝓞 L)), ← tomain_hypotheses_bundle_automorphic_transfer_framework_2, reduction_data.matrix_sub_bound, OrderIso.apply_symm_apply]
  have hpo := ((h.torsion_subgroup_properties p reduction_data ε hε epsilon_minus_one_mem hε0 hu hu' hcard S).1.sum_submodule
    (h.torsion_subgroup_properties p reduction_data ε hε epsilon_minus_one_mem hε0 hu hu' hcard S').1).1
  rw [hsplit, h.torsion_subgroup_meet_matrix p reduction_data ε hε epsilon_minus_one_mem hε0 hu hu' hcard, h.torsion_subgroup_meet_matrix p reduction_data ε hε epsilon_minus_one_mem hε0 hu hu' hcard,
    htop, hc1, norm_inv_two_complex_le_one, inf_assoc, ← matroid_structure_entropy_decomposition_determinant_4.Sub.sub_sup_eq_inf_comap_inl_inr]
  exact inf_eq_right.2 hpo.2.1

theorem torsion_subgroup_map_inequality (ε : ℕ → 𝓞 L) (hε : telescoping_sequence p.1.P ε) (epsilon_minus_one_mem : ∀ N : ℕ, ε N - 1 ∈ p.1.ker_2 ^ N)
    (hε0 : ∀ (N : ℕ) (h_prime_ideal_2 : Ideal (𝓞 L)), h_prime_ideal_2.IsPrime → ((p.1.P : ℕ) : 𝓞 L) ∈ h_prime_ideal_2 → h_prime_ideal_2 ≠ p.1.ker_2 →
      ε N ∈ h_prime_ideal_2 ^ N)
    (hu : coherent_subobject_family (h.A.pl p.1.P).T h.ω ε u) (hu' : coherent_subobject_family (h.A.pl p.1.P).T h.ω (fun N => 1 - ε N) u')
    (hcard : Nat.card (𝓞 L ⧸ p.1.ker_2) = (p.1.P : ℕ) ^ f) {κ κ' : Type} [Fintype κ] [Fintype κ'] (t : Matrix κ' κ (𝓞 L)) (S : h.W.M.Sub κ) :
    reduction_data.iso κ' (((reduction_data.iso κ).symm (h.def_torsion_subgroup p reduction_data S)).map t) ≤ h.def_torsion_subgroup p reduction_data (S.map (toF t)) := by
  classical
  apply (reduction_data.J κ').le_iff_le.1
  rw [reduction_data.matrix_sub_property, h.torsion_subgroup_characterization p reduction_data hε hu, h.torsion_subgroup_characterization p reduction_data hε hu, h.e_commutes_with_matrix_map]
  unfold subobject_map_matrix
  exact le_inf ((matroid_structure_entropy_decomposition_determinant_4.Sub.sub_map_mono _ inf_le_left).trans (h.A.op_commutes_with _ _ _))
    ((matroid_structure_entropy_decomposition_determinant_4.Sub.sub_map_mono _ inf_le_right).trans (matrix_action_le_sub _ _ (h.pl_prime_property _) hε hu t))

theorem map_commutes_with_group_action_field_ext_galois_submodule (ε : ℕ → 𝓞 L) (hε : telescoping_sequence p.1.P ε) (epsilon_minus_one_mem : ∀ N : ℕ, ε N - 1 ∈ p.1.ker_2 ^ N)
    (hε0 : ∀ (N : ℕ) (h_prime_ideal_2 : Ideal (𝓞 L)), h_prime_ideal_2.IsPrime → ((p.1.P : ℕ) : 𝓞 L) ∈ h_prime_ideal_2 → h_prime_ideal_2 ≠ p.1.ker_2 →
      ε N ∈ h_prime_ideal_2 ^ N)
    (hu : coherent_subobject_family (h.A.pl p.1.P).T h.ω ε u) (hu' : coherent_subobject_family (h.A.pl p.1.P).T h.ω (fun N => 1 - ε N) u')
    (hcard : Nat.card (𝓞 L ⧸ p.1.ker_2) = (p.1.P : ℕ) ^ f) (a : reduction_data.T'.group_action_on_matroid (exists_renaming_subgroup pair_index_type_entropy_decomposition_determinant))
    (ha : ∀ (g : exists_renaming_subgroup pair_index_type_entropy_decomposition_determinant) {κ : Type} [Fintype κ], ∀ S ∈ reduction_data.T'.C κ, reduction_data.J κ (a.app g S) = (h.A.universal_parametrization_main p.1.P).app g (reduction_data.J κ S))
    (g : exists_renaming_subgroup pair_index_type_entropy_decomposition_determinant) {κ : Type} [Fintype κ] (S : h.W.M.Sub κ) :
    a.app g (h.def_torsion_subgroup p reduction_data S) = h.def_torsion_subgroup p reduction_data ((h.W.act.hom g).app κ S) := by
  classical
  have hm := h.torsion_subgroup_membership p reduction_data hε hu S
  apply (reduction_data.J κ).injective
  rw [ha g _ hm, h.torsion_subgroup_characterization p reduction_data hε hu, h.torsion_subgroup_characterization p reduction_data hε hu,
    (h.A.universal_parametrization_main p.1.P).good_map_inter g (h.A.approx_dual_basis _ _).1.1 (hu κ).1, h.A.param_eq_average, ← h.equiv_invariant_under_linear_map,
    group_action_fixes_sub_field_valuation_galois_3 _ _ (h.pl_prime_property _) hε hu]

theorem map_preserves_sup_field_ext_galois_submodule (ε : ℕ → 𝓞 L) (hε : telescoping_sequence p.1.P ε) (epsilon_minus_one_mem : ∀ N : ℕ, ε N - 1 ∈ p.1.ker_2 ^ N)
    (hε0 : ∀ (N : ℕ) (h_prime_ideal_2 : Ideal (𝓞 L)), h_prime_ideal_2.IsPrime → ((p.1.P : ℕ) : 𝓞 L) ∈ h_prime_ideal_2 → h_prime_ideal_2 ≠ p.1.ker_2 →
      ε N ∈ h_prime_ideal_2 ^ N)
    (hu : coherent_subobject_family (h.A.pl p.1.P).T h.ω ε u) (hu' : coherent_subobject_family (h.A.pl p.1.P).T h.ω (fun N => 1 - ε N) u')
    (hcard : Nat.card (𝓞 L ⧸ p.1.ker_2) = (p.1.P : ℕ) ^ f) (U U' : h.W.M.Sub Unit) (hU : U ∈ h.W.step_family) (hU' : U' ∈ h.W.step_family) :
    h.def_torsion_subgroup p reduction_data (U ⊔ U') = h.def_torsion_subgroup p reduction_data U ⊔ h.def_torsion_subgroup p reduction_data U' := by
  classical
  apply (reduction_data.J Unit).injective
  rw [reduction_data.J_preserves_sup_submodule_embedding_lattice_preservation, h.torsion_subgroup_characterization p reduction_data hε hu, h.torsion_subgroup_characterization p reduction_data hε hu, h.torsion_subgroup_characterization p reduction_data hε hu, map_sup,
    h.field_ext_join_apply_eq p.1.P hU hU']
  exact lattice_absorption_join _ _ (h.pl_prime_property _) hε hu hu' _ _ (h.A.approx_dual_basis _ _).1.1 (h.localized_e_is_good _ _)
    (h.A.approx_dual_basis _ _).1.2.1 (h.A.approx_dual_basis _ _).1.1 (h.localized_e_is_good _ _) (h.A.approx_dual_basis _ _).1.2.1

def truncate_at_j (ε : ℕ → 𝓞 L) (hε : telescoping_sequence p.1.P ε) (epsilon_minus_one_mem : ∀ N : ℕ, ε N - 1 ∈ p.1.ker_2 ^ N)
    (hε0 : ∀ (N : ℕ) (h_prime_ideal_2 : Ideal (𝓞 L)), h_prime_ideal_2.IsPrime → ((p.1.P : ℕ) : 𝓞 L) ∈ h_prime_ideal_2 → h_prime_ideal_2 ≠ p.1.ker_2 →
      ε N ∈ h_prime_ideal_2 ^ N)
    (hu : coherent_subobject_family (h.A.pl p.1.P).T h.ω ε u) (hu' : coherent_subobject_family (h.A.pl p.1.P).T h.ω (fun N => 1 - ε N) u')
    (hcard : Nat.card (𝓞 L ⧸ p.1.ker_2) = (p.1.P : ℕ) ^ f) : field_bridge_data L (𝓞 L) h.W.M p.1.P p.1.ker_2 where
  inj := IsFractionRing.injective (𝓞 L) L
  sub_unit_trivial := h.W.mass
  T := reduction_data.T'
  distance_struct := reduction_data.distance_struct
  iso := reduction_data.iso
  rel_commutes := reduction_data.rel_commutes
  iso_map := reduction_data.iso_map
  matrix_sub_bound := reduction_data.matrix_sub_bound
  h_sub_mul_bound := reduction_data.h_sub_mul_bound
  field_bridge := reduction_data.field_bridge
  matrix_sieve_property := reduction_data.matrix_sieve_property
  iterated_derivation_submodule_power_bound := reduction_data.iterated_derivation_submodule_power_bound
  field_reduction := reduction_data.field_reduction
  matrix_property_2 := reduction_data.matrix_property_2
  val := reduction_data.val
  val_residue_exists := reduction_data.val_residue_exists
  val_eq_one_4 := reduction_data.val_eq_one_4
  scalar := reduction_data.scalar
  conjugate_tau {κ} _ := ⟨h.def_torsion_subgroup p reduction_data, h.torsion_subgroup_monotone_field_ext_galois_submodule p reduction_data ε hε epsilon_minus_one_mem hε0 hu hu' hcard⟩
  approx_dual_basis S := h.torsion_subgroup_properties p reduction_data ε hε epsilon_minus_one_mem hε0 hu hu' hcard S
  sub_module_cond S S' := h.torsion_subgroup_sum_decomposition p reduction_data ε hε epsilon_minus_one_mem hε0 hu hu' hcard S S'
  image_intersection t S S' := h.torsion_subgroup_meet_matrix p reduction_data ε hε epsilon_minus_one_mem hε0 hu hu' hcard t S S'
  op_commutes_with t S := h.torsion_subgroup_map_inequality p reduction_data ε hε epsilon_minus_one_mem hε0 hu hu' hcard t S

end Ext

end additive_combinatorics_sieve.Field
