module
public import Proofs.torsion_subgroup_construction
public import Proofs.lattice_map_properties
public import Proofs.galois_ext_structure_lift
public import Proofs.field_map_iso_compat
public import Proofs.closure_measure_convergence

namespace entropy_decomposition_determinant.structure_equiv_lift
end entropy_decomposition_determinant.structure_equiv_lift
open entropy_decomposition_determinant.structure_equiv_lift

@[expose] public section

noncomputable section
open scoped BigOperators NumberField ENNReal
namespace additive_combinatorics_sieve.Field
open entropy_decomposition_determinant

namespace Ext
variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] (h : Ext L) (p : transcendental_witness L)
  {u u' : ∀ (κ : Type) [Fintype κ], (h.A.pl p.1.P).T.Sub (κ × h.D)} {f : ℕ}
  (reduction_data : field_reduction_structure (h.A.pl p.1.P).T h.ω p.1.P p.1.ker_2 u f)

theorem map_compat_field_ext_galois_submodule {κ : Type} [Fintype κ] [DecidableEq κ] (S : h.W.M.Sub κ) :
    finite_strict_complete_distance.theta_log_map (M := (h.A.res p.1.P).M) (h.reduce_submodule_mod_p_field_valuation_galois p.1.ι S) = finite_strict_complete_distance.theta_log_map S := by
  haveI : p.1.ker_2.IsPrime := RingHom.ker_isPrime p.1.ι
  obtain ⟨d⟩ := ext_structure_field_ext_galois_submodule.omega_S_nonempty h p.2 p.1.ker_2 (prime_in_ker p.1.ι)
  have e1 := field_map_iso_compat_2.field_map_iso_compat h p d.reduction_data d.ε d.hε d.epsilon_minus_one_mem d.hε0 d.hu d.hu' d.hcard
    (1 : Matrix κ κ (𝓞 L)) S
  rw [Matrix.map_one _ (map_zero _) (map_one _), matroid_structure_entropy_decomposition_determinant_4.Sub.map_one_eq_self, matroid_structure_entropy_decomposition_determinant_4.Sub.map_one_eq_self,
    OrderIso.apply_symm_apply] at e1
  rw [e1]
  exact (h.torsion_subgroup_properties p d.reduction_data d.ε d.hε d.epsilon_minus_one_mem d.hε0 d.hu d.hu' d.hcard S).2

theorem matrix_iso_compat (ε : ℕ → 𝓞 L) (hε : telescoping_sequence p.1.P ε) (epsilon_minus_one_mem : ∀ N : ℕ, ε N - 1 ∈ p.1.ker_2 ^ N)
    (hε0 : ∀ (N : ℕ) (h_prime_ideal_2 : Ideal (𝓞 L)), h_prime_ideal_2.IsPrime → ((p.1.P : ℕ) : 𝓞 L) ∈ h_prime_ideal_2 → h_prime_ideal_2 ≠ p.1.ker_2 →
      ε N ∈ h_prime_ideal_2 ^ N)
    (hu : coherent_subobject_family (h.A.pl p.1.P).T h.ω ε u) (hu' : coherent_subobject_family (h.A.pl p.1.P).T h.ω (fun N => 1 - ε N) u')
    (hcard : Nat.card (𝓞 L ⧸ p.1.ker_2) = (p.1.P : ℕ) ^ f) {κ κ' : Type} [Fintype κ] [Fintype κ'] [DecidableEq κ] [DecidableEq κ'] (t : Matrix κ' κ (𝓞 L)) (S : h.W.M.Sub κ) :
    finite_strict_complete_distance.theta_log_map (M := (h.A.res p.1.P).M) ((h.reduce_submodule_mod_p_field_valuation_galois p.1.ι S).map (t.map p.1.ι)) =
      reduction_data.T'.rank_in_subset (reduction_data.iso κ' (((reduction_data.iso κ).symm (h.def_torsion_subgroup p reduction_data S)).map t)) := by
  exact field_map_iso_compat_2.field_map_iso_compat h p reduction_data ε hε epsilon_minus_one_mem hε0 hu hu' hcard t S

theorem matrix_relation_bound (ε : ℕ → 𝓞 L) (hε : telescoping_sequence p.1.P ε) (epsilon_minus_one_mem : ∀ N : ℕ, ε N - 1 ∈ p.1.ker_2 ^ N)
    (hε0 : ∀ (N : ℕ) (h_prime_ideal_2 : Ideal (𝓞 L)), h_prime_ideal_2.IsPrime → ((p.1.P : ℕ) : 𝓞 L) ∈ h_prime_ideal_2 → h_prime_ideal_2 ≠ p.1.ker_2 →
      ε N ∈ h_prime_ideal_2 ^ N)
    (hu : coherent_subobject_family (h.A.pl p.1.P).T h.ω ε u) (hu' : coherent_subobject_family (h.A.pl p.1.P).T h.ω (fun N => 1 - ε N) u')
    (hcard : Nat.card (𝓞 L ⧸ p.1.ker_2) = (p.1.P : ℕ) ^ f) {κ κ' : Type} [Fintype κ] [Fintype κ'] [DecidableEq κ] [DecidableEq κ'] (t : Matrix κ' κ (𝓞 L)) (S : h.W.M.Sub κ) :
    (h.A.res p.1.P).M.rel (h.reduce_submodule_mod_p_field_valuation_galois p.1.ι (S.map (toF t))) ((h.reduce_submodule_mod_p_field_valuation_galois p.1.ι S).map (t.map p.1.ι)) ≤
      reduction_data.T'.rel (h.def_torsion_subgroup p reduction_data (S.map (toF t))) (reduction_data.iso κ' (((reduction_data.iso κ).symm (h.def_torsion_subgroup p reduction_data S)).map t)) := by
  set Y := h.reduce_submodule_mod_p_field_valuation_galois p.1.ι (S.map (toF t)) with h_y_def_4
  set Z := (h.reduce_submodule_mod_p_field_valuation_galois p.1.ι S).map (t.map p.1.ι) with z_def_3
  set B' := h.def_torsion_subgroup p reduction_data (S.map (toF t)) with hB'
  set X := reduction_data.iso κ' (((reduction_data.iso κ).symm (h.def_torsion_subgroup p reduction_data S)).map t) with h_ratio_quantity_eq
  have morphism_eq_z : Z ≤ Y := h.reduce_map_inequality p.1.ι p.2 t S
  have bound_add_diophantine_approximation_bounds_7 := (h.A.res p.1.P).M.rel_add (bot_le : (⊥ : (h.A.res p.1.P).M.tomatroid_structure_entropy_decomposition_determinant_4.Sub κ') ≤ Z) morphism_eq_z
  have h_rel_ne_top : (h.A.res p.1.P).M.rel Y Z ≠ ⊤ := finite_strict_complete_distance.rel_C_L_finite Y Z
  have z_eq_eval_sum : (h.A.res p.1.P).M.rel Z ⊥ ≠ ⊤ := finite_strict_complete_distance.rel_C_L_finite Z ⊥
  have h_log_cubed : finite_strict_complete_distance.theta_log_map (M := (h.A.res p.1.P).M) Y = ((h.A.res p.1.P).M.rel Y Z).toReal +
      finite_strict_complete_distance.theta_log_map (M := (h.A.res p.1.P).M) Z := by
    change ((h.A.res p.1.P).M.rel Y ⊥).toReal = _ + ((h.A.res p.1.P).M.rel Z ⊥).toReal
    rw [bound_add_diophantine_approximation_bounds_7, ENNReal.toReal_add h_rel_ne_top z_eq_eval_sum]
  have hY : finite_strict_complete_distance.theta_log_map (M := (h.A.res p.1.P).M) Y = reduction_data.T'.rank_in_subset B' := by
    rw [h_y_def_4, h.map_compat_field_ext_galois_submodule p (S.map (toF t))]
    exact (h.torsion_subgroup_properties p reduction_data ε hε epsilon_minus_one_mem hε0 hu hu' hcard (S.map (toF t))).2.symm
  have one_point_weighted_sum_probabilistic_independence_bounds : finite_strict_complete_distance.theta_log_map (M := (h.A.res p.1.P).M) Z = reduction_data.T'.rank_in_subset X :=
    field_map_iso_compat_2.field_map_iso_compat h p reduction_data ε hε epsilon_minus_one_mem hε0 hu hu' hcard t S
  have hXC : X ∈ reduction_data.T'.C κ' := reduction_data.field_bridge t _ (h.torsion_subgroup_properties p reduction_data ε hε epsilon_minus_one_mem hε0 hu hu' hcard S).1.1
  have hcf : reduction_data.T'.rel X (reduction_data.T'.nat_poly_bound_growth_bound_predicates 1 (reduction_data.T'.o.pow κ')) ≠ ⊤ := closed_sub_lattice_presentation.rel_finite_for_pow_element hXC 1
  have distance_triangle_ineq := distance_structure_entropy_decomposition_determinant.rel_triangle_ineq _ B' X (reduction_data.T'.nat_poly_bound_growth_bound_predicates 1 (reduction_data.T'.o.pow κ'))
  by_cases hb : reduction_data.T'.rel B' X = ⊤
  · rw [hb]; exact le_top
  rw [← ENNReal.toReal_le_toReal h_rel_ne_top hb]
  have h1 : reduction_data.T'.rank_in_subset B' ≤ (reduction_data.T'.rel B' X).toReal + reduction_data.T'.rank_in_subset X := by
    unfold ring_like_structure_on_relation.rank_in_subset
    rw [← ENNReal.toReal_add hb hcf]
    exact ENNReal.toReal_mono (ENNReal.add_ne_top.2 ⟨hb, hcf⟩) distance_triangle_ineq
  linarith

theorem sub_congruence_independent_of_decidable_eq {P : Nat.Primes} (ι : 𝓞 L →+* algebraic_closure_zmod P) {κ : Type} [Fintype κ] (i₁ i₂ : DecidableEq κ)
    (S : h.W.M.Sub κ) : (letI := i₁; h.reduce_submodule_mod_p_field_valuation_galois ι S) = (letI := i₂; h.reduce_submodule_mod_p_field_valuation_galois ι S) := by
  cases Subsingleton.elim i₁ i₂
  rfl

def build_mass_form_structure (ε : ℕ → 𝓞 L) (hε : telescoping_sequence p.1.P ε) (epsilon_minus_one_mem : ∀ N : ℕ, ε N - 1 ∈ p.1.ker_2 ^ N)
    (hε0 : ∀ (N : ℕ) (h_prime_ideal_2 : Ideal (𝓞 L)), h_prime_ideal_2.IsPrime → ((p.1.P : ℕ) : 𝓞 L) ∈ h_prime_ideal_2 → h_prime_ideal_2 ≠ p.1.ker_2 →
      ε N ∈ h_prime_ideal_2 ^ N)
    (hu : coherent_subobject_family (h.A.pl p.1.P).T h.ω ε u) (hu' : coherent_subobject_family (h.A.pl p.1.P).T h.ω (fun N => 1 - ε N) u')
    (hcard : Nat.card (𝓞 L ⧸ p.1.ker_2) = (p.1.P : ℕ) ^ f) : reduction_data_field_valuation_galois (h.truncate_at_j p reduction_data ε hε epsilon_minus_one_mem hε0 hu hu' hcard) p.1.ι (h.A.res p.1.P).M where
  ker := rfl
  top_val_eq_one_2 := (h.A.res p.1.P).mass
  red {κ} _ := by
    classical
    exact ⟨h.reduce_submodule_mod_p_field_valuation_galois p.1.ι, fun _ _ hS => h.lattice_map_subgroup_monotone p.1.ι hS⟩
  preserves_lattice_configuration_box_element S := by
    classical
    exact h.map_compat_field_ext_galois_submodule p S
  red_top_is_top_ring_hom_reduction_properties := (h.sub_congruence_independent_of_decidable_eq p.1.ι _ _ ⊤).trans (h.lattice_map_top_is_top p.1.ι)
  dual_map_preserves_submodule_join S S' := by
    classical
    exact (h.sub_congruence_independent_of_decidable_eq p.1.ι _ _ _).trans (h.reduce_preserves_join p.1.ι p.2 S S')
  image_map_matrix_compatibility t S := by
    classical
    exact h.reduce_map_inequality p.1.ι p.2 t S
  matrix_sub_property_2 t S := by
    classical
    exact h.matrix_relation_bound p reduction_data ε hε epsilon_minus_one_mem hε0 hu hu' hcard t S
  matrix_sub_property_3 t S := by
    classical
    exact h.matrix_iso_compat p reduction_data ε hε epsilon_minus_one_mem hε0 hu hu' hcard t S

end Ext

end additive_combinatorics_sieve.Field
