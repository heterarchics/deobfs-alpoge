module

public import Proofs.frobenius_submodule_gen
public import Proofs.lattice_homomorphism

@[expose] public section

open MeasureTheory Filter Topology Polynomial
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace entropy_decomposition_determinant
open normed_smul_metric_space katet_metric_space matroid_structure_entropy_decomposition_determinant_2 matroid_structure_entropy_decomposition_determinant_2.Sub
namespace matrix_step_filtration_foundations.monotone_retraction_generator
variable {K : Type} [Field K] [Infinite K] {Λ : chain_threshold_structure K} {M : finite_strict_complete_distance.{0} K}

theorem gen_hom_compat {N : finite_strict_complete_distance.{0} K} (φ : M.tomatroid_structure_entropy_decomposition_determinant_2.Hom N.tomatroid_structure_entropy_decomposition_determinant_2)
    (hφ : ∀ A : M.Sub Unit, finite_strict_complete_distance.r_log_bound (M := N) (φ.app Unit A) = finite_strict_complete_distance.r_log_bound A) (f : ℕ) (𝔟 : integral_element_structure M) (h : 𝔟.bdd_above_condition) :
    iteration_data.hom φ hφ (iteration_data.gen Λ f 𝔟 h) = iteration_data.gen Λ f (𝔟.hom φ) ((𝔟.hom_preserves_invariants φ hφ).2.1.2 h) :=
  iteration_data.ext fun _ => (𝔟.hom_map_point φ hφ _).symm

section term_gxugwy
variable [DecidableEq K] (γ : GL (Fin 2) K)

omit [Infinite K] in
theorem gl_action_equivariance (f : ℕ) : ∃ γ' : GL (Fin 2) K, ∀ s, Λ.exists_root_extending_independent_tuple f (γ • s) = γ' • Λ.exists_root_extending_independent_tuple f s := by
  let ψ : K →+* K := (Λ.φ.symm : K →+* K) ^ f
  have e : Λ.exists_root_extending_independent_tuple f = OnePoint.map ψ := by rw [chain_threshold_structure.exists_root_extending_independent_tuple, RingHom.coe_pow]; rfl
  exact ⟨_, fun s => by rw [e, OnePoint.map_smul]⟩

theorem gl_action_gen_compat {f : ℕ} {γ' : GL (Fin 2) K} (hγ : ∀ s, Λ.exists_root_extending_independent_tuple f (γ • s) = γ' • Λ.exists_root_extending_independent_tuple f s) (𝔟 : integral_element_structure M)
    (h : 𝔟.bdd_above_condition) : iteration_data.F_gl_action_compat γ (iteration_data.gen Λ f 𝔟 h) = iteration_data.gen Λ f (𝔟.F_gl_action_compat γ') ((𝔟.gl_preserves_invariants γ').2.1.2 h) := iteration_data.ext fun s => by
  change 𝔟.ef (scaled_y0 (Λ.exists_root_extending_independent_tuple f (γ • s))) = (𝔟.F_gl_action_compat γ').ef (scaled_y0 (Λ.exists_root_extending_independent_tuple f s))
  obtain ⟨u, hu, e⟩ := substitution_scaling γ' (Λ.exists_root_extending_independent_tuple f s)
  rw [𝔟.gl_action_on_point, e, 𝔟.scalar_multiplication_commutes_with_evaluation _ hu, hγ]
end term_gxugwy

omit [Infinite K] in
theorem q_power_nonzero_monotone_retraction_generator_2 (i : ℕ) : Λ.q ^ i ≠ 0 := (pow_pos Λ.q_pos i).ne'

namespace monotone_retraction_structure
variable {j : ℕ} {s : OnePoint K} {c c' : pair_with_step_bound M} {F F' : iteration_data Λ M →o M.Sub Unit} (hF : monotone_retraction_structure j s c F)
include hF

theorem lift_preserves (x : iteration_data Λ M) : step_function_structure_entropy_decomposition_determinant.is_orthogonal_at_level c.z c.z' (F x) := by
  refine c.H_dominates_image.mirror_set_closure_properties.2.2.2.2 fun ε hε => ?_
  obtain ⟨_, ⟨i, 𝔟, h, rfl⟩, of_target⟩ := element_in_scaled_submodule_generator j x ε hε
  refine ⟨_, ?_, (hF.pt_bound_by_dist _ _).trans_lt of_target⟩
  have eval_with_bound := 𝔟.proj_map_integrality (det_ne_zero_2 (Λ.exists_root_extending_independent_tuple (j + i) s)) (c.smul (Λ.q ^ i))
  rw [step_function_structure_entropy_decomposition_determinant.is_orthogonal_at_level, smul_z_component, smul_z_prime_component, bregman_smul_right, bregman_smul_right, ← mul_add, mul_eq_zero] at eval_with_bound
  rw [hF.gen]
  exact eval_with_bound.resolve_left (by exact_mod_cast q_power_nonzero_monotone_retraction_generator_2 i)

theorem zero_2 (hz : c.z = 0) (x : iteration_data Λ M) : F x = x.1 s := by
  refine monotone_valuation_uniqueness j F.mono (iteration_data.ev s).mono hF.val (iteration_data.x1_val_eq s) (fun i 𝔟 h => ?_) x
  rw [hF.gen, gen_sub_def, 𝔟.proj_map_trivial_when_z_zero (det_ne_zero_2 _) _ (by rw [smul_z_component, hz, normed_smul_metric_space.norm_smul_zero])]
  change _ = 𝔟.ef (scaled_y0 (Λ.exists_root_extending_independent_tuple (j + i) s))
  rcases one_point_matrix_entry_sign (Λ.exists_root_extending_independent_tuple (j + i) s) with e | e
  · rw [e]
  · rw [e, ← neg_one_smul K, 𝔟.scalar_multiplication_commutes_with_evaluation _ (neg_ne_zero.2 one_ne_zero)]

theorem computable_succ_computable_function_closure_5 : monotone_retraction_structure (j + 1) s (c.smul Λ.q) F := by
  refine ⟨hF.val, fun i 𝔟 h => ?_⟩
  rw [Nat.add_assoc, hF.gen]
  exact gen_sub_well_defined _ (by rw [smul_z_mul, pow_add, pow_one, mul_comm]) (by rw [smul_zprime_mul, pow_add, pow_one, mul_comm])

theorem congr (m : ℤ) (hz : c'.z = c.z.is_unit_translation m) (hz' : c'.z' = c.z'.is_unit_translation (-m)) : monotone_retraction_structure j s c' F := by
  refine ⟨hF.val, fun i 𝔟 h => ?_⟩
  rw [hF.gen]
  refine (𝔟.proj_map_z_equiv_invariance (det_ne_zero_2 _) _ (det_ne_zero_2 _) (one_smul K _).symm _ ((Λ.q ^ i : ℕ) * m) ?_ ?_).symm
  · rw [smul_z_component, smul_z_component, hz, smul_commute_monotone_retraction_generator (q_power_nonzero_monotone_retraction_generator_2 i), Int.cast_mul, Int.cast_natCast]
  · rw [smul_z_prime_component, smul_z_prime_component, hz', smul_commute_monotone_retraction_generator (q_power_nonzero_monotone_retraction_generator_2 i), Int.cast_mul, Int.cast_natCast, mul_neg]

theorem unique_2 (hF' : monotone_retraction_structure j s c F') (x : iteration_data Λ M) : F x = F' x :=
  monotone_valuation_uniqueness j F.mono F'.mono hF.val hF'.val (fun i 𝔟 h => (hF.gen i 𝔟 h).trans (hF'.gen i 𝔟 h).symm) x

theorem F_gl_action_compat [DecidableEq K] (γ : GL (Fin 2) K) {t : OnePoint K} (hF' : monotone_retraction_structure j t c F') (e : s = γ • t) (x : iteration_data Λ M) :
    F' (iteration_data.F_gl_action_compat γ x) = F x := by
  refine monotone_valuation_uniqueness j (F := fun x => F' (iteration_data.F_gl_action_compat γ x)) (F'.mono.comp (iteration_data.F_gl_action_compat γ).monotone) F.mono
    (fun x => (hF'.val _).trans (iteration_data.scalar_twist_preserves_val γ x)) hF.val (fun i 𝔟 h => ?_) x
  obtain ⟨γ', hγ⟩ := gl_action_equivariance (Λ := Λ) γ (j + i)
  rw [gl_action_gen_compat γ hγ, hF'.gen, hF.gen, e, gen_sub_def, gen_sub_def, gl_equivariance, hγ]

theorem hom {N : finite_strict_complete_distance.{0} K} (φ : M.tomatroid_structure_entropy_decomposition_determinant_2.Hom N.tomatroid_structure_entropy_decomposition_determinant_2)
    (hφ : ∀ A : M.Sub Unit, finite_strict_complete_distance.r_log_bound (M := N) (φ.app Unit A) = finite_strict_complete_distance.r_log_bound A) {d : pair_with_step_bound N} {G : iteration_data Λ N →o N.Sub Unit}
    (hG : monotone_retraction_structure j s d G) (hz : d.z = finite_strict_complete_distance.cone_maps_to_cone φ hφ c.z) (hz' : d.z' = finite_strict_complete_distance.cone_maps_to_cone φ hφ c.z') (x : iteration_data Λ M) :
    G (iteration_data.hom φ hφ x) = φ.app Unit (F x) := by
  refine monotone_valuation_uniqueness j (L := N.Sub Unit) (F := fun x => G (iteration_data.hom φ hφ x)) (G := fun x => φ.app Unit (F x))
    (G.mono.comp (iteration_data.hom φ hφ).mono) (fun _ _ h => φ.mono (F.mono h))
    (fun x => (hG.val _).trans (iteration_data.hom_preserves_val_complete_lattice_valuation_rank_2 φ hφ x)) (fun x => (hφ _).trans (hF.val x)) (fun i 𝔟 h => ?_) x
  rw [gen_hom_compat, hG.gen, hF.gen]
  refine 𝔟.basis_hom_map_commutes (det_ne_zero_2 _) _ φ hφ _ ?_ ?_
  · rw [smul_z_component, smul_z_component, hz, finite_strict_complete_distance.cone_maps_to_cone, finite_strict_complete_distance.cone_maps_to_cone, step_function_structure_entropy_decomposition_determinant.projection_smul]
  · rw [smul_z_prime_component, smul_z_prime_component, hz', finite_strict_complete_distance.cone_maps_to_cone, finite_strict_complete_distance.cone_maps_to_cone, step_function_structure_entropy_decomposition_determinant.projection_smul]

theorem compl_pair_distance_bound (hF' : monotone_retraction_structure j s c' F') {A B : M.Sub Unit} (hAB : IsCompl A B)
    (hs : ∀ a, bounded_orbit_point A B (c.z.step a) ∧ bounded_orbit_point A B (c.z'.step a) ∧ bounded_orbit_point A B (c'.z.step a) ∧
      bounded_orbit_point A B (c'.z'.step a))
    (he : ∀ a, c.z.step a ⊓ A = c'.z.step a ⊓ A ∧ c.z'.step a ⊓ A = c'.z'.step a ⊓ A) (x : iteration_data Λ M) :
    valued_lattice.discr_abs_ge_one (F x) (F' x) ≤ 4 * finite_strict_complete_distance.r_log_bound B := by
  refine valued_lattice.le_of_step_le_on_dense (element_in_scaled_submodule_generator j) (f := fun x => valued_lattice.discr_abs_ge_one (F x) (F' x))
    (fun x ε hε => ⟨ε / 2, half_pos hε, fun y of_target => ?_⟩) ?_ x
  · linarith [valued_lattice.triangle_inequality_relation (F x) (F y) (F' x), valued_lattice.triangle_inequality_relation (F y) (F' y) (F' x), hF.pt_bound_by_dist x y,
      hF'.pt_bound_by_dist y x, valued_lattice.dist_comm_modular_lattice_metric_2 y x]
  · rintro _ ⟨i, 𝔟, h, rfl⟩
    have hq : ((Λ.q ^ i : ℕ) : ℝ≥0) ≠ 0 := Nat.cast_ne_zero.2 (q_power_nonzero_monotone_retraction_generator_2 i)
    rw [hF.gen, hF'.gen]
    refine 𝔟.distance_bound_four_B (det_ne_zero_2 _) _ _ hAB (fun a => ?_) fun a => ?_
    all_goals simp only [smul_z_component, smul_z_prime_component, step_function_structure_entropy_decomposition_determinant.smul_step_eq_step_div hq]
    exacts [hs _, he _]

end monotone_retraction_structure

end matrix_step_filtration_foundations.monotone_retraction_generator
end entropy_decomposition_determinant
