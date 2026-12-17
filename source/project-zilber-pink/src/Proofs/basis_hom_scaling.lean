module
public import Proofs.shifted_submodule_sieve

@[expose] public section

open Polynomial
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace entropy_decomposition_determinant
open normed_smul_metric_space katet_metric_space matroid_structure_entropy_decomposition_determinant_4 matroid_structure_entropy_decomposition_determinant_4.Sub
namespace matrix_step_filtration_foundations.shifted_submodule_hilbert_sieve
variable {K : Type} [Field K] {M : finite_strict_complete_distance.{0} K}

variable {g : Matrix (Fin 2) (Fin 2) K}

section Hom
variable {N : finite_strict_complete_distance.{0} K} (φ : M.tomatroid_structure_entropy_decomposition_determinant_4.Hom N.tomatroid_structure_entropy_decomposition_determinant_4)

private theorem hom_commutes_with_sup {J : Type} [Fintype J] (A : J → M.Sub Unit) :
    φ.app J (singletons_iInf A) = singletons_iInf (M := N) fun j => φ.app Unit (A j) := by
  simp only [singletons_iInf, ← Finset.inf_univ_eq_iInf, matroid_structure_entropy_decomposition_determinant_4.Hom.hom_map_finset_inf_hom_submodule_lattice_action_3]
  exact Finset.inf_congr rfl fun j _ => φ.reindex_t_app _ _

private theorem phi_app_iSup {J : Type} [Fintype J] (A : J → M.Sub Unit) :
    φ.app Unit (⨆ j, A j) = ⨆ j, (φ.app Unit (A j) : N.Sub Unit) := by
  simp only [← Finset.sup_univ_eq_iSup, matroid_structure_entropy_decomposition_determinant_4.Hom.hom_map_finset_sup_hom_submodule_lattice_action_3]

theorem compatible_with_hom (hg : g.det ≠ 0) (𝔟 : integral_element_structure M) (c : pair_with_step_bound M)
    (hφ : ∀ A : M.Sub Unit, finite_strict_complete_distance.theta_log_map (M := N) (φ.app Unit A) = finite_strict_complete_distance.theta_log_map A) (c' : pair_with_step_bound N)
    (hz : c'.z = finite_strict_complete_distance.lift_filter_from_submodule φ hφ c.z) (hz' : c'.z' = finite_strict_complete_distance.lift_filter_from_submodule φ hφ c.z') :
    (𝔟.hom φ).proj_map_x g c' = φ.app Unit (𝔟.proj_map_x g c) := by
  have hR : is_step_function_matrix_step_filtration_foundations (finite_strict_complete_distance.lift_filter_from_submodule φ hφ c.z) c.R :=
    ⟨fun a => by simp only [finite_strict_complete_distance.isometry_step_commutes, c.int.1 a], by simp [c.int.2.1], by simp [c.int.2.2]⟩
  rw [depends_only_on_z_zprime_shifted_submodule_hilbert_sieve_3 hg _ (c := ⟨_, _, c.R, finite_strict_complete_distance.map_preserves_relation_matroid_filtration_valuation φ hφ c.weight_inverse_exists, hR⟩) hz hz', integral_element_structure.proj_map_x,
      integral_element_structure.proj_map_x, phi_app_iSup]
  refine iSup_congr fun j => ?_
  simp only [integral_element_structure.div_nat_map, φ.hom_map_inf_hom_submodule_lattice_action_3, φ.hom_map_sup_hom_submodule_lattice_action_3, φ.eval_map_commutes_group_action_estimates, hom_commutes_with_sup, integral_element_structure.hom_app_fin _ φ hφ,
      finite_strict_complete_distance.isometry_step_commutes]
end Hom

private theorem invariant_under_q_scaling {z : M.F} {R : ℕ} (hz : is_step_function_matrix_step_filtration_foundations z R) {q : ℕ} (hq : 0 < q) {k : ℤ} (a : ℤ)
    (h₁ : q * (a - 1) < k := by (try split_ifs) <;> push_cast <;> linarith)
    (h₂ : k ≤ q * a := by (try split_ifs) <;> push_cast <;> linarith) :
    approx_star ((q : ℝ≥0) • z) k = approx_star z a := by
  have hq' : (0 : ℝ) < q := Nat.cast_pos.2 hq
  have ha : ⌈(k : ℝ) / q⌉ = a := by
    rw [Int.ceil_eq_iff, lt_div_iff₀ hq', div_le_iff₀ hq']
    norm_cast
    constructor <;> linarith
  rw [approx_star, approx_star, step_function_structure_entropy_decomposition_determinant.smul_step_eq_apply (by exact_mod_cast hq.ne'), NNReal.coe_natCast, hz.1 (_ / _), ha]

private theorem index_extraction_shifted_submodule_hilbert_sieve {q r e : ℕ} (x : Fin e → M.W) (j : Fin ((e + q - 1 - r) / q)) (k : Fin e)
    (h : (k : ℕ) = q * j + r) : multiplicative_action_instance M.W (one_point_case_split_teichmuller_lift_aggregation K q r e) x j = x k := by
  rw [mulVec_apply_x, Finset.sum_eq_single k (fun i _ hi => by
    simp [one_point_case_split_teichmuller_lift_aggregation, show (i : ℕ) ≠ q * j + r from fun e => hi (Fin.ext (e.trans h.symm))]) (by simp)]
  simp [one_point_case_split_teichmuller_lift_aggregation, h]

private theorem pullback_membership_via_subsample (hg : g.det ≠ 0) (𝔟 : integral_element_structure M) {q : ℕ} (hq : 0 < q) {R : ℕ}
    {x : Fin (2 * (q * R) + 1) → M.W} (hx : x ∈ (compatible_family_truncated_gauge_approximation.pull q (𝔟.cons_vector g) _).1)
    (f : Fin (2 * R + 1) → Fin (2 * (q * R) + 1)) (hf : ∀ i, (f i : ℕ) = q * i) :
    (fun i => x (f i)) ∈ (𝔟.cons_vector g (2 * R + 1)).1 := by
  have hy := (iInf_le _ ⟨0, hq⟩ : compatible_family_truncated_gauge_approximation.pull q (𝔟.cons_vector g) _ ≤ _) hx
  have hn : 2 * R + 1 ≤ (2 * (q * R) + 1 + q - 1 - 0) / q := by
    rw [Nat.le_div_iff_mul_le hq]
    ring_nf
    omega
  rw [← integral_element_structure.map_trunc_compatibility_filtration_winding_number_lattice_3 𝔟 hg hn]
  refine ⟨_, hy, funext fun i => ?_⟩
  rw [trunc_cast_identity hn]
  exact index_extraction_shifted_submodule_hilbert_sieve x _ (f i) (by simp [hf])

theorem pull_smul_identity (𝔟 : integral_element_structure M) (c : pair_with_step_bound M) (Λ : chain_threshold_structure K) (s : OnePoint K) :
    (𝔟.pull Λ).proj_map_x (one_point_matrix_matrix_step_filtration_foundations s) (c.smul Λ.q) = 𝔟.proj_map_x (one_point_matrix_matrix_step_filtration_foundations (Λ.up 1 s)) c := by
  have hg : ∀ t : OnePoint K, (one_point_matrix_matrix_step_filtration_foundations t).det ≠ 0 := fun t => by simp [one_point_matrix_det_one_matrix_step_filtration_foundations_3]
  have hq := Λ.q_pos
  refine finite_strict_complete_distance.rank_antisymm_matroid_filtration_valuation_3 ?_ (by rw [swap_image_rank_one (hg _), swap_image_rank_one (hg _), (𝔟.pull_scales_by_q Λ).1])
  rw [step_decomposition_sup_inf_shifted_submodule_hilbert_sieve, step_decomposition_sup_inf_shifted_submodule_hilbert_sieve]
  refine iSup_le fun j => Sub.injective_order fun w hw => ?_
  obtain ⟨x, hx, hxi, hxj⟩ := mem_step_filter_characterization.1 hw.1
  have hs : w ∈ (approx_star ((Λ.q : ℝ≥0) • c.z') _).submodule_of_sub := hw.2
  have h1 := Sub.sub_le_implies_sub_le (step_filter_upper_bound _ _ _ j) hw.1
  dsimp only [pair_with_step_bound.smul] at hxj hs h1
  rw [integral_element_structure.pull_factors_through] at hx
  obtain ⟨j', r, hr, hj⟩ : ∃ j' r, r < Λ.q ∧ (j : ℕ) = Λ.q * j' + r :=
    ⟨j / Λ.q, j % Λ.q, Nat.mod_lt _ hq, (Nat.div_add_mod _ _).symm⟩
  rcases Nat.eq_zero_or_pos r with rfl | hr0
  ·
    have hj' : j' < 2 * c.R + 1 := by
      have := j.2
      simp only [pair_with_step_bound.smul, hj] at this
      nlinarith
    have hf : ∀ i : Fin (2 * c.R + 1), Λ.q * (i : ℕ) < 2 * (Λ.q * c.R) + 1 := fun i => by
      nlinarith [i.2]
    have hy := pullback_membership_via_subsample (hg _) 𝔟 hq hx (fun i => ⟨_, hf i⟩) fun _ => rfl
    have j_eq_j_prime : (⟨Λ.q * j', hf ⟨j', hj'⟩⟩ : Fin (2 * (Λ.q * c.R) + 1)) = j := Fin.ext (by simp [hj])
    apply Sub.sub_le_implies_sub_le (le_iSup _ (⟨j', hj'⟩ : Fin (2 * c.R + 1)))
    refine Sub.mem_inf_sub_unit_to_submodule_iff.2 ⟨mem_step_filter_characterization.2 ⟨_, hy, fun i => ?_, ?_⟩, ?_⟩
    · have key : (⟨_, hf i⟩ : Fin (2 * (c.smul Λ.q).R + 1)) < j ↔ i < ⟨j', hj'⟩ := by
        simp [Fin.lt_def, hj, hq]
      have := hxi ⟨_, hf i⟩
      simp only [key] at this
      dsimp only [pair_with_step_bound.smul] at this
      rwa [invariant_under_q_scaling c.int hq (c.R - i + if i < ⟨j', hj'⟩ then 1 else 0)] at this
    · dsimp only
      rw [j_eq_j_prime]
      rwa [invariant_under_q_scaling c.int hq (c.R - j' + 1)] at hxj
    · rwa [invariant_under_q_scaling c.pair_snd_has_int_bound hq (-(c.R - j'))] at hs
  ·
    rw [invariant_under_q_scaling c.int hq (c.R - j' - 1 + 1)] at h1
    rw [invariant_under_q_scaling c.pair_snd_has_int_bound hq (-(c.R - j' - 1))] at hs
    exact intersection_of_adjacent_submodules_is_zero h1 hs ▸ zero_mem _

end matrix_step_filtration_foundations.shifted_submodule_hilbert_sieve
end entropy_decomposition_determinant
