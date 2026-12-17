import Proofs.weight_decomposition_exponential
import Proofs.valuation_property_template

set_option synthInstance.maxSize 9999
set_option synthInstance.maxHeartbeats 200000
open fast_growing_bounds_algebraic.X
set_option autoImplicit false
noncomputable section
namespace almost_complex_lattice_automorphic.weight_decomposition_proximity
open Matrix
section section_irreducible
variable {n : ℕ} {L : structure_alt_jac n} {K : Type} [Field K] [CharZero K]
section str
variable {X Y : sq_matrix n K} {u0 u1 double_submodule_via_product : vec_2 n K}
end str
section three_way_shifted_sum
variable {x E F : vec_2 n K} (one_point_weighted_sum_probabilistic_independence_bounds : bounded_representation_data L 2 x) (hE : E ∈ wt L x 2) (hF : F ∈ wt L x (-2))
  (hEF : ad L K E *ᵥ F = x)
end three_way_shifted_sum
end section_irreducible
theorem structure_property_transfer [fast_growing_bounds_algebraic.T.Sc] (surjectivity_onto_X : almost_complex_lattice_automorphic.weight_decomposition_proximity.T.unipotent_surjection_statement) : almost_complex_lattice_automorphic.weight_decomposition_proximity.T.inversion_conjugacy := by
  intro c
  obtain ⟨C, hC⟩ := surjectivity_onto_X c
  refine ⟨0, fun _ _ => ⟨0, ?_⟩⟩
  intro n L l _inst a β B δ w t d hB
  obtain ⟨h_unipotent_radical_subgroup, -, hex⟩ := hC n L ℚ_[l] (p_adic_val l) (l ^ β) d.ok.1
  have ty := d.ty.1
  obtain ⟨-, implies_euclidean_plane, zmod_two_2, hEF, -⟩ := ty.two hB
  obtain ⟨-, hZ2, -, span_eps_eq_span_h, h_f_prop⟩ := ty.level_c_preservation
  have hl : (l : ℚ_[l]) ≠ 0 := Nat.cast_ne_zero.2 (Fact.out : l.Prime).ne_zero
  obtain ⟨μ, h_mu_def_2⟩ : ∃ μ : ℚ_[l], μ = (l : ℚ_[l]) ^ a := ⟨_, rfl⟩
  have hμ : μ ≠ 0 := by rw [h_mu_def_2]; exact pow_ne_zero _ hl
  have lie_adjugation_intertwining := ad_e_cubed_is_zero hZ2 implies_euclidean_plane
  have uniform_scaling_bound := ad_f_cubed_is_zero hZ2 zmod_two_2
  have mem_pow_mul_E : ∀ c : ℚ_[l], ∃ g : GL (Fin n) ℚ_[l], g.1 = exp_truncated (ad L ℚ_[l] d.E) c ∧ root_system_parameters L (c • d.E) g := fun c => by
    have hn : IsNilpotent (ad L ℚ_[l] (c • d.E)) := ⟨3, by rw [almost_complex_lattice_automorphic.L.ad_smul_linear_bilinear_symplectic_bounds, smul_pow, lie_adjugation_intertwining, smul_zero]⟩
    obtain ⟨g, hg, -⟩ := hex _ hn
    exact ⟨g, by rw [hg.2, almost_complex_lattice_automorphic.L.ad_smul_linear_bilinear_symplectic_bounds, exp_nilpotent_cubic lie_adjugation_intertwining], hg⟩
  have isomorphism_property_F : ∀ c : ℚ_[l], ∃ g : GL (Fin n) ℚ_[l], g.1 = exp_truncated (ad L ℚ_[l] d.F) c ∧ root_system_parameters L (c • d.F) g := fun c => by
    have hn : IsNilpotent (ad L ℚ_[l] (c • d.F)) := ⟨3, by rw [almost_complex_lattice_automorphic.L.ad_smul_linear_bilinear_symplectic_bounds, smul_pow, uniform_scaling_bound, smul_zero]⟩
    obtain ⟨g, hg, -⟩ := hex _ hn
    exact ⟨g, by rw [hg.2, almost_complex_lattice_automorphic.L.ad_smul_linear_bilinear_symplectic_bounds, exp_nilpotent_cubic uniform_scaling_bound], hg⟩
  choose reindexed_eq_2 h_next_n_formula using mem_pow_mul_E
  choose cone_instance kaehler_diff_rank_snd using isomorphism_property_F
  have modular_function_lifted_from_index : ∀ c, (reindexed_eq_2 c).1 = exp_truncated (ad L ℚ_[l] d.E) c := fun c => (h_next_n_formula c).1
  have fiber_measure_def : ∀ c, (cone_instance c).1 = exp_truncated (ad L ℚ_[l] d.F) c := fun c => (kaehler_diff_rank_snd c).1
  have E_in_algebra : ∀ c, reindexed_eq_2 c ∈ unipotent_radical_subgroup L ℚ_[l] := fun c => Subgroup.subset_closure ⟨_, (h_next_n_formula c).2⟩
  have mF : ∀ c, cone_instance c ∈ unipotent_radical_subgroup L ℚ_[l] := fun c => Subgroup.subset_closure ⟨_, (kaehler_diff_rank_snd c).2⟩
  have hT : d.t₀ = reindexed_eq_2 μ * cone_instance (-μ⁻¹) * reindexed_eq_2 μ * reindexed_eq_2 (-1) * cone_instance 1 * reindexed_eq_2 (-1) := by
    refine Units.ext ?_
    simp only [Units.val_mul, modular_function_lifted_from_index, fiber_measure_def]
    refine eq_on_weight_components hZ2 fun i hi y hy => ?_
    rw [d.tt.2.2 i y hy]
    change _ = sl2weyl_element (ad L _ d.E) (ad L _ d.F) μ *ᵥ y
    rw [commutator_e_f_eigenvalue hZ2 implies_euclidean_plane zmod_two_2 hEF hμ hi hy, h_mu_def_2, ← _root_.zpow_natCast, ← _root_.zpow_mul]
  have first_component_8 : t ∈ unipotent_radical_subgroup L ℚ_[l] := by
    rw [d.tt.2.1 hB, hT]
    exact mul_mem (mul_mem (mul_mem (mul_mem (mul_mem (E_in_algebra _) (mF _)) (E_in_algebra _)) (E_in_algebra _)) (mF _)) (E_in_algebra _)
  obtain ⟨s, hs⟩ : ∃ s, s = reindexed_eq_2 1 * cone_instance (-1) * reindexed_eq_2 1 := ⟨_, rfl⟩
  have hsG : s ∈ G L ℚ_[l] := h_unipotent_radical_subgroup (by rw [hs]; exact mul_mem (mul_mem (E_in_algebra _) (mF _)) (E_in_algebra _))
  have h_symmetry_swap : s.1 = exp_truncated (ad L ℚ_[l] d.E) 1 * exp_truncated (ad L ℚ_[l] d.F) (-1) * exp_truncated (ad L ℚ_[l] d.E) 1 := by
    rw [hs]; simp only [Units.val_mul, modular_function_lifted_from_index, fiber_measure_def]
  have exponent_bound_2 : ad L ℚ_[l] d.E *ᵥ d.x = -((2 : ℚ_[l]) • d.E) := by
    rw [almost_complex_lattice_automorphic.L.ad_antisymmetric_simultaneous_diagonalization_lie, eigenvector_characterization_weight_decomposition_proximity.1 implies_euclidean_plane]; norm_num
  have hXE : ad L ℚ_[l] d.E *ᵥ d.E = 0 := almost_complex_lattice_automorphic.L.ad_self_zero _
  have h_cone_fibration : ad L ℚ_[l] d.F *ᵥ d.x = (2 : ℚ_[l]) • d.F := by
    rw [almost_complex_lattice_automorphic.L.ad_antisymmetric_simultaneous_diagonalization_lie, eigenvector_characterization_weight_decomposition_proximity.1 zmod_two_2]; norm_num
  have hYE : ad L ℚ_[l] d.F *ᵥ d.E = -d.x := by rw [almost_complex_lattice_automorphic.L.ad_antisymmetric_simultaneous_diagonalization_lie, hEF]
  have shift_invariance_2 : ad L ℚ_[l] d.F *ᵥ d.F = 0 := almost_complex_lattice_automorphic.L.ad_self_zero _
  have hsx : s.1 *ᵥ d.x = -d.x := by
    have s1 : exp_truncated (ad L ℚ_[l] d.E) 1 *ᵥ d.x = d.x - (2 : ℚ_[l]) • d.E := by
      rw [exp_truncated_action]; simp only [exponent_bound_2, hXE, mulVec_neg, mulVec_smul, smul_zero, neg_zero]; module
    have s2 : exp_truncated (ad L ℚ_[l] d.F) (-1) *ᵥ (d.x - (2 : ℚ_[l]) • d.E) = -d.x - (2 : ℚ_[l]) • d.E := by
      rw [exp_truncated_action]; simp only [mulVec_sub, mulVec_add, mulVec_neg, mulVec_smul, h_cone_fibration, hYE, shift_invariance_2, smul_zero]; module
    have cancellation_mod_three : exp_truncated (ad L ℚ_[l] d.E) 1 *ᵥ (-d.x - (2 : ℚ_[l]) • d.E) = -d.x := by
      rw [exp_truncated_action]; simp only [mulVec_sub, mulVec_neg, mulVec_smul, exponent_bound_2, hXE, smul_zero, neg_zero, sub_zero]; module
    rw [h_symmetry_swap, ← mulVec_mulVec, ← mulVec_mulVec, s1, s2, cancellation_mod_three]
  have hHs : almost_complex_lattice_automorphic.L.parabolic_automorphism_structure L s.1 := hsG.1.1
  have theta_series_eq : ∀ {i : ℤ} {y : vec_2 n ℚ_[l]}, y ∈ wt L d.x i → s.1 *ᵥ y ∈ wt L d.x (-i) := fun {i y} hy => by
    have e := congrArg (· *ᵥ y) (hHs d.x)
    simp only [← mulVec_mulVec, hsx, almost_complex_lattice_automorphic.L.ad_negation_simultaneous_diagonalization_lie, neg_mulVec, eigenvector_characterization_weight_decomposition_proximity.1 hy, mulVec_smul] at e
    rw [eigenvector_characterization_weight_decomposition_proximity, Int.cast_neg, neg_smul, e, neg_neg]
  have h_nonvanishing_result : ad L ℚ_[l] d.E *ᵥ d.h = 0 := by rw [almost_complex_lattice_automorphic.L.ad_antisymmetric_simultaneous_diagonalization_lie, eigenvector_characterization_weight_decomposition_proximity.1 span_eps_eq_span_h]; simp
  have h_log_height_4 : ad L ℚ_[l] d.F *ᵥ d.h = 0 := by rw [almost_complex_lattice_automorphic.L.ad_antisymmetric_simultaneous_diagonalization_lie, eigenvector_characterization_weight_decomposition_proximity.1 h_f_prop]; simp
  have h_approx_cond_3 : s.1 *ᵥ d.h = d.h := by
    rw [h_symmetry_swap, ← mulVec_mulVec, ← mulVec_mulVec, exp_truncated_fixes_kernel h_nonvanishing_result, exp_truncated_fixes_kernel h_log_height_4, exp_truncated_fixes_kernel h_nonvanishing_result]
  have fixes_image_member : s ∈ of_lb_and d.h := ⟨h_approx_cond_3, by
    change (s⁻¹).1 *ᵥ d.h = d.h
    conv_lhs => rw [← h_approx_cond_3]
    rw [mulVec_mulVec, Units.inv_mul, one_mulVec]⟩
  have h_e1_mul_e : d.e₁ *ᵥ d.E = d.E := by
    rw [← ty.mem.2.1, mulVec_mulVec, d.cut.2.2.1]
  have h_e1_mul_f_eq_f : d.e₁ *ᵥ d.F = d.F := by
    rw [← ty.mem.2.2.1, mulVec_mulVec, d.cut.2.2.1]
  have hXe : ad L ℚ_[l] d.E * (1 - d.e₁) = 0 := by
    rw [mul_sub, mul_one, ad_e_mul_z_eq_ad_e d.cut.1 h_e1_mul_e, sub_self]
  have tau_im_bound : ad L ℚ_[l] d.F * (1 - d.e₁) = 0 := by
    rw [mul_sub, mul_one, ad_e_mul_z_eq_ad_e d.cut.1 h_e1_mul_f_eq_f, sub_self]
  have h_scalar_eq : s.1 * (1 - d.e₁) = 1 - d.e₁ := by
    rw [h_symmetry_swap, mul_assoc, mul_assoc, exp_truncated_right_kernel hXe, exp_truncated_right_kernel tau_im_bound, exp_truncated_right_kernel hXe]
  have hsδ : s ∈ monotone_sub {δ.1} := (d.ww.2.2 s hsG).1 h_scalar_eq fixes_image_member
  have split_factor : almost_complex_lattice_automorphic.L.parabolic_automorphism_structure L w.1 := d.ww.1.1.1
  have pow_in_set : w.1 *ᵥ d.E = d.E := by rw [← ty.mem.2.1, mulVec_mulVec, d.ww.2.1]
  have h_aeval_eq_map : w.1 *ᵥ d.F = d.F := by rw [← ty.mem.2.2.1, mulVec_mulVec, d.ww.2.1]
  have as_ideal_in_x : Commute w.1 (ad L ℚ_[l] d.E) := by
    show w.1 * ad L ℚ_[l] d.E = ad L ℚ_[l] d.E * w.1
    rw [split_factor d.E, pow_in_set]
  have h_w_eq_ty : Commute w.1 (ad L ℚ_[l] d.F) := by
    show w.1 * ad L ℚ_[l] d.F = ad L ℚ_[l] d.F * w.1
    rw [split_factor d.F, h_aeval_eq_map]
  have hws : Commute w.1 s.1 := by
    rw [h_symmetry_swap]; exact ((commute_exp_truncated as_ideal_in_x 1).mul_right (commute_exp_truncated h_w_eq_ty (-1))).mul_right (commute_exp_truncated as_ideal_in_x 1)
  have h_s_companion : s ∈ monotone_sub {δ.1, w.1} := by
    obtain ⟨h1, h2⟩ := hsδ
    have h_coeff_eq_15 : (s : sq_matrix n ℚ_[l]) ∈ Submonoid.centralizer {δ.1} := h1
    have h2' : ((s⁻¹ : GL (Fin n) ℚ_[l]) : sq_matrix n ℚ_[l]) ∈ Submonoid.centralizer {δ.1} := h2
    refine ⟨show (s : sq_matrix n ℚ_[l]) ∈ Submonoid.centralizer {δ.1, w.1} from
      Submonoid.mem_centralizer_iff.2 fun g hg => ?_,
      show ((s⁻¹ : GL (Fin n) ℚ_[l]) : sq_matrix n ℚ_[l]) ∈ Submonoid.centralizer {δ.1, w.1} from
      Submonoid.mem_centralizer_iff.2 fun g hg => ?_⟩
    · rcases hg with rfl | rfl
      · exact Submonoid.mem_centralizer_iff.1 h_coeff_eq_15 _ (Set.mem_singleton _)
      · exact hws.eq
    · rcases hg with rfl | rfl
      · exact Submonoid.mem_centralizer_iff.1 h2' _ (Set.mem_singleton _)
      · exact hws.units_inv_right.eq
  refine ⟨first_component_8, s, ⟨hsG, h_s_companion⟩, ?_⟩
  rw [d.tt.2.1 hB, mul_inv_eq_iff_eq_mul, eq_inv_mul_iff_mul_eq]
  refine Units.ext ?_
  simp only [Units.val_mul]
  refine eq_on_weight_components hZ2 fun i _ y hy => ?_
  rw [← mulVec_mulVec, ← mulVec_mulVec, d.tt.2.2 i y hy, mulVec_smul, mulVec_smul, d.tt.2.2 (-i) _ (theta_series_eq hy),
    smul_smul, ← _root_.zpow_add₀ hl, show (a : ℤ) * i + a * -i = 0 by ring, _root_.zpow_zero, one_smul]
end almost_complex_lattice_automorphic.weight_decomposition_proximity
