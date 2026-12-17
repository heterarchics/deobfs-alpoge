module
public import Proofs.twisted_derivation_descent
public import Proofs.derivation_transcendence_decomposition

@[expose] public section

noncomputable section
namespace valuation_height_bounds_3.derivation_height_main
open Module MvPolynomial

theorem derivation_scaling_main_property : twisted_derivations := by
  intro p_adic_density_averaging measurable_predicate SL carlson_prop k _ _ r ι ρ hρ ω G homogeneous_submodule_as_span nonvanishing_persists_on_closed_ball_valuation_transfer_conjugat E C K _ _ _ _ _ _ _ _ _ _ _ _ _ o ξ hξ hK hC m p e lam he is_homogeneous_2 h_e_s_in_j
  classical
  haveI : CharZero E := charZero_of_injective_algebraMap (algebraMap k E).injective
  haveI : CharZero K := charZero_of_injective_algebraMap (algebraMap k K).injective
  haveI : IsScalarTower k C K := IsScalarTower.of_algebraMap_eq fun x => by
    rw [IsScalarTower.algebraMap_apply k E K, IsScalarTower.algebraMap_apply E C K,
      ← IsScalarTower.algebraMap_apply k E C]
  obtain ⟨n, h_p_adic_density, h_witness_77, hn, choose_witness_7, hψ⟩ := p_adic_density_averaging k r ι ρ hρ ω G nonvanishing_persists_on_closed_ball_valuation_transfer_conjugat E C K o ξ hξ hK hC p lam is_homogeneous_2
  obtain ⟨P, hP⟩ := gluing_data_structure_derivation_height_main.pointed_stalk_hom.common_zero_gives_projective_point (ω := ω) hρ hξ.2.2 ⟨o, hξ.1, by rw [hξ.2.1]; exact one_ne_zero⟩
  obtain ⟨ψ, psi_not_in_p⟩ := gluing_data_structure_derivation_height_main.pointed_stalk_hom.common_zero_gives_projective_point (ω := ω) hρ choose_witness_7.2.2
    ⟨h_p_adic_density, choose_witness_7.1, by rw [choose_witness_7.2.1]; exact one_ne_zero⟩
  obtain ⟨h_nhd_mem, β, hβ, h_nonneg_2⟩ := gluing_data_structure_derivation_height_main.pointed_stalk_hom.projective_point_has_nonvanishing_representative hρ
    ((n • @id (G.pointed_stalk_hom K) P - G.map hρ (IsScalarTower.toAlgHom k C K) (@id (G.pointed_stalk_hom C) ψ) : G.pointed_stalk_hom K) : ω.pointed_stalk_hom K)
  have b_witness : ∀ a (D : Derivation k K K), ω.gen_element_of_index_schanuel_main_existence a h_nhd_mem β D =
      n • ω.gen_element_of_index_schanuel_main_existence a o ξ D - ω.gen_element_of_index_schanuel_main_existence a h_p_adic_density (fun l => algebraMap C K (h_witness_77 l)) D := by
    intro a D
    rw [← G.p_map_decomposition hρ a D h_nonneg_2 hβ, map_sub, map_nsmul]
    dsimp only [id]
    rw [G.p_map_decomposition hρ a D hP hξ]
    exact congrArg _ (G.p_map_decomposition hρ a D (G.base_change_map_ideal_hom_spec hρ (IsScalarTower.toAlgHom k C K) psi_not_in_p)
      (derivation_decomposition.algebra_map_preserves_order (IsScalarTower.toAlgHom k C K) choose_witness_7))
  have h_sum_eq_zero : ∀ (D : Derivation E K K) i, ∑ a, lam i a • ω.gen_element_of_index_schanuel_main_existence a h_nhd_mem β D = 0 := by
    intro D i
    have hB : ∀ a, ω.gen_element_of_index_schanuel_main_existence a h_nhd_mem β D =
        n • ω.gen_element_of_index_schanuel_main_existence a o ξ D - ω.gen_element_of_index_schanuel_main_existence a h_p_adic_density (fun l => algebraMap C K (h_witness_77 l)) D := fun a =>
      b_witness a (D.restrictScalars k)
    have hB' : ∑ a, lam i a • ω.gen_element_of_index_schanuel_main_existence a h_nhd_mem β D = n • ∑ a, lam i a • ω.gen_element_of_index_schanuel_main_existence a o ξ D -
        ∑ a, lam i a • ω.gen_element_of_index_schanuel_main_existence a h_p_adic_density (fun l => algebraMap C K (h_witness_77 l)) D := by
      rw [Finset.smul_sum, ← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun a _ => by rw [hB a, smul_sub, smul_comm (lam i a) n]
    rw [hB', sub_eq_zero]
    obtain ⟨floor_scaled_decay, Y_function_t_eq_three, h_c_exists_3⟩ := derivation_extension_and_kernel_structure.transcendence_basis_exists_from_adjoin_top (C := C) hK
    obtain ⟨Dc, approximation_admissibility, v, h_diff_det, hD⟩ := twisted_derivations.derivation_decomposition_transcendence_basis h_c_exists_3 D
    have h_log_height_bound_3 : ∀ (z : Fin (r + 1) → K) o', ∑ a, lam i a • ω.gen_element_of_index_schanuel_main_existence a o' z D =
        ∑ j, D (algebraMap C K (Y_function_t_eq_three j)) * ∑ a, lam i a • ω.gen_element_of_index_schanuel_main_existence a o' z (approximation_admissibility j) +
          ∑ a, lam i a • ω.gen_element_of_index_schanuel_main_existence a o' z v := by
      intro z o'
      have h_linear_map_2 : ∀ a, ω.gen_element_of_index_schanuel_main_existence a o' z D =
          ∑ j, D (algebraMap C K (Y_function_t_eq_three j)) * ω.gen_element_of_index_schanuel_main_existence a o' z (approximation_admissibility j) + ω.gen_element_of_index_schanuel_main_existence a o' z v := by
        intro a
        simp only [gluing_data_structure_derivation_height_main.gen_element_of_index_schanuel_main_existence]
        rw [Finset.sum_congr rfl fun l _ => congrArg (fun t => aeval z (ω.c a o' l) * t) (hD (z l))]
        simp only [mul_add, Finset.sum_add_distrib, Finset.mul_sum]
        congr 1
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun l _ => by ring
      simp only [h_linear_map_2, smul_add, Finset.sum_add_distrib, Finset.smul_sum, mul_smul_comm, Finset.mul_sum]
      congr 1
      exact Finset.sum_comm
    have h_psi_eq_3 : ∑ a, lam i a • ω.gen_element_of_index_schanuel_main_existence a h_p_adic_density (fun l => algebraMap C K (h_witness_77 l)) v = 0 :=
      Finset.sum_eq_zero fun a _ => by
        simp only [gluing_data_structure_derivation_height_main.gen_element_of_index_schanuel_main_existence, Derivation.map_algebraMap, mul_zero, Finset.sum_const_zero, smul_zero]
    rw [h_log_height_bound_3, h_log_height_bound_3, h_psi_eq_3, is_homogeneous_2 v i, add_zero, add_zero, Finset.smul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [← twisted_derivations.derivation_algebra_map_commute ω lam h_p_adic_density h_witness_77 (Dc j) (approximation_admissibility j) (h_diff_det j) i, hψ (approximation_admissibility j) (Dc j) (h_diff_det j) i,
      mul_smul_comm]
  have h_final_4 : ∀ j, ∃ D : Derivation E K K, ∀ a, ω.gen_element_of_index_schanuel_main_existence a h_nhd_mem β D = algebraMap E K (e j a) := by
    intro j
    obtain ⟨v, frame_derivative_formula⟩ := h_e_s_in_j j
    refine ⟨((n : K)⁻¹ • v).restrictScalars E, fun a => ?_⟩
    have hB := b_witness a (((n : K)⁻¹ • v).restrictScalars k)
    have eval2_homogeneous_scaling_compatible_embedding_lifting : ∀ (z : Fin (r + 1) → K) o', ω.gen_element_of_index_schanuel_main_existence a o' z (((n : K)⁻¹ • v).restrictScalars k) =
        (n : K)⁻¹ * ω.gen_element_of_index_schanuel_main_existence a o' z v := by
      intro z o'
      simp only [gluing_data_structure_derivation_height_main.gen_element_of_index_schanuel_main_existence, Derivation.coe_restrictScalars, Derivation.coe_smul, Pi.smul_apply, smul_eq_mul,
        Finset.mul_sum]
      exact Finset.sum_congr rfl fun l _ => by ring
    have psi_zero_eq : ω.gen_element_of_index_schanuel_main_existence a h_p_adic_density (fun l => algebraMap C K (h_witness_77 l)) v = 0 := by
      simp only [gluing_data_structure_derivation_height_main.gen_element_of_index_schanuel_main_existence, Derivation.map_algebraMap, mul_zero, Finset.sum_const_zero]
    have quadratic_form_real_part_nonnegativity : (n : K) ≠ 0 := Nat.cast_ne_zero.2 hn.ne'
    refine hB.trans ?_
    rw [eval2_homogeneous_scaling_compatible_embedding_lifting, eval2_homogeneous_scaling_compatible_embedding_lifting, psi_zero_eq, frame_derivative_formula a, mul_zero, sub_zero, nsmul_eq_mul]
    field_simp
  obtain ⟨K₀, _, _, _, _, orthogonal_pair_l, ζ, hζ, h_zeta_in_k, hcov⟩ := carlson_prop k r ι ρ hρ ω G E K o ξ (P : G.pointed_stalk_hom K) hξ hP hK
  obtain ⟨q, hq, group_action_jet_smoothness⟩ := SL k r ι ρ hρ ω G homogeneous_submodule_as_span E K K₀ m p e lam he h_nhd_mem β hβ h_sum_eq_zero h_final_4 orthogonal_pair_l ζ hζ h_zeta_in_k
  obtain ⟨N, s, x, hx, hint⟩ := hcov q hq
  have hxc : ∀ j, ω.base_point_condition orthogonal_pair_l (x j) := fun j => by
    refine ⟨hζ.1, ?_, fun i => ?_⟩
    · have := (hx j).2.1 (X orthogonal_pair_l - 1) (by simp [hζ.2.1])
      simpa [sub_eq_zero] using this
    · have := (hx j).2.1 (map (algebraMap k E) (ρ i)) (by rw [aeval_map_algebraMap]; exact hζ.2.2 i)
      rwa [aeval_map_algebraMap] at this
  have hxj : ∀ j (D : Derivation k K K), (∀ c : E, D (algebraMap E K c) = 0) → ∀ a,
      ω.gen_element_of_index_schanuel_main_existence a orthogonal_pair_l (x j) D = ω.gen_element_of_index_schanuel_main_existence a o ξ D := by
    intro j D hDE a
    obtain ⟨valuation_scalar_bound, Y_sum_component, unique_derivation_implies_homogeneous_irreducibility, h_aeval_eq_zero⟩ := gluing_data_structure_derivation_height_main.pointed_stalk_hom.projective_point_has_nonvanishing_representative hρ (s j : ω.pointed_stalk_hom E)
    rw [← G.p_map_decomposition hρ a D (hx j).1 (hxc j)]
    erw [map_sub]
    rw [G.p_map_decomposition hρ a D hP hξ,
      G.p_map_decomposition hρ a D (G.base_change_map_ideal_hom_spec hρ (IsScalarTower.toAlgHom k E K) h_aeval_eq_zero)
      (derivation_decomposition.algebra_map_preserves_order (IsScalarTower.toAlgHom k E K) unique_derivation_implies_homogeneous_irreducibility)]
    have h0 : ω.gen_element_of_index_schanuel_main_existence a valuation_scalar_bound (fun l => (IsScalarTower.toAlgHom k E K) (Y_sum_component l)) D = 0 := by
      simp only [gluing_data_structure_derivation_height_main.gen_element_of_index_schanuel_main_existence, IsScalarTower.coe_toAlgHom', hDE, mul_zero, Finset.sum_const_zero]
    rw [h0, sub_zero]
  have hj : ∀ j : Fin N, ∃ (nn : ℕ) (o' : Fin (r + 1)) (y : Fin (r + 1) → C), 0 < nn ∧ ω.base_point_condition o' y ∧
      (∀ (D : Derivation E K K) (D' : Derivation E C C), (∀ f, D (algebraMap C K f) = algebraMap C K (D' f)) →
        ∀ i, algebraMap C K (∑ a, lam i a • ω.gen_element_of_index_schanuel_main_existence a o' y D') = nn • ∑ a, lam i a • ω.gen_element_of_index_schanuel_main_existence a o ξ D) ∧
      ∀ O : ValuationSubring K, (∀ c, algebraMap E K c ∈ O) → (∀ l, x j l ∈ O) → (aeval (x j) q)⁻¹ ∈ O →
        def_valuation_dominance ω.Λ O fun l => algebraMap C K (y l) := by
    intro j
    have homogeneous_form_eval_diophantine_approximation_main_2 : ∀ q' : MvPolynomial (Fin (r + 1)) E,
        aeval (fun l => algebraMap K (AlgebraicClosure K) (x j l)) q' =
          algebraMap K (AlgebraicClosure K) (aeval (x j) q') := fun q' =>
      twisted_derivations.aeval_alg_hom_commute (IsScalarTower.toAlgHom E K (AlgebraicClosure K)) (x j) q'
    obtain ⟨h_compat_residue, η, hη, h_eta_cond, generic_point_support⟩ := group_action_jet_smoothness (AlgebraicClosure K) (fun l => algebraMap K _ (x j l))
      (fun q' h => by rw [homogeneous_form_eval_diophantine_approximation_main_2, (hx j).2.1 q' h, map_zero])
      (by rw [homogeneous_form_eval_diophantine_approximation_main_2]; exact (map_ne_zero _).2 (hx j).2.2)
    have hxv : ∀ (v : Derivation C K K) i, ∑ a, lam i a • ω.gen_element_of_index_schanuel_main_existence a orthogonal_pair_l (x j) v = 0 := fun v i => by
      have := fun a => hxj j (v.restrictScalars k) (fun c => by
        rw [Derivation.coe_restrictScalars, IsScalarTower.algebraMap_apply E C K, Derivation.map_algebraMap]) a
      simp only [Derivation.coe_restrictScalars] at this
      rw [← is_homogeneous_2 v i]
      exact Finset.sum_congr rfl fun a _ => by rw [this a]
    obtain ⟨nn, o', y, hnn, hy, h_descent_2, h_descent⟩ := twisted_derivations.descent_to_subfield hρ G homogeneous_submodule_as_span measurable_predicate hC lam hxv
      (aeval (x j) q) hη (fun O h1 h2 h3 => h_eta_cond O h1 h2 (by rwa [homogeneous_form_eval_diophantine_approximation_main_2])) generic_point_support
    refine ⟨nn, o', y, hnn, hy, fun D D' h_eq_16 i => ?_, h_descent⟩
    rw [h_descent_2 D D' h_eq_16 i]
    have := fun a => hxj j (D.restrictScalars k) (fun c => by
      rw [Derivation.coe_restrictScalars, Derivation.map_algebraMap]) a
    simp only [Derivation.coe_restrictScalars] at this
    simp only [this]
  choose nn o' y hnn hy h_descent_2 h_descent using hj
  refine ⟨N, nn, o', y, fun j => ⟨hnn j, hy j, h_descent_2 j⟩, fun O hE h_ball_exists => ?_⟩
  obtain ⟨j, h_x_ne_zero, h_ratio_in_o_2⟩ := hint O hE h_ball_exists
  exact ⟨j, h_descent j O hE h_x_ne_zero h_ratio_in_o_2⟩

end valuation_height_bounds_3.derivation_height_main
