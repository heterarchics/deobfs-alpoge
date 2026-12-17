import Proofs.matrix_gramian_commutator
set_option autoImplicit false

noncomputable section
open MvPolynomial Filter Topology
open scoped InnerProductSpace
namespace derivation_frame_existence.spectral_sl2_analytic
namespace pair_data_approximation_germ_main
variable {n : ℕ}
def spectral_decomposition_core (Y : Matrix (Fin n) (Fin n) ℂ) : hermitian_complex_structure n →ₗ[ℂ] hermitian_complex_structure n := ∑ i, ∑ j, Y i j • (LinearMap.mulLeft ℂ (X j : hermitian_complex_structure n) ∘ₗ (pderiv i : Derivation ℂ (hermitian_complex_structure n) (hermitian_complex_structure n)).toLinearMap)
theorem matrix_twisted_derivation_apply (Y : Matrix (Fin n) (Fin n) ℂ) (G : hermitian_complex_structure n) : spectral_decomposition_core Y G = ∑ i, ∑ j, Y i j • (X j * pderiv i G) := by
  simp [spectral_decomposition_core, LinearMap.sum_apply]
theorem matrix_twisted_derivation_linear (Y Z : Matrix (Fin n) (Fin n) ℂ) (m : ℂ) (G : hermitian_complex_structure n) : spectral_decomposition_core (Y + m • Z) G = spectral_decomposition_core Y G + m • spectral_decomposition_core Z G := by
  simp only [matrix_twisted_derivation_apply, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, add_smul, mul_smul, Finset.sum_add_distrib, Finset.smul_sum]
theorem twisted_derivation_in_module (Y : Matrix (Fin n) (Fin n) ℂ) (G : hermitian_complex_structure n) : spectral_decomposition_core Y G ∈ base_to_add_hom G := by
  rw [matrix_twisted_derivation_apply]
  exact Submodule.sum_mem _ fun i _ => Submodule.sum_mem _ fun j _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨(j, i), rfl⟩)
theorem module_element_killed_by_twisted_derivation {G ξ : hermitian_complex_structure n} (h : ξ ∈ base_to_add_hom G) : ∃ Y, ξ + spectral_decomposition_core Y G = 0 := by
  obtain ⟨c, hc⟩ := (Submodule.mem_span_range_iff_exists_fun ℂ).1 (neg_mem h)
  refine ⟨Matrix.of fun i j => c (j, i), ?_⟩
  rw [matrix_twisted_derivation_apply, Finset.sum_comm, add_eq_zero_iff_neg_eq, ← hc, Fintype.sum_prod_type]
  rfl
theorem twisted_derivation_preserves_homogeneity {d : ℕ} (hd : 1 ≤ d) (Y : Matrix (Fin n) (Fin n) ℂ) {G : hermitian_complex_structure n} (h : G.IsHomogeneous d) : (spectral_decomposition_core Y G).IsHomogeneous d := by
  rw [matrix_twisted_derivation_apply, ← mem_homogeneousSubmodule]
  refine Submodule.sum_mem _ fun i _ => Submodule.sum_mem _ fun j _ => Submodule.smul_mem _ _ ?_
  have := (isHomogeneous_X ℂ j).mul (h.pderiv (i := i))
  rwa [Nat.add_sub_cancel' hd] at this
theorem drop_prefix_x {T I : Type} {l : Filter T} (s : Finset I) (v : I → hermitian_complex_structure n) {a : T → I → ℂ} {b : I → ℂ} (h : ∀ α, Tendsto (a · α) l (𝓝 (b α))) (β : Fin n →₀ ℕ) :
    Tendsto (fun t => (∑ α ∈ s, a t α • v α).coeff β) l (𝓝 ((∑ α ∈ s, b α • v α).coeff β)) := by
  show Tendsto (fun t => lcoeff ℂ β (∑ α ∈ s, a t α • v α)) l (𝓝 (lcoeff ℂ β (∑ α ∈ s, b α • v α)))
  simp only [map_sum, map_smul, smul_eq_mul]
  exact tendsto_finset_sum _ fun α _ => (h α).mul_const _
end pair_data_approximation_germ_main
open pair_data_approximation_germ_main in
theorem lift_composition_from_homogeneous_poly_properties : coefficient_height_control → perturbation_derivative_bound → Lift := by
  intro sl predicate_pullback_morphism n d r c θ F hd hm hF
  obtain ⟨s1, ⟨s, hs, ex⟩, main_theorem_chain_2_main_implication_chains, -⟩ := sl n d
  obtain ⟨δ, δ0, ε, -, op⟩ := predicate_pullback_morphism n d F hd hF
  have z0 : ∀ G : hermitian_complex_structure n, 0 ≤ size G := fun G => Finset.sum_nonneg fun _ _ => norm_nonneg _
  by_contra hc
  have key : ∀ k : ℕ, ∃ G ξ : hermitian_complex_structure n, G.IsHomogeneous d ∧ ξ.IsHomogeneous d ∧ size (G - F) ≤ 1 / (k + 1 : ℝ) ∧ size ξ ≤ 2 ∧ ‖θ G ξ‖ ≤ 1 / (k + 1 : ℝ) ∧ ∀ Y, 1 ≤ size (ξ + spectral_decomposition_core Y G) := fun k => by
    have var_index_eq : (0 : ℝ) < k + 1 := by positivity
    obtain ⟨G, ξ, hG, hδ, hξ, hY⟩ : ∃ G ξ : hermitian_complex_structure n, G.IsHomogeneous d ∧ size (G - F) < min δ (1 / (k + 1 : ℝ)) ∧ ξ.IsHomogeneous d ∧ ∀ Y, (k + 1 : ℝ) * ‖θ G ξ‖ < size (ξ + spectral_decomposition_core Y G) := by
      by_contra hn
      refine hc ⟨min δ (1 / (k + 1 : ℝ)), lt_min δ0 (by positivity), k + 1, var_index_eq.le, fun G ξ a b e => ?_⟩
      by_contra hy
      exact hn ⟨G, ξ, a, b, e, fun Y => not_le.1 fun h => hy ⟨Y, by rwa [matrix_twisted_derivation_apply] at h⟩⟩
    have constraint_function : periodicity_data d G := by
      have := (op (G - F) (hG.sub hF.1) (hδ.trans_le (min_le_left _ _))).1
      rwa [add_sub_cancel] at this
    have t0 : 0 < ‖θ G ξ‖ := norm_pos_iff.2 fun h => by
      obtain ⟨Y, e⟩ := module_element_killed_by_twisted_derivation ((hm.ker G ξ constraint_function hξ).1 h)
      have := hY Y
      rw [e, h, norm_zero, mul_zero] at this
      simp [size] at this
    obtain ⟨m, hm1, exponential_inverse_for_level_two, Y₀, m_ge_three⟩ : ∃ m : ℝ, (k + 1 : ℝ) * ‖θ G ξ‖ ≤ m ∧ (∀ Y, m ≤ size (ξ + spectral_decomposition_core Y G)) ∧ ∃ Y, size (ξ + spectral_decomposition_core Y G) < 2 * m := by
      have a := le_ciInf fun Y => (hY Y).le
      refine ⟨_, a, fun Y => ciInf_le ⟨0, Set.forall_mem_range.2 fun _ => z0 _⟩ Y, exists_lt_of_ciInf_lt ?_⟩
      linarith [mul_pos var_index_eq t0]
    have m0 : 0 < m := (mul_pos var_index_eq t0).trans_le hm1
    have relation_compose : (m : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 m0.ne'
    have nm : ‖(m : ℂ)⁻¹‖ = m⁻¹ := by rw [norm_inv, Complex.norm_real, Real.norm_of_nonneg m0.le]
    refine ⟨G, (m : ℂ)⁻¹ • (ξ + spectral_decomposition_core Y₀ G), hG, (mem_homogeneousSubmodule _ _).1 (Submodule.smul_mem _ _ ((mem_homogeneousSubmodule _ _).2 (hξ.add (twisted_derivation_preserves_homogeneity hd Y₀ hG)))),
      (hδ.trans_le (min_le_right _ _)).le, ?_, ?_, fun Y => ?_⟩
    · rw [(s1 _ 0 _ 0).2.2, nm, inv_mul_le_iff₀ m0]; linarith
    · rw [map_smul, map_add, (hm.ker G _ constraint_function (twisted_derivation_preserves_homogeneity hd Y₀ hG)).2 (twisted_derivation_in_module Y₀ G), add_zero, norm_smul, nm, inv_mul_le_iff₀ m0, mul_one_div, le_div_iff₀ var_index_eq]
      linarith
    · have e : (m : ℂ)⁻¹ • (ξ + spectral_decomposition_core Y₀ G) + spectral_decomposition_core Y G = (m : ℂ)⁻¹ • (ξ + spectral_decomposition_core (Y₀ + (m : ℂ) • Y) G) := by
        rw [matrix_twisted_derivation_linear, ← add_assoc, smul_add _ (ξ + _), inv_smul_smul₀ relation_compose]
      rw [e, (s1 _ 0 _ 0).2.2, nm, le_inv_mul_iff₀ m0, mul_one]
      exact exponential_inverse_for_level_two _
  choose G ξ hG hξ h1 h2 h3 h4 using key
  let U := hyperfilter ℕ
  have t0 : Tendsto (fun k : ℕ => 1 / (k + 1 : ℝ)) U (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat.mono_left Nat.hyperfilter_le_atTop
  have identity_germ : limit_of_homogeneous_family d U G F := (main_theorem_chain_2_main_implication_chains ℕ U G F hF.1 (.of_forall hG)).2 (squeeze_zero (fun _ => z0 _) h1 t0)
  choose b _ hb using fun α => (isCompact_closedBall (0 : ℂ) 2).ultrafilter_le_nhds (U.map fun k => (ξ k).coeff α)
    (le_principal_iff.2 (mem_map.2 (univ_mem' fun k => mem_closedBall_zero_iff.2 ((s1 (ξ k) 0 0 α).1.trans (h2 k)))))
  have h_trans_basis : limit_of_homogeneous_family d U ξ (∑ α ∈ s, b α • monomial α (1 : ℂ)) := ⟨(mem_homogeneousSubmodule _ _).1 (Submodule.sum_mem _ fun α hα => Submodule.smul_mem _ _ (hs α hα)), .of_forall hξ,
    fun β => (drop_prefix_x s (fun α => monomial α (1 : ℂ)) (a := fun k α => (ξ k).coeff α) hb β).congr fun k => by rw [← (ex _ (hξ k)).1]⟩
  generalize (∑ α ∈ s, b α • monomial α (1 : ℂ) : hermitian_complex_structure n) = η at h_trans_basis
  have e0 : θ F η = 0 := by
    have a := (hm.cont ℕ U G ξ ξ F η η hF.2 identity_germ h_trans_basis h_trans_basis).norm
    have a2 : Tendsto (fun k => ‖θ (G k) (ξ k)‖) U (𝓝 0) := squeeze_zero (fun _ => norm_nonneg _) h3 t0
    have a3 := le_of_tendsto_of_tendsto' a (a2.mul a2) fun k => norm_inner_le_norm _ _
    rw [mul_zero, norm_le_zero_iff] at a3
    exact inner_self_eq_zero.1 a3
  obtain ⟨Y, hY⟩ := module_element_killed_by_twisted_derivation ((hm.ker F η hF h_trans_basis.1).1 e0)
  have hh : ∀ k, (ξ k + spectral_decomposition_core Y (G k)).IsHomogeneous d := fun k => (hξ k).add (twisted_derivation_preserves_homogeneity hd Y (hG k))
  have coeff_bounded_by_X_pow : ∀ H : hermitian_complex_structure n, H.IsHomogeneous d → ∑ α ∈ s, H.coeff α • spectral_decomposition_core Y (monomial α (1 : ℂ)) = spectral_decomposition_core Y H := fun H h => by
    conv_rhs => rw [(ex H h).1]
    simp only [map_sum, map_smul]
  have poly_size_bound := (main_theorem_chain_2_main_implication_chains ℕ U (fun k => ξ k + spectral_decomposition_core Y (G k)) 0 (isHomogeneous_zero _ _ _) (.of_forall hh)).1 ⟨isHomogeneous_zero _ _ _, .of_forall hh, fun β => by
    have a := drop_prefix_x s (fun α => spectral_decomposition_core Y (monomial α (1 : ℂ))) (a := fun k α => (G k).coeff α) identity_germ.2.2 β
    simp only [coeff_bounded_by_X_pow F hF.1, coeff_bounded_by_X_pow _ (hG _)] at a
    rw [← hY]
    show Tendsto (fun k => lcoeff ℂ β (ξ k + spectral_decomposition_core Y (G k))) _ (𝓝 (lcoeff ℂ β (η + spectral_decomposition_core Y F)))
    simp only [map_add]
    exact (h_trans_basis.2.2 β).add a⟩
  simp only [sub_zero] at poly_size_bound
  exact absurd (ge_of_tendsto' poly_size_bound fun k => h4 k Y) (by norm_num)
end derivation_frame_existence.spectral_sl2_analytic
