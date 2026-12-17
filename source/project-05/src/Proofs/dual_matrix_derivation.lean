module
public import Proofs.valuation_height_bound_2
public import Proofs.transcendence_degree_bound_3
public import Proofs.algebraic_specialization

@[expose] public section

noncomputable section
namespace valuation_height_bounds_4.derivation_height_main.implication_chain_ab
open MvPolynomial

theorem linear_independent_dual_basis {k : Type} [Field k] {n g : ℕ} {e : Fin n → Fin g → k} (he : LinearIndependent k e) :
    ∃ lam : Fin g → Fin n → k, ∀ i j, ∑ a, e i a * lam a j = if i = j then 1 else 0 := by
  classical
  let f : (Fin n → k) →ₗ[k] (Fin g → k) := Fintype.linearCombination k e
  have hf : LinearMap.ker f = ⊥ := by
    rw [LinearMap.ker_eq_bot']
    intro c hc
    funext i
    exact Fintype.linearIndependent_iff.1 he c (by simpa [f, Fintype.linearCombination_apply] using hc) i
  obtain ⟨g', hg'⟩ := LinearMap.exists_leftInverse_of_injective f hf
  refine ⟨fun a j => g' (Pi.single a 1) j, fun i j => ?_⟩
  have h1 : e i = ∑ a, e i a • (Pi.single a (1 : k) : Fin g → k) := by
    funext a
    simp [Finset.sum_apply, Pi.single_apply]
  have h2 : e i = f (Pi.single i 1) := by
    simp [f, Fintype.linearCombination_apply, Pi.single_apply]
  have h3 : g' (e i) = Pi.single i 1 := by
    rw [h2, ← LinearMap.comp_apply, hg', LinearMap.id_apply]
  have h4 : ∑ a, e i a * g' (Pi.single a 1) j = g' (e i) j := by
    conv_rhs => rw [h1]
    simp [map_sum, map_smul, Finset.sum_apply]
  rw [h4, h3, Pi.single_apply]
  by_cases h : i = j
  · subst h; simp
  · simp [h, Ne.symm h]

variable {k : Type} [Field k] {r : ℕ} {ι : Type} {ρ : ι → MvPolynomial (Fin (r + 1)) k} {ω : gluing_data_structure_derivation_height_main ρ}
  {K : Type} [Field K] [Algebra k K] {o : Fin (r + 1)} {ζ : Fin (r + 1) → K}

theorem derivation_ratio_expansion (hρ : aeval_scaling_coefficients ρ) (Φ : ω.good_basis_structure_derivation_height_main o ζ) {b : Fin (r + 1)}
    (hb : ω.Λ b = ∅) (h_transitive : ζ b ≠ 0) (d : Fin ω.g → Fin (r + 1) → MvPolynomial (Fin (r + 1)) k)
    (hd : ∀ i l, ∑ a, algebraMap k K (Φ.e i a) * aeval (fun m => ζ m / ζ b) (d a l) = Φ.D i (ζ l / ζ b))
    (D : Derivation k K K) (l : Fin (r + 1)) :
    D (ζ l / ζ b) = ∑ a, ω.gen_element_of_index_schanuel_main_existence a b (fun m => ζ m / ζ b) D * aeval (fun m => ζ m / ζ b) (d a l) := by
  classical
  set ζ' : Fin (r + 1) → K := fun m => ζ m / ζ b with hζ'
  have aeval_homogeneous_scaling_span_integrality_transcendence : ζ' = (ζ b)⁻¹ • ζ := funext fun m => by simp [ζ', div_eq_inv_mul]
  have torsion_pow_bound : ω.base_point_condition b ζ' := by
    refine ⟨hb, by simp [ζ', h_transitive], fun i => ?_⟩
    obtain ⟨e, he⟩ := hρ i
    rw [aeval_homogeneous_scaling_span_integrality_transcendence, tensor_product_transcendence_degree.aeval_homogeneous_scaling_valuation_subring_evaluation_bounds he, Φ.rename_to_expanded_vars_extension_existence_and_growth_bounds.2.2 i, mul_zero]
  obtain ⟨P, hP⟩ := gluing_data_structure_derivation_height_main.pointed_stalk_hom.common_zero_gives_projective_point (ω := ω) hρ Φ.rename_to_expanded_vars_extension_existence_and_growth_bounds.2.2
    ⟨o, Φ.rename_to_expanded_vars_extension_existence_and_growth_bounds.1, by rw [Φ.rename_to_expanded_vars_extension_existence_and_growth_bounds.2.1]; exact one_ne_zero⟩
  have hP' : P.compatibility_condition_extension_data_boundedness ζ' := by
    rw [aeval_homogeneous_scaling_span_integrality_transcendence]
    exact hP.smul (inv_ne_zero h_transitive)
  have complex_sign_to_zmod2 : ∀ i a, ω.gen_element_of_index_schanuel_main_existence a b ζ' (Φ.D i) = algebraMap k K (Φ.e i a) := fun i a =>
    (gluing_data_structure_derivation_height_main.derivation_independent_of_representative hρ hP' hP torsion_pow_bound Φ.rename_to_expanded_vars_extension_existence_and_growth_bounds a (Φ.D i)).trans (Φ.coloring_product_expansion i a)
  let W : Fin (r + 1) → K := fun m =>
    (if m = l then 1 else 0) - ∑ a, aeval ζ' (ω.c a b m) * aeval ζ' (d a l)
  have hR : ∀ Δ : Derivation k K K,
      Δ (ζ' l) - ∑ a, ω.gen_element_of_index_schanuel_main_existence a b ζ' Δ * aeval ζ' (d a l) = ∑ m, W m * Δ (ζ' m) := by
    intro Δ
    simp only [W, gluing_data_structure_derivation_height_main.gen_element_of_index_schanuel_main_existence, Finset.sum_mul, sub_mul, Finset.sum_sub_distrib, ite_mul, one_mul, zero_mul,
      Finset.sum_ite_eq', Finset.mem_univ, if_true]
    congr 1
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun m _ => Finset.sum_congr rfl fun a _ => ?_
    ring
  have h_ev_eq : ∀ i, ∑ m, W m * Φ.D i (ζ' m) = 0 := by
    intro i
    rw [← hR, sub_eq_zero]
    simp only [complex_sign_to_zmod2]
    exact (hd i l).symm
  have hΔ : ∀ t, D t = ∑ i, Φ.D.repr D i * Φ.D i t := fun t => by
    have h := congrArg (fun D' : Derivation k K K => (D' : K →ₗ[k] K) t) (Φ.D.sum_repr D)
    simp only [Derivation.coe_sum_linearMap, LinearMap.sum_apply,
      Derivation.coe_smul_linearMap, LinearMap.smul_apply, Derivation.coeFn_coe, smul_eq_mul] at h
    exact h.symm
  rw [← sub_eq_zero, hR]
  simp only [hΔ, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_eq_zero fun i _ => ?_
  have := h_ev_eq i
  calc ∑ m, W m * (Φ.D.repr D i * Φ.D i (ζ' m)) = Φ.D.repr D i * ∑ m, W m * Φ.D i (ζ' m) := by
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun m _ => by ring
    _ = 0 := by rw [this, mul_zero]

theorem derivation_ratio_expansion_algebra_map [CharZero k] (hρ : aeval_scaling_coefficients ρ) (Φ : ω.good_basis_structure_derivation_height_main o ζ) {b : Fin (r + 1)}
    (hb : ω.Λ b = ∅) (h_transitive : ζ b ≠ 0) (d : Fin ω.g → Fin (r + 1) → MvPolynomial (Fin (r + 1)) k)
    (hd : ∀ i l, ∑ a, algebraMap k K (Φ.e i a) * aeval (fun m => ζ m / ζ b) (d a l) = Φ.D i (ζ l / ζ b))
    {M : Type} [Field M] [Algebra k M] (κ : K →ₐ[k] M) (Δ : Derivation k M M) (l : Fin (r + 1)) :
    Δ (κ (ζ l / ζ b)) = ∑ a, ω.gen_element_of_index_schanuel_main_existence a b (fun m => κ (ζ m / ζ b)) Δ * aeval (fun m => κ (ζ m / ζ b)) (d a l) := by
  classical
  letI : Algebra K M := κ.toRingHom.toAlgebra
  haveI : IsScalarTower k K M := IsScalarTower.of_algebraMap_eq fun c => (κ.commutes c).symm
  obtain ⟨n, y, hy⟩ := derivation_extension_and_kernel_structure.transcendence_basis_exists_from_adjoin_top (E := k) (C := K) (K := K) Φ.adjoin
  obtain ⟨bas, scaled_transcendence_basis⟩ := derivation_extension_and_kernel_structure.dual_basis_existence_and_ratio (E := k) (C := K) (K := K) hy
  have exp_nilpotent_intertiner : ∀ m, Δ (κ (ζ m / ζ b)) = ∑ s, Δ (κ (y s)) * κ (bas s (ζ m / ζ b)) := fun m =>
    tensor_product_transcendence_degree.derivation_algebra_map_expansion (E := k) (L := K) (M := M) hy (fun s => bas s) scaled_transcendence_basis Δ _
  have hK := fun s => derivation_ratio_expansion hρ Φ hb h_transitive d hd (bas s)
  have hc : ∀ p : MvPolynomial (Fin (r + 1)) k,
      aeval (fun m => κ (ζ m / ζ b)) p = κ (aeval (fun m => ζ m / ζ b) p) := fun p =>
    tensor_product_transcendence_degree.aeval_alg_hom_commute κ _ p
  have complex_sign_to_zmod2 : ∀ a, ω.gen_element_of_index_schanuel_main_existence a b (fun m => κ (ζ m / ζ b)) Δ =
      ∑ s, Δ (κ (y s)) * κ (ω.gen_element_of_index_schanuel_main_existence a b (fun m => ζ m / ζ b) (bas s)) := by
    intro a
    simp only [gluing_data_structure_derivation_height_main.gen_element_of_index_schanuel_main_existence, exp_nilpotent_intertiner, hc, map_sum, map_mul, Finset.mul_sum]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun s _ => Finset.sum_congr rfl fun m _ => by ring
  rw [exp_nilpotent_intertiner, Finset.sum_congr rfl fun s _ => by rw [hK s l]]
  simp only [complex_sign_to_zmod2, hc, map_sum, map_mul, Finset.mul_sum, Finset.sum_mul]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun s _ => by ring

end valuation_height_bounds_4.derivation_height_main.implication_chain_ab
