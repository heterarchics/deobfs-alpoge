module
public import Proofs.minor_divisibility_lifting

@[expose] public section

namespace bounded_height_framework.gaussian_theta_transformations.valuation_ring_division_transfer

open bounded_height_framework.graded_localization_algebra TensorProduct descent_data_frobenius_lifting

private theorem tensor_element_expansion {B T M ι : Type} [CommRing B] [CommRing T] [Algebra B T]
    [AddCommGroup M] [Module B M] [Fintype ι] (l : ι → M →ₗ[B] B) (s : ι → M)
    (hs : ∀ m, m = ∑ i, l i m • s i) (t : T ⊗[B] M) :
    t = ∑ i, linear_map_tensor_base_change B T (l i) t • ((1 : T) ⊗ₜ[B] s i) := by
  induction t using TensorProduct.inductionOn with
  | tmul a m =>
    conv_lhs => rw [hs m, tmul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [linear_map_tensor_base_change, LinearMap.comp_apply, LinearMap.baseChange_tmul, LinearEquiv.coe_coe,
      AlgebraTensorModule.rid_tmul, smul_tmul', smul_eq_mul, mul_one, smul_tmul]
  | add t t' ht ht' =>
    simp only [map_add, add_smul, Finset.sum_add_distrib]
    rw [← ht, ← ht']

private theorem pi_component_is_unit {R K : Type} [CommRing R] [Field K] [Algebra R K] {g : ℕ}
    {F : geometric_data_bundle R K g} {B : Type} [CommRing B] [Algebra R B] [Algebra B K]
    (π : framed_variety_data F B) (i : Fin g) : IsUnit (π.action_2 i) := by
  unfold framed_variety_data.action_2 first_entry_indicator
  split_ifs
  exacts [isUnit_one, π.h_minor_is_unit]

theorem prior_hypotheses_implies_measure_transfer_valuation_ring_division_transfer_3 : prior_hypotheses_implies_measure_transfer_valuation_ring_division_transfer_2 := by
  intro hF R K _ _ _ g F B T _ _ _ _ _ π 𝒟 μ cone_satisfaction_2 h_log_height_4 hμ
  classical
  obtain ⟨-, -, -, eventually_near_zero, degree_bound_eq_2, -, -⟩ := h_log_height_4
  obtain ⟨s, hs⟩ := π.span_decomposition
  have cone_witt_cond : ∀ z, z ∈ 𝒟.degree_submodule (F.order + 2) ↔
      z ∈ LinearMap.range (base_change_linear_map F B T (F.order + 2)) := fun z => by
    rw [← (cone_satisfaction_2.2.2.2.2 (F.order + 2) (by omega)).2 z]
    change (∀ c, 𝒟.pole c ^ (F.order + 2) * z ∈ 𝒟.adjoin_subalgebra c) ↔ _
    simp only [degree_bound_eq_2, eventually_near_zero]
  have h_bound_90 : ∀ ω : Fin g → T ⊗[B] normalized_weyl_element B F.coord,
      ω ∈ 𝒟.triple_from_pair ↔ ∀ i, ω i ∈ LinearMap.range (base_change_linear_map F B T (F.order + 2)) := fun ω => by
    simp [geometric_setup_linear_recurrence_and_polynomial_bounds.triple_from_pair, Submodule.mem_pi, cone_witt_cond]
  have h_det_formula := (hF B K _ _ g F.coord π.graded_localization π.injective).2.2.1 π.base
  have group_convolution_form : ∀ (ω : 𝒟.triple_from_pair) j l t, base_change_linear_map F B T _ t =
      algebraMap B T (π.action_2 j) • (ω : Fin g → T ⊗[B] normalized_weyl_element B F.coord) j →
      μ.form (π.base, j, l) ω = linear_map_tensor_base_change B T (π.form l) t := fun ω j l t ht =>
    hμ.2 _ _ _ _ _ <| by
      rw [ht, smul_smul, ← map_mul, Finset.sum_eq_single j]
      · simp [framed_variety_data.iterate_residue]
      · intro i _ hij
        simp [framed_variety_data.iterate_residue, h_det_formula, hij]
      · simp
  let c : Fin g → T := fun j => ((((pi_component_is_unit π j).map (algebraMap B T)).unit)⁻¹ : Tˣ)
  have hc : ∀ j, c j * algebraMap B T (π.action_2 j) = 1 := fun j =>
    ((pi_component_is_unit π j).map (algebraMap B T)).val_inv_mul
  let Φ : Fin g → T ⊗[B] span_power B F.coord (F.order + 2) →ₗ[T] Fin g → T ⊗[B] normalized_weyl_element B F.coord :=
    fun j => LinearMap.single T _ j ∘ₗ base_change_linear_map F B T _
  have hΦ : ∀ j t, Φ j t ∈ 𝒟.triple_from_pair := fun j t => (h_bound_90 _).2 fun i => by
    rcases eq_or_ne i j with rfl | hij
    · simp [Φ]
    · simp [Φ, hij]
  let ω : (Fin g → F.base_type_2) × Fin g × F.monic_homogeneous_degree_condition → 𝒟.triple_from_pair := fun e =>
    if e.1 = π.base then c e.2.1 • ⟨_, hΦ e.2.1 (1 ⊗ₜ s e.2.2)⟩ else 0
  refine ⟨ω, fun η => ?_⟩
  have ht : ∀ j, ∃ t, base_change_linear_map F B T _ t =
      algebraMap B T (π.action_2 j) • (η : Fin g → T ⊗[B] normalized_weyl_element B F.coord) j := fun j =>
    (h_bound_90 _).1 (𝒟.triple_from_pair.smul_mem (algebraMap B T (π.action_2 j)) η.2) j
  choose t ht using ht
  have hj : ∀ j, ∑ l, μ.form (π.base, j, l) η • (ω (π.base, j, l) : Fin g → _) =
      Pi.single j ((η : Fin g → T ⊗[B] normalized_weyl_element B F.coord) j) := fun j => by
    simp only [ω, ↓reduceIte, group_convolution_form η j _ _ (ht j), Submodule.coe_smul, smul_comm _ (c j),
      ← Finset.smul_sum]
    rw [← Finset.sum_congr rfl fun l _ => (Φ j).map_smul _ _, ← map_sum,
      ← tensor_element_expansion _ _ hs]
    simp only [Φ, LinearMap.comp_apply, LinearMap.single_apply, ht, ← Pi.single_smul, smul_smul,
      hc, one_smul]
  ext1
  rw [Fintype.sum_prod_type, Fintype.sum_eq_single π.base fun E hE => by simp [ω, hE],
    Fintype.sum_prod_type, Submodule.coe_sum]
  simp only [Submodule.coe_sum, Submodule.coe_smul, hj, Finset.univ_sum_single]

end bounded_height_framework.gaussian_theta_transformations.valuation_ring_division_transfer
