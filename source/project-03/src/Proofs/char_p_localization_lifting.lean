module
public import Proofs.frobenius_lifting_2

@[expose] public section

namespace bounded_height_framework.gaussian_theta_transformations.descent_data_frobenius_lifting

variable {g n n' : ℕ} {ι B S R K : Type} [CommRing B] [CommRing S] [CommRing R] [CommRing K]
  [Algebra B S] [Algebra R K]

private theorem charP_subalgebra (p : ℕ) [CharP K p] (C : Subalgebra R K) : CharP C p :=
  ⟨fun x ↦ by rw [← CharP.cast_eq_zero_iff K p x, ← Subtype.val_inj]; rfl⟩

private theorem is_localization_comap_submonoid (𝒟 : geometric_setup_linear_recurrence_and_polynomial_bounds g n n' ι B S R K) (c : ι) :
    IsLocalization ((IsUnit.submonoid S).comap (algebraMap (𝒟.jacobian_alg_hom c) S)) S where
  map_units τ := τ.2
  surj z := by
    obtain ⟨τ, hτ, hu, hz⟩ := 𝒟.exists_unit c z
    exact ⟨(⟨τ * z, hz⟩, ⟨⟨τ, hτ⟩, hu⟩), mul_comm z τ⟩
  exists_of_eq h := ⟨1, by rw [Subtype.val_injective h]⟩

theorem red_lift_implication_descent_data_frobenius_lifting_2 : implies_germ_main := by
  intro left_kernel_of_one_minus_eps p _ g n n' ι B S R K _ _ _ _ _ _ _ 𝒟 ε δ hδ c
  let L := 𝒟.jacobian_alg_hom c
  let C := 𝒟.adjoin_subalgebra c
  have := charP_subalgebra p C
  have := 𝒟.smooth c
  let π : L →+* C := (𝒟.red.comp L.val.toRingHom).codRestrict C fun v ↦ 𝒟.red_in_teichmuller_prod c v v.2
  have hπ : π.comp (algebraMap B L) = (algebraMap R C).comp 𝒟.base :=
    RingHom.ext fun b ↦ Subtype.ext (𝒟.residue_map_coe_eq_residue b)
  obtain ⟨δ₁, hδ₁, e₁⟩ := left_kernel_of_one_minus_eps p B L C π (algebraMap R C ε) (fun b ↦ algebraMap R C (δ b))
    (hπ ▸ hδ.map (algebraMap R C))
  have := is_localization_comap_submonoid 𝒟 c
  have := Algebra.FormallySmooth.of_isLocalization
    (Rₘ := S) ((IsUnit.submonoid S).comap (algebraMap L S))
  obtain ⟨δ', h_delta_prime_bound, e'⟩ := left_kernel_of_one_minus_eps p L S K 𝒟.red (algebraMap R K ε) (fun v ↦ δ₁ v) (hδ₁.map (algebraMap C K))
  refine ⟨δ', h_delta_prime_bound, fun b ↦ ?_, fun v boolean_component_weight ↦ ?_⟩
  · exact (e' (algebraMap B L b)).trans (congrArg Subtype.val (e₁ b))
  · exact (e' ⟨v, boolean_component_weight⟩) ▸ (δ₁ ⟨v, boolean_component_weight⟩).2

end bounded_height_framework.gaussian_theta_transformations.descent_data_frobenius_lifting
