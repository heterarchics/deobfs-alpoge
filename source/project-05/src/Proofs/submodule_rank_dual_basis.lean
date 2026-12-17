module
public import Proofs.dual_basis_derivations_2

@[expose] public section

noncomputable section
namespace valuation_height_bounds_4.derivations_and_power_series_independence
open Module

theorem submodule_rank_via_dual_basis {K : Type} [Field K] {n m : ℕ} (N : Submodule K (Fin n → K))
    (e : Fin m → Fin n → K) (σ : Fin m → Fin n) (he : ∀ s, e s ∈ N)
    (h_height_bound_24 : ∀ s s', e s (σ s') = if s = s' then 1 else 0)
    (h_deformation : ∀ v ∈ N, v = ∑ s, v (σ s) • e s) : finrank K N = m := by
  let f : N →ₗ[K] (Fin m → K) := (LinearMap.funLeft K K σ).comp N.subtype
  have hinj : Function.Injective f := by
    intro v w h
    have h' : ∀ s, (v : Fin n → K) (σ s) = (w : Fin n → K) (σ s) := fun s => congrFun h s
    apply Subtype.ext
    rw [h_deformation v v.2, h_deformation w w.2]
    simp only [h']
  have hsurj : Function.Surjective f := by
    intro c
    refine ⟨⟨∑ s, c s • e s, N.sum_mem fun s _ => N.smul_mem _ (he s)⟩, ?_⟩
    funext s'
    simp [f, LinearMap.funLeft_apply, Finset.sum_apply, h_height_bound_24]
  rw [(LinearEquiv.ofBijective f ⟨hinj, hsurj⟩).finrank_eq, Module.finrank_fin_fun]

variable {k : Type} [Field k] [NumberField k] {r : ℕ} {w_type : Type}
  {ρ : w_type → MvPolynomial (Fin (r + 1)) k} {ω : gluing_data ρ} {Z : number_field_data_structure_derivations_and_power_series_independence k r}

namespace number_field_data_structure_derivations_and_power_series_independence

theorem kernel_intersection_rank {I₀ : Fin Z.n → Fin ω.g}
    (δ : Basis (Fin Z.n) Z.K (Derivation ℚ Z.K Z.K))
    (log_height_rational_bound : ∀ I, Z.ratio_def ω I₀ I = (Matrix.of fun i p => Z.submodule_x ω (I i) (δ p)).det)
    (complex_sign_to_zmod2 : ∀ a p, Z.submodule_x ω a (δ p) = Z.ratio_def ω I₀ (Function.update I₀ p a)) {m : ℕ}
    (e : Fin m → Fin Z.n → Z.K) (σ : Fin m → Fin Z.n)
    (he : ∀ s a q, ∑ p, e s p * δ p (Z.submodule_x ω a (δ q)) = 0)
    (h_height_bound_24 : ∀ s s', e s (σ s') = if s = s' then 1 else 0)
    (h_deformation : ∀ u : Fin Z.n → Z.K, (∀ a q, ∑ p, u p * δ p (Z.submodule_x ω a (δ q)) = 0) →
      u = ∑ s, u (σ s) • e s) :
    finrank Z.K ↥(⨅ I, LinearMap.ker (eval_derivation (Z.ratio_def ω I₀ I))) = m := by
  set M := ⨅ I, LinearMap.ker (eval_derivation (Z.ratio_def ω I₀ I)) with hM
  set N := derivation_annihilator_submodule_derivations_and_power_series_independence (fun p => δ p) fun val_in_ring_of_int : Fin ω.g × Fin Z.n =>
    Z.submodule_x ω val_in_ring_of_int.1 (δ val_in_ring_of_int.2) with hN
  have homogeneous_form_eval_diophantine_approximation_main_2 : ∀ (X : Derivation ℚ Z.K Z.K) y, X y = ∑ p, δ.equivFun X p * δ p y := by
    intro X y
    rw [← eval_derivation_apply y X]
    conv_lhs => rw [← δ.sum_equivFun X]
    simp only [map_sum, map_smul, eval_derivation_apply, smul_eq_mul]
  have hmem : ∀ X, X ∈ M ↔ δ.equivFun X ∈ N := by
    intro X
    rw [hM, Submodule.mem_iInf]
    simp only [LinearMap.mem_ker, eval_derivation_apply]
    rw [deriv_annihilator_equiv (δ := ⇑δ) log_height_rational_bound complex_sign_to_zmod2 X, hN, derivation_annihilator_mem_iff, Prod.forall]
    simp only [homogeneous_form_eval_diophantine_approximation_main_2 X]
  have is_unit_preserved_under_ring_map : M.map (δ.equivFun : Derivation ℚ Z.K Z.K →ₗ[Z.K] (Fin Z.n → Z.K)) = N := by
    ext u
    rw [Submodule.mem_map_equiv, hmem, LinearEquiv.apply_symm_apply]
  rw [← LinearEquiv.finrank_map_eq δ.equivFun M, is_unit_preserved_under_ring_map]
  exact submodule_rank_via_dual_basis N e σ (fun s => derivation_annihilator_mem_iff.2 fun val_in_ring_of_int => he s val_in_ring_of_int.1 val_in_ring_of_int.2)
    h_height_bound_24 fun u hu => h_deformation u fun a q => derivation_annihilator_mem_iff.1 hu (a, q)

end number_field_data_structure_derivations_and_power_series_independence

end valuation_height_bounds_4.derivations_and_power_series_independence
