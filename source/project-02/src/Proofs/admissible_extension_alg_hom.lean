import Proofs.eigenvalue_decomposition
import Proofs.valuation_reduction_map_2

noncomputable section

namespace bounded_height_framework.reduced_basis_valuation.lattice_reduction_main

open Module Finset
open scoped NNReal Classical

namespace admissible_extension_alg_hom

def admissible_extension_algHom {L : Type} [Field L] {S : galois_frame_structure L} (I : S.matroid_isomorphism S) : (∀ i, S.K i) →ₐ[L] (∀ i, S.K i) :=
  Pi.algHom L S.K fun i => (I.φ i).symm.toAlgHom.comp (Pi.evalAlgHom L S.K (I.π i))

theorem admissible_extension_algHom_bijective {L : Type} [Field L] {S : galois_frame_structure L} (I : S.matroid_isomorphism S) : Function.Bijective (admissible_extension_algHom I) := by
  refine ⟨fun f g h => funext fun j => ?_, fun g => ⟨I.π.piCongrLeft S.K fun i => I.φ i (g i), funext fun i => ?_⟩⟩
  · obtain ⟨i, rfl⟩ := I.π.surjective j
    exact (I.φ i).symm.injective (congrFun h i)
  · exact (I.φ i).symm_apply_eq.2 (Equiv.piCongrLeft_apply_apply S.K I.π (fun i => I.φ i (g i)) i)

end admissible_extension_alg_hom

theorem prop_3_hypothesis_chain_b_lattice_reduction_main : implication_prop_f_g_to_h := by
  intro _ hM L Ω F _ _ _ _ _ _ t hb hg C b S M hm _ hk γ hγ
  choose σ hσ using hk γ hγ
  have hinj : Function.Injective σ := fun i i' h =>
    hm.inj (Valuation.ext fun f => by rw [← hσ i, h, hσ i'])
  obtain ⟨I, choice_I2_lower_bound, choice_alpha_exponential_bound, choice_lower_bound, choice_K_times_bound_choice_cardinality_bounds_2, choice_n0_cubic_bound, choice_divides_power_of_two, -⟩ := hM.action L Ω F t hb C.X b S M hm.pre S M hm.pre (equivalence_instance C γ)
    (fun x => γ.commutes ⟨_, C.N.1.algebraMap_mem (algebraMap L _ x)⟩) (fun c => (hγ c).symm)
    (.ofBijective σ hinj.bijective_of_finite) hσ
  have frame_derivative_formula : ∀ i f, M.v (I.π i) (C.ρ γ f) = M.v i f := choice_I2_lower_bound ▸ hσ
  let G : galois_descent_data_lattice_reduction_main S := ⟨I, (AlgEquiv.ofBijective _ (admissible_extension_alg_hom.admissible_extension_algHom_bijective I)).symm, .ofBijective _ choice_divides_power_of_two, fun f i => by
    have := congrFun ((AlgEquiv.ofBijective _ (admissible_extension_alg_hom.admissible_extension_algHom_bijective I)).apply_symm_apply f) i
    exact (I.φ i).symm_apply_eq.1 this, fun _ => rfl, choice_lower_bound⟩
  refine ⟨G, fun k => ?_, choice_n0_cubic_bound⟩
  have hρ : ∀ (k : ℕ) f, (equivalence_instance C (γ ^ (k + 1))).σ f = C.ρ γ ((equivalence_instance C (γ ^ k)).σ f) := fun k f => by
    change C.ρ _ f = (C.ρ γ * C.ρ (γ ^ k)) f
    rw [← map_mul, pow_succ']
  have h0 : (equivalence_instance C (γ ^ 0)).σ = 1 := by
    change C.ρ _ = 1
    rw [pow_zero, map_one]
  induction k with
  | zero =>
    refine ⟨fun i f => by rw [h0]; rfl, fun i i' f y hi _ hy => ?_, fun β x => ?_⟩
    · obtain rfl : i = i' := hi
      rw [h0]
      exact hy
    · have : x.map_3 (equivalence_instance C (γ ^ 0)) = x := valuation_subring_data_reduced_basis_valuation.valuation_ext_of_ring_equiv (by
        ext a
        change (equivalence_instance C (γ ^ 0)).σ.symm a ∈ x.R ↔ _
        rw [h0]
        rfl)
      rw [this]
      rfl
  | succ k ih =>
    refine ⟨fun i f => ?_, fun i i' f y hi hf hy => ?_, fun β x => ?_⟩
    · rw [hρ, pow_succ', Equiv.Perm.mul_apply, ← ih.v i f]
      exact frame_derivative_formula _ _
    · rw [pow_succ', Equiv.Perm.mul_apply] at hi
      subst hi
      rw [hρ, pow_succ', AlgEquiv.mul_apply]
      refine (G.map _ _).trans ?_
      rw [ih.red i _ f y rfl hf hy]
      exact (choice_alpha_exponential_bound _ _ ((ih.v i f).trans_le hf)).symm
    · have : x.map_3 (equivalence_instance C (γ ^ (k + 1))) = (x.map_3 (equivalence_instance C (γ ^ k))).map_3 (equivalence_instance C γ) :=
        valuation_subring_data_reduced_basis_valuation.valuation_ext_of_ring_equiv (by
          ext a
          obtain ⟨a, rfl⟩ := (equivalence_instance C (γ ^ (k + 1))).σ.surjective a
          change (equivalence_instance C (γ ^ (k + 1))).σ.symm _ ∈ x.R ↔ (equivalence_instance C (γ ^ k)).σ.symm ((C.ρ γ).symm _) ∈ x.R
          rw [RingEquiv.symm_apply_apply, hρ, RingEquiv.symm_apply_apply, RingEquiv.symm_apply_apply])
      rw [this, pow_succ', Equiv.Perm.mul_apply, ← ih.cls β x]
      exact choice_K_times_bound_choice_cardinality_bounds_2 _ _

end bounded_height_framework.reduced_basis_valuation.lattice_reduction_main
