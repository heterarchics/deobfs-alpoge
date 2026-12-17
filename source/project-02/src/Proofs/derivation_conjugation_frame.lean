import Proofs.submodule_rank_pair_property
import Proofs.laurent_series_valuation_3

namespace bounded_height_framework.reduced_basis_valuation.Pair.pair_derivation_conjugation

open IntermediateField bounded_height_framework.reduced_basis_valuation

def conjugate_derivation_by_ring_equiv {A : Type} [CommRing A] (g : A ≃+* A) (d : Derivation ℤ A A) :
    Derivation ℤ A A where
  toFun x := g.symm (d (g x))
  map_add' x y := by simp
  map_smul' n x := by simp
  map_one_eq_zero' := by simp
  leibniz' x y := by simp [Derivation.leibniz, smul_eq_mul]

theorem conjugated_derivation_apply {A : Type} [CommRing A] (g : A ≃+* A) (d : Derivation ℤ A A) (x : A) :
    conjugate_derivation_by_ring_equiv g d x = g.symm (d (g x)) := rfl

theorem derivation_preserves_rational_function_field {L Ω : Type} [Field L] [Field Ω] [Algebra L Ω] (t : Ω)
    (d : Derivation ℤ Ω Ω) (ht : d t ∈ L⟮t⟯) (hL : ∀ c : L, d (algebraMap L Ω c) ∈ L⟮t⟯) {y : Ω}
    (hy : y ∈ L⟮t⟯) :
    d y ∈ L⟮t⟯ := by
  refine IntermediateField.adjoin_induction L (p := fun y _ => d y ∈ L⟮t⟯) ?_ ?_ ?_ ?_ ?_ hy
  · intro x hx
    rw [Set.mem_singleton_iff.mp hx]
    exact ht
  · exact hL
  · intro x y _ _ hx hy
    rw [map_add]
    exact add_mem hx hy
  · intro x hx' hx
    rw [Derivation.leibniz_inv, smul_eq_mul]
    exact mul_mem (neg_mem (pow_mem (inv_mem hx') 2)) hx
  · intro x y hx' hy' hx hy
    rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul]
    exact add_mem (mul_mem hx' hy) (mul_mem hy' hx)

theorem rho_commutes_with_derivative {L Ω : Type} [Field L] [Field Ω] [Algebra L Ω] {t : Ω} (hB : transcendental_extension_setup L t)
    (hX : unique_derivation_extension_char_zero) (d : Derivation ℤ Ω Ω) (hd : ∀ y ∈ L⟮t⟯, d y ∈ L⟮t⟯) (g : Ω ≃+* Ω)
    (hg : ∀ y ∈ L⟮t⟯, g y = y) (c : Ω) : d (g c) = g (d c) := by
  have : CharZero L := hB.char
  have := hB.alg
  let height_data_distance : Derivation ℤ L⟮t⟯ L⟮t⟯ :=
    { toFun := fun y => ⟨d y, hd y y.2⟩
      map_add' := fun x y => by ext; simp
      map_smul' := fun n x => by ext; simp
      map_one_eq_zero' := by ext; simp
      leibniz' := fun x y => by ext; simp [Derivation.leibniz] }
  obtain ⟨A, -, huniq⟩ := hX L⟮t⟯ Ω height_data_distance
  have h1 : d = A := huniq d fun y => rfl
  have h2 : conjugate_derivation_by_ring_equiv g d = A := huniq (conjugate_derivation_by_ring_equiv g d) fun y => by
    change g.symm (d (g y)) = d y
    rw [hg y y.2, RingEquiv.symm_apply_eq, hg _ (hd y y.2)]
  have h3 := congrArg (fun D : Derivation ℤ Ω Ω => D c) (h2.trans h1.symm)
  simp only [conjugated_derivation_apply, RingEquiv.symm_apply_eq] at h3
  exact h3

section Frame

variable {Ω F : Type} [Field Ω] [Field F] [Algebra Ω F] [alg_closed_char_zero_with_transcendental_ext Ω F]

def transported_frame_derivation (X : Frame Ω F) (j : F ≃+* F) (τ : Ω ≃+* Ω)
    (hj : ∀ c, j (algebraMap Ω F c) = algebraMap Ω F (τ c)) : Derivation Ω F F where
  toFun f := j (X.D (j.symm f))
  map_add' x y := by simp
  map_smul' c f := by
    have hc : j.symm (algebraMap Ω F c) = algebraMap Ω F (τ.symm c) := by
      rw [RingEquiv.symm_apply_eq, hj, RingEquiv.apply_symm_apply]
    simp only [Algebra.smul_def, map_mul, hc, RingHom.id_apply]
    rw [← Algebra.smul_def, X.D.map_smul, Algebra.smul_def, map_mul, hj, RingEquiv.apply_symm_apply]
  map_one_eq_zero' := by simp
  leibniz' x y := by simp [Derivation.leibniz, smul_eq_mul]

theorem frame_derivation_commutes_with_j (hO : derivation_scaling_by_unit_value) (X : Frame Ω F) (j : F ≃+* F) (τ : Ω ≃+* Ω)
    (hj : ∀ c, j (algebraMap Ω F c) = algebraMap Ω F (τ c)) (hx : j X.x = X.x) (f : F) :
    X.D (j f) = j (X.D f) := by
  have hx' : j.symm X.x = X.x := by rw [RingEquiv.symm_apply_eq, hx]
  have h := hO Ω F X.D (transported_frame_derivation X j τ hj) X.x X.hD
  have h1 : transported_frame_derivation X j τ hj X.x = 1 := by
    change j (X.D (j.symm X.x)) = 1
    rw [hx', X.hD, map_one]
  rw [h1, one_smul] at h
  have h2 := congrArg (fun D : Derivation Ω F F => D (j f)) h
  rw [← h2]
  change j (X.D (j.symm (j f))) = j (X.D f)
  rw [RingEquiv.symm_apply_apply]

theorem frame_ring_sets_invariant_under_compatible_automorphism (hw : conjecture_bundle_reduced_basis_valuation) (X : Frame Ω F) (j : F ≃+* F) (τ : Ω ≃+* Ω)
    (hj : ∀ c, j (algebraMap Ω F c) = algebraMap Ω F (τ c)) (hx : j X.x = X.x) (n : ℤ) {q : F}
    (hq : q ∈ X.R n 0) : j q ∈ X.R n 0 := by
  have hj' : ∀ c, j.symm (algebraMap Ω F c) = algebraMap Ω F (τ.symm c) := fun c => by
    rw [RingEquiv.symm_apply_eq, hj, RingEquiv.apply_symm_apply]
  let φ : FieldIsomorphism Ω F F := ⟨j, τ, hj⟩
  let ψ : FieldIsomorphism Ω F F := ⟨j.symm, τ.symm, hj'⟩
  unfold Frame.R at hq ⊢
  rw [hw.valuation_ring_membership] at hq ⊢
  intro P'
  set P := P'.map_3 ψ
  have hP : P.map_3 φ = P' := by
    apply valuation_subring_data_reduced_basis_valuation.divisor_eq_of_same_radical
    ext a
    simp [P, φ, ψ, valuation_subring_data_reduced_basis_valuation.map_3, ValuationSubring.mem_comap]
  have add_order_eq_n : ∀ f, P'.to_fin_conversion (j f) = P.to_fin_conversion f := fun f => by
    rw [← hP]
    exact (hw.frame_place_compat Ω F F φ P f).1
  have hz : P'.to_fin_conversion (j P.frame_K_of_other_place) = 1 := by rw [add_order_eq_n, P.valuation_uniformizer_val hw.h_val_surjective]
  have hK : X.K P' = X.K P := by
    rw [hw.frame_k_formula Ω F X P' _ hz, hw.frame_k_formula Ω F X P _ (P.valuation_uniformizer_val hw.h_val_surjective),
      frame_derivation_commutes_with_j hw.derivation_scaling_value X j τ hj hx, add_order_eq_n]
  have h := hq P
  simp only [Finsupp.smul_apply, add_zero, smul_eq_mul] at h ⊢
  rw [hK]
  rcases h with h | h
  · left
    rw [h, map_zero]
  · right
    rwa [add_order_eq_n]

end Frame

end bounded_height_framework.reduced_basis_valuation.Pair.pair_derivation_conjugation
