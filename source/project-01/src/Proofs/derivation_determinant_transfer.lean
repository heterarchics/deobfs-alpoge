import Proofs.irreducibility_framework
import Proofs.alg_closed_specialization

set_option autoImplicit false
noncomputable section

open MvPolynomial derivation_frame_existence

namespace ideal_saturation_main_theorems.derivation_determinant_transfer

theorem finite_exceptional_set_for_specialization {E L I : Type} [Field E] [Field L] [Algebra E L] [Finite I] (z : I → L) : ∃ T : Set E, T.Finite ∧ ∀ (A : Type) [CommRing A] (ι : A →+* E),
    Function.Injective ι → T ⊆ Set.range ι → ∀ (k : Type) [Field k] [IsAlgClosed k] (φ : A →+* k), ∃ w : I → k,
      ∀ P : MvPolynomial I A, eval₂ ((algebraMap E L).comp ι) z P = 0 → eval₂ φ w P = 0 := by
  obtain ⟨M, hM, le⟩ := Ideal.exists_le_maximal _ (RingHom.ker_ne_top (aeval z : MvPolynomial I E →ₐ[E] L))
  obtain ⟨z', rfl⟩ := eq_vanishingIdeal_singleton_of_isMaximal (AlgebraicClosure E) hM
  obtain ⟨T, f, h⟩ := alg_closed_specialization_extension.spec z'
  refine ⟨T, f, fun A _ ι inj s k _ _ φ => (h A ι inj s k φ).imp fun w hw P e => hw P ?_⟩
  rw [← eval₂_map] at e ⊢
  exact (mem_vanishingIdeal_singleton_iff _ _).1 (le e)

theorem parametrized_family_existence {k A L I : Type} [CommRing k] [CommRing A] [CommRing L] [Algebra k L] [Fintype I] (ψ : A →+* L) (D : Derivation k L L)
    (h : ∀ c, D (ψ c) = 0) (z : I → L) (f : MvPolynomial I A) : D (eval₂ ψ z f) = ∑ i, eval₂ ψ z (pderiv i f) * D (z i) := by
  classical
  induction f using MvPolynomial.induction_on with
  | C a => simp [h]
  | add p q hp hq => simp only [eval₂_add, map_add, hp, hq, add_mul, Finset.sum_add_distrib]
  | mul_X p i hp =>
    simp only [eval₂_mul, eval₂_X, Derivation.leibniz, smul_eq_mul, eval₂_add, hp, add_mul, Finset.sum_add_distrib, Finset.mul_sum, mul_assoc]
    congr 1
    rw [Finset.sum_eq_single i (fun b _ n => by rw [pderiv_X_of_ne n.symm, eval₂_zero, zero_mul, mul_zero]) (by simp), pderiv_X_self, eval₂_one, one_mul]

variable {σ : monomial_kind} {A : Type} [CommRing A] (P : algebraic_patch_data σ A) (β : Fin σ.q)

def G_composition {K : Type} [CommRing K] (φ : A →+* K) (x : Fin σ.N' → K) (w : Fin σ.r × Fin σ.n → Fin σ.N' → K) (s : K) : K := eval₂ φ x (P.u β) * s *
  (Matrix.of fun a b : Fin σ.r × Fin σ.n => ∑ m, eval₂ φ x (P.h β * pderiv m (P.ψ β b.1 (σ.S β b.1 b.2)) -
    P.ψ β b.1 (σ.S β b.1 b.2) * pderiv m (P.h β)) * s ^ 2 * w a m).det

theorem def_ring_homomorphism_compat {K K' : Type} [CommRing K] [CommRing K'] (g : K →+* K') (φ : A →+* K) (x : Fin σ.N' → K) (w : Fin σ.r × Fin σ.n → Fin σ.N' → K) (s : K) :
    g (G_composition P β φ x w s) = G_composition P β (g.comp φ) (g ∘ x) (fun a m => g (w a m)) (g s) := by
  rw [G_composition, G_composition, map_mul, map_mul, eval₂_comp_left, g.map_det]
  refine congrArg _ (congrArg _ (Matrix.ext fun a b => ?_))
  simp only [RingHom.mapMatrix_apply, Matrix.map_apply, Matrix.of_apply, map_sum, map_mul g, map_pow, eval₂_comp_left]

theorem equals_scaled {K : Type} [Field K] (φ : A →+* K) (x : Fin σ.N' → K) (w : Fin σ.r × Fin σ.n → Fin σ.N' → K) :
    P.eval_2 φ β x w = G_composition P β φ x w (eval₂ φ x (P.h β))⁻¹ := by
  simp only [algebraic_patch_data.eval_2, G_composition, div_eq_mul_inv, inv_pow]

theorem derivation_determinant_ratio_identity {k L : Type} [CommRing k] [Field L] [Algebra k L] (ψ : A →+* L) (D : Fin σ.r × Fin σ.n → Derivation k L L) (h : ∀ a c, D a (ψ c) = 0)
    (z : Fin σ.N' → L) : P.eval_2 ψ β z (fun a m => D a (z m)) = eval₂ ψ z (P.u β) / eval₂ ψ z (P.h β) *
      (Matrix.of fun u v : Fin σ.r × Fin σ.n => D u (P.scaled_y0 ψ β z v.1 (σ.S β v.1 v.2))).det := by
  refine congrArg _ (congrArg _ (Matrix.ext fun a b => ?_))
  simp only [Matrix.of_apply, algebraic_patch_data.scaled_y0, Derivation.leibniz_div, parametrized_family_existence ψ _ (h a), smul_eq_mul, Finset.mul_sum, ← Finset.sum_sub_distrib, eval₂_sub, eval₂_mul]
  exact Finset.sum_congr rfl fun m _ => by ring

theorem pass {K K' : Type} [Field K] [Field K'] (φ : A →+* K) (φ' : A →+* K') (I : Ideal (exponential_map_posdef σ.N' A))
    (v : Fin σ.N' ⊕ (Fin σ.r × Fin σ.n) × Fin σ.N' ⊕ Bool → K) (v' : Fin σ.N' ⊕ (Fin σ.r × Fin σ.n) × Fin σ.N' ⊕ Bool → K')
    (H : ∀ Q, eval₂ φ v Q = 0 → eval₂ φ' v' Q = 0) (m : Fin σ.N') (on : ∀ f ∈ I, eval₂ φ (v ∘ .inl) f = 0)
    (matrix_power : ∀ a, (fun i => v (.inr (.inl (a, i)))) ∈ base_to_add_hom I φ (v ∘ .inl)) (h1 : eval₂ φ (v ∘ .inl) (P.h β) * v (.inr (.inr true)) = 1)
    (h2 : v (.inl m) * P.eval_2 φ β (v ∘ .inl) (fun a i => v (.inr (.inl (a, i)))) * v (.inr (.inr false)) = 1) :
    ∃ x w, is_pull_family I φ' x ∧ (∀ a, w a ∈ base_to_add_hom I φ' x) ∧ P.eval_2 φ' β x w ≠ 0 := by
  have nat_index_eq := H (rename .inl (P.h β) * X (.inr (.inr true)) - 1) (by rw [eval₂_sub, eval₂_mul, eval₂_rename, eval₂_X, eval₂_one, h1, sub_self])
  rw [eval₂_sub, eval₂_mul, eval₂_rename, eval₂_X, eval₂_one, sub_eq_zero] at nat_index_eq
  have e : ∀ {K : Type} [Field K] (φ : A →+* K) (v : Fin σ.N' ⊕ (Fin σ.r × Fin σ.n) × Fin σ.N' ⊕ Bool → K), eval₂ φ (v ∘ .inl) (P.h β) * v (.inr (.inr true)) = 1 →
      eval₂ φ v (X (.inl m) * G_composition P β C (X ∘ .inl) (fun a i => X (.inr (.inl (a, i)))) (X (.inr (.inr true))) * X (.inr (.inr false)) - 1) =
        v (.inl m) * P.eval_2 φ β (v ∘ .inl) (fun a i => v (.inr (.inl (a, i)))) * v (.inr (.inr false)) - 1 := fun φ v h => by
    rw [eval₂_sub, eval₂_mul, eval₂_mul, eval₂_X, eval₂_X, eval₂_one, equals_scaled, ← eq_inv_of_mul_eq_one_right h, ← coe_eval₂Hom, def_ring_homomorphism_compat, eval₂Hom_comp_C]
    simp only [Function.comp_def, eval₂Hom_X']
  have pair_two_eq_add := (e φ' v' nat_index_eq).symm.trans (H _ ((e φ v h1).trans (sub_eq_zero.2 h2)))
  have pair_three_eq_mul := mul_ne_zero_iff.1 (left_ne_zero_of_mul_eq_one (sub_eq_zero.1 pair_two_eq_add))
  refine ⟨_, _, ⟨fun z => pair_three_eq_mul.1 (congrFun z m), fun f q => ?_⟩, fun a f q => ?_, pair_three_eq_mul.2⟩
  · rw [← eval₂_rename]
    exact H _ ((eval₂_rename _ _ _ _).trans (on f q))
  · have := H (∑ i, rename .inl (pderiv i f) * X (.inr (.inl (a, i)))) (by
      simp only [eval₂_sum, eval₂_mul, eval₂_rename, eval₂_X]
      exact matrix_power a f q)
    simpa only [eval₂_sum, eval₂_mul, eval₂_rename, eval₂_X] using this

end ideal_saturation_main_theorems.derivation_determinant_transfer

namespace ideal_saturation_main_theorems
open derivation_determinant_transfer

theorem hypothesis_chain_implication_ideal_saturation_main_theorems : auxiliary_data_spectral_sl2_analytic → coeff_in_support_range → descent_with_nonvanishing := by
  intro o _ k E L J _ _ _ _ _ _ _ _ _ N n d a b e r m p κ τ δ y A₀ G G₀ γ γ₀ l₀ S₀ x D ω _ b_prime_anticommutes_with_a _ _ _ _ _ ga N' d' q e' q' l S G' P z pa
  have _ : CharZero k := (algebraMap k ℂ).charZero
  have kill : ∀ u c, D (.inr u) (algebraMap E L c) = 0 := fun u c => by
    rw [((o.derivation_axioms_2 k L).2.2 E).2 p τ δ b_prime_anticommutes_with_a.basis b_prime_anticommutes_with_a.dual]
    exact Finset.sum_eq_zero fun i _ => mul_eq_zero_of_right _ ((ga.dual (.inr u) (.inl i)).trans (ite_eq_right Sum.inr_ne_inl))
  have g_at_base : ∀ j, aeval z (G' j) = 0 := fun j => (pa.build_monic_poly.2 _ _ (pa.fg_implies_finite_span.1 j)).1 fun _ => ⟨0, Ideal.mul_mem_left _ _ (Ideal.subset_span ⟨j, rfl⟩)⟩
  have on : ∀ {A : Type} [CommRing A] (ψ : A →+* L) (F : Fin q' → exponential_map_posdef N' A), (∀ j, eval₂ ψ z (F j) = 0) → ∀ f ∈ gen F, eval₂ ψ z f = 0 := fun ψ F h =>
    show gen F ≤ RingHom.ker (eval₂Hom ψ z) from Ideal.span_le.2 (Set.range_subset_iff.2 h)
  obtain ⟨β, -⟩ := pa.cover L (algebraMap E L) z ⟨pa.build_monic_poly.1, on _ G' g_at_base⟩
  obtain ⟨i₀, hi⟩ := Function.ne_iff.1 pa.build_monic_poly.1
  obtain ⟨h0, -, hω, -⟩ := pa.val β
  obtain ⟨T, param_power, hT⟩ := finite_exceptional_set_for_specialization (E := E) (Sum.elim z (Sum.elim (fun c : (Fin r × Fin n) × Fin N' => D (.inr c.1) (z c.2)) fun c : Bool =>
    cond c (aeval z (P.h β))⁻¹ (z i₀ * ω)⁻¹))
  refine ⟨T, param_power, fun A _ _ _ G₁ P₁ _ subspace_family_trivial _ _ _ gb_result eisenstein_e2 φ => ?_⟩
  subst gb_result eisenstein_e2
  obtain ⟨w, hw⟩ := hT A (A.val : A →+* E) Subtype.val_injective (fun c h => ⟨⟨c, subspace_family_trivial h⟩, rfl⟩) ℂ (φ : A →+* ℂ)
  simp only [algebraic_patch_data.span_2, algebraic_patch_data.scaled_y0, span_2, aeval_def, eval₂_map] at g_at_base h0 hω hw
  have z0 := on _ G₁ g_at_base
  have threshold_k : ∀ u c, D (.inr u) (((algebraMap E L).comp (A.val : A →+* E)) c) = 0 := fun u c => kill u _
  obtain ⟨x', w', h⟩ := derivation_determinant_transfer.pass P₁ β _ _ (gen G₁) _ w hw i₀ z0 (fun u f q => (parametrized_family_existence _ (D (.inr u)) (threshold_k u) z f).symm.trans (by rw [z0 f q, map_zero]))
    (mul_inv_cancel₀ h0) ((congrArg (z i₀ * · * (z i₀ * ω)⁻¹) ((derivation_determinant_ratio_identity P₁ β _ (fun u => D (.inr u)) threshold_k z).trans hω)).trans
      (mul_inv_cancel₀ (mul_ne_zero hi ga.ne)))
  exact ⟨x', β, w', h⟩

end ideal_saturation_main_theorems
