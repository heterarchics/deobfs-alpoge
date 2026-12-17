import Proofs.scheme_valuation_cover

noncomputable section

namespace bounded_height_framework.scheme_height_bounds.Scheme

open Module reduced_basis_valuation IntermediateField NumberField special_subvariety_dynamical_conjectures smooth_proper_integral_curve KaehlerDifferential AlgebraicGeometry
open scoped Classical TensorProduct

namespace derivation_transcendence

theorem derivation_implies_transcendental {k L : Type} [Field k] [Field L] [Algebra k L] [IsAlgClosed k]
    (D : Derivation k L L) (y : L) (h : D y = 1) : Transcendental k y := by
  intro halg
  have hirr := minpoly.irreducible halg.isIntegral
  obtain ⟨c, hc⟩ := minpoly.mem_range_of_degree_eq_one k y
    (IsAlgClosed.degree_eq_one_of_irreducible k hirr)
  rw [← hc, Derivation.map_algebraMap] at h
  exact zero_ne_one h

end derivation_transcendence

theorem derivation_transcendence : scheme_prop_a_frame_integral_criterion := by
  intro cl sk h_le_submodule
  intro E K₁ _ _ _ _ hff K _ _ _ _ _ _ _ _ X d hadj hx hd F _ _ n C σ m φ t hm ht hC top_val_eq
  intro Y q p i hY hi hp
  have : IsAlgClosed dual_algebraic_closure_Q := alg_closed_char_zero_with_transcendental_ext.h_alg_closed (k := dual_algebraic_closure_Q) (F := K)
  obtain ⟨t', ht'⟩ := hC _ hY
  have hYX : Y.D = Y.D X.x • X.D := cl.derivation_scaling_value dual_algebraic_closure_Q K X.D Y.D X.x X.hD
  have hdt : d t = 1 := by
    apply (algebraMap K₁ K).injective
    rw [← hd, ht, X.hD, map_one]
  have h1 : Y.D X.x * algebraMap K₁ K (d t') = 1 := by
    have := congrArg (fun D : Derivation dual_algebraic_closure_Q K K => D Y.x) hYX
    simp only [Derivation.smul_apply, smul_eq_mul] at this
    rw [← hd, ht', ← this, Y.hD]
  have h_d_ne_zero_3 : d t' ≠ 0 := by
    intro h0
    rw [h0, map_zero, mul_zero] at h1
    exact zero_ne_one h1
  set ψ : K₁ := (d t')⁻¹ with hψ
  have h_psi_compat : algebraMap K₁ K ψ = Y.D X.x := by
    rw [hψ, map_inv₀]
    exact (eq_inv_of_mul_eq_one_left h1).symm
  have hd' : ∀ a, Y.D (algebraMap K₁ K a) = algebraMap K₁ K ((ψ • d) a) := by
    intro a
    rw [Derivation.smul_apply, smul_eq_mul, map_mul, h_psi_compat, ← hd]
    conv_lhs => rw [hYX]
    rfl
  have h_cone_fibration : Y.x ∈ Set.range (algebraMap K₁ K) := ⟨t', ht'⟩
  have pred_trace : Transcendental E t' := by
    have h := derivation_transcendence.derivation_implies_transcendental Y.D Y.x Y.hD
    rw [← ht'] at h
    exact (transcendental_algebraMap_iff (algebraMap K₁ K).injective).mp
      (Transcendental.of_tower_top E (L := dual_algebraic_closure_Q) h)
  have hp' : Polynomial.aeval (IntermediateField.AdjoinSimple.gen dual_algebraic_closure_Q Y.x) p =
      Algebra.trace dual_algebraic_closure_Q⟮Y.x⟯ K
        ((algebraMap K₁ K (φ * ψ ^ m) * Polynomial.aeval Y.x q ^ m) ^ i) := by
    rw [hp]
    congr 2
    rw [RingHom.map_mul, RingHom.map_pow, h_psi_compat]
    ring
  have hT := h_le_submodule E K₁ hff K Y (ψ • d) hadj h_cone_fibration hd' σ m i (φ * ψ ^ m) t' q p hm hi ht' hp'
  have hD : KaehlerDifferential.D E K₁ t = ψ • KaehlerDifferential.D E K₁ t' := by
    obtain ⟨-, ⟨s, hs⟩, hbij⟩ := sk.separating_polynomial_def E K₁ hff.1
    obtain ⟨a, ha⟩ := (hbij s hs).2 (KaehlerDifferential.D E K₁ t)
    obtain ⟨b, hb⟩ := (hbij s hs).2 (KaehlerDifferential.D E K₁ t')
    beta_reduce at ha hb
    have idempotent_commutes_with_a := congrArg d.liftKaehlerDifferential ha
    have matrix_dim := congrArg d.liftKaehlerDifferential hb
    simp only [LinearMap.map_smul, Derivation.liftKaehlerDifferential_comp_D, smul_eq_mul] at idempotent_commutes_with_a matrix_dim
    have corollary_Q : b ≠ 0 := by intro h0; rw [h0, zero_mul] at matrix_dim; exact h_d_ne_zero_3 matrix_dim.symm
    have h_hypothesis_9 : a = (d s)⁻¹ :=
      eq_inv_of_mul_eq_one_left (idempotent_commutes_with_a.trans hdt)
    rw [← ha, ← hb, smul_smul]
    congr 1
    rw [h_hypothesis_9, hψ, ← matrix_dim, mul_inv, mul_comm b⁻¹, mul_assoc, inv_mul_cancel₀ corollary_Q, mul_one]
  have h_one_le_mul := sk.lindelof_scaling E K₁ hff (σ.comp (algebraMap E dual_algebraic_closure_Q)) m t' t φ ψ (by omega) pred_trace hD
  rw [h_one_le_mul] at top_val_eq
  exact hT.trans top_val_eq

end bounded_height_framework.scheme_height_bounds.Scheme
