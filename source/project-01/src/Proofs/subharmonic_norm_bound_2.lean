import Proofs.matrix_gramian_commutator

open Filter Topology Metric
open scoped InnerProductSpace

namespace derivation_frame_existence.spectral_sl2_analytic

theorem norm_bound_on_ball_from_subharmonic : coefficient_height_control → subharmonic_global_bound → norm_bound_on_ball := by
  intro sl recursive_sequence_def n d r c θ m Φ η t₀ t R rel_iff_char_equiv predicate_pullback_morphism ht ratio_le_sum_cross
  obtain ⟨V, hV⟩ : ∃ V : ℂ → hermitian_complex_structure n, ∀ s ξ, coefficientwise_derivative Φ ξ s → V s = ξ := ⟨fun s => Classical.epsilon (coefficientwise_derivative Φ · s), fun s ξ h =>
    MvPolynomial.ext _ _ fun α => (Classical.epsilon_spec (p := (coefficientwise_derivative Φ · s)) ⟨ξ, h⟩ α).unique (h α)⟩
  have g : ∀ s ∈ ball t₀ R, derivation_frame_structure d Φ s := fun s u => ⟨fun α => (rel_iff_char_equiv α).analyticAt (isOpen_ball.mem_nhds u),
    mem_of_superset (isOpen_ball.mem_nhds u) fun x v => (predicate_pullback_morphism x v).1⟩
  have k : ∀ s ∈ ball t₀ R, derivation_frame_structure d V s ∧ coefficientwise_derivative Φ (V s) s := fun s u => by
    obtain ⟨ξ, a, b⟩ := ((sl n d).2.2.2 Φ s (g s u)).2.1
    have e : ∀ᶠ x in 𝓝 s, ξ x = V x := b.mono fun x h => (hV x _ h).symm
    refine ⟨⟨fun α => (a.1 α).congr (e.mono fun x h => congrArg (fun F : hermitian_complex_structure n => F.coeff α) h), (a.2.and e).mono fun x h => ?_⟩, ?_⟩
    · rw [← h.2]
      exact h.1
    · rw [← e.self_of_nhds]
      exact b.self_of_nhds
  have q : ∀ v : EuclideanSpace ℂ (Fin r × Fin r), (⟪v, v⟫_ℂ).re = ‖v‖ ^ 2 := fun v => inner_self_eq_norm_sq (𝕜 := ℂ) v
  have q' : ∀ v : EuclideanSpace ℂ (Fin r × Fin r), gram_determinant_derivation_frame_existence (fun _ : Fin 1 => v) = ‖v‖ ^ 2 := fun v => by
    rw [gram_determinant_derivation_frame_existence, Matrix.det_unique]
    exact q v
  rw [← hV t η ratio_le_sum_cross]
  refine recursive_sequence_def (fun s => ‖θ (Φ s) (V s)‖ ^ 2) t₀ R c m.pos (fun s u => ContinuousAt.continuousWithinAt ?_) (fun s u p => ?_) t ht
  · have a := ((sl n d).2.2.2 V s (k s u).1).1
    have := (Complex.continuous_re.tendsto _).comp (m.cont ℂ (𝓝 s) Φ V V _ _ _ (predicate_pullback_morphism s u).2 ((sl n d).2.2.2 Φ s (g s u)).1 a a)
    simp only [Function.comp_def, q] at this
    exact this
  · have := (m.support 1 Φ (fun _ => V) (V s) s (g s u) (predicate_pullback_morphism s u).2 (fun _ => (k s u).1) (k s u).2 (p.trans_eq (q' _).symm)).2
      (Submodule.subset_span ⟨0, rfl⟩)
    simp only [q'] at this
    exact this

end derivation_frame_existence.spectral_sl2_analytic
