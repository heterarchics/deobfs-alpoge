import Proofs.langlands_chamber_conditions

noncomputable section
namespace bounded_height_framework_2.witt_vector_valuation_filtration
open NumberField

private lemma diagonal_entry_nonzero_matrix_log_division_identities (hD : irreducible_decomposition) {F ι : Type} [Field F] {n : ℕ}
    (M : Matrix ι (Fin n) F) (τ : Fin n ≃ ι) (i : Fin n) : (cross_file_main_result M τ).2 i i ≠ 0 := by
  unfold cross_file_main_result
  split_ifs with h
  · obtain ⟨Y, B, h_y_b⟩ := hD F ι n M τ h
    have hs : bounded_lu_decomposition M τ (Classical.epsilon fun p : Matrix ι (Fin n) F × Matrix (Fin n) (Fin n) F =>
        bounded_lu_decomposition M τ p.1 p.2).1 (Classical.epsilon fun p : Matrix ι (Fin n) F ×
        Matrix (Fin n) (Fin n) F => bounded_lu_decomposition M τ p.1 p.2).2 :=
      Classical.epsilon_spec (p := fun p : Matrix ι (Fin n) F × Matrix (Fin n) (Fin n) F =>
        bounded_lu_decomposition M τ p.1 p.2) ⟨(Y, B), h_y_b⟩
    intro h0
    have hi := hs.2.2.1 i
    rw [h0, zero_mul] at hi
    exact h i.succ hi.symm
  · simp

private lemma d_nonzero {F : Type} [Field F] [NumberField F] {s r : ℕ} (d : data_bundle_witt_vector_valuation_filtration_3 F s r)
    (b : Bool) : d.inverse_flag b ≠ 0 := by
  have homogeneous_scaling_identity : d.loc_scale ≠ 0 := (Nat.ceil_pos.mpr (Real.exp_pos _)).ne'
  cases b <;> simp [data_bundle_witt_vector_valuation_filtration_3.inverse_flag, homogeneous_scaling_identity]

theorem nonzero_property_from_galois_invariant_approximation : nonzero_property_from_hypotheses := by
  intro hD F _ _ s r φ _ d k θ g 𝓛 c V A S ch hP hC e
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, h_extra_37, -, -, -, -, hK, -⟩ := hP
  refine ⟨fun l => h_extra_37.ne_zero l, fun a => ⟨(hK.1 a).1, d_nonzero d a⟩, fun j => ⟨?_, ?_⟩⟩
  · exact hC.2.2.1 j
  · intro f i
    exact diagonal_entry_nonzero_matrix_log_division_identities hD _ _ i

end bounded_height_framework_2.witt_vector_valuation_filtration
