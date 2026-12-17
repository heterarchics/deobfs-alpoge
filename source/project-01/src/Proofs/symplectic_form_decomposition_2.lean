import Proofs.spectral_lattice_embedding
import Proofs.idempotent_matrix_factorization

namespace matrix_quadratic_forms_2

open ring_automorphism_lifting.K Matrix

variable {g c N q δ : ℕ} {Ω : Matrix (Fin g) (Fin g) ℂ} {Ω' : Matrix (Fin c) (Fin c) ℂ}
  {e : V (Fin g) →ₗ[ℝ] V (Fin g)} {T : V (Fin c) →ₗ[ℝ] V (Fin g)} {Λ : AddSubgroup (V (Fin g))}

private theorem real_matrix_vec_mul_complex_coe {α β : Type} [Fintype β] (X : Matrix α β ℝ) (x : β → ℝ) :
    X.map ((↑) : ℝ → ℂ) *ᵥ (fun i => (x i : ℂ)) = fun i => ((X *ᵥ x) i : ℂ) := by
  ext; simp [mulVec, dotProduct]

private theorem idempotent_decomposition_with_symplectic (sym_implies : symmetric_positive_definite_imaginary Ω) (δ₀ : δ ≠ 0) {E : Matrix (Fin g ⊕ Fin g) (Fin g ⊕ Fin g) ℝ}
    {F : Matrix (Fin g ⊕ Fin g) (Fin g ⊕ Fin g) ℤ} {L : Matrix (Fin g) (Fin g) ℂ}
    (hF : F.map ((↑) : ℤ → ℝ) = (δ : ℝ) • E) (embed_lower_right : E * E = E)
    (lin : extend_omega Ω * E.map ((↑) : ℝ → ℂ) = L * extend_omega Ω) :
    ∃ c ≤ g, ∃ (W : Matrix (Fin c) (Fin c) ℂ) (A : Matrix (Fin g) (Fin c) ℂ)
      (U : Matrix (Fin g ⊕ Fin g) (Fin c ⊕ Fin c) ℝ) (S : Matrix (Fin c ⊕ Fin c) (Fin g ⊕ Fin g) ℝ), symmetric_positive_definite_imaginary W ∧
      extend_omega Ω * U.map ((↑) : ℝ → ℂ) = A * extend_omega W ∧ Uᵀ * -J (Fin g) ℝ * U = -J (Fin c) ℝ ∧
      (∀ x (m : _ → ℤ), U *ᵥ x = (↑) ∘ m → ∃ m' : _ → ℤ, x = (↑) ∘ m') ∧ E * U = U ∧ U * S = E := by
  obtain ⟨c, hc, W, A, U, S, hW, hA, form, US, extension_with_nonvanishing, int⟩ := existence_of_polarized_factorization Complex.ofRealHom sym_implies
    (Int.natCast_ne_zero.2 δ₀) (e := F) (N := L)
    (Matrix.map_injective (Int.cast_injective (α := ℝ)) (by
      have e : ((δ : ℤ) • F).map ((↑) : ℤ → ℝ) = (δ : ℝ) • F.map (↑) := by
        ext
        simp only [map_apply, Matrix.smul_apply, smul_eq_mul, Int.cast_mul, Int.cast_natCast]
      beta_reduce
      rw [int_matrix_map_mul_matrix_quadratic_forms_2, e, hF, Matrix.smul_mul, Matrix.mul_smul, embed_lower_right]))
    (by
      rw [← lin, ← Matrix.mul_smul, ← integer_to_complex_via_real_embedding, hF]
      congr 1
      ext; simp)
  replace US : U * S = E := smul_right_injective _ (Nat.cast_ne_zero.2 δ₀ : (δ : ℝ) ≠ 0) (by
    simpa using US.trans hF)
  exact ⟨c, hc, W, A, U, S, hW, hA, form, int, by rw [← US, Matrix.mul_assoc, extension_with_nonvanishing, Matrix.mul_one], US⟩

private theorem dual_conjugate_commutes {n : ℕ} (W : Matrix (Fin n) (Fin n) ℂ) (a : V (Fin n)) :
    affine_transform W a = extend_omega W *ᵥ fun i => (Sum.elim a.1 a.2 i : ℝ) := by
  rw [fromCols_mulVec, one_mulVec]
  rfl

private theorem symplectic_form_formula {n : ℕ} (a b : V (Fin n)) :
    sym a b = Sum.elim a.1 a.2 ⬝ᵥ -J (Fin n) ℝ *ᵥ Sum.elim b.1 b.2 := by
  simp [sym, J, fromBlocks_neg, fromBlocks_mulVec, sub_eq_add_neg, neg_mulVec]

theorem spectral_projection_structure.range_preserving_embedding (sym_implies : symmetric_positive_definite_imaginary Ω) (h : spectral_projection_structure Ω e) (δ₀ : δ ≠ 0)
    (bounded_degree_polynomial_representation_height_integrality_etal : ∀ l, ∃ l', δ • e (lattice_span l) = lattice_span l') : ∃ c ≤ g, ∃ (Ω' : Matrix (Fin c) (Fin c) ℂ)
      (T : V (Fin c) →ₗ[ℝ] V (Fin g)), integral_lattice_embedding Ω Ω' T ∧ LinearMap.range T = LinearMap.range e := by
  let s (n : ℕ) := LinearEquiv.sumArrowLequivProdArrow (Fin n) (Fin n) ℝ ℝ
  have elim {n} (x) : Sum.elim (s n x).1 (s n x).2 = x := Sum.elim_comp_inl_inr x
  have ae_main_result_eq {n} (W) (x) : affine_transform W (s n x) = extend_omega W *ᵥ fun i => (x i : ℝ) := by rw [dual_conjugate_commutes, elim]
  have h_sym_eq_inner {n} (x y) : sym (s n x) (s n y) = x ⬝ᵥ -J (Fin n) ℝ *ᵥ y := by rw [symplectic_form_formula, elim, elim]
  have h_energy_eq_2 {n} (m : Fin n ⊕ Fin n → ℤ) : s n ((↑) ∘ m) = lattice_span (m ∘ .inl, m ∘ .inr) := rfl
  have energy_vector_eq {n} (l) : lattice_span l = s n ((↑) ∘ Sum.elim l.1 l.2) := rfl
  let E := LinearMap.toMatrix' ((s g).symm.toLinearMap ∘ₗ e ∘ₗ (s g).toLinearMap)
  have hE (x) : e (s g x) = s g (E *ᵥ x) := by
    rw [LinearMap.toMatrix'_mulVec]
    exact ((s g).apply_symm_apply _).symm
  choose f hf using fun i : Fin g ⊕ Fin g => bounded_degree_polynomial_representation_height_integrality_etal (Pi.single i 1 ∘ .inl, Pi.single i 1 ∘ .inr)
  obtain ⟨L, hL⟩ := h.linear
  obtain ⟨c, hc, W, A, U, S, hW, hA, form, int, max_poly_weight, US⟩ := idempotent_decomposition_with_symplectic sym_implies δ₀ (E := E) (L := L)
    (F := of fun k i => Sum.elim (f i).1 (f i).2 k)
    (by
      ext k i
      have := hf i
      rw [← h_energy_eq_2, hE, energy_vector_eq, ← map_nsmul] at this
      simpa [mulVec, dotProduct, Pi.single_apply] using (congrFun ((s g).injective this) k).symm)
    (ext_iff_mulVec.2 fun x => (s g).injective (by rw [← mulVec_mulVec, ← hE, ← hE, h.idempotent]))
    (by
      ext k i
      have := hL (s g (Pi.single i 1))
      rw [hE, ae_main_result_eq, ae_main_result_eq, ← real_matrix_vec_mul_complex_coe, mulVec_mulVec, mulVec_mulVec] at this
      simpa [mulVec, dotProduct, Pi.single_apply, apply_ite ((↑) : ℝ → ℂ)] using congrFun this k)
  have hT (x) : ((s g).toLinearMap ∘ₗ toLin' U ∘ₗ (s c).symm.toLinearMap) (s c x) = s g (U *ᵥ x) := by simp
  generalize (s g).toLinearMap ∘ₗ toLin' U ∘ₗ (s c).symm.toLinearMap = T at hT
  refine ⟨c, hc, W, T, ⟨hW, ⟨A, (s c).surjective.forall.2 fun x => ?_⟩, (s c).surjective.forall₂.2 fun x y => ?_,
    (s c).surjective.forall.2 fun x l k => ?_⟩, le_antisymm ?_ ?_⟩
  · rw [hT, ae_main_result_eq, ae_main_result_eq, ← real_matrix_vec_mul_complex_coe, mulVec_mulVec, mulVec_mulVec, hA]
  · rw [hT, hT, h_sym_eq_inner, h_sym_eq_inner, ← vecMul_transpose U, ← dotProduct_mulVec, mulVec_mulVec, mulVec_mulVec, form]
  · rw [hT, energy_vector_eq] at k
    obtain ⟨m, rfl⟩ := int x _ ((s g).injective k)
    exact ⟨_, h_energy_eq_2 m⟩
  · rintro _ ⟨a, rfl⟩
    obtain ⟨x, rfl⟩ := (s c).surjective a
    exact ⟨s g (U *ᵥ x), by rw [hE, hT, mulVec_mulVec, max_poly_weight]⟩
  · rintro _ ⟨a, rfl⟩
    obtain ⟨x, rfl⟩ := (s g).surjective a
    exact ⟨s c (S *ᵥ x), by rw [hE, hT, mulVec_mulVec, US]⟩

end matrix_quadratic_forms_2
