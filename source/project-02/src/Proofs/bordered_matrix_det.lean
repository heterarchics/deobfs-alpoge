import Proofs.derivation_presentation_structure

noncomputable section

namespace bounded_height_framework.smooth_proper_integral_curve.derivation_interpolation_data



namespace bordered_matrix_determinant

open MvPolynomial

variable {A B : Type} [CommRing A] [CommRing B] [Algebra A B] {n : ℕ}

def corner_pair (φ : MvPolynomial (Fin (n + 1)) A →+* B)
    (c : Fin n → Fin n → MvPolynomial (Fin (n + 1)) A) : Matrix (Fin (n + 1)) (Fin (n + 1)) B :=
  Matrix.of fun i m =>
    Fin.cases (Fin.cases 1 (fun _ => 0) m) (fun j => Fin.cases 0 (fun k => φ (c j k)) m) i

omit [Algebra A B] in
theorem bordered_matrix_det_eq_phi_det (φ : MvPolynomial (Fin (n + 1)) A →+* B)
    (c : Fin n → Fin n → MvPolynomial (Fin (n + 1)) A) :
    (corner_pair φ c).det = φ (Matrix.of c).det := by
  rw [Matrix.det_succ_row_zero, Fin.sum_univ_succ, RingHom.map_det]
  simp [corner_pair]
  congr 1

theorem aeval_bordered_matrix_det_identity (x : Fin (n + 1) → B) (f g : Fin n → MvPolynomial (Fin (n + 1)) A)
    (c : Fin n → Fin n → MvPolynomial (Fin (n + 1)) A)
    (hf : ∀ k, aeval x (f k) = 0) (hc : ∀ j, ∑ k, c j k * f k = g j)
    (p : MvPolynomial (Fin (n + 1)) A) :
    aeval x (jacobian_determinant_field_extension_valuation g p) = aeval x (Matrix.of c).det * aeval x (jacobian_determinant_field_extension_valuation f p) := by
  let φ : MvPolynomial (Fin (n + 1)) A →+* B := (aeval x).toRingHom
  have key : φ.mapMatrix (Matrix.of fun i j => pderiv j (Fin.cons (α := fun _ => _) p g i)) =
      corner_pair φ c *
        φ.mapMatrix (Matrix.of fun i j => pderiv j (Fin.cons (α := fun _ => _) p f i)) := by
    ext i l
    refine Fin.cases ?_ (fun j => ?_) i
    · simp [corner_pair, Matrix.mul_apply, Fin.sum_univ_succ]
    · simp [corner_pair, Matrix.mul_apply, Fin.sum_univ_succ, ← hc j, map_sum, hf, φ]
  have h1 := RingHom.map_det φ (Matrix.of fun i j => pderiv j (Fin.cons (α := fun _ => _) p g i))
  have h2 := RingHom.map_det φ (Matrix.of fun i j => pderiv j (Fin.cons (α := fun _ => _) p f i))
  unfold jacobian_determinant_field_extension_valuation
  change φ _ = φ _ * φ _
  rw [h1, h2, key, Matrix.det_mul, bordered_matrix_det_eq_phi_det]

end bordered_matrix_determinant

theorem bordered_matrix_determinant : implies_scheme_function_field_main_construction_3 := by
  intro _ A B _ _ _ δ δ' n x ⟨P, hPx, hP⟩ ⟨Q, hQx, hQ⟩
  have hmem : ∀ j, Q.relation j ∈ Ideal.span (Set.range P.relation) := by
    intro j
    rw [P.span_range_relation_eq_ker, P.ker_eq_ker_aeval_val, RingHom.mem_ker, hPx, ← hQx]
    exact Q.aeval_val_relation j
  choose c hc using fun j => Ideal.mem_span_range_iff_exists_fun.mp (hmem j)
  refine ⟨MvPolynomial.aeval x (Matrix.of c).det, ?_⟩
  ext b
  obtain ⟨p, rfl⟩ := P.aeval_val_surjective b
  have hfx : ∀ k, MvPolynomial.aeval x (P.relation k) = 0 := fun k => by
    rw [← hPx]; exact P.aeval_val_relation k
  rw [Derivation.smul_apply, smul_eq_mul, hP p, hPx, ← hQx, hQ p, hQx,
    bordered_matrix_determinant.aeval_bordered_matrix_det_identity x P.relation Q.relation c hfx hc p]

end bounded_height_framework.smooth_proper_integral_curve.derivation_interpolation_data
