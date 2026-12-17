import Proofs.diophantine_axiom_framework
import Proofs.algebraic_specialization_bounds

set_option autoImplicit false
noncomputable section
namespace ideal_saturation_main_theorems
open MvPolynomial NumberField Module
open derivation_frame_existence (size_bound_class)

namespace algebraic_specialization_bounds

theorem size_monotone_inductive_step_arithmetic {L : Type} [Field L] {H H' : ℝ} {x : L} (h : size_bound_class H x) (l : H ≤ H') : size_bound_class H' x :=
  ⟨h.1.imp fun _ a => ⟨a.1, a.2.1.trans l, a.2.2⟩, fun ι => (h.2 ι).trans l⟩

theorem bound (st : uniform_boundedness_principle) (sr : derivation_frame_existence.algebraic_dependence_height_bound_derivation_frame_existence) {ι κ ν : Type} [Fintype ι] [Fintype κ] (T : κ → MvPolynomial ι ℚ) (W : ν → MvPolynomial ι ℚ)
    (alg : ∀ (K : Type) [Field K] [CharZero K] (x : ι → K), (∃ l, aeval x (W l) ≠ 0) →
      ∀ i, IsAlgebraic (IntermediateField.adjoin ℚ (Set.range fun a => aeval x (T a))) (x i)) (r : ℕ) :
    ∃ c : ℕ, ∀ (L : Type) [Field L] [NumberField L] (y : ι → L) (H : ℝ), finrank ℚ L ≤ r → 1 ≤ H → (∃ l, aeval y (W l) ≠ 0) →
      (∀ a, size_bound_class H (aeval y (T a))) → ∀ i, size_bound_class (c * H ^ c) (y i) := by
  refine st ι (fun c L _ _ y => ∀ H : ℝ, finrank ℚ L ≤ r → 1 ≤ H → (∃ l, aeval y (W l) ≠ 0) → (∀ a, size_bound_class H (aeval y (T a))) →
    ∀ i, size_bound_class (c * H ^ c) (y i)) (fun c c' l F _ _ y h H h1 h2 h3 h4 i => size_monotone_inductive_step_arithmetic (h H h1 h2 h3 h4 i) (mono h2 l)) fun K _ _ x _ => ?_
  by_cases o : ∃ l, aeval x (W l) ≠ 0
  · have e : (Set.range fun a => aeval x (T ((Fintype.equivFin κ).symm a))) = Set.range fun a => aeval x (T a) :=
      (Fintype.equivFin κ).symm.surjective.range_comp fun a => aeval x (T a)
    obtain ⟨u, Q, u0, hQ⟩ := homogeneous_ideal_generation (fun a => T ((Fintype.equivFin κ).symm a)) x (by rw [e]; exact alg K x o)
    choose c hc using fun i => sr _ r (Q i)
    exact ⟨u, ∑ i, c i, u0, fun F _ _ y hy hu H h1 h2 _ h4 i => size_monotone_inductive_step_arithmetic (hc i F _ (y i) H h1 h2 (fun a => h4 _) (hQ F y hy hu i).1
      (hQ F y hy hu i).2) (mono h2 (Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)))⟩
  · exact ⟨1, 0, by simp, fun F _ _ y hy _ H _ _ h3 => h3.elim fun l n => absurd (hy _ (by_contra fun z => o ⟨l, z⟩)) n⟩

variable (lower_half_digit : polynomial_action_properties) {s N d : ℕ} {K : Type} [Field K] [CharZero K]
include lower_half_digit

theorem eval_composed_with_w_is_zero {F : approximate_eigen_valuation s N K} (h : support_bounded_by_degree_ideal_saturation_main_theorems d F) (D : Derivation ℚ K K) (z : ∀ α : column_degree_d_exponent_finset s N d, D (F.coeff α.1) = 0) : derivation_coefficient_map_ideal_saturation_main_theorems D F = 0 := by
  refine MvPolynomial.ext _ _ fun α => (((lower_half_digit s N K F).2.2.2.2.2.2.2.2.2 ℚ D).1 α).trans ?_
  by_cases m : α ∈ column_degree_d_exponent_finset s N d
  · exact z ⟨α, m⟩
  · rw [notMem_support_iff.1 fun a => m (h a), map_zero]
    rfl

theorem power_product_in {F : approximate_eigen_valuation s N K} (g : GL (Fin N) K) {I : Fin N × Fin N → tree_node_tree_pullback_submodule s N →₀ ℕ} (t : (jacobian_coefficient_matrix I F).det ≠ 0) (D : Derivation ℚ K K)
    (h1 : derivation_coefficient_map_ideal_saturation_main_theorems D F = 0) (h2 : derivation_coefficient_map_ideal_saturation_main_theorems D (matrix_substitution_polynomial g.val F) = 0) : g.val.map D = 0 := by
  have z : ∀ w : Matrix (Fin N) (Fin N) K, matrix_substitution_polynomial w (0 : approximate_eigen_valuation s N K) = 0 := fun w => map_zero _
  rw [((lower_half_digit s N K F).2.2.2.2.2.2.2.2.2 ℚ D).2.2.2 g, h1, z, zero_add, (lower_half_digit s N K F).2.2.2.2.2.2.2.1, ← Matrix.mul_assoc, Units.mul_inv,
    Matrix.one_mul] at h2
  have h3 := congrArg (matrix_substitution_polynomial (g⁻¹).val) h2
  rw [(lower_half_digit s N K _).2.1, Units.mul_inv, (lower_half_digit s N K _).1, z] at h3
  have h4 := Matrix.eq_zero_of_mulVec_eq_zero t (v := fun r => (g.val.map D * (g⁻¹).val) r.1 r.2) (funext fun q =>
    ((lower_half_digit s N K F).2.2.2.2.2.2.1 _ I q).symm.trans (by rw [h3]; rfl))
  have h5 : g.val.map D * (g⁻¹).val = 0 := Matrix.ext fun i j => congrFun h4 (i, j)
  rw [← Matrix.mul_one (g.val.map D), ← g.inv_mul, ← Matrix.mul_assoc, h5, Matrix.zero_mul]

theorem teichm_ller_lift (x : column_degree_d_exponent_finset s N d ⊕ Fin N × Fin N → K) :
    (∀ α, aeval x ((matrix_substitution_polynomial (Matrix.of fun i j => X (.inr (i, j))) (reconstruct_from_coefficients_ideal_saturation_main_theorems fun β : column_degree_d_exponent_finset s N d => X (.inl β)) :
      approximate_eigen_valuation s N (MvPolynomial (column_degree_d_exponent_finset s N d ⊕ Fin N × Fin N) ℚ)).coeff α) =
        (matrix_substitution_polynomial (Matrix.of fun i j => x (.inr (i, j))) (reconstruct_from_coefficients_ideal_saturation_main_theorems fun β => x (.inl β))).coeff α) ∧
    ∀ I, aeval x ((Matrix.of fun i j => X (.inr (i, j))).det * (jacobian_coefficient_matrix I (reconstruct_from_coefficients_ideal_saturation_main_theorems fun β : column_degree_d_exponent_finset s N d => X (.inl β))).det :
      MvPolynomial (column_degree_d_exponent_finset s N d ⊕ Fin N × Fin N) ℚ) =
        (Matrix.of fun i j => x (.inr (i, j))).det * (jacobian_coefficient_matrix I (reconstruct_from_coefficients_ideal_saturation_main_theorems fun β => x (.inl β))).det := by
  obtain ⟨f, hf⟩ : ∃ f : MvPolynomial (column_degree_d_exponent_finset s N d ⊕ Fin N × Fin N) ℚ →+* K, ∀ P, aeval x P = f P :=
    ⟨(aeval x : MvPolynomial (column_degree_d_exponent_finset s N d ⊕ Fin N × Fin N) ℚ →ₐ[ℚ] K).toRingHom, fun _ => rfl⟩
  have fx : ∀ i, f (X i) = x i := fun i => (hf _).symm.trans (aeval_X x i)
  have e1 : map f (reconstruct_from_coefficients_ideal_saturation_main_theorems fun β : column_degree_d_exponent_finset s N d => X (.inl β)) = reconstruct_from_coefficients_ideal_saturation_main_theorems fun β => x (.inl β) := by
    simp only [reconstruct_from_coefficients_ideal_saturation_main_theorems, map_sum, map_monomial, fx]
  have e2 : (Matrix.of fun i j : Fin N => X (.inr (i, j))).map f = Matrix.of fun i j => x (.inr (i, j)) := Matrix.ext fun i j => fx _
  refine ⟨fun α => ?_, fun I => ?_⟩
  · rw [hf, ← coeff_map, ((lower_half_digit s N _ _).2.2.2.2.2.1 K f).1, e1, e2]
  · rw [hf, map_mul, f.map_det, f.map_det, RingHom.mapMatrix_apply, RingHom.mapMatrix_apply, e2, ← ((lower_half_digit s N _ _).2.2.2.2.2.1 K f).2.2.1, e1]

end algebraic_specialization_bounds

attribute [local irreducible] column_degree_d_exponent_finset matrix_substitution_polynomial reconstruct_from_coefficients_ideal_saturation_main_theorems jacobian_coefficient_matrix
open algebraic_specialization_bounds in
theorem main_result_chain : polynomial_action_properties → derivation_frame_existence.derivation_axioms → derivation_frame_existence.algebraic_dependence_height_bound_derivation_frame_existence → uniform_boundedness_principle → gl_entry_height_bound := by
  intro lower_half_digit fourier_transform_sum_a_identity sr st s N d r
  obtain ⟨T, W, hT⟩ : ∃ (T : column_degree_d_exponent_finset s N d ⊕ column_degree_d_exponent_finset s N d → MvPolynomial (column_degree_d_exponent_finset s N d ⊕ Fin N × Fin N) ℚ)
      (W : (Fin N × Fin N → tree_node_tree_pullback_submodule s N →₀ ℕ) → MvPolynomial (column_degree_d_exponent_finset s N d ⊕ Fin N × Fin N) ℚ), ∀ (K : Type) [Field K] [CharZero K]
        (x : column_degree_d_exponent_finset s N d ⊕ Fin N × Fin N → K) (F : approximate_eigen_valuation s N K) (g : Matrix (Fin N) (Fin N) K), (reconstruct_from_coefficients_ideal_saturation_main_theorems fun β => x (.inl β)) = F →
        (Matrix.of fun i j => x (.inr (i, j))) = g → (∀ α, aeval x (T (.inl α)) = x (.inl α)) ∧
          (∀ α, aeval x (T (.inr α)) = (matrix_substitution_polynomial g F).coeff α.1) ∧ ∀ I, aeval x (W I) = g.det * (jacobian_coefficient_matrix I F).det := by
    refine ⟨Sum.elim (fun α => X (.inl α)) fun α => (matrix_substitution_polynomial (Matrix.of fun i j => X (.inr (i, j)))
      (reconstruct_from_coefficients_ideal_saturation_main_theorems fun β : column_degree_d_exponent_finset s N d => X (.inl β)) : approximate_eigen_valuation s N (MvPolynomial (column_degree_d_exponent_finset s N d ⊕ Fin N × Fin N) ℚ)).coeff α.1,
      fun I => (Matrix.of fun i j => X (.inr (i, j))).det * (jacobian_coefficient_matrix I (reconstruct_from_coefficients_ideal_saturation_main_theorems fun β : column_degree_d_exponent_finset s N d => X (.inl β))).det, ?_⟩
    rintro K _ _ x _ _ rfl rfl
    simp only [Sum.elim_inl, Sum.elim_inr]
    exact ⟨fun α => aeval_X _ _, fun α => (teichm_ller_lift lower_half_digit x).1 α.1, (teichm_ller_lift lower_half_digit x).2⟩
  obtain ⟨c, hc⟩ := bound st sr T W (by
    rintro K _ _ x ⟨I, o⟩ i
    rw [(hT K x _ _ rfl rfl).2.2] at o
    obtain ⟨g, hg⟩ := (Matrix.isUnit_iff_isUnit_det _).2 (left_ne_zero_of_mul o).isUnit
    obtain ⟨t1, t2, -⟩ := hT K x _ _ rfl hg.symm
    refine ((fourier_transform_sum_a_identity ℚ K).1 _ _).2 fun D hD => ?_
    have d1 : ∀ α, D (x (.inl α)) = 0 := fun α => hD _ ⟨.inl α, t1 α⟩
    rcases i with α | ⟨i, j⟩
    · exact d1 α
    · obtain ⟨m1, rho_inv_mul_eq_one⟩ := (lower_half_digit s N K 0).2.2.2.2.1 d fun β => x (.inl β)
      have z := power_product_in lower_half_digit g (right_ne_zero_of_mul o) D (eval_composed_with_w_is_zero lower_half_digit m1 D fun α => by rw [rho_inv_mul_eq_one, d1])
        (eval_composed_with_w_is_zero lower_half_digit (((lower_half_digit s N K _).2.2.2.1 d m1).1 _) D fun α => hD _ ⟨.inr α, t2 α⟩)
      rw [hg] at z
      exact congrFun (congrFun z i) j) r
  refine ⟨c, fun L _ _ F g H hr hH hF ⟨I, t⟩ hS i j => ?_⟩
  obtain ⟨u1, primrec_snd_unpair, witt_vector_generator_root_height_bounds_3_2⟩ := hT L (Sum.elim (fun α : column_degree_d_exponent_finset s N d => F.coeff α.1) fun p : Fin N × Fin N => g.val p.1 p.2) F g.val
    ((lower_half_digit s N L F).2.2.2.1 d hF).2.2.2 rfl
  refine hc L (Sum.elim (fun α : column_degree_d_exponent_finset s N d => F.coeff α.1) fun p : Fin N × Fin N => g.val p.1 p.2) H hr hH
    ⟨I, (witt_vector_generator_root_height_bounds_3_2 I).trans_ne (mul_ne_zero g.det_ne_zero t)⟩ ?_ (.inr (i, j))
  rintro (α | α)
  · rw [u1]
    exact (hS α.1).1
  · rw [primrec_snd_unpair]
    exact (hS α.1).2

end ideal_saturation_main_theorems
