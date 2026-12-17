import Proofs.transcendence_parametrization

noncomputable section

namespace bounded_height_framework.transcendence_schanuel

open MvPolynomial transcendence_height_bounds V.extended_scheme_height_properties

variable {M : ℕ} (X : transcendence_data_transcendence_height_bounds_2 M)

theorem algebraic_element_in_valuation_subring_transcendence_schanuel {O : ValuationSubring X.K} (hO : ∀ q : ℚ, algebraMap ℚ X.K q ∈ O)
    {a : X.K} (ha : IsAlgebraic ℚ a) : a ∈ O := by
  let : Algebra ℚ O := ((algebraMap ℚ X.K).codRestrict O hO).toAlgebra
  have : IsScalarTower ℚ O X.K := IsScalarTower.of_algebraMap_eq fun _ => rfl
  obtain ⟨y, hy⟩ := IsIntegrallyClosed.isIntegral_iff.1 (ha.isIntegral.tower_top (A := O))
  exact hy ▸ y.2

theorem discriminant_eq (u : Fin X.n → X.K) :
    X.max_det_abs u = (Matrix.of fun i j => X.D j (u i)).det * (∏ i, u i)⁻¹ := by
  have h : (Matrix.of fun i j => X.D j (u i) / u i) =
      Matrix.diagonal (fun i => (u i)⁻¹) * Matrix.of fun i j => X.D j (u i) := by
    ext i j
    simp [Matrix.diagonal_mul, div_eq_inv_mul]
  rw [transcendence_data_transcendence_height_bounds_2.max_det_abs, h, Matrix.det_mul, Matrix.det_diagonal, Finset.prod_inv_distrib, mul_comm]

theorem inverse_bounded (O : ValuationSubring X.K) {t m : ℕ} (c : Fin t → X.K) (hc : ∀ a, c a ∈ O)
    (z : Fin t → Fin m → Fin X.n → X.K) (P : (Fin X.n → X.K) → Prop) (hP : P fun _ => 1)
    (hz : ∀ a e, P (z a e)) :
    ∃ u, P u ∧ O.valuation (∑ a, c a * ∏ e, X.max_det_abs (z a e)) ≤ O.valuation (X.max_det_abs u) ^ m := by
  classical
  by_cases kernel_nonzero : Nonempty (Fin t × Fin m)
  · obtain ⟨⟨a₀, e₀⟩, -, hmax⟩ := Finset.exists_max_image Finset.univ
      (fun p : Fin t × Fin m => O.valuation (X.max_det_abs (z p.1 p.2))) Finset.univ_nonempty
    refine ⟨z a₀ e₀, hz a₀ e₀, Valuation.map_sum_le _ fun a _ => ?_⟩
    rw [map_mul, map_prod]
    calc O.valuation (c a) * ∏ e, O.valuation (X.max_det_abs (z a e)) ≤
          1 * ∏ _e : Fin m, O.valuation (X.max_det_abs (z a₀ e₀)) :=
          mul_le_mul' ((O.valuation_le_one_iff _).2 (hc a))
            (Finset.prod_le_prod fun e _ => hmax (a, e) (Finset.mem_univ _))
      _ = _ := by rw [one_mul, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  · refine ⟨fun _ => 1, hP, ?_⟩
    rcases Nat.eq_zero_or_pos m with rfl | hm
    · simp only [Fin.prod_univ_zero, mul_one, pow_zero]
      exact Valuation.map_sum_le _ fun a _ => (O.valuation_le_one_iff _).2 (hc a)
    · have ht : t = 0 := by
        by_contra ht
        exact kernel_nonzero ⟨(⟨0, Nat.pos_of_ne_zero ht⟩, ⟨0, hm⟩)⟩
      subst ht
      simp

theorem main_result_24 : conditional_main_result_transcendence_schanuel := by
  intro hF M r N s d X B k _ _ _ g x _ nonvanishing_log_representation hoff
  obtain ⟨-, m, ω, ⟨h_orthogonal_nilpotent, h, hh, h_log_height⟩, hω⟩ := nonvanishing_log_representation
  obtain ⟨ev, hinj, aeval_height_bound_height_valuation_bounds⟩ := hF k X.K X.n m X.D
  have h0 : ev (ω 0) ≠ 0 := fun h0 => h_orthogonal_nilpotent (hinj (h0.trans (map_zero ev).symm))
  refine ⟨m, fun i => ev (ω i), ?_, fun i O b hb => ?_⟩
  · have h_ratio_in_oval : (fun i : Fin X.n => ev (ω i.succ) / ev (ω 0)) = h := by
      funext i
      rw [h_log_height, map_smul, smul_eq_mul, mul_div_assoc, div_self h0, mul_one]
    rw [h_ratio_in_oval]
    exact hh.restrictScalars (algebraMap ℚ k).injective
  · have hk : ∀ a : k, algebraMap k X.K a ∈ O := fun a => algebraic_element_in_valuation_subring_transcendence_schanuel X hb.1
      (by simpa using ((Algebra.IsIntegral.isIntegral (R := ℚ) a).map (IsScalarTower.toAlgHom ℚ k X.K)).isAlgebraic)
    obtain ⟨t, c, z, hc, hz, h_key_witness⟩ := hω i O hk
    have complex_sign_to_zmod2 : ev (ω i) = ∑ a, c a * ∏ e, X.max_det_abs (z a e) := by
      rw [h_key_witness, map_sum]
      refine Finset.sum_congr rfl fun a _ => ?_
      rw [map_smul, aeval_height_bound_height_valuation_bounds, smul_eq_mul]
      simp only [discriminant_eq, Finset.prod_mul_distrib, Finset.prod_inv_distrib, div_eq_mul_inv]
      ring
    obtain ⟨u, ⟨hu0, hU⟩, hle⟩ := inverse_bounded X O c hc z
      (fun u => (∀ l, u l ≠ 0) ∧ (exists_nonvanishing_homogeneous X B O b → ∀ l, O.valuation (u l) = 1))
      ⟨fun _ => one_ne_zero, fun _ _ => map_one _⟩
      (fun a e => ⟨fun l => (hz a e l).1, fun ho l => (hz a e l).2 (hoff O b hb ho)⟩)
    refine ⟨u, hu0, ?_, hU⟩
    change O.valuation (ev (ω i)) ≤ _
    rw [complex_sign_to_zmod2]
    exact hle

end bounded_height_framework.transcendence_schanuel
