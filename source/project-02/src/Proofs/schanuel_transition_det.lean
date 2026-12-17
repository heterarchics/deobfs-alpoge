module
public import Proofs.schanuel_generated_subalgebra
public import Proofs.derivation_transcendence_basis_2

@[expose] public section

noncomputable section
namespace valuation_height_bounds_3.derivation_height_main.schanuel_main_existence_2
open NumberField Height Module MvPolynomial diophantine_approximation_height_bounds bounded_height_framework.V bounded_height_framework.V.algebraic_independence_bounding

private theorem det_change_of_basis_derivations {K : Type} [Field K] [CharZero K] {p m d : ℕ} (V : Fin p → Fin m → K) (z : Fin m → K)
    (b b' : Basis (Fin d) K (Derivation ℚ K K)) (J : Fin d → Fin p) :
    (Matrix.of fun i t => ∑ l, V (J i) l * b' t (z l)).det =
      (Matrix.of fun i t => ∑ l, V (J i) l * b t (z l)).det * (b.toMatrix b').det := by
  rw [← Matrix.det_mul]
  congr 1
  ext i t
  have h : ∀ x, b' t x = ∑ u, b.toMatrix b' u t * b u x := by
    intro x
    conv_lhs => rw [← b.sum_toMatrix_smul_self b' t]
    rw [jacobian_criterion_and_field_adjoin_construction.sum_derivations_apply_pointwise_growth_derivations_and_transcendence]
    simp [smul_eq_mul]
  simp only [Matrix.of_apply, Matrix.mul_apply, h, Finset.mul_sum, Finset.sum_mul]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun l _ => by ring

private theorem transition_matrix_det_nonzero {K M : Type} [Field K] [AddCommGroup M] [Module K M] {d : ℕ}
    (b b' : Basis (Fin d) K M) : (b.toMatrix b').det ≠ 0 := by
  have h := congrArg Matrix.det (b.toMatrix_mul_toMatrix_flip b')
  rw [Matrix.det_mul, Matrix.det_one] at h
  exact left_ne_zero_of_mul_eq_one h

theorem schanuel_main_existence (S : number_field_setup) (g : ℕ) (θ : S.k) (hθ : IntermediateField.adjoin ℚ {θ} = ⊤)
    (C : Type) [Field C] [CharZero C] [Algebra S.k C] [Algebra S.E C] [IsScalarTower S.k S.E C] (N p : ℕ)
    (n : Fin N → ℕ) (o : Fin N → Fin (S.r + 1)) (y : Fin N × Fin (S.r + 1) → C) (lam : Fin p × Fin S.ω.g → S.E)
    (w : Derivation S.E C C → Fin p → C)
    (hy : ∀ j, 0 < n j ∧ n j ≤ g ∧ S.ω.base_point_condition (o j) (fun l => y (j, l)) ∧ ∀ (D : Derivation S.E C C) i,
      ∑ b, lam (i, b) • S.ω.gen_element_of_index_schanuel_main_existence b (o j) (fun l => y (j, l)) D = n j • w D i)
    (h_threshold_2 : ∀ D, determinant_height_bound w D → D = 0)
    (T₀ : Finset (Option ((Fin p × Fin S.ω.g) ⊕ (Fin N × Fin (S.r + 1))))) (kernel_nonzero : T₀.Nonempty)
    (hind : AlgebraicIndependent ℚ fun t : T₀ => combined_field_map θ lam y t)
    (halg : ∀ i, IsAlgebraic (IntermediateField.adjoin ℚ (Set.range fun t : T₀ => combined_field_map θ lam y t))
      (combined_field_map θ lam y i)) {d : ℕ}
    (shift_deriv : Basis (Fin d) (gen (combined_field_map θ lam y)) (Derivation ℚ (gen (combined_field_map θ lam y)) (gen (combined_field_map θ lam y))))
    (j₀ : Fin N) :
    ∃ J : Fin (d + 1) → Fin d → Fin p, reindexed_matrix_det S θ lam y hθ n o j₀ shift_deriv (J 0) ≠ 0 ∧
      AlgebraicIndependent ℚ fun s : Fin d =>
        reindexed_matrix_det S θ lam y hθ n o j₀ shift_deriv (J s.succ) / reindexed_matrix_det S θ lam y hθ n o j₀ shift_deriv (J 0) := by
  classical
  haveI : Algebra.IsAlgebraic S.k S.E := IsAlgClosure.isAlgebraic
  haveI : CharZero S.E := charZero_of_injective_algebraMap (algebraMap S.k S.E).injective
  haveI : Algebra.IsAlgebraic ℚ S.E := Algebra.IsAlgebraic.trans ℚ S.k S.E
  have hE : ∀ e : S.E, IsAlgebraic ℚ (algebraMap S.E C e) := fun e =>
    (Algebra.IsAlgebraic.isAlgebraic e).algebraMap
  let V : Fin p → Fin (S.r + 1) → gen (combined_field_map θ lam y) := coeff S θ lam y hθ n o j₀
  let z : Fin (S.r + 1) → gen (combined_field_map θ lam y) := evaluation_2 S θ lam y j₀
  have quadratic_form_real_part_nonnegativity : (n j₀ : C) ≠ 0 := Nat.cast_ne_zero.2 (hy j₀).1.ne'
  have hz_2 : ∀ D : Derivation S.E C C, w D = fun i => ∑ l, (V i l : C) * D (z l : C) := by
    intro D
    funext i
    have h := (hy j₀).2.2.2 D i
    rw [nsmul_eq_mul] at h
    have h2 : w D i = (n j₀ : C)⁻¹ * ∑ b, lam (i, b) • S.ω.gen_element_of_index_schanuel_main_existence b (o j₀) (fun l => y (j₀, l)) D := by
      rw [h, inv_mul_cancel_left₀ quadratic_form_real_part_nonnegativity]
    rw [h2]
    simp only [gluing_data_structure_derivation_height_main.gen_element_of_index_schanuel_main_existence, Algebra.smul_def, Finset.mul_sum, V, z, coeff, auxiliary_element, evaluation_2, Finset.sum_mul]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun l _ => Finset.sum_congr rfl fun a _ => by ring
  have nonvanishing_persists_on_closed_ball_valuation_transfer_conjugat : ∀ (D D' : Derivation S.E C C) i, D (w D' i) - D' (w D i) = w ⁅D, D'⁆ i := by
    intro D D' i
    have frame_derivative_formula : ∀ X : Derivation S.E C C,
        (n j₀ : C) * w X i = ∑ b, lam (i, b) • S.ω.gen_element_of_index_schanuel_main_existence b (o j₀) (fun l => y (j₀, l)) X := fun X => by
      rw [← nsmul_eq_mul]; exact ((hy j₀).2.2.2 X i).symm
    have hc : ∀ b, D (S.ω.gen_element_of_index_schanuel_main_existence b (o j₀) (fun l => y (j₀, l)) D') - D' (S.ω.gen_element_of_index_schanuel_main_existence b (o j₀) (fun l => y (j₀, l)) D) =
        S.ω.gen_element_of_index_schanuel_main_existence b (o j₀) (fun l => y (j₀, l)) (⁅D, D'⁆ : Derivation S.E C C) := by
      intro b
      have h_sum_elim_eq_2 : (⇑(⁅D.restrictScalars S.k, D'.restrictScalars S.k⁆ : Derivation S.k C C) : C → C) = ⇑(⁅D, D'⁆ : Derivation S.E C C) :=
        funext fun a => by simp [Derivation.commutator_apply]
      have h := S.closed C (o j₀) (fun l => y (j₀, l)) (hy j₀).2.2.1 b (D.restrictScalars S.k)
        (D'.restrictScalars S.k)
      rw [h_sum_elim_eq_2] at h
      exact h
    have hmul : ∀ (X : Derivation S.E C C) (c : C), X ((n j₀ : C) * c) = (n j₀ : C) * X c := fun X c => by
      simp [Derivation.leibniz, Derivation.map_natCast, smul_eq_mul]
    refine mul_left_cancel₀ quadratic_form_real_part_nonnegativity ?_
    rw [mul_sub, ← hmul, ← hmul, frame_derivative_formula, frame_derivative_formula, frame_derivative_formula, map_sum, map_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun b _ => ?_
    rw [Derivation.map_smul, Derivation.map_smul, ← smul_sub, hc]
  have h_smooth_nonneg : ∀ D, w D = 0 → determinant_height_bound w D := fun D hD u => ⟨⁅D, u⁆, funext fun i => by
    have h := nonvanishing_persists_on_closed_ball_valuation_transfer_conjugat D u i
    rw [hD] at h
    simpa using h⟩
  have hinj : ∀ D : Derivation S.E C C, (fun i => ∑ l, (V i l : C) * D (z l : C)) = 0 → D = 0 :=
    fun D h => h_threshold_2 D (h_smooth_nonneg D (by rw [hz_2]; exact h))
  have derivation_height_bound : ∀ D, determinant_height_bound (fun (D : Derivation S.E C C) i => ∑ l, (V i l : C) * D (z l : C)) D → D = 0 :=
    fun D h => h_threshold_2 D (by rw [funext hz_2]; exact h)
  have h_exists_derivation : ∃ D : Derivation S.E C C, D ≠ 0 := by
    obtain ⟨t₀, ht₀⟩ := kernel_nonzero
    let x : gen (combined_field_map θ lam y) := ⟨combined_field_map θ lam y t₀, IntermediateField.subset_adjoin _ _ ⟨t₀, rfl⟩⟩
    have pred_trace : Transcendental ℚ (combined_field_map θ lam y t₀) := hind.transcendental ⟨t₀, ht₀⟩
    obtain ⟨δ, hδ⟩ : ∃ δ : Derivation ℚ (gen (combined_field_map θ lam y)) (gen (combined_field_map θ lam y)), δ x ≠ 0 := by
      by_contra h
      push_neg at h
      have h1 : IsAlgebraic (⊥ : IntermediateField ℚ (gen (combined_field_map θ lam y))) x :=
        derivations_and_power_series_independence.algebraic_from_derivations ⊥ fun D _ => h D
      haveI : Algebra.IsAlgebraic ℚ (⊥ : IntermediateField ℚ (gen (combined_field_map θ lam y))) :=
        Algebra.IsAlgebraic.of_finite ℚ _
      exact pred_trace ((h1.restrictScalars ℚ).algHom (gen (combined_field_map θ lam y)).val)
    obtain ⟨Δ, hΔ⟩ := jacobian_criterion_and_field_adjoin_construction.lift_derivation_to_base (gen (combined_field_map θ lam y)) hE δ
    refine ⟨Δ, fun h0 => hδ (Subtype.ext ?_)⟩
    have h := hΔ x
    rw [h0] at h
    simpa using h.symm
  have hfg : ∃ (m : ℕ) (ξ : Fin m → gen (combined_field_map θ lam y)), IntermediateField.adjoin ℚ (Set.range ξ) = ⊤ :=
    ⟨_, _, adjoin_subtype_cons_one_eq_top (combined_field_map θ lam y)⟩
  obtain ⟨h_t0_bound, hn_second_component, h_triple_2⟩ :=
    jacobian_criterion_and_field_adjoin_construction.transfer_nonvanishing_derivations (gen (combined_field_map θ lam y)) hfg hE V z h_exists_derivation hinj derivation_height_bound
  have hK : (⊤ : IntermediateField ℚ (gen (combined_field_map θ lam y))).FG :=
    ⟨Finset.univ.image (pad_with_one (combined_field_map θ lam y)), by simpa using adjoin_subtype_cons_one_eq_top (combined_field_map θ lam y)⟩
  obtain ⟨d', interpolation_valuation_bound, J, -, j_squared_eq_neg_one, h_indep_subset_2⟩ := jacobian_criterion_and_field_adjoin_construction.jacobian_criterion_algebraic_independence_jacobian_criterion_and_field_adjoin_construction hK V z h_t0_bound hn_second_component h_triple_2
  have hd : d' = d := by
    have h1 := Module.finrank_eq_card_basis shift_deriv
    have h2 := Module.finrank_eq_card_basis interpolation_valuation_bound
    simp only [Fintype.card_fin] at h1 h2
    omega
  subst hd
  have hP := transition_matrix_det_nonzero shift_deriv interpolation_valuation_bound
  have hm : ∀ s, (Matrix.of fun i t => ∑ l, V (J s i) l * interpolation_valuation_bound t (z l)).det =
      reindexed_matrix_det S θ lam y hθ n o j₀ shift_deriv (J s) * (shift_deriv.toMatrix interpolation_valuation_bound).det :=
    fun s => det_change_of_basis_derivations V z shift_deriv interpolation_valuation_bound (J s)
  refine ⟨J, fun h => j_squared_eq_neg_one (by rw [hm, h, zero_mul]), ?_⟩
  have h_sum_elim_eq_2 : (fun s : Fin _ => reindexed_matrix_det S θ lam y hθ n o j₀ shift_deriv (J s.succ) / reindexed_matrix_det S θ lam y hθ n o j₀ shift_deriv (J 0)) =
      fun s => (Matrix.of fun i t => ∑ l, V (J s.succ i) l * interpolation_valuation_bound t (z l)).det /
        (Matrix.of fun i t => ∑ l, V (J 0 i) l * interpolation_valuation_bound t (z l)).det := by
    funext s
    rw [hm, hm, mul_div_mul_right _ _ hP]
  rw [h_sum_elim_eq_2]
  exact h_indep_subset_2

end valuation_height_bounds_3.derivation_height_main.schanuel_main_existence_2
