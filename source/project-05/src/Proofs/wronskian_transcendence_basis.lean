module
public import Proofs.geometric_height_statements
public import Proofs.vandermonde_derivation_ratio
public import Proofs.integral_derivation_valuation
public import Proofs.transcendence_basis_eval

@[expose] public section

noncomputable section
namespace bounded_height_framework.distance_completeness.geometric_height_bound_statements.transcendence_degree_wronskian_bounds
open diophantine_approximation_height_bounds bounded_height_framework.V bounded_height_framework.V.algebraic_independence_bounding

def derivation_wronskian_matrix_transcendence_degree_wronskian_bounds {K L : Type} [Field K] [Field L] [CharZero L] [Algebra K L] {n : ℕ}
    (F : Fin n → Derivation ℚ L L) (w : Fin n → K) : Matrix (Fin n) (Fin n) L :=
  Matrix.of fun a j => F j (algebraMap K L (w a)) / algebraMap K L (w a)

theorem derivation_chain_rule_transcendence_degree_wronskian_bounds (ext : derivation_logarithmic_matrix.derivation_uniqueness_from_basis_derivation_logarithmic_matrix_3) {g : ℕ} {P : Pair}
    {T : Fin P.n → Fin (P.M + 1)} (hP : pair_good_condition g P T) (hT : height_bound_implication_chain.pair_orthogonality_condition P T) {L : Type} [Field L]
    [CharZero L] [Algebra P.K L] (F : Derivation ℚ L L) (w : P.K) :
    F (algebraMap P.K L w) = ∑ c, F (algebraMap P.K L (P.x (T c))) * algebraMap P.K L (P.shift_deriv c w) := by
  classical
  have h_equivariant_perm := (derivation_logarithmic_matrix.wronskian_transcendence_independence.transcendence_basis_bot_iff _).2 (composed_map_is_transcendence_basis hP)
  let d₁ : Fin P.n → Derivation ℚ P.K L := fun c => (Algebra.linearMap P.K L).compDer (P.shift_deriv c)
  have hd₁ : ∀ c v, d₁ c v = algebraMap P.K L (P.shift_deriv c v) := fun _ _ => rfl
  let d : Derivation ℚ P.K L :=
    F.compAlgebraMap P.K - ∑ c, F (algebraMap P.K L (P.x (T c))) • d₁ c
  have hd : ∀ v, d v = F (algebraMap P.K L v) -
      ∑ c, F (algebraMap P.K L (P.x (T c))) * algebraMap P.K L (P.shift_deriv c v) := by
    intro v
    have hs : ∀ s : Finset (Fin P.n), (∑ c ∈ s, F (algebraMap P.K L (P.x (T c))) • d₁ c) v =
        ∑ c ∈ s, F (algebraMap P.K L (P.x (T c))) * algebraMap P.K L (P.shift_deriv c v) := by
      intro s
      induction s using Finset.induction_on with
      | empty => simp
      | insert c s hc ih => rw [Finset.sum_insert hc, Finset.sum_insert hc, Derivation.add_apply, ih,
          Derivation.smul_apply, smul_eq_mul, hd₁]
    simp only [d, Derivation.sub_apply, Derivation.compAlgebraMap_apply, hs]
  have h0 := ext P.K ⊥ L (Fin P.n) (P.x ∘ T) h_equivariant_perm d ?_ ?_
  · have := hd w
    rw [h0, Derivation.zero_apply] at this
    exact sub_eq_zero.1 this.symm
  · intro v boolean_component_weight
    obtain ⟨q, rfl⟩ := IntermediateField.mem_bot.1 boolean_component_weight
    exact Derivation.map_algebraMap _ q
  · intro b
    rw [hd, sub_eq_zero, Finset.sum_eq_single b]
    · simp [hT b b]
    · intro c _ hcb
      simp [hT b c, Ne.symm hcb]
    · intro hb
      exact absurd (Finset.mem_univ b) hb

theorem transcendence_basis_derivations_exist (dual : derivation_logarithmic_matrix.existence_dual_derivations) (ext : derivation_logarithmic_matrix.derivation_uniqueness_from_basis_derivation_logarithmic_matrix_3)
    {M ι : Type} [Field M] [CharZero M] [Fintype ι] [DecidableEq ι] (ξ : ι → M)
    (hξ : IsTranscendenceBasis ℚ ξ) :
    ∃ F : ι → Derivation ℚ M M, (∀ j k, F j (ξ k) = if j = k then ξ k else 0) ∧
      ∀ (D : Derivation ℚ M M) (z : M), D z = ∑ j, D (ξ j) / ξ j * F j z := by
  obtain ⟨diophantine_approx_class, -, h_norm_bound_7⟩ := dual M ⊥ ι ξ ((derivation_logarithmic_matrix.wronskian_transcendence_independence.transcendence_basis_bot_iff ξ).2 hξ)
  have xi_ne_zero : ∀ j, ξ j ≠ 0 := fun j => hξ.1.ne_zero j
  let F : ι → Derivation ℚ M M := fun j => ξ j • diophantine_approx_class j
  have f_eval_ortho : ∀ j k, F j (ξ k) = if j = k then ξ k else 0 := by
    intro j k
    change ξ j * diophantine_approx_class j (ξ k) = _
    rw [h_norm_bound_7]
    split_ifs with hjk
    · rw [hjk, mul_one]
    · rw [mul_zero]
  refine ⟨F, f_eval_ortho, fun D z => ?_⟩
  have hsum : D = ∑ j, (D (ξ j) / ξ j) • F j := by
    have h0 := ext M ⊥ M ι ξ ((derivation_logarithmic_matrix.wronskian_transcendence_independence.transcendence_basis_bot_iff ξ).2 hξ)
      (D - ∑ j, (D (ξ j) / ξ j) • F j) ?_ ?_
    · exact sub_eq_zero.1 h0
    · intro x hx
      obtain ⟨q, rfl⟩ := IntermediateField.mem_bot.1 hx
      exact Derivation.map_algebraMap _ q
    · intro k
      rw [Derivation.sub_apply, derivation_logarithmic_matrix.wronskian_transcendence_independence.sum_derivation_apply, sub_eq_zero]
      simp_rw [f_eval_ortho]
      rw [Finset.sum_eq_single k (fun j _ hjk => by rw [ite_eq_right_iff.2 (fun h => absurd h hjk), mul_zero])
        (fun hk => absurd (Finset.mem_univ k) hk), ite_eq_left_iff.2 (fun h => absurd rfl h),
        div_mul_cancel₀ _ (xi_ne_zero k)]
  conv_lhs => rw [hsum]
  rw [derivation_logarithmic_matrix.wronskian_transcendence_independence.sum_derivation_apply]

theorem wronskian_det_factorization (ext : derivation_logarithmic_matrix.derivation_uniqueness_from_basis_derivation_logarithmic_matrix_3) {g : ℕ} {P : Pair}
    {T : Fin P.n → Fin (P.M + 1)} (hP : pair_good_condition g P T) (hT : height_bound_implication_chain.pair_orthogonality_condition P T) {L : Type} [Field L]
    [CharZero L] [Algebra P.K L] (F : Fin P.n → Derivation ℚ L L) (w : Fin P.n → P.K) :
    (derivation_wronskian_matrix_transcendence_degree_wronskian_bounds F w).det = algebraMap P.K L (P.determinant_ratio w) *
      (∏ c, algebraMap P.K L (P.x (T c))) * (derivation_wronskian_matrix_transcendence_degree_wronskian_bounds F (P.x ∘ T)).det := by
  have h : derivation_wronskian_matrix_transcendence_degree_wronskian_bounds F w = (algebraMap P.K L).mapMatrix (derivation_valuation_main.gaussian_space_structure.pair_matrix P w) *
      Matrix.diagonal (fun c => algebraMap P.K L (P.x (T c))) * derivation_wronskian_matrix_transcendence_degree_wronskian_bounds F (P.x ∘ T) := by
    ext a j
    rw [Matrix.mul_apply]
    simp only [Matrix.mul_diagonal, derivation_wronskian_matrix_transcendence_degree_wronskian_bounds, Matrix.of_apply, RingHom.mapMatrix_apply, Matrix.map_apply,
      derivation_valuation_main.gaussian_space_structure.pair_matrix, Function.comp_apply]
    rw [derivation_chain_rule_transcendence_degree_wronskian_bounds ext hP hT (F j) (w a), Finset.sum_div]
    refine Finset.sum_congr rfl fun c _ => ?_
    have hc : algebraMap P.K L (P.x (T c)) ≠ 0 := (map_ne_zero _).2 (P.x_ne _)
    rw [map_div₀]
    field_simp
  rw [h, Matrix.det_mul, Matrix.det_mul, ← RingHom.map_det, Matrix.det_diagonal]
  rfl

theorem wronskian_det_ratio {P : Pair} (u : Fin P.n → P.K) (hu : P.determinant_ratio u ≠ 0) {L : Type}
    [Field L] [CharZero L] [Algebra P.K L] (D : Fin P.n → Derivation ℚ L L)
    (hD : ∀ l a, D l (algebraMap P.K L a) = algebraMap P.K L (derivation_valuation_main.gaussian_space_structure.pair_derivation P u l a))
    (w : Fin P.n → P.K) :
    (derivation_wronskian_matrix_transcendence_degree_wronskian_bounds D w).det = algebraMap P.K L (P.determinant_ratio w / P.determinant_ratio u) := by
  have h : derivation_wronskian_matrix_transcendence_degree_wronskian_bounds D w = (algebraMap P.K L).mapMatrix
      (Matrix.of fun l i => derivation_valuation_main.gaussian_space_structure.pair_derivation P u i (w l) / w l) := by
    ext l i
    simp [derivation_wronskian_matrix_transcendence_degree_wronskian_bounds, hD, map_div₀]
  rw [h, ← RingHom.map_det, derivation_valuation_main.gaussian_space_structure.vandermonde_det_ratio_formula P u hu w, mul_div_assoc,
    div_self hu, mul_one]

theorem wronskian_matrix_multiplication {K L : Type} [Field K] [Field L] [CharZero L] [Algebra K L] {n : ℕ}
    (F D : Fin n → Derivation ℚ L L) (ξ : Fin n → L)
    (hD : ∀ l z, D l z = ∑ k, D l (ξ k) / ξ k * F k z) (w : Fin n → K) :
    derivation_wronskian_matrix_transcendence_degree_wronskian_bounds D w = derivation_wronskian_matrix_transcendence_degree_wronskian_bounds F w * derivation_wronskian_matrix_transcendence_degree_wronskian_bounds D ξ := by
  ext a l
  simp only [derivation_wronskian_matrix_transcendence_degree_wronskian_bounds, Matrix.mul_apply, Matrix.of_apply, Algebra.algebraMap_self, RingHom.id_apply]
  rw [hD l, Finset.sum_div]
  exact Finset.sum_congr rfl fun k _ => by ring

end bounded_height_framework.distance_completeness.geometric_height_bound_statements.transcendence_degree_wronskian_bounds
