module
public import Proofs.local_galois_implications

@[expose] public section

open scoped BigOperators

noncomputable section

namespace bounded_height_framework.height_bound_implications.Loc

open Polynomial NumberField bounded_height_framework.height_bound_implications.Core

theorem algebra_map_comp_eval {γ ι L : Type} [Field L] [NumberField L] (c : γ → ℤ) (t : ι → ℚ) :
    (algebraMap ℚ L).comp (mv_eval_with_integer_and_ring_vars c t) = mv_eval_with_integer_and_ring_vars c fun l => (t l : L) := by
  refine MvPolynomial.ringHom_ext (fun r => by simp [mv_eval_with_integer_and_ring_vars]) fun i => ?_
  cases i <;> simp [mv_eval_with_integer_and_ring_vars, eq_ratCast]

theorem rename_comp_evaluation_eq {γ σ ν ζ φ S : Type} [CommRing S] {δ : ℕ} (c : γ → ℤ)
    (x : σ ⊕ local_state_type ν ζ φ δ → S) :
    (mv_eval_with_integer_and_ring_vars c x).comp (MvPolynomial.rename (R := ℤ) (Sum.map id (sum_map_inl_x (ζ := ζ) (φ := φ) (δ := δ)))).toRingHom =
      mv_eval_with_integer_and_ring_vars c (x ∘ sum_map_inl_x) := by
  refine MvPolynomial.ringHom_ext (fun r => by simp [mv_eval_with_integer_and_ring_vars]) fun i => ?_
  cases i <;> simp [mv_eval_with_integer_and_ring_vars, sum_map_inl_x]

theorem eval_as_coefficient_sum {R S : Type} [CommSemiring R] [CommSemiring S] (f : R →+* S) {p : R[X]} {n : ℕ}
    (hp : p.degree < n) (x : S) : p.eval₂ f x = ∑ k : Fin n, f (p.coeff k) * x ^ (k : ℕ) := by
  by_cases h0 : p = 0
  · simp [h0]
  · rw [eval₂_eq_sum_range' f ((natDegree_lt_iff_degree_lt h0).2 hp) x,
      Fin.sum_univ_eq_sum_range (fun k => f (p.coeff k) * x ^ k) n]

def local_coefficient_map {ζ : Type} {δ : ℕ} (θ e' : ζ → ℚ[X]) (e : ℚ[X]) (vp β : ℚ) : local_index_type ζ δ → ℚ
  | .inl (i, j, k) => if j = 0 then (θ i).coeff k else (e' i).coeff k
  | .inr (.inl k) => e.coeff k
  | .inr (.inr j) => if j = 0 then vp else β

structure local_equivalence {B B' R η ζ : Type} [CommRing B] [CommRing B'] [CommRing R] (𝒞 : local_data_structure_local_embedding_approximation_2 B η ζ) (χ : B →+* R)
    (𝒞' : local_data_structure_local_embedding_approximation_2 B' η ζ) (χ' : B' →+* R) : Prop where
  D : χ 𝒞.D = χ' 𝒞'.D
  vp : χ 𝒞.vp = χ' 𝒞'.vp
  β : χ 𝒞.β = χ' 𝒞'.β
  W : 𝒞.W.map χ = 𝒞'.W.map χ'
  substitution_preserves_property : ∀ i, (𝒞.substitution_preserves_property i).map χ = (𝒞'.substitution_preserves_property i).map χ'
  be : ∀ x, 𝒞.be.eval₂ χ x = 𝒞'.be.eval₂ χ' x
  e : ∀ x, 𝒞.e.eval₂ χ x = 𝒞'.e.eval₂ χ' x
  y : ∀ j x, (𝒞.y j).eval₂ χ x = (𝒞'.y j).eval₂ χ' x
  sc_nnreal : ∀ i x, (𝒞.sc_nnreal i).eval₂ χ x = (𝒞'.sc_nnreal i).eval₂ χ' x
  off_diagonal_block : ∀ i x, (𝒞.off_diagonal_block i).eval₂ χ x = (𝒞'.off_diagonal_block i).eval₂ χ' x
  θ : ∀ i x, (𝒞.θ i).eval₂ χ x = (𝒞'.θ i).eval₂ χ' x
  e' : ∀ i x, (𝒞.e' i).eval₂ χ x = (𝒞'.e' i).eval₂ χ' x

section Agree

variable {B B' R η ζ A : Type} {E : ζ → Type} [CommRing B] [CommRing B'] [CommRing R] [Fintype A]
  [∀ i, Fintype (E i)] {𝒞 : local_data_structure_local_embedding_approximation_2 B η ζ} {χ : B →+* R} {𝒞' : local_data_structure_local_embedding_approximation_2 B' η ζ} {χ' : B' →+* R}

def local_equivalence.transfer_solution (h : local_equivalence 𝒞 χ 𝒞' χ') (S : 𝒞'.specialization_data_local_embedding_approximation χ' A E) : 𝒞.specialization_data_local_embedding_approximation χ A E where
  Θ := S.Θ
  ρ := S.ρ
  s := S.s
  inj := S.inj
  transfer_solution := ⟨h.W.trans S.transfer_solution.1, fun i => (h.substitution_preserves_property i).trans (S.transfer_solution.2 i)⟩
  sc_nnreal := fun i a => (h.sc_nnreal i _).trans (S.sc_nnreal i a)

theorem local_equivalence.transfer_solution_predicate (h : local_equivalence 𝒞 χ 𝒞' χ') (S : 𝒞'.specialization_data_local_embedding_approximation χ' A E) (T : local_data_structure_local_embedding_approximation_3 R η ζ A E) :
    (h.transfer_solution S).tendsto_cubic_bound T ↔ S.tendsto_cubic_bound T := by
  simp only [local_data_structure_local_embedding_approximation_2.specialization_data_local_embedding_approximation.tendsto_cubic_bound, local_equivalence.transfer_solution, h.D, h.vp, h.β, h.be, h.e, h.y, h.θ, h.e', h.off_diagonal_block]

theorem local_equivalence.transfer_solution_bound (h : local_equivalence 𝒞 χ 𝒞' χ') (S : 𝒞'.specialization_data_local_embedding_approximation χ' A E) (k₂ : ℕ) :
    (h.transfer_solution S).span_relation_weighted_sum_generators k₂ ↔ S.span_relation_weighted_sum_generators k₂ := by
  simp only [local_data_structure_local_embedding_approximation_2.specialization_data_local_embedding_approximation.span_relation_weighted_sum_generators, local_equivalence.transfer_solution, h.D, h.vp, h.β, h.e, h.θ, h.e']

end Agree

theorem eval_map_algebra_map_eq {γ ι L : Type} [Field L] [NumberField L] (c : γ → ℤ) (t : ι → ℚ)
    (P : (MvPolynomial (γ ⊕ ι) ℤ)[X]) (x : L) :
    (P.map (mv_eval_with_integer_and_ring_vars c t)).eval₂ (algebraMap ℚ L) x = P.eval₂ (mv_eval_with_integer_and_ring_vars c fun l => (t l : L)) x := by
  rw [eval₂_map, algebra_map_comp_eval]

theorem eval_map_coe_commute {γ ι L : Type} [Field L] [NumberField L] (c : γ → ℤ) (t : ι → ℚ)
    (P : MvPolynomial (γ ⊕ ι) ℤ) : ((mv_eval_with_integer_and_ring_vars c t P : ℚ) : L) = mv_eval_with_integer_and_ring_vars c (fun l => (t l : L)) P := by
  rw [← algebra_map_comp_eval c t, RingHom.comp_apply, eq_ratCast]

theorem local_equivalence_from_data {γ σ ν η ζ φ L : Type} [Field L] [NumberField L] (𝒜 : polynomial_data_structure γ (σ ⊕ ν) η ζ φ)
    (δ : ℕ) (c : γ → ℤ) (t : σ ⊕ ν → ℚ) (θ e' : ζ → ℚ[X]) (e : ℚ[X]) (vp β : ℚ)
    (hθ : ∀ i, (θ i).degree < δ) (coroot_commutes_with_other_e : ∀ i, (e' i).degree < δ) (he : e.degree < δ)
    (t' : σ ⊕ local_state_type ν ζ φ δ → ℚ) (germ_weighted_count : t' ∘ sum_map_inl_x = t) (fiber_sign_card_bound : ∀ v, t' (build_triple none v) = local_coefficient_map θ e' e vp β v) :
    local_equivalence (extend_polynomial_system 𝒜 δ none) (mv_eval_with_integer_and_ring_vars c fun l => (t' l : L)) ((trivial_polynomial_system 𝒜 𝒜.inf c t).local_data_update θ e' e vp β)
      (algebraMap ℚ L) := by
  have hχ : (mv_eval_with_integer_and_ring_vars c fun l => (t' l : L)).comp
      (MvPolynomial.rename (R := ℤ) (Sum.map id (sum_map_inl_x (ζ := ζ) (φ := φ) (δ := δ)))).toRingHom =
      (algebraMap ℚ L).comp (mv_eval_with_integer_and_ring_vars c t) := by
    rw [rename_comp_evaluation_eq, algebra_map_comp_eval, ← germ_weighted_count]
    rfl
  have hV : ∀ v, (mv_eval_with_integer_and_ring_vars c fun l => (t' l : L)) (MvPolynomial.X (Sum.inr (build_triple none v))) =
      algebraMap ℚ L (local_coefficient_map θ e' e vp β v) := by
    intro v
    simp [mv_eval_with_integer_and_ring_vars, fiber_sign_card_bound, eq_ratCast]
  have hsum : ∀ (p : ℚ[X]), p.degree < δ → ∀ (V : Fin δ → local_index_type ζ δ),
      (∀ k, local_coefficient_map θ e' e vp β (V k) = p.coeff k) → ∀ x : L,
      (∑ k : Fin δ, C (MvPolynomial.X (R := ℤ) (Sum.inr (build_triple (σ := σ) (ν := ν) none (V k)) : γ ⊕ _)) *
        X ^ (k : ℕ)).eval₂ (mv_eval_with_integer_and_ring_vars c fun l => (t' l : L)) x = p.eval₂ (algebraMap ℚ L) x := by
    intro p hp V h_pullback_eq x
    rw [eval_as_coefficient_sum _ hp x, eval₂_finset_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [eval₂_mul, eval₂_C, eval₂_X_pow, hV, h_pullback_eq]
  simp only [extend_polynomial_system, trivial_polynomial_system, local_data_structure_local_embedding_approximation_2.local_data_update, Option.getD_none]
  refine ⟨RingHom.congr_fun hχ 𝒜.D, by simpa [local_coefficient_map] using hV (.inr (.inr 0)),
    by simpa [local_coefficient_map] using hV (.inr (.inr 1)), ?_, fun i => ?_, fun x => ?_, fun x => ?_, fun j x => ?_,
    fun i x => ?_, fun i x => ?_, fun i x => ?_, fun i x => ?_⟩
  · rw [Polynomial.map_map, Polynomial.map_map, hχ]
  · rw [Polynomial.map_map, Polynomial.map_map, hχ]
  · rw [eval₂_map, eval₂_map, hχ]
  · exact hsum e he (fun k => .inr (.inl k)) (fun k => by simp [local_coefficient_map]) x
  · rw [eval₂_map, eval₂_map, hχ]
  · rw [eval₂_map, eval₂_map, hχ]
  · rw [eval₂_map, eval₂_map, hχ]
  · exact hsum (θ i) (hθ i) (fun k => .inl (i, 0, k)) (fun k => by simp [local_coefficient_map]) x
  · exact hsum (e' i) (coroot_commutes_with_other_e i) (fun k => .inl (i, 1, k)) (fun k => by simp [local_coefficient_map]) x

theorem loc_prop_g_holds_local_embedding_approximation : loc_prop_g := by
  intro h_intro_89 limit_of_frobenius_twists γ σ ν η ζ φ _ _ _ _ _ 𝒜 δ k k₁ k₂ M N D' b hk₂ h_degree_bound_17
  obtain ⟨e_image_finset, transcendence_linear_dependence_from_unique_derivation⟩ := h_intro_89 γ σ ν η ζ φ 𝒜 δ k 𝒜.inf
  obtain ⟨cN, pow_le_house_pow⟩ := limit_of_frobenius_twists δ k₁ k₂ (Fintype.card η + Fintype.card ζ) hk₂
  refine ⟨cN * (e_image_finset + 1), ?_⟩
  intro J c t L _ _ _ ϑ τ h existence_special_eigenvector hh hy hz
  obtain ⟨A, E, _, _, _, S, a₀, _, hΘ, hA, hE, -, -, -, hτ⟩ := transcendence_linear_dependence_from_unique_derivation J c t L ϑ existence_special_eigenvector
  obtain ⟨tau_witness, rho_bound, h_tau_result⟩ := hτ τ
  have left_kernel_of_one_minus_eps : 1 ≤ J := existence_special_eigenvector.size.1
  have hD : (trivial_polynomial_system 𝒜 𝒜.inf c t).D ≠ 0 := existence_special_eigenvector.with_forms_holds.2.1
  have hxi : ∀ i, S.ρ i (S.s i a₀) = 𝒜.a2_2 c t ϑ 𝒜.inf i := by
    intro i
    rw [← S.sc_nnreal i a₀, hΘ]
    exact eval_map_algebra_map_eq c t _ ϑ
  have complex_sign_to_zmod2 : ∀ (P : (MvPolynomial (γ ⊕ (σ ⊕ ν)) ℤ)[X]) (x : L),
      aeval x (P.map (mv_eval_with_integer_and_ring_vars c t)) / (((trivial_polynomial_system 𝒜 𝒜.inf c t).D : ℚ) : L) =
        eval_mod_p c (polynomial_data_structure.scaled_base_point t L) x P / mv_eval_with_integer_and_ring_vars c (polynomial_data_structure.scaled_base_point t L) 𝒜.D := fun P x =>
    congrArg₂ (· / ·) (by rw [aeval_def]; exact eval_map_algebra_map_eq c t P x) (eval_map_coe_commute c t 𝒜.D)
  have y_coord : ∀ j, ‖τ (aeval (S.Θ a₀) ((trivial_polynomial_system 𝒜 𝒜.inf c t).y j) / (((trivial_polynomial_system 𝒜 𝒜.inf c t).D : ℚ) : L))‖ ≤
      Real.exp h := fun j => by
    rw [hΘ]; exact (congrArg (fun z => ‖τ z‖) (complex_sign_to_zmod2 _ ϑ)).le.trans (hy j)
  have one_point_measure_def : ∀ i, ‖τ (aeval (S.ρ i (S.s i a₀)) ((trivial_polynomial_system 𝒜 𝒜.inf c t).off_diagonal_block i) /
      (((trivial_polynomial_system 𝒜 𝒜.inf c t).D : ℚ) : L))‖ ≤ Real.exp h := fun i => by
    rw [hxi i]; exact (congrArg (fun z => ‖τ z‖) (complex_sign_to_zmod2 _ _)).le.trans (hz i)
  have hbe : aeval (S.Θ a₀) (trivial_polynomial_system 𝒜 𝒜.inf c t).be / (((trivial_polynomial_system 𝒜 𝒜.inf c t).D : ℚ) : L) =
      𝒜.evaluate_be_over_D c t ϑ 𝒜.inf := by
    rw [hΘ]; exact complex_sign_to_zmod2 _ ϑ
  obtain ⟨θ, e', e, vp, β, h_2, symplectic_faithful, h_intro_4, hβ⟩ :=
    pow_le_house_pow L η ζ A E (trivial_polynomial_system 𝒜 𝒜.inf c t) S a₀ τ (e_image_finset * J) h hA hE le_rfl hD
      (mul_nonneg (Nat.cast_nonneg _) (by linarith)) hh tau_witness rho_bound h_tau_result y_coord one_point_measure_def
  have total_coeff_degree : ∀ p ∈ Set.range θ ∪ Set.range e' ∪ {e}, p.degree < δ := fun p hp => (h_2.1 p hp).1
  have key : (cN : ℝ) * (e_image_finset * J + 1) ≤ ((cN * (e_image_finset + 1) : ℕ) : ℝ) * J := by
    push_cast
    nlinarith [(Nat.cast_nonneg cN : (0 : ℝ) ≤ cN), (Nat.cast_nonneg e_image_finset : (0 : ℝ) ≤ e_image_finset)]
  have beta_ne_zero_2 : β ≠ 0 := fun h0 => symplectic_faithful.2.2.1 (by
    change algebraMap ℚ L β = 0
    rw [h0, map_zero])
  refine ⟨local_coefficient_map θ e' e vp β, fun v => ?_, by simpa [local_coefficient_map] using beta_ne_zero_2, ?_, fun t' germ_weighted_count fiber_sign_card_bound => ?_⟩
  · rcases v with ⟨i, j, l⟩ | l | j
    · simp only [local_coefficient_map]
      split_ifs
      · exact ((h_2.1 (θ i) (by simp)).2 l).trans key
      · exact ((h_2.1 (e' i) (by simp)).2 l).trans key
    · exact ((h_2.1 e (by simp)).2 l).trans key
    · simp only [local_coefficient_map]
      split_ifs
      · exact h_2.2.1.trans key
      · exact h_2.2.2.trans key
  · have : |(β : ℝ)| ≤ 2 * ‖τ (𝒜.evaluate_be_over_D c t ϑ 𝒜.inf)‖ := by rw [← hbe]; exact hβ
    simpa [local_coefficient_map] using this
  · have h_sum_le_tower := local_equivalence_from_data (L := L) 𝒜 δ c t θ e' e vp β
      (fun i => total_coeff_degree _ (by simp)) (fun i => total_coeff_degree _ (by simp)) (total_coeff_degree _ (by simp)) t' germ_weighted_count fiber_sign_card_bound
    obtain ⟨-, hCS⟩ := h_degree_bound_17 L (mv_eval_with_integer_and_ring_vars c fun l => (t' l : L))
    obtain ⟨unit_witness, hunit⟩ := hCS A E (h_sum_le_tower.transfer_solution (S.local_data_update θ e' e vp β))
    have mv_eval_ne_zero : mv_eval_with_integer_and_ring_vars c (fun l => (t' l : L)) D' ≠ 0 := unit_witness ((h_sum_le_tower.transfer_solution_bound _ k₂).2 symplectic_faithful)
    refine ⟨fun h0 => mv_eval_ne_zero (by rw [← eval_map_coe_commute, h0, Rat.cast_zero]), fun a => ?_⟩
    obtain ⟨T, r, h_good_regime, h_theta_param, hr, hrange⟩ := hunit (isUnit_iff_ne_zero.2 mv_eval_ne_zero)
    have two_r_t_eq_rho : r a ∈ T.triple_from_pair := hrange ▸ Set.mem_range_self a
    have hb := h_intro_4 T ((h_sum_le_tower.transfer_solution_predicate _ T).1 h_good_regime) h_theta_param (r a) two_r_t_eq_rho
    have hra : ((mv_eval_with_integer_and_ring_vars c t' (b a) / mv_eval_with_integer_and_ring_vars c t' D' ^ N : ℚ) : L) = r a := by
      rw [Rat.cast_div, Rat.cast_pow, eval_map_coe_commute, eval_map_coe_commute, ← hr a]
      exact mul_div_cancel_left₀ _ (pow_ne_zero _ mv_eval_ne_zero)
    have hnorm : ∀ x : ℚ, ‖τ (x : L)‖ = |(x : ℝ)| := fun x => by
      rw [map_ratCast, ← Complex.ofReal_ratCast, Complex.norm_real, Real.norm_eq_abs]
    rw [← hnorm, hra]
    refine hb.trans (Real.exp_le_exp.2 (mul_le_mul_of_nonneg_right ?_ (by linarith)))
    push_cast
    nlinarith [(Nat.cast_nonneg cN : (0 : ℝ) ≤ cN), (Nat.cast_nonneg e_image_finset : (0 : ℝ) ≤ e_image_finset)]

end bounded_height_framework.height_bound_implications.Loc
