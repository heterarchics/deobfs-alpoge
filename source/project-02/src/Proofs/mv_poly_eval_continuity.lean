import Proofs.hypothesis_chain_props

noncomputable section

open Set Topology Polynomial

namespace bounded_height_framework.height_bound_conjectures_2.adelic_structure

open bounded_height_framework.main_multivariable_approximation (lifting_data_valuation_ring_axioms abelian_data complex_analytic_data_condition eval_poly_at_point_lift_preservation_main_theorems ring_hom_from_pq map_polynomial_to_complex)

variable {k K : Type} [Field k] [Field K] [Algebra k K] {n : ℕ}

private def eval_chart_hom (ξ : Fin n → K) (t : K) : Polynomial (MvPolynomial (Fin n) k) →+* K :=
  eval₂RingHom (MvPolynomial.aeval ξ : MvPolynomial (Fin n) k →ₐ[k] K).toRingHom t

private lemma eval_two_eq_aeval_two (ξ : Fin n → K) (t : K) (S : Polynomial (MvPolynomial (Fin n) k)) :
    eval_poly_at_point_lift_preservation_main_theorems ξ t S = eval_chart_hom ξ t S := rfl

private lemma eval_const_eq_aeval (ξ : Fin n → K) (t : K) (c : MvPolynomial (Fin n) k) :
    eval_chart_hom ξ t (C c) = MvPolynomial.aeval ξ c := by
  simp [eval_chart_hom]

variable [Algebra k ℂ]

private def eval_pair_ring_hom (p : lifting_data_valuation_ring_axioms n × ℂ) : Polynomial (MvPolynomial (Fin n) k) →+* ℂ :=
  eval₂RingHom (MvPolynomial.aeval p.1 : MvPolynomial (Fin n) k →ₐ[k] ℂ).toRingHom p.2

private lemma eval_pair_const_eq_eval_map (p : lifting_data_valuation_ring_axioms n × ℂ) (c : MvPolynomial (Fin n) k) :
    eval_pair_ring_hom p (C c) = MvPolynomial.eval p.1 (MvPolynomial.map (algebraMap k ℂ) c) := by
  simp [eval_pair_ring_hom, MvPolynomial.eval_map, MvPolynomial.aeval_def]

private lemma eval_transform_eq_eval_pair (S : Polynomial (MvPolynomial (Fin n) k)) (p : lifting_data_valuation_ring_axioms n × ℂ) :
    ring_hom_from_pq (map_polynomial_to_complex S) p = eval_pair_ring_hom p S := by
  simp only [ring_hom_from_pq, map_polynomial_to_complex, eval_pair_ring_hom, coe_eval₂RingHom, eval₂_map]
  refine congrArg (fun f => eval₂ f p.2 S) (RingHom.ext fun c => ?_)
  simp [MvPolynomial.eval_map, MvPolynomial.aeval_def]

private lemma eval_complex_continuous (T : Polynomial (MvPolynomial (Fin n) ℂ)) : Continuous (ring_hom_from_pq T) := by
  unfold ring_hom_from_pq
  simp only [eval₂_eq_sum_range]
  exact continuous_finsetSum _ fun i _ =>
    ((MvPolynomial.continuous_eval _).comp continuous_fst).mul (continuous_snd.pow i)

private lemma eval_base_continuous (S : Polynomial (MvPolynomial (Fin n) k)) :
    Continuous fun p : lifting_data_valuation_ring_axioms n × ℂ => eval_pair_ring_hom p S := by
  exact (eval_complex_continuous (map_polynomial_to_complex S)).congr fun p => eval_transform_eq_eval_pair S p

section Points

variable {R : Subalgebra k K}

private def complex_points_of_subalgebra.phi_to_alg_hom (φ : complex_points_of_subalgebra R) : R →ₐ[k] ℂ := φ

private lemma complex_points_of_subalgebra.val_agrees_with_phi_height_bound_roth_theorem_2 (φ : complex_points_of_subalgebra R) {s : K} (h : s ∈ R) : φ.val s = φ.phi_to_alg_hom ⟨s, h⟩ := by
  simp only [complex_points_of_subalgebra.val, h, ↓reduceDIte]
  rfl

private lemma complex_points_of_subalgebra.phi_val_off_mem (φ : complex_points_of_subalgebra R) {s : K} (h : s ∉ R) : φ.val s = 0 := by
  simp only [complex_points_of_subalgebra.val, h, ↓reduceDIte]

private lemma complex_points_of_subalgebra.val_add_height_bound_valuation_framework (φ : complex_points_of_subalgebra R) {s s' : K} (hs : s ∈ R) (hs' : s' ∈ R) :
    φ.val (s + s') = φ.val s + φ.val s' := by
  rw [φ.val_agrees_with_phi_height_bound_roth_theorem_2 hs, φ.val_agrees_with_phi_height_bound_roth_theorem_2 hs', φ.val_agrees_with_phi_height_bound_roth_theorem_2 (add_mem hs hs'), ← map_add]
  rfl

private lemma complex_points_of_subalgebra.valuation_val_mul (φ : complex_points_of_subalgebra R) {s s' : K} (hs : s ∈ R) (hs' : s' ∈ R) :
    φ.val (s * s') = φ.val s * φ.val s' := by
  rw [φ.val_agrees_with_phi_height_bound_roth_theorem_2 hs, φ.val_agrees_with_phi_height_bound_roth_theorem_2 hs', φ.val_agrees_with_phi_height_bound_roth_theorem_2 (mul_mem hs hs'), ← map_mul]
  rfl

private lemma complex_points_of_subalgebra.ring_hom_preserves_pow_discriminant_height_main (φ : complex_points_of_subalgebra R) {s : K} (hs : s ∈ R) (m : ℕ) : φ.val (s ^ m) = φ.val s ^ m := by
  rw [φ.val_agrees_with_phi_height_bound_roth_theorem_2 hs, φ.val_agrees_with_phi_height_bound_roth_theorem_2 (pow_mem hs m), ← map_pow]
  rfl

private lemma complex_points_of_subalgebra.phi_val_algebra_map (φ : complex_points_of_subalgebra R) (c : k) : φ.val (algebraMap k K c) = algebraMap k ℂ c := by
  rw [φ.val_agrees_with_phi_height_bound_roth_theorem_2 (R.algebraMap_mem c), ← φ.phi_to_alg_hom.commutes c]
  rfl

private lemma complex_points_of_subalgebra.ring_hom_preserves_one_discriminant_height_main (φ : complex_points_of_subalgebra R) : φ.val (1 : K) = 1 := by
  simpa using φ.phi_val_algebra_map 1

private lemma complex_points_of_subalgebra.valuation_zero_at_zero_valuation_residue_field_approximation (φ : complex_points_of_subalgebra R) : φ.val (0 : K) = 0 := by
  simpa using φ.phi_val_algebra_map 0

omit [Algebra k ℂ] in
private lemma aeval_fin_bot_in_adjoin {ξ : Fin n → K} (hξ : ∀ i, ξ i ∈ R) (c : MvPolynomial (Fin n) k) :
    MvPolynomial.aeval ξ c ∈ R := by
  have h : MvPolynomial.aeval ξ c ∈ Algebra.adjoin k (range ξ) := by
    rw [Algebra.adjoin_range_eq_range_aeval]
    exact ⟨c, rfl⟩
  exact Algebra.adjoin_le (range_subset_iff.2 hξ) h

private lemma complex_points_of_subalgebra.valuation_commutes_with_aeval_algebraic_independence_derivations_2 (φ : complex_points_of_subalgebra R) {ξ : Fin n → K} (hξ : ∀ i, ξ i ∈ R) (c : MvPolynomial (Fin n) k) :
    φ.val (MvPolynomial.aeval ξ c) = MvPolynomial.aeval (φ.evaluate_tag ξ) c := by
  induction c using MvPolynomial.induction_on with
  | C a => simpa using φ.phi_val_algebra_map a
  | add p q hp hq => rw [map_add, φ.val_add_height_bound_valuation_framework (aeval_fin_bot_in_adjoin hξ p) (aeval_fin_bot_in_adjoin hξ q), hp, hq, map_add]
  | mul_X p i hp =>
    rw [map_mul, φ.valuation_val_mul (aeval_fin_bot_in_adjoin hξ p) (aeval_fin_bot_in_adjoin hξ _), hp, map_mul, MvPolynomial.aeval_X,
      MvPolynomial.aeval_X]
    rfl

omit [Algebra k ℂ] in
private lemma eval2_mem_localization {ξ : Fin n → K} {t : K} (hξ : ∀ i, ξ i ∈ R) (ht : t ∈ R)
    (S : Polynomial (MvPolynomial (Fin n) k)) : eval_chart_hom ξ t S ∈ R := by
  induction S using Polynomial.induction_on' with
  | add p q hp hq => rw [map_add]; exact add_mem hp hq
  | monomial m a =>
    simp only [eval_chart_hom, coe_eval₂RingHom, eval₂_monomial, AlgHom.toRingHom_eq_coe, RingHom.coe_coe]
    exact mul_mem (aeval_fin_bot_in_adjoin hξ a) (pow_mem ht m)

private lemma complex_points_of_subalgebra.ring_hom_commutes_eval2 (φ : complex_points_of_subalgebra R) {ξ : Fin n → K} {t : K} (hξ : ∀ i, ξ i ∈ R) (ht : t ∈ R)
    (S : Polynomial (MvPolynomial (Fin n) k)) : φ.val (eval_chart_hom ξ t S) = eval_pair_ring_hom (φ.evaluate_tag ξ, φ.val t) S := by
  induction S using Polynomial.induction_on' with
  | add p q hp hq => rw [map_add, φ.val_add_height_bound_valuation_framework (eval2_mem_localization hξ ht p) (eval2_mem_localization hξ ht q), hp, hq, map_add]
  | monomial m a =>
    simp only [eval_chart_hom, eval_pair_ring_hom, coe_eval₂RingHom, eval₂_monomial, AlgHom.toRingHom_eq_coe, RingHom.coe_coe]
    rw [φ.valuation_val_mul (aeval_fin_bot_in_adjoin hξ a) (pow_mem ht m), φ.ring_hom_preserves_pow_discriminant_height_main ht, φ.valuation_commutes_with_aeval_algebraic_independence_derivations_2 hξ]

end Points

section Cover

variable {ξ : Fin n → K} {t : K} {Δ : MvPolynomial (Fin n) k}

omit [Algebra k ℂ] in
private lemma xi_i_mem_localization (i : Fin n) : ξ i ∈ adjoin_with_inverted_polynomial ξ t Δ :=
  Algebra.subset_adjoin (mem_insert_of_mem _ (mem_insert_of_mem _ (mem_range_self i)))

omit [Algebra k ℂ] in
private lemma t_mem_localization : t ∈ adjoin_with_inverted_polynomial ξ t Δ := Algebra.subset_adjoin (mem_insert _ _)

omit [Algebra k ℂ] in
private lemma inverse_delta_mem_localization : (MvPolynomial.aeval ξ Δ)⁻¹ ∈ adjoin_with_inverted_polynomial ξ t Δ :=
  Algebra.subset_adjoin (mem_insert_of_mem _ (mem_insert _ _))

variable {Z : abelian_data n}

private lemma aeval_nonvanishing (morphism_evaluation_at_points : complex_analytic_data_condition ξ t Δ Z) : MvPolynomial.aeval ξ Δ ≠ 0 := by
  obtain ⟨hdisc, ⟨P, hP, -, existence_of_differentiable_determinant_function⟩, -⟩ := morphism_evaluation_at_points
  intro h0
  have hdvd : P ∣ C Δ := (existence_of_differentiable_determinant_function _).1 (by rw [eval_two_eq_aeval_two, eval_const_eq_aeval, h0])
  have h1 : Z.eqn ∣ C Z.affine_ratio_map := by
    rw [hP, hdisc, ← Polynomial.map_C]
    exact Polynomial.map_dvd _ hdvd
  have h2 := Polynomial.natDegree_le_of_dvd h1 (Polynomial.C_ne_zero.2 Z.period_pair_discriminant_nonzero)
  rw [Polynomial.natDegree_C] at h2
  exact absurd Z.degree_pos (by omega)

private lemma exists_poly_rep_localization (morphism_evaluation_at_points : complex_analytic_data_condition ξ t Δ Z) {s : K} (hs : s ∈ adjoin_with_inverted_polynomial ξ t Δ) :
    ∃ r : ℕ × Polynomial (MvPolynomial (Fin n) k), eval_chart_hom ξ t r.2 = MvPolynomial.aeval ξ Δ ^ r.1 * s := by
  have hδ := aeval_nonvanishing morphism_evaluation_at_points
  induction hs using Algebra.adjoin_induction with
  | mem x hx =>
    rcases hx with rfl | rfl | ⟨i, rfl⟩
    · exact ⟨(0, X), by simp [eval_chart_hom]⟩
    · exact ⟨(1, 1), by simp [hδ]⟩
    · exact ⟨(0, C (MvPolynomial.X i)), by simp [eval_chart_hom]⟩
  | algebraMap c => exact ⟨(0, C (MvPolynomial.C c)), by simp [eval_chart_hom]⟩
  | add x y _ _ hx hy =>
    obtain ⟨⟨e, S⟩, hS⟩ := hx
    obtain ⟨⟨e', S'⟩, hS'⟩ := hy
    refine ⟨(e + e', C Δ ^ e' * S + C Δ ^ e * S'), ?_⟩
    simp only [map_add, map_mul, map_pow, eval_const_eq_aeval] at hS hS' ⊢
    rw [hS, hS']
    ring
  | mul x y _ _ hx hy =>
    obtain ⟨⟨e, S⟩, hS⟩ := hx
    obtain ⟨⟨e', S'⟩, hS'⟩ := hy
    refine ⟨(e + e', S * S'), ?_⟩
    simp only [map_mul] at hS hS' ⊢
    rw [hS, hS']
    ring

private lemma eventually_poly_rep_localization (morphism_evaluation_at_points : complex_analytic_data_condition ξ t Δ Z) {s : K} (hs : s ∈ adjoin_with_inverted_polynomial ξ t Δ) :
    ∀ᶠ e : ℕ in Filter.atTop, ∃ S : Polynomial (MvPolynomial (Fin n) k),
      eval_poly_at_point_lift_preservation_main_theorems ξ t S = MvPolynomial.aeval ξ Δ ^ e * s := by
  obtain ⟨⟨e₀, S⟩, hS⟩ := exists_poly_rep_localization morphism_evaluation_at_points hs
  refine Filter.eventually_atTop.2 ⟨e₀, fun e he => ⟨C Δ ^ (e - e₀) * S, ?_⟩⟩
  rw [eval_two_eq_aeval_two, map_mul, map_pow, eval_const_eq_aeval, hS, ← mul_assoc, ← pow_add, Nat.sub_add_cancel he]

end Cover

section Lift

variable {ξ : Fin n → K} {t : K} {Δ : MvPolynomial (Fin n) k} {Z : abelian_data n}

open Classical in
private def generating_finset (morphism_evaluation_at_points : complex_analytic_data_condition ξ t Δ Z) (q : lifting_data_valuation_ring_axioms n × ℂ) (s : K) : ℂ :=
  if h : s ∈ adjoin_with_inverted_polynomial ξ t Δ then
    eval_pair_ring_hom q (Classical.choose (exists_poly_rep_localization morphism_evaluation_at_points h)).2 / eval_pair_ring_hom q (C Δ) ^ (Classical.choose (exists_poly_rep_localization morphism_evaluation_at_points h)).1
  else 0

omit [Algebra k ℂ] in
private lemma eval2_cross_mul_eq_zero {s : K} {e e' : ℕ} {S S' : Polynomial (MvPolynomial (Fin n) k)}
    (h : eval_chart_hom ξ t S = MvPolynomial.aeval ξ Δ ^ e * s) (h' : eval_chart_hom ξ t S' = MvPolynomial.aeval ξ Δ ^ e' * s) :
    eval_chart_hom ξ t (S * C Δ ^ e' - S' * C Δ ^ e) = 0 := by
  rw [map_sub, map_mul, map_mul, map_pow, map_pow, eval_const_eq_aeval, h, h']
  ring

private lemma localization_to_complex_well_defined (morphism_evaluation_at_points : complex_analytic_data_condition ξ t Δ Z) {q : lifting_data_valuation_ring_axioms n × ℂ}
    (existence_of_differentiable_determinant_function : ∀ S : Polynomial (MvPolynomial (Fin n) k), eval_chart_hom ξ t S = 0 → eval_pair_ring_hom q S = 0) (hd : eval_pair_ring_hom q (C Δ) ≠ 0) {s : K}
    (hs : s ∈ adjoin_with_inverted_polynomial ξ t Δ) {e : ℕ} {S : Polynomial (MvPolynomial (Fin n) k)}
    (h : eval_chart_hom ξ t S = MvPolynomial.aeval ξ Δ ^ e * s) :
    generating_finset morphism_evaluation_at_points q s = eval_pair_ring_hom q S / eval_pair_ring_hom q (C Δ) ^ e := by
  have hc := Classical.choose_spec (exists_poly_rep_localization morphism_evaluation_at_points hs)
  simp only [generating_finset, hs, ↓reduceDIte]
  rw [div_eq_div_iff (pow_ne_zero _ hd) (pow_ne_zero _ hd), ← sub_eq_zero]
  have := existence_of_differentiable_determinant_function _ (eval2_cross_mul_eq_zero hc h)
  rwa [map_sub, map_mul, map_mul, map_pow, map_pow] at this

private def lift_to_geometric_fiber (morphism_evaluation_at_points : complex_analytic_data_condition ξ t Δ Z) (q : lifting_data_valuation_ring_axioms n × ℂ)
    (existence_of_differentiable_determinant_function : ∀ S : Polynomial (MvPolynomial (Fin n) k), eval_chart_hom ξ t S = 0 → eval_pair_ring_hom q S = 0) (hd : eval_pair_ring_hom q (C Δ) ≠ 0) :
    adjoin_with_inverted_polynomial ξ t Δ →ₐ[k] ℂ where
  toFun r := generating_finset morphism_evaluation_at_points q r
  map_one' := by
    rw [localization_to_complex_well_defined morphism_evaluation_at_points existence_of_differentiable_determinant_function hd (1 : adjoin_with_inverted_polynomial ξ t Δ).2 (e := 0) (S := 1) (by simp)]
    simp
  map_mul' r r' := by
    obtain ⟨⟨e, S⟩, h⟩ := exists_poly_rep_localization morphism_evaluation_at_points r.2
    obtain ⟨⟨e', S'⟩, h'⟩ := exists_poly_rep_localization morphism_evaluation_at_points r'.2
    rw [localization_to_complex_well_defined morphism_evaluation_at_points existence_of_differentiable_determinant_function hd r.2 h, localization_to_complex_well_defined morphism_evaluation_at_points existence_of_differentiable_determinant_function hd r'.2 h',
      localization_to_complex_well_defined morphism_evaluation_at_points existence_of_differentiable_determinant_function hd (r * r').2 (e := e + e') (S := S * S')
        (by simp only [map_mul, Subalgebra.coe_mul, h, h']; ring)]
    rw [map_mul, pow_add, mul_div_mul_comm]
  map_zero' := by
    rw [localization_to_complex_well_defined morphism_evaluation_at_points existence_of_differentiable_determinant_function hd (0 : adjoin_with_inverted_polynomial ξ t Δ).2 (e := 0) (S := 0) (by simp)]
    simp
  map_add' r r' := by
    obtain ⟨⟨e, S⟩, h⟩ := exists_poly_rep_localization morphism_evaluation_at_points r.2
    obtain ⟨⟨e', S'⟩, h'⟩ := exists_poly_rep_localization morphism_evaluation_at_points r'.2
    rw [localization_to_complex_well_defined morphism_evaluation_at_points existence_of_differentiable_determinant_function hd r.2 h, localization_to_complex_well_defined morphism_evaluation_at_points existence_of_differentiable_determinant_function hd r'.2 h',
      localization_to_complex_well_defined morphism_evaluation_at_points existence_of_differentiable_determinant_function hd (r + r').2 (e := e + e') (S := C Δ ^ e' * S + C Δ ^ e * S')
        (by simp only [map_add, map_mul, map_pow, eval_const_eq_aeval, Subalgebra.coe_add, h, h']; ring)]
    rw [map_add, map_mul, map_mul, map_pow, map_pow]
    field_simp
    ring
  commutes' c := by
    rw [localization_to_complex_well_defined morphism_evaluation_at_points existence_of_differentiable_determinant_function hd (algebraMap k (adjoin_with_inverted_polynomial ξ t Δ) c).2 (e := 0) (S := C (MvPolynomial.C c))
      (by simp [eval_chart_hom])]
    simp [eval_pair_ring_hom]

end Lift

section Embedding

variable {ξ : Fin n → K} {t : K} {Δ : MvPolynomial (Fin n) k} {Z : abelian_data n}

private lemma complex_points_of_subalgebra.ring_hom_localization_commutes_eval2 (φ : complex_points_of_subalgebra (adjoin_with_inverted_polynomial ξ t Δ)) (S : Polynomial (MvPolynomial (Fin n) k)) :
    φ.val (eval_chart_hom ξ t S) = eval_pair_ring_hom (φ.evaluate_tag ξ, φ.val t) S :=
  φ.ring_hom_commutes_eval2 xi_i_mem_localization t_mem_localization S

private lemma complex_points_of_subalgebra.ring_hom_localization_commutes_delta (φ : complex_points_of_subalgebra (adjoin_with_inverted_polynomial ξ t Δ)) :
    φ.val (MvPolynomial.aeval ξ Δ) = eval_pair_ring_hom (φ.evaluate_tag ξ, φ.val t) (C Δ) := by
  rw [← φ.ring_hom_localization_commutes_eval2, eval_const_eq_aeval]

private lemma complex_points_of_subalgebra.evaluation_at_specialization_nonzero (morphism_evaluation_at_points : complex_analytic_data_condition ξ t Δ Z) (φ : complex_points_of_subalgebra (adjoin_with_inverted_polynomial ξ t Δ)) :
    eval_pair_ring_hom (φ.evaluate_tag ξ, φ.val t) (C Δ) ≠ 0 := by
  have hm : MvPolynomial.aeval ξ Δ ∈ adjoin_with_inverted_polynomial ξ t Δ := aeval_fin_bot_in_adjoin xi_i_mem_localization Δ
  have h := φ.valuation_val_mul hm inverse_delta_mem_localization
  rw [mul_inv_cancel₀ (aeval_nonvanishing morphism_evaluation_at_points), φ.ring_hom_preserves_one_discriminant_height_main, φ.ring_hom_localization_commutes_delta] at h
  exact left_ne_zero_of_mul_eq_one h.symm

private lemma complex_points_of_subalgebra.evaluation_vanishes_on_ideal (φ : complex_points_of_subalgebra (adjoin_with_inverted_polynomial ξ t Δ)) {S : Polynomial (MvPolynomial (Fin n) k)}
    (hS : eval_chart_hom ξ t S = 0) : eval_pair_ring_hom (φ.evaluate_tag ξ, φ.val t) S = 0 := by
  rw [← φ.ring_hom_localization_commutes_eval2, hS, φ.valuation_zero_at_zero_valuation_residue_field_approximation]

private lemma complex_points_of_subalgebra.val_equals_eval_composition (morphism_evaluation_at_points : complex_analytic_data_condition ξ t Δ Z) (φ : complex_points_of_subalgebra (adjoin_with_inverted_polynomial ξ t Δ)) (s : K) :
    φ.val s = generating_finset morphism_evaluation_at_points (φ.evaluate_tag ξ, φ.val t) s := by
  by_cases hs : s ∈ adjoin_with_inverted_polynomial ξ t Δ
  · obtain ⟨⟨e, S⟩, h⟩ := exists_poly_rep_localization morphism_evaluation_at_points hs
    have hd := φ.evaluation_at_specialization_nonzero morphism_evaluation_at_points
    rw [localization_to_complex_well_defined morphism_evaluation_at_points (fun _ => φ.evaluation_vanishes_on_ideal) hd hs h, eq_div_iff (pow_ne_zero _ hd)]
    have h' := congrArg φ.val h
    rw [φ.ring_hom_localization_commutes_eval2, φ.valuation_val_mul (pow_mem (aeval_fin_bot_in_adjoin xi_i_mem_localization Δ) _) hs,
      φ.ring_hom_preserves_pow_discriminant_height_main (aeval_fin_bot_in_adjoin xi_i_mem_localization Δ), φ.ring_hom_localization_commutes_delta] at h'
    rw [h', mul_comm]
  · simp [generating_finset, hs, φ.phi_val_off_mem hs]

private lemma specialization_map_is_embedding (morphism_evaluation_at_points : complex_analytic_data_condition ξ t Δ Z) :
    IsEmbedding fun φ : complex_points_of_subalgebra (adjoin_with_inverted_polynomial ξ t Δ) => (φ.evaluate_tag ξ, φ.val t) := by
  let D : Set (lifting_data_valuation_ring_axioms n × ℂ) := {q | eval_pair_ring_hom q (C Δ) ≠ 0}
  let F : complex_points_of_subalgebra (adjoin_with_inverted_polynomial ξ t Δ) → D := fun φ => ⟨(φ.evaluate_tag ξ, φ.val t), φ.evaluation_at_specialization_nonzero morphism_evaluation_at_points⟩
  let H : D → K → ℂ := fun q s => generating_finset morphism_evaluation_at_points q.1 s
  have hG : (fun φ : complex_points_of_subalgebra (adjoin_with_inverted_polynomial ξ t Δ) => fun s => φ.val s) = H ∘ F :=
    funext fun φ => funext fun s => φ.val_equals_eval_composition morphism_evaluation_at_points s
  have hind : IsInducing fun φ : complex_points_of_subalgebra (adjoin_with_inverted_polynomial ξ t Δ) => fun s => φ.val s := ⟨rfl⟩
  have hF : Continuous F := Continuous.subtype_mk
    ((continuous_pi fun i => (continuous_apply (ξ i)).comp hind.continuous).prodMk
      ((continuous_apply t).comp hind.continuous)) _
  have hH : Continuous H := continuous_pi fun s => by
    by_cases h : s ∈ adjoin_with_inverted_polynomial ξ t Δ
    · simp only [H, generating_finset, h, ↓reduceDIte]
      exact ((eval_base_continuous _).comp continuous_subtype_val).div
        (((eval_base_continuous _).comp continuous_subtype_val).pow _) fun q => pow_ne_zero _ q.2
    · simp only [H, generating_finset, h, ↓reduceDIte]
      exact continuous_const
  refine ⟨IsInducing.subtypeVal.comp (IsInducing.of_comp hF hH (hG ▸ hind)), fun φ φ' h => ?_⟩
  have frame_derivative_formula : ∀ s, φ.val s = φ'.val s := fun s => by
    have := congrFun (congrArg H (Subtype.ext h : F φ = F φ')) s
    rwa [← Function.comp_apply (f := H), ← hG, ← Function.comp_apply (f := H) (g := F), ← hG] at this
  exact AlgHom.ext fun r => by
    have := frame_derivative_formula r
    rwa [φ.val_agrees_with_phi_height_bound_roth_theorem_2 r.2, φ'.val_agrees_with_phi_height_bound_roth_theorem_2 r.2] at this

end Embedding

section Range

variable {ξ : Fin n → K} {t : K} {Δ : MvPolynomial (Fin n) k} {Z : abelian_data n}

private lemma specialization_map_range_equals_Z (morphism_evaluation_at_points : complex_analytic_data_condition ξ t Δ Z) :
    range (fun φ : complex_points_of_subalgebra (adjoin_with_inverted_polynomial ξ t Δ) => (φ.evaluate_tag ξ, φ.val t)) = Z.adjoin_element_of_sequence := by
  obtain ⟨hdisc, ⟨P, hP, -, existence_of_differentiable_determinant_function⟩, -⟩ := id morphism_evaluation_at_points
  have h_q_in_omega_set : ∀ q : lifting_data_valuation_ring_axioms n × ℂ, MvPolynomial.eval q.1 Z.affine_ratio_map = eval_pair_ring_hom q (C Δ) := fun q => by
    rw [hdisc, eval_pair_const_eq_eval_map]
  ext q
  constructor
  · rintro ⟨φ, rfl⟩
    refine ⟨?_, ?_⟩
    · rw [hP, eval_transform_eq_eval_pair]
      exact φ.evaluation_vanishes_on_ideal ((existence_of_differentiable_determinant_function P).2 dvd_rfl)
    · rw [h_q_in_omega_set]
      exact φ.evaluation_at_specialization_nonzero morphism_evaluation_at_points
  · rintro ⟨h0, hd⟩
    rw [h_q_in_omega_set] at hd
    have h_eval_zero_13 : ∀ S : Polynomial (MvPolynomial (Fin n) k), eval_chart_hom ξ t S = 0 → eval_pair_ring_hom q S = 0 :=
      fun S hS => by
        obtain ⟨Q, rfl⟩ := (existence_of_differentiable_determinant_function S).1 hS
        rw [map_mul, ← eval_transform_eq_eval_pair, ← hP, h0, zero_mul]
    let φ : complex_points_of_subalgebra (adjoin_with_inverted_polynomial ξ t Δ) := lift_to_geometric_fiber morphism_evaluation_at_points q h_eval_zero_13 hd
    refine ⟨φ, Prod.ext (funext fun i => ?_) ?_⟩
    · change φ.val (ξ i) = q.1 i
      rw [φ.val_agrees_with_phi_height_bound_roth_theorem_2 (xi_i_mem_localization i)]
      change generating_finset morphism_evaluation_at_points q (ξ i) = q.1 i
      rw [localization_to_complex_well_defined morphism_evaluation_at_points h_eval_zero_13 hd (xi_i_mem_localization i) (e := 0) (S := C (MvPolynomial.X i)) (by simp [eval_chart_hom])]
      simp [eval_pair_ring_hom]
    · change φ.val t = q.2
      rw [φ.val_agrees_with_phi_height_bound_roth_theorem_2 t_mem_localization]
      change generating_finset morphism_evaluation_at_points q t = q.2
      rw [localization_to_complex_well_defined morphism_evaluation_at_points h_eval_zero_13 hd t_mem_localization (e := 0) (S := X) (by simp [eval_chart_hom])]
      simp [eval_pair_ring_hom]

end Range

theorem embedding_and_polynomial_approximation_discriminant_height_main_3 : embedding_and_polynomial_approximation_discriminant_height_main_2 := by
  intro k K _ _ _ _ n ξ t Δ Z morphism_evaluation_at_points
  refine ⟨specialization_map_is_embedding morphism_evaluation_at_points, specialization_map_range_equals_Z morphism_evaluation_at_points, aeval_nonvanishing morphism_evaluation_at_points,
    fun S => ⟨eval2_mem_localization xi_i_mem_localization t_mem_localization S, fun φ => ?_⟩,
    fun s hs => eventually_poly_rep_localization morphism_evaluation_at_points hs⟩
  rw [eval_transform_eq_eval_pair]
  exact φ.ring_hom_localization_commutes_eval2 S

end bounded_height_framework.height_bound_conjectures_2.adelic_structure
