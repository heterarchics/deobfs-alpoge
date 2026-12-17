import Proofs.denominator_clearing_subalgebra
import Proofs.tensor_sum_nonzero
import Proofs.extend_algebra_map_nonzero

noncomputable section

open MvPolynomial

namespace bounded_height_framework.main_multivariable_approximation.tensor_product_denominator_clearing

open bounded_height_framework.main_multivariable_approximation

theorem schwarz_lemma_contradiction (hD : density_of_nonvanishing_homomorphisms_main_multivariable_approximation_3) {k K κ ι : Type} [Field k] [Algebra k ℂ]
    [Field K] [Algebra k K]
    [Fintype κ] [Fintype ι] {n : ℕ} {ξ : Fin n → K} {t : K} {Δ : MvPolynomial (Fin n) k}
    {Z : abelian_data n}
    {c : ι → ℂ} {F : ι → Polynomial (MvPolynomial (Fin n) k)}
    {G : κ → Polynomial (MvPolynomial (Fin n) k)}
    {B : ℝ}
    (h_main_bound_4 : ∀ (B : Type) [CommRing B] [IsDomain B] [Algebra k B] [Algebra.FiniteType k B],
      IsReduced (TensorProduct k ℂ B))
    (morphism_evaluation_at_points : complex_analytic_data_condition ξ t Δ Z) (hc : LinearIndependent k c)
    (hB : ∀ p ∈ Z.adjoin_element_of_sequence, ‖∑ a, c a * ring_hom_from_pq (map_polynomial_to_complex (F a)) p‖ ^ 2 ≤
      B * squared_norm_sum_main_multivariable_approximation fun j => ring_hom_from_pq (map_polynomial_to_complex (G j)) p)
    (O : ValuationSubring K) (hO : ∀ a : k, algebraMap k K a ∈ O) (a0 : ι)
    (rational_in_zmultiples_implies_zero : eval_poly_at_point_lift_preservation_main_theorems ξ t (F a0) ≠ 0)
    (hu : ∀ a, eval_poly_at_point_lift_preservation_main_theorems ξ t (F a) / eval_poly_at_point_lift_preservation_main_theorems ξ t (F a0) ∈ O)
    (hw : ∀ j, O.valuation (eval_poly_at_point_lift_preservation_main_theorems ξ t (G j) / eval_poly_at_point_lift_preservation_main_theorems ξ t (F a0)) < 1) : False := by
  classical
  set pair_zero_eq_encode_decode_state := eval_poly_at_point_lift_preservation_main_theorems ξ t (F a0) with h_pair_zero_eq
  set u : ι → K := fun a => eval_poly_at_point_lift_preservation_main_theorems ξ t (F a) / pair_zero_eq_encode_decode_state with hu_def
  set w : κ → K := fun j => eval_poly_at_point_lift_preservation_main_theorems ξ t (G j) / pair_zero_eq_encode_decode_state with h_w_def_2
  set index_map_2 : Fin n → K := fun i => if ξ i ∈ O then ξ i else (ξ i)⁻¹ with h_set_def
  set t' : K := if t ∈ O then t else t⁻¹ with h_t_def_3
  have all_in_o : ∀ i, index_map_2 i ∈ O := fun i => by
    simp only [h_set_def]
    split_ifs with h
    exacts [h, (O.mem_or_inv_mem _).resolve_left h]
  have h_t_prime_mem : t' ∈ O := by
    simp only [h_t_def_3]
    split_ifs with h
    exacts [h, (O.mem_or_inv_mem _).resolve_left h]
  set eval_term : Set K := Set.range u ∪ Set.range w ∪ Set.range index_map_2 ∪ {t'} with h_subspace_bound
  set A : Subalgebra k K := Algebra.adjoin k eval_term with ha_def_2
  have hgf : eval_term.Finite :=
    (((Set.finite_range u).union (Set.finite_range w)).union (Set.finite_range index_map_2)).union
      (Set.finite_singleton t')
  have : Algebra.FiniteType k A := by
    rw [← Subalgebra.fg_iff_finiteType, ha_def_2, ← hgf.coe_toFinset]
    exact Subalgebra.fg_adjoin_finset _
  have a_in_o : ∀ x ∈ A, x ∈ O := by
    intro x hx
    induction hx using Algebra.adjoin_induction with
    | mem x hx =>
      rcases hx with ((⟨a, rfl⟩ | ⟨j, rfl⟩) | ⟨i, rfl⟩) | hx
      · exact hu a
      · exact (O.valuation_le_one_iff _).1 (hw j).le
      · exact all_in_o i
      · rw [Set.mem_singleton_iff.1 hx]; exact h_t_prime_mem
    | algebraMap r => exact hO r
    | add x y _ _ hx hy => exact O.add_mem _ _ hx hy
    | mul x y _ _ hx hy => exact O.mul_mem _ _ hx hy
  have h_u_leq_abs_a : ∀ a, u a ∈ A := fun a => Algebra.subset_adjoin (Or.inl (Or.inl (Or.inl ⟨a, rfl⟩)))
  have h_w_ne_zero : ∀ j, w j ∈ A := fun j => Algebra.subset_adjoin (Or.inl (Or.inl (Or.inr ⟨j, rfl⟩)))
  have h_in_or_inv : ∀ i, ξ i ∈ A ∨ (ξ i)⁻¹ ∈ A := fun i => by
    have : index_map_2 i ∈ A := Algebra.subset_adjoin (Or.inl (Or.inr ⟨i, rfl⟩))
    simp only [h_set_def] at this
    split_ifs at this
    exacts [Or.inl this, Or.inr this]
  have htA : t ∈ A ∨ t⁻¹ ∈ A := by
    have : t' ∈ A := Algebra.subset_adjoin (Or.inr rfl)
    simp only [h_t_def_3] at this
    split_ifs at this
    exacts [Or.inl this, Or.inr this]
  obtain ⟨h, x_minus_base, height_bound_with_discriminant_height_and_lattice_definitions, hhx⟩ := denominator_clearing_finite_family A (denominator_clearing_from_inverses morphism_evaluation_at_points A h_in_or_inv htA)
    (Sum.elim ξ ![t, (aeval ξ Δ)⁻¹, pair_zero_eq_encode_decode_state, pair_zero_eq_encode_decode_state⁻¹] : Fin n ⊕ Fin 4 → K)
  let ρ : A →+* O := (A.val.toRingHom).codRestrict O.toSubring (fun x => a_in_o x x.2)
  let q : Ideal A := (IsLocalRing.maximalIdeal O).comap ρ
  have : q.IsPrime := Ideal.comap_isPrime _ _
  let φ : ι → A ⧸ q := fun a => Ideal.Quotient.mk q ⟨u a, h_u_leq_abs_a a⟩
  have hu0 : (⟨u a0, h_u_leq_abs_a a0⟩ : A) = 1 := Subtype.ext (show pair_zero_eq_encode_decode_state / pair_zero_eq_encode_decode_state = 1 from div_self rational_in_zmultiples_implies_zero)
  have hφ : φ ≠ 0 := by
    intro h0
    have := congrFun h0 a0
    simp only [φ, hu0, map_one, Pi.zero_apply] at this
    exact one_ne_zero this
  obtain ⟨map_to_V, hzb⟩ := exists_algebra_map_nonvanishing_sum (h_main_bound_4 (A ⧸ q)) hc hφ
  let z : A →ₐ[k] ℂ := map_to_V.comp (Ideal.Quotient.mkₐ k q)
  have hzw : ∀ j, z ⟨w j, h_w_ne_zero j⟩ = 0 := by
    intro j
    have : (⟨w j, h_w_ne_zero j⟩ : A) ∈ q := by
      change ρ _ ∈ IsLocalRing.maximalIdeal O
      rw [ValuationSubring.valuation_lt_one_iff]
      exact hw j
    simp [z, Ideal.Quotient.eq_zero_iff_mem.2 this]
  obtain ⟨ε, hε, h_free_module_equiv⟩ := punctured_nhhood_eventually_implies_ball (κ := κ) c (fun a => z ⟨u a, h_u_leq_abs_a a⟩) B hzb
  have h_nonvanishing_16 : (⟨h, x_minus_base⟩ : A) ≠ 0 := fun h0 => height_bound_with_discriminant_height_and_lattice_definitions (congrArg Subtype.val h0)
  obtain ⟨z', h_z_exists_2, hz'⟩ := hD k A (ι ⊕ κ) ⟨h, x_minus_base⟩
    (Sum.elim (fun a => (⟨u a, h_u_leq_abs_a a⟩ : A)) (fun j => (⟨w j, h_w_ne_zero j⟩ : A))) z h_nonvanishing_16 ε hε
  obtain ⟨R, h_coeff_bounded_2, choice_extension, hR, h_partial_choice⟩ := symplectic_basis_extend A ⟨h, x_minus_base⟩ h_nonvanishing_16 z' h_z_exists_2
  have hxR : ∀ e, (Sum.elim ξ ![t, (aeval ξ Δ)⁻¹, pair_zero_eq_encode_decode_state, pair_zero_eq_encode_decode_state⁻¹] : Fin n ⊕ Fin 4 → K) e ∈ R :=
    fun e => hR _ (hhx e)
  have h_xi_in_r : ∀ i, ξ i ∈ R := fun i => hxR (Sum.inl i)
  have log_bound_7 : t ∈ R := hxR (Sum.inr 0)
  have h_inv_aeval_in_r : (aeval ξ Δ)⁻¹ ∈ R := hxR (Sum.inr 1)
  have h_pair_zero_in_r_2 : pair_zero_eq_encode_decode_state ∈ R := hxR (Sum.inr 2)
  have h_pair_zero_in_r : pair_zero_eq_encode_decode_state⁻¹ ∈ R := hxR (Sum.inr 3)
  obtain ⟨p, hp, hpS⟩ := chart_hom_existence morphism_evaluation_at_points R h_xi_in_r log_bound_7 h_inv_aeval_in_r choice_extension
  set eisenstein_series_bounds_2 := choice_extension ⟨pair_zero_eq_encode_decode_state, h_pair_zero_in_r_2⟩ with h_eisenstein_bounds
  have h_w_nonneg : eisenstein_series_bounds_2 ≠ 0 := by
    intro h0
    have h1 : (⟨pair_zero_eq_encode_decode_state, h_pair_zero_in_r_2⟩ * ⟨pair_zero_eq_encode_decode_state⁻¹, h_pair_zero_in_r⟩ : R) = 1 := Subtype.ext (mul_inv_cancel₀ rational_in_zmultiples_implies_zero)
    have := congrArg choice_extension h1
    rw [map_mul, ← h_eisenstein_bounds, h0, zero_mul, map_one] at this
    exact zero_ne_one this
  have complex_sign_to_zmod2 : ∀ (S : Polynomial (MvPolynomial (Fin n) k))
      (x : K) (hx : x ∈ A), eval_poly_at_point_lift_preservation_main_theorems ξ t S = x * pair_zero_eq_encode_decode_state →
      ring_hom_from_pq (map_polynomial_to_complex S) p = z' ⟨x, hx⟩ * eisenstein_series_bounds_2 := by
    intro S x hx hS
    rw [← complex_eval_eq_map_then_eval, hpS, ← h_partial_choice, h_eisenstein_bounds, ← map_mul]
    congr 1
    apply Subtype.ext
    simp [mv_poly_eval_into_subalgebra_coeq, hS]
  have hFa : ∀ a, ring_hom_from_pq (map_polynomial_to_complex (F a)) p = z' ⟨u a, h_u_leq_abs_a a⟩ * eisenstein_series_bounds_2 := fun a =>
    complex_sign_to_zmod2 _ _ _ (by simp [hu_def, div_mul_cancel₀ _ rational_in_zmultiples_implies_zero])
  have h_eval_split_2 : ∀ j, ring_hom_from_pq (map_polynomial_to_complex (G j)) p = z' ⟨w j, h_w_ne_zero j⟩ * eisenstein_series_bounds_2 := fun j =>
    complex_sign_to_zmod2 _ _ _ (by simp [h_w_def_2, div_mul_cancel₀ _ rational_in_zmultiples_implies_zero])
  have hbound := hB p hp
  simp only [hFa, h_eval_split_2] at hbound
  have hsum : ∑ a, c a * (z' ⟨u a, h_u_leq_abs_a a⟩ * eisenstein_series_bounds_2) = (∑ a, c a * z' ⟨u a, h_u_leq_abs_a a⟩) * eisenstein_series_bounds_2 := by
    rw [Finset.sum_mul]
    exact Finset.sum_congr rfl fun a _ => by ring
  have analytic_at_squared_norm : (squared_norm_sum_main_multivariable_approximation fun j => z' ⟨w j, h_w_ne_zero j⟩ * eisenstein_series_bounds_2) = (squared_norm_sum_main_multivariable_approximation fun j => z' ⟨w j, h_w_ne_zero j⟩) * ‖eisenstein_series_bounds_2‖ ^ 2 := by
    unfold squared_norm_sum_main_multivariable_approximation
    rw [Finset.sum_mul]
    exact Finset.sum_congr rfl fun j _ => by rw [norm_mul, mul_pow]
  rw [hsum, analytic_at_squared_norm, norm_mul, mul_pow] at hbound
  have hlt := h_free_module_equiv (fun a => z' ⟨u a, h_u_leq_abs_a a⟩) (fun j => z' ⟨w j, h_w_ne_zero j⟩)
    (fun a => by simpa using hz' (Sum.inl a)) (fun j => by simpa [hzw] using hz' (Sum.inr j))
  have hW : 0 < ‖eisenstein_series_bounds_2‖ ^ 2 := by positivity
  nlinarith

end bounded_height_framework.main_multivariable_approximation.tensor_product_denominator_clearing
