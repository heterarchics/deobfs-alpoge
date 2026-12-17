import Proofs.hensel_lift_transcendence

section

noncomputable section
namespace multivariate_polynomial_homogeneous.witt_vector_height_assembly.hensel_lift_transcendence
open Polynomial

namespace vandermonde_dual_numbers

theorem vandermonde_monic_degree {R : Type} [CommRing R] [Algebra ℚ R] [Nontrivial R] {d : ℕ} (t : Fin d → R) :
    (monic_poly_from_coeffs_hensel_lift_main_2 t).Monic ∧ (monic_poly_from_coeffs_hensel_lift_main_2 t).natDegree = d := by
  have h := degree_sum_fin_lt t
  refine ⟨monic_X_pow_add h, ?_⟩
  rw [monic_poly_from_coeffs_hensel_lift_main_2, natDegree_add_eq_left_of_degree_lt (by rwa [degree_X_pow]), natDegree_X_pow]

theorem vandermonde_map_ring_hom_vandermonde_dual_numbers {R S : Type} [CommRing R] [Algebra ℚ R] [CommRing S] [Algebra ℚ S] (f : R →+* S)
    {d : ℕ} (t : Fin d → R) : (monic_poly_from_coeffs_hensel_lift_main_2 t).map f = monic_poly_from_coeffs_hensel_lift_main_2 (fun l => f (t l)) := by
  simp [monic_poly_from_coeffs_hensel_lift_main_2, Polynomial.map_sum]

theorem charpoly_of_number_field_element {F : Type} [Field F] [NumberField F] {d : ℕ} (x₀ : F)
    (hd : Module.finrank ℚ F = d) : monic_poly_from_coeffs_hensel_lift_main_2 (number_field_height_closure.charpoly_coefficient_map d x₀) = (Algebra.lmul ℚ F
        x₀).charpoly := by
  have hm := LinearMap.charpoly_monic (Algebra.lmul ℚ F x₀)
  have hn : (Algebra.lmul ℚ F x₀).charpoly.natDegree = d := by
    rw [LinearMap.charpoly_natDegree, hd]
  conv_rhs => rw [hm.as_sum, hn]
  rw [monic_poly_from_coeffs_hensel_lift_main_2, ← Fin.sum_univ_eq_sum_range
      (fun i => C ((Algebra.lmul ℚ F x₀).charpoly.coeff i) * X ^ i) d]
  rfl

theorem left_mul_matrix_factorization_number_field_height_closure {F L : Type} [Field F] [NumberField F] [Field L]
    [CharZero L] {d : ℕ}
    (σ : Fin d → (F →ₐ[ℚ] L)) (e : Module.Basis (Fin d) ℚ F) (x : F) :
    (Matrix.of fun i j => σ i (e j)) * (Algebra.leftMulMatrix e x).map (algebraMap ℚ L) =
      Matrix.diagonal (fun i => σ i x) * Matrix.of fun i j => σ i (e j) := by
  ext i j
  have h : σ i (x * e j) = ∑ k, σ i (e k) * algebraMap ℚ L (e.repr (x * e j) k) := by
    conv_lhs => rw [← e.sum_repr (x * e j)]
    rw [map_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [Algebra.smul_def, map_mul, AlgHom.commutes, mul_comm]
  rw [Matrix.mul_apply, Matrix.diagonal_mul, Matrix.of_apply, ← map_mul, h]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [Matrix.of_apply, Matrix.map_apply, Algebra.leftMulMatrix_apply, LinearMap.toMatrix_apply]
  rfl

theorem embedding_matrix_nonsingular_number_field_height_closure {F L : Type} [Field F] [NumberField F] [Field L] [CharZero L]
    [IsAlgClosed L]
    {d : ℕ} (σ : Fin d ≃ (F →ₐ[ℚ] L)) (e : Module.Basis (Fin d) ℚ F) :
    (Matrix.of fun i j => σ i (e j)).det ≠ 0 := by
  have hT : (Matrix.of fun i j => σ i (e j)) =
      (Algebra.embeddingsMatrixReindex ℚ L e σ).transpose := by
    ext i j
    rfl
  rw [hT, Matrix.det_transpose]
  intro h0
  have h := Algebra.discr_eq_det_embeddingsMatrixReindex_pow_two ℚ L e σ
  rw [h0, zero_pow two_ne_zero, ← map_zero (algebraMap ℚ L)] at h
  exact Algebra.discr_not_zero_of_basis ℚ e ((algebraMap ℚ L).injective h)

theorem charpoly_product_over_embeddings {F L : Type} [Field F] [NumberField F] [Field L] [CharZero L]
    [IsAlgClosed L]
    {d : ℕ} (σ : Fin d ≃ (F →ₐ[ℚ] L)) (x : F) (hd : Module.finrank ℚ F = d) :
    (Algebra.lmul ℚ F x).charpoly.map (algebraMap ℚ L) = ∏ i, (X - C (σ i x)) := by
  let e : Module.Basis (Fin d) ℚ F := Module.finBasisOfFinrankEq ℚ F hd
  have hQ : IsUnit (Matrix.of fun i j => σ i (e j)).det := (embedding_matrix_nonsingular_number_field_height_closure σ e).isUnit
  have hM : (Algebra.leftMulMatrix e x).map (algebraMap ℚ L) =
      (Matrix.of fun i j => σ i (e j))⁻¹ *
        (Matrix.diagonal (fun i => σ i x) * Matrix.of fun i j => σ i (e j)) := by
    rw [← left_mul_matrix_factorization_number_field_height_closure (fun i => σ i) e x, ← Matrix.mul_assoc,
      Matrix.nonsing_inv_mul _ hQ, Matrix.one_mul]
  rw [← LinearMap.charpoly_toMatrix (Algebra.lmul ℚ F x) e, ← Algebra.leftMulMatrix_apply,
    ← Matrix.charpoly_map, hM, Matrix.charpoly_mul_comm, Matrix.mul_assoc,
    Matrix.mul_nonsing_inv _ hQ, Matrix.mul_one, Matrix.charpoly_diagonal]

theorem roots_of_split_product {R : Type} [CommRing R] [IsDomain R] {d : ℕ} (v : Fin d → R) :
    (∏ i, (X - C (v i))).roots = Multiset.map v Finset.univ.val := by
  have h := roots_multiset_prod_X_sub_C (Multiset.map v Finset.univ.val)
  rwa [Multiset.map_map, Function.comp_def, ← Finset.prod_eq_multiset_prod] at h

theorem filter_card_eq_multiset_count {α : Type} [DecidableEq α] {d : ℕ} (f : Fin d → α) (c : α) :
    (Finset.univ.filter fun j => f j = c).card =
        Multiset.count c (Multiset.map f Finset.univ.val) := by
  rw [Multiset.count_map, Finset.card_def, Finset.filter_val]
  congr 1
  exact Multiset.filter_congr fun _ _ => eq_comm

theorem multiset_map_eq_implies_permutation {α : Type} [DecidableEq α] {d : ℕ} (f g : Fin d → α)
    (h : Multiset.map f Finset.univ.val = Multiset.map g Finset.univ.val) :
    ∃ e : Fin d ≃ Fin d, ∀ i, g (e i) = f i := by
  have hc : ∀ c, Fintype.card {a // f a = c} = Fintype.card {b // g b = c} := fun c => by
    rw [Fintype.card_subtype, Fintype.card_subtype, filter_card_eq_multiset_count, filter_card_eq_multiset_count, h]
  exact ⟨Equiv.ofFiberEquiv fun c => Fintype.equivOfCardEq (hc c), Equiv.ofFiberEquiv_map _⟩

def ideal_all_coeffs (L : Type) [CommRing L] : PowerSeries L →+* DualNumber L where
  toFun f := TrivSqZeroExt.inl (PowerSeries.coeff 0 f) + TrivSqZeroExt.inr (PowerSeries.coeff 1 f)
  map_one' := by ext <;> simp [PowerSeries.coeff_one]
  map_mul' f g := by
    ext
    · simp
    · simp [PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_succ]
  map_zero' := by ext <;> simp
  map_add' f g := by ext <;> simp

theorem triv_sq_zero_ext_power_series_truncation {L : Type} [CommRing L] (f : PowerSeries L) :
    ideal_all_coeffs L f = TrivSqZeroExt.inl (PowerSeries.coeff 0 f) + TrivSqZeroExt.inr
        (PowerSeries.coeff 1 f) :=
  rfl

theorem eval_dual_number_snd_component {L : Type} [CommRing L] (P U : L[X]) (y b : L) :
    (eval (TrivSqZeroExt.inl y + TrivSqZeroExt.inr b)
      (P.map (TrivSqZeroExt.inlHom L L) + C DualNumber.eps * U.map
      (TrivSqZeroExt.inlHom L L))).snd = (derivative P).eval y * b + U.eval y := by
  have hsq : (TrivSqZeroExt.inr b : DualNumber L) ^ 2 = 0 := by
    rw [sq, TrivSqZeroExt.inr_mul_inr]
  have hinl : ∀ Q : L[X], eval (TrivSqZeroExt.inl y) (Q.map (TrivSqZeroExt.inlHom L L)) =
      TrivSqZeroExt.inl (Q.eval y) := fun Q => eval_map_apply (TrivSqZeroExt.inlHom L L) y
  rw [eval_add_of_sq_eq_zero _ _ _ hsq]
  simp [derivative_map, hinl]
  ring

theorem dual_number_inr_eq_eps_mul_inl {L : Type} [CommRing L] (b : L) :
    (TrivSqZeroExt.inr b : DualNumber L) = DualNumber.eps * TrivSqZeroExt.inl b := by
  ext <;> simp

end vandermonde_dual_numbers

open vandermonde_dual_numbers in
theorem power_series_factorization_lift_hensel_lift_transcendence : vandermonde_dual_numbers := by
  intro main_implication h_intro_var F L _ _ _ _ _ d x₀ σ u γ hd h_min_bound
  classical
  set t := number_field_height_closure.charpoly_coefficient_map d x₀ with ht
  set U : ℚ[X] := ∑ l, C (u l) * X ^ (l : ℕ) with hU
  set G : (PowerSeries L)[X] := monic_poly_from_coeffs_hensel_lift_main_2 (fun l => PowerSeries.map (algebraMap ℚ L) (γ l)) with hG
  have g_in_closure : (monic_poly_from_coeffs_hensel_lift_main_2 t).map (algebraMap ℚ L) = ∏ i, (X - C (σ i x₀)) := by
    rw [ht, charpoly_of_number_field_element x₀ hd, charpoly_product_over_embeddings σ x₀ hd]
  have hsym : ∀ s ∈ hasse_derivative_list d G, PowerSeries.coeff 0 s = 0 → s = 0 := by
    intro s hs h0
    let φ : PowerSeries ℚ →ₐ[ℚ] PowerSeries L := (PowerSeries.map (algebraMap ℚ L)).toRatAlgHom
    have hmem : s ∈ reversed_hasse_list (φ ∘ γ) := List.mem_append_left _ hs
    rw [main_implication.1 _ _ φ d γ] at hmem
    obtain ⟨f, hf, rfl⟩ := List.mem_map.1 hmem
    have rational_in_zmultiples_implies_zero : PowerSeries.coeff 0 f = 0 := by
      apply (algebraMap ℚ L).injective
      simpa [φ] using h0
    rw [h_min_bound.2 f hf rational_in_zmultiples_implies_zero, map_zero]
  obtain ⟨a, w_analytic_at, -, h_c_prime_2⟩ := h_intro_var L d G (vandermonde_monic_degree _).1 (vandermonde_monic_degree _).2 hsym
  have hconst : ∏ j, (X - C (PowerSeries.coeff 0 (a j))) = ∏ i, (X - C (σ i x₀)) := by
    have h := congrArg (Polynomial.map (PowerSeries.constantCoeff (R := L))) w_analytic_at
    have h1 : ∀ l, PowerSeries.constantCoeff (PowerSeries.map (algebraMap ℚ L) (γ l)) =
        algebraMap ℚ L (t l) :=
      fun l => by rw [← (h_min_bound.1 l).1, ← PowerSeries.coeff_zero_eq_constantCoeff_apply,
                    PowerSeries.coeff_map]
    rw [hG, vandermonde_map_ring_hom_vandermonde_dual_numbers] at h
    simp only [h1] at h
    rw [← g_in_closure, vandermonde_map_ring_hom_vandermonde_dual_numbers, h]
    simp [Polynomial.map_prod]
  have hroots : Multiset.map (fun j => PowerSeries.coeff 0 (a j)) Finset.univ.val =
      Multiset.map (fun i => σ i x₀) Finset.univ.val := by
    rw [← roots_of_split_product, hconst, roots_of_split_product]
  obtain ⟨e, he⟩ := multiset_map_eq_implies_permutation _ _ hroots.symm
  refine ⟨fun i => a (e i), ?_, fun i => ⟨he i, ?_⟩⟩
  · rw [w_analytic_at]
    exact (Equiv.prod_comp e fun j => X - C (a j)).symm
  set y := σ i x₀ with hy
  set m := rootMultiplicity x₀ ((monic_poly_from_coeffs_hensel_lift_main_2 t).map (algebraMap ℚ F)) with hm
  have h_support_finite_3 : m = Multiset.count y (Multiset.map (fun i => σ i x₀) Finset.univ.val) := by
    rw [← roots_of_split_product, ← g_in_closure, count_roots, hm,
      eq_rootMultiplicity_map (σ i : F →+* L).injective x₀, Polynomial.map_map]
    congr 2
    exact (σ i).comp_algebraMap
  have hm1 : 1 ≤ m := by
    rw [h_support_finite_3]
    exact Multiset.one_le_count_iff_mem.2 (Multiset.mem_map_of_mem _ (Finset.mem_univ i))
  have hdvd : (X - C (a (e i))) ^ m ∣ G := by
    rw [w_analytic_at, ← Finset.prod_filter_mul_prod_filter_not Finset.univ
      (fun j => PowerSeries.coeff 0 (a j) = y)]
    refine Dvd.dvd.mul_right (dvd_of_eq ?_) _
    have h : ∀ j ∈ Finset.univ.filter (fun j => PowerSeries.coeff 0 (a j) = y),
        X - C (a j) = X - C (a (e i)) := fun j hj => by
      rw [h_c_prime_2 j (e i) ((Finset.mem_filter.1 hj).2.trans (he i).symm)]
    rw [Finset.prod_congr rfl h, Finset.prod_const,
      filter_card_eq_multiset_count (fun j => PowerSeries.coeff 0 (a j)) y, hroots, ← h_support_finite_3]
  have bounded_integral_power_and_root : eval (a (e i)) (hasseDeriv (m - 1) G) = 0 := by
    have h_min_spec : G ≠ 0 := (vandermonde_monic_degree _).1.ne_zero
    have hlt : m - 1 < rootMultiplicity (a (e i)) G := by
      have := (le_rootMultiplicity_iff h_min_spec).2 hdvd
      omega
    have h1 := isRoot_iterate_derivative_of_lt_rootMultiplicity hlt
    rw [← factorial_smul_hasseDeriv, IsRoot.def, LinearMap.smul_apply, eval_smul,
        nsmul_eq_mul] at h1
    have kernel_nonzero : ((m - 1).factorial : PowerSeries L) ≠ 0 := fun h => by
      have h2 := congrArg (PowerSeries.coeff 0) h
      simp [Nat.factorial_ne_zero] at h2
    exact (mul_eq_zero.1 h1).resolve_left kernel_nonzero
  have h_map_eq_meet : G.map (ideal_all_coeffs L) =
      ((monic_poly_from_coeffs_hensel_lift_main_2 t).map (algebraMap ℚ L)).map (TrivSqZeroExt.inlHom L L) +
        C DualNumber.eps * (U.map (algebraMap ℚ L)).map (TrivSqZeroExt.inlHom L L) := by
    have h1 : ∀ l, ideal_all_coeffs L (PowerSeries.map (algebraMap ℚ L) (γ l)) =
        TrivSqZeroExt.inl (algebraMap ℚ L (t l)) + DualNumber.eps * TrivSqZeroExt.inl
            (algebraMap ℚ L (u l)) :=
      fun l => by rw [triv_sq_zero_ext_power_series_truncation, PowerSeries.coeff_map, PowerSeries.coeff_map, (h_min_bound.1 l).1,
                    (h_min_bound.1 l).2,
        dual_number_inr_eq_eps_mul_inl]
    rw [hG, vandermonde_map_ring_hom_vandermonde_dual_numbers, vandermonde_map_ring_hom_vandermonde_dual_numbers, vandermonde_map_ring_hom_vandermonde_dual_numbers, hU]
    simp only [h1, monic_poly_from_coeffs_hensel_lift_main_2, Polynomial.map_sum, Polynomial.map_mul, Polynomial.map_pow, map_X,
      map_C, C_add, C_mul, Finset.mul_sum]
    rw [add_assoc, ← Finset.sum_add_distrib]
    congr 1
    refine Finset.sum_congr rfl fun l _ => ?_
    simp only [TrivSqZeroExt.inlHom_apply]
    ring
  have hfo := congrArg (fun z => (ideal_all_coeffs L z).snd) bounded_integral_power_and_root
  simp only [map_zero, TrivSqZeroExt.snd_zero] at hfo
  rw [← eval_map_apply, ← hasseDeriv_map, h_map_eq_meet, triv_sq_zero_ext_power_series_truncation, he i, map_add, ← smul_eq_C_mul,
    map_smul, smul_eq_C_mul, hasseDeriv_map (TrivSqZeroExt.inlHom L L),
    hasseDeriv_map (TrivSqZeroExt.inlHom L L), eval_dual_number_snd_component, hasseDeriv_map, hasseDeriv_map,
    derivative_map, eval_map_algebraMap, eval_map_algebraMap] at hfo
  have hσ : ∀ P : ℚ[X], aeval (σ i x₀) P = σ i (aeval x₀ P) :=
      fun P => aeval_algHom_apply (σ i) x₀ P
  rw [hσ, hσ] at hfo
  have hF0 : (monic_poly_from_coeffs_hensel_lift_main_2 t).map (algebraMap ℚ F) ≠ 0 := ((vandermonde_monic_degree t).1.map _).ne_zero
  have hD : aeval x₀ (derivative (hasseDeriv (m - 1) (monic_poly_from_coeffs_hensel_lift_main_2 t))) ≠ 0 := by
    intro h0
    rw [← eval_map_algebraMap, ← derivative_map, ← hasseDeriv_map] at h0
    have hcomp := LinearMap.congr_fun (hasseDeriv_comp (R := F) 1 (m - 1))
        ((monic_poly_from_coeffs_hensel_lift_main_2 t).map (algebraMap ℚ F))
    rw [LinearMap.comp_apply, hasseDeriv_one', show 1 + (m - 1) = m by omega, Nat.choose_one_right,
      LinearMap.smul_apply] at hcomp
    rw [hcomp, eval_smul, smul_eq_zero] at h0
    have h3 := eval_iterate_derivative_rootMultiplicity (p := (monic_poly_from_coeffs_hensel_lift_main_2 t).map (algebraMap ℚ F))
        (t := x₀)
    rw [← hm, ← factorial_smul_hasseDeriv, LinearMap.smul_apply, eval_smul] at h3
    have h4 := eval_divByMonic_pow_rootMultiplicity_ne_zero x₀ hF0
    rw [← hm] at h4
    rcases h0 with h0 | h0
    · omega
    · rw [h0, smul_zero] at h3
      exact h4 (by simpa [Nat.factorial_ne_zero] using h3.symm)
  show PowerSeries.coeff 1 (a (e i)) =
    σ i (-aeval x₀ (hasseDeriv (m - 1) U) / aeval x₀ (derivative (hasseDeriv (m - 1) (monic_poly_from_coeffs_hensel_lift_main_2 t))))
  rw [map_div₀, map_neg, eq_div_iff ((map_ne_zero (σ i)).2 hD)]
  linear_combination hfo

end multivariate_polynomial_homogeneous.witt_vector_height_assembly.hensel_lift_transcendence
