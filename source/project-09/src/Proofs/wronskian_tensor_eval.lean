import Proofs.denominator_outside_prime

noncomputable section

namespace bounded_height_framework.computable_polynomial_axioms_and_schanuel

open MvPolynomial Module V.extended_scheme_height_properties

namespace prime_condition_prop

variable {K : Type} [Field K] [CharZero K] {n m : ℕ}

def submodule_x {t : ℕ} (c : Fin t → K) (z : Fin t → Fin m → Fin n → K) : tensor_exterior_power ℚ K n m :=
  ∑ a, c a • (PiTensorProduct.tprod K fun e => kaehler_differential_wedge ℚ n (z a e) : tensor_exterior_power ℚ K n m)

theorem eval_tensor_wronskian_det (δ : Basis (Fin n) K (Derivation ℚ K K)) (ev : tensor_exterior_power ℚ K n m →ₗ[K] K)
    (homogeneous_form_eval_diophantine_approximation_main_2 : ∀ z : Fin m → Fin n → K, ev (PiTensorProduct.tprod K fun e => kaehler_differential_wedge ℚ n (z e)) =
      ∏ e, (Matrix.of fun i j => δ j (z e i)).det)
    {t : ℕ} (c : Fin t → K) (z : Fin t → Fin m → Fin n → K) :
    ev (submodule_x c z) = ∑ a, c a * ∏ e, matrix_determinant_algebraic_height_bounds_5 δ (z a e) := by
  simp [submodule_x, map_sum, map_smul, homogeneous_form_eval_diophantine_approximation_main_2, matrix_determinant_algebraic_height_bounds_5]

theorem taylor_remainder_estimate (δ : Basis (Fin n) K (Derivation ℚ K K)) (O : ValuationSubring K) {y : K}
    (h : y ∈ Submodule.span O {w | ∃ z : Fin m → Fin n → O, w = ∏ e, matrix_determinant_algebraic_height_bounds_5 δ fun a => z e a}) :
    ∃ (t : ℕ) (c : Fin t → K) (z : Fin t → Fin m → Fin n → K), (∀ a, c a ∈ O) ∧
      (∀ a e i, z a e i ∈ O) ∧ y = ∑ a, c a * ∏ e, matrix_determinant_algebraic_height_bounds_5 δ (z a e) := by
  obtain ⟨t, c, g, hg⟩ := Submodule.mem_span_set'.1 h
  choose off_diagonal_block z_decomposition using fun a => (g a).2
  refine ⟨t, fun a => c a, fun a e i => off_diagonal_block a e i, fun a => (c a).2, fun a e i => (off_diagonal_block a e i).2, ?_⟩
  rw [← hg]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [z_decomposition a, Algebra.smul_def]
  rfl

open Classical in
def nonvanishing_extension {N : ℕ} (η : Fin N → K) : Fin (N + 1) → K := Fin.cons 1 fun i => if η i = 0 then 1 else η i

omit [CharZero K] in
theorem nonvanishing_extension_ne_zero {N : ℕ} (η : Fin N → K) (b : Fin (N + 1)) : nonvanishing_extension η b ≠ 0 := by
  refine Fin.cases ?_ (fun i => ?_) b
  · simp [nonvanishing_extension]
  · by_cases h : η i = 0 <;> simp [nonvanishing_extension, h]

theorem adjoin_contains_original {N : ℕ} (η : Fin N → K) (i : Fin N) :
    η i ∈ IntermediateField.adjoin ℚ (Set.range (nonvanishing_extension η)) := by
  by_cases h : η i = 0
  · rw [h]
    exact zero_mem _
  · exact IntermediateField.subset_adjoin _ _ ⟨i.succ, by simp [nonvanishing_extension, h]⟩

def make_from_eta {N : ℕ} (η : Fin N → K) (hη : IntermediateField.adjoin ℚ (Set.range η) = ⊤) :
    generating_tuple_data ℚ K where
  M := N
  x := nonvanishing_extension η
  x_zero := by simp [nonvanishing_extension]
  x_ne := nonvanishing_extension_ne_zero η
  adjoin_eq_top_2 := by
    rw [eq_top_iff, ← hη, IntermediateField.adjoin_le_iff]
    rintro _ ⟨i, rfl⟩
    exact adjoin_contains_original η i

theorem dual_basis_of_independent (homogeneous_form_eval_diophantine_approximation_main_2 : property_v_evaluation_determinant) (δ : Basis (Fin n) K (Derivation ℚ K K))
    (f : Fin (n + 1) → K) (hreg : ∀ i (O : ValuationSubring K), (∀ q : ℚ, (q : K) ∈ O) →
      f i ∈ Submodule.span O {w | ∃ z : Fin m → Fin n → O, w = ∏ e, matrix_determinant_algebraic_height_bounds_5 δ fun a => z e a}) :
    ∃ (ev : tensor_exterior_power ℚ K n m →ₗ[K] K) (ω : Fin (n + 1) → tensor_exterior_power ℚ K n m),
      (∀ z : Fin m → Fin n → K, ev (PiTensorProduct.tprod K fun e => kaehler_differential_wedge ℚ n (z e)) =
        ∏ e, (Matrix.of fun i j => δ j (z e i)).det) ∧ (∀ i, ev (ω i) = f i) ∧
      ∀ i (O : ValuationSubring K), (∀ a : ℚ, algebraMap ℚ K a ∈ O) →
        is_expressible_over_set ℚ n m (O : Set K) (ω i) := by
  choose t c z hc hz hf using fun i => taylor_remainder_estimate δ ⊤ (hreg i ⊤ fun _ => trivial)
  obtain ⟨ev, hinj, term_igvlny⟩ := homogeneous_form_eval_diophantine_approximation_main_2 ℚ K n m δ
  have hω : ∀ i, ev (submodule_x (c i) (z i)) = f i := fun i => (eval_tensor_wronskian_det δ ev term_igvlny _ _).trans (hf i).symm
  refine ⟨ev, fun i => submodule_x (c i) (z i), term_igvlny, hω, fun i O hO => ?_⟩
  obtain ⟨t', c', z', hc', hz', hf'⟩ :=
    taylor_remainder_estimate δ O (hreg i O fun q => by simpa using hO q)
  exact ⟨t', c', z', hc', hz', hinj ((hω i).trans (hf'.trans (eval_tensor_wronskian_det δ ev term_igvlny c' z').symm))⟩

omit [CharZero K] in
theorem product_indexing_lemma {N M : ℕ} (y : Fin (M + 1) → K) (hy : ∀ b, y b ≠ 0)
    (η : Fin N → K) : ∃ (M' : ℕ) (x : Fin (M' + 1) → K) (e : Fin (M + 1) × Fin (N + 1) → Fin (M' + 1)),
      Function.Surjective e ∧ e (0, 0) = 0 ∧ (∀ b, x b ≠ 0) ∧
        ∀ a d, x (e (a, d)) = y a * nonvanishing_extension η d := by
  have hcard : (M + 1) * (N + 1) = M * (N + 1) + N + 1 := by ring
  let e : Fin (M + 1) × Fin (N + 1) ≃ Fin (M * (N + 1) + N + 1) :=
    finProdFinEquiv.trans (finCongr hcard)
  refine ⟨M * (N + 1) + N, fun j => y (e.symm j).1 * nonvanishing_extension η (e.symm j).2, e, e.surjective,
    Fin.ext ?_, fun b => mul_ne_zero (hy _) (nonvanishing_extension_ne_zero η _), fun a d => ?_⟩
  · simp [e]
  · simp

theorem wronskian_decomposition_in_set (δ : Basis (Fin n) K (Derivation ℚ K K)) (ev : tensor_exterior_power ℚ K n m →ₗ[K] K)
    (term_igvlny : ∀ z : Fin m → Fin n → K, ev (PiTensorProduct.tprod K fun e => kaehler_differential_wedge ℚ n (z e)) =
      ∏ e, (Matrix.of fun i j => δ j (z e i)).det) {S : Set K} {ω : tensor_exterior_power ℚ K n m}
    (h : is_expressible_over_set ℚ n m S ω) : ∃ (t : ℕ) (c : Fin t → K) (z : Fin t → Fin m → Fin n → K),
      (∀ a, c a ∈ S) ∧ (∀ a e i, z a e i ∈ S) ∧ ev ω = ∑ a, c a * ∏ e, matrix_determinant_algebraic_height_bounds_5 δ (z a e) := by
  obtain ⟨t, c, z, hc, hz, hω⟩ := h
  exact ⟨t, c, z, hc, hz, (congrArg ev hω).trans (eval_tensor_wronskian_det δ ev term_igvlny c z)⟩

def prime_spectrum_restrict {A B : Subalgebra ℚ K} (hle : A ≤ B) (q : PrimeSpectrum B) : PrimeSpectrum A :=
  ⟨q.asIdeal.comap (Subalgebra.inclusion hle), inferInstance⟩

theorem local_ring_membership_restriction (Y : generating_tuple_data ℚ K) (b₁ : Fin (Y.M + 1)) {B : Subalgebra ℚ K}
    (hle : Y.adjoin_subalgebra b₁ ≤ B) (q : PrimeSpectrum B) {y : K}
    (hy : y ∈ Y.localization_denominators b₁ (prime_spectrum_restrict hle q)) : has_denominator_outside_prime B q y := by
  obtain ⟨s, hs, hsy⟩ := hy
  exact ⟨Subalgebra.inclusion hle s, hs, hle hsy⟩

theorem ev_omega_in_span_of_determinants (δ : Basis (Fin n) K (Derivation ℚ K K)) (ev : tensor_exterior_power ℚ K n m →ₗ[K] K)
    (term_igvlny : ∀ z : Fin m → Fin n → K, ev (PiTensorProduct.tprod K fun e => kaehler_differential_wedge ℚ n (z e)) =
      ∏ e, (Matrix.of fun i j => δ j (z e i)).det) (Y : generating_tuple_data ℚ K) (ω : tensor_exterior_power ℚ K n m)
    (hY : ∀ b (q : PrimeSpectrum (Y.adjoin_subalgebra b)), is_expressible_over_set ℚ n m (Y.localization_denominators b q) ω)
    {M : ℕ} (x : Fin (M + 1) → K) (b : Fin (M + 1)) (b₁ : Fin (Y.M + 1))
    (hle : Y.adjoin_subalgebra b₁ ≤ Algebra.adjoin ℚ (Set.range fun j => x j / x b)) :
    ev ω ∈ Submodule.span (Algebra.adjoin ℚ (Set.range fun j => x j / x b))
      (Set.range fun I : Fin m → Fin n → Fin (M + 1) => ∏ e, matrix_determinant_algebraic_height_bounds_5 δ fun a => x (I e a) / x b) := by
  refine mem_submodule_of_all_primes _ _ fun q' => ?_
  obtain ⟨t', c', z', hc', hz', h_omega_ge_half⟩ := wronskian_decomposition_in_set δ ev term_igvlny (hY b₁ (prime_spectrum_restrict hle q'))
  rw [h_omega_ge_half]
  exact span_membership_local_ring δ (fun j => x j / x b) q' c' z'
    (fun a => local_ring_membership_restriction Y b₁ hle q' (hc' a))
    fun a e' j => local_ring_membership_restriction Y b₁ hle q' (hz' a e' j)

end prime_condition_prop

open prime_condition_prop in
theorem prime_condition_prop_holds : prime_condition_prop := by
  intro homogeneous_form_eval_diophantine_approximation_main_2 infimum_related_value K _ _ n N δ η hn hη hgen
  obtain ⟨m, f, hind, hreg⟩ := hgen n δ hn
  obtain ⟨ev, ω, term_igvlny, hω, complex_sign_to_zmod2⟩ := dual_basis_of_independent homogeneous_form_eval_diophantine_approximation_main_2 δ f hreg
  obtain ⟨Y, hY⟩ := infimum_related_value ℚ K n m (n + 1) ω ⟨make_from_eta η hη⟩ complex_sign_to_zmod2
  obtain ⟨M, x, e, he, he0, coord_ne_zero, hx⟩ := product_indexing_lemma Y.x Y.x_ne η
  refine ⟨M, m, x, f, ?_, coord_ne_zero, fun i => ?_, hind, fun i b => ?_⟩
  · rw [← he0, hx, Y.x_zero]
    simp [nonvanishing_extension]
  · by_cases h : η i = 0
    · exact Or.inl h
    · refine Or.inr ⟨e (0, i.succ), ?_⟩
      rw [hx, Y.x_zero]
      simp [nonvanishing_extension, h]
  · obtain ⟨⟨b₁, d₁⟩, rfl⟩ := he b
    rw [← hω i]
    refine ev_omega_in_span_of_determinants δ ev term_igvlny Y (ω i) (hY i) x _ b₁ (Algebra.adjoin_le ?_)
    rintro _ ⟨a, rfl⟩
    refine Algebra.subset_adjoin ⟨e (a, d₁), ?_⟩
    show x (e (a, d₁)) / x (e (b₁, d₁)) = Y.x a / Y.x b₁
    rw [hx, hx]
    exact mul_div_mul_right _ _ (nonvanishing_extension_ne_zero η d₁)

end bounded_height_framework.computable_polynomial_axioms_and_schanuel
