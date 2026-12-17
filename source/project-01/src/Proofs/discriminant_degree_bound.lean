import Proofs.schneider_transcendence_height

noncomputable section

open MvPolynomial NumberField Module Height

namespace bounded_height_framework_2.schneider_transcendence_height.algebraic_integer_height_bounds

private lemma monic_root_in_nontrivial_ring_implies_positive_degree {A : Type*} [CommRing A] [Nontrivial A] {n : ℕ}
    {g : Polynomial ℤ} (hg : g.Monic) (total_coeff_degree : g.natDegree = n) {y : A}
    (hy : Polynomial.aeval y g = 0) : 0 < n := by
  rcases Nat.eq_zero_or_pos n with h | h
  · rw [h, Polynomial.Monic.natDegree_eq_zero hg] at total_coeff_degree
    simp [total_coeff_degree] at hy
  · exact h

private lemma root_magnitude_bound_by_coefficients {n : ℕ} {g : Polynomial ℤ} {B : ℝ} (hg : g.Monic)
    (total_coeff_degree : g.natDegree = n) (hB0 : 0 ≤ B) (hB : ∀ i < n, |(g.coeff i : ℝ)| ≤ B) {z : ℂ}
    (hz : Polynomial.aeval z g = 0) : ‖z‖ ≤ 1 + n * B := by
  by_contra h
  rw [not_le] at h
  have quadratic_form_real_part_nonnegativity : (0 : ℝ) ≤ n * B := mul_nonneg (Nat.cast_nonneg n) hB0
  have h1 : 1 < ‖z‖ := by linarith
  have hlead : g.coeff n = 1 := by rw [← total_coeff_degree]; exact hg.coeff_natDegree
  have hsum : (∑ i ∈ Finset.range n, (g.coeff i : ℂ) * z ^ i) + z ^ n = 0 := by
    rw [← hz, Polynomial.aeval_eq_sum_range, total_coeff_degree, Finset.sum_range_succ, hlead]
    simp [zsmul_eq_mul]
  rcases n with _ | n
  · simp at hsum
  have hle : ‖z‖ ^ (n + 1) ≤ (n + 1 : ℕ) * B * ‖z‖ ^ n := by
    have heq : z ^ (n + 1) = -∑ i ∈ Finset.range (n + 1), (g.coeff i : ℂ) * z ^ i := by
      linear_combination hsum
    calc ‖z‖ ^ (n + 1) = ‖∑ i ∈ Finset.range (n + 1), (g.coeff i : ℂ) * z ^ i‖ := by
          rw [← norm_pow, heq, norm_neg]
      _ ≤ ∑ i ∈ Finset.range (n + 1), ‖(g.coeff i : ℂ) * z ^ i‖ := norm_sum_le _ _
      _ ≤ ∑ _i ∈ Finset.range (n + 1), B * ‖z‖ ^ n := by
          refine Finset.sum_le_sum fun i hi => ?_
          rw [norm_mul, norm_pow, Complex.norm_intCast]
          have hi' : i < n + 1 := Finset.mem_range.1 hi
          exact mul_le_mul (hB i hi') (pow_le_pow_right₀ h1.le (by omega)) (by positivity) hB0
      _ = (n + 1 : ℕ) * B * ‖z‖ ^ n := by
          rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]; ring
  have hpos : 0 < ‖z‖ ^ n := by positivity
  have : ‖z‖ ≤ (n + 1 : ℕ) * B := by
    rw [pow_succ] at hle
    exact le_of_mul_le_mul_right (by linarith) hpos
  linarith

private lemma power_in_span_of_lower_powers {E : Type*} [Field E] [CharZero E] {n : ℕ} {g : Polynomial ℤ}
    (hg : g.Monic) (total_coeff_degree : g.natDegree = n) {y : E} (hy : Polynomial.aeval y g = 0) (e : ℕ) :
    y ^ e ∈ Submodule.span ℚ (Set.range fun i : Fin n => y ^ (i : ℕ)) := by
  set G := g.map (algebraMap ℤ ℚ) with hG
  have measurable_g : G.Monic := hg.map _
  have h_log_height_bound_17 : G.natDegree = n := by rw [hG, hg.natDegree_map, total_coeff_degree]
  have h_g_exists_2 : Polynomial.aeval y G = 0 := by rw [hG, Polynomial.aeval_map_algebraMap, hy]
  have wronskian_valuation_bounds : G ≠ 1 := by
    intro h
    rw [h, map_one] at h_g_exists_2
    exact one_ne_zero h_g_exists_2
  have hlt : (Polynomial.X ^ e %ₘ G).natDegree < n :=
    h_log_height_bound_17 ▸ Polynomial.natDegree_modByMonic_lt _ measurable_g wronskian_valuation_bounds
  have complex_sign_to_zmod2 : y ^ e = Polynomial.aeval y (Polynomial.X ^ e %ₘ G) := by
    rw [Polynomial.aeval_modByMonic_eq_self_of_root h_g_exists_2]; simp
  rw [complex_sign_to_zmod2, Polynomial.aeval_eq_sum_range' hlt]
  refine Submodule.sum_mem _ fun i hi => Submodule.smul_mem _ _ (Submodule.subset_span ?_)
  exact ⟨⟨i, Finset.mem_range.1 hi⟩, rfl⟩

private def monomial_product_algebraic_integer_height_bounds {E : Type*} [Field E] {m n : ℕ} (x : Fin m → E)
    (α : Fin m → Fin n) : E :=
  ∏ k, x k ^ (α k : ℕ)

private lemma monomials_span_full_algebra {E : Type*} [Field E] [CharZero E] {n m : ℕ}
    {g : Polynomial ℤ} {x : Fin m → E} (hg : g.Monic) (total_coeff_degree : g.natDegree = n)
    (hx : ∀ k, Polynomial.aeval (x k) g = 0) (hgen : Algebra.adjoin ℚ (Set.range x) = ⊤) :
    Submodule.span ℚ (Set.range (monomial_product_algebraic_integer_height_bounds (n := n) x)) = ⊤ := by
  classical
  let S := Submodule.span ℚ (Set.range (monomial_product_algebraic_integer_height_bounds (n := n) x))
  have hmul : ∀ k, ∀ s ∈ S, x k * s ∈ S := by
    intro k
    have key : ∀ α : Fin m → Fin n, x k * monomial_product_algebraic_integer_height_bounds x α ∈ S := by
      intro α
      let R := ∏ j ∈ Finset.univ.erase k, x j ^ (α j : ℕ)
      have hα : monomial_product_algebraic_integer_height_bounds x α = x k ^ (α k : ℕ) * R :=
        (Finset.mul_prod_erase _ _ (Finset.mem_univ k)).symm
      have h_update_col : ∀ i : Fin n, x k ^ (i : ℕ) * R ∈ S := by
        intro i
        have h : monomial_product_algebraic_integer_height_bounds x (Function.update α k i) = x k ^ (i : ℕ) * R := by
          rw [monomial_product_algebraic_integer_height_bounds, ← Finset.mul_prod_erase _ _ (Finset.mem_univ k),
            Function.update_self]
          congr 1
          refine Finset.prod_congr rfl fun j hj => ?_
          rw [Function.update_of_ne (Finset.ne_of_mem_erase hj)]
        rw [← h]
        exact Submodule.subset_span ⟨_, rfl⟩
      have h_deformation : Submodule.span ℚ (Set.range fun i : Fin n => x k ^ (i : ℕ)) ≤
          S.comap (LinearMap.mulRight ℚ R) := by
        rw [Submodule.span_le]
        rintro _ ⟨i, rfl⟩
        exact h_update_col i
      have h := h_deformation (power_in_span_of_lower_powers hg total_coeff_degree (hx k) ((α k : ℕ) + 1))
      rw [hα, ← mul_assoc, ← pow_succ']
      exact h
    have hS : S ≤ S.comap (LinearMap.mulLeft ℚ (x k)) :=
      Submodule.span_le.2 (by rintro _ ⟨α, rfl⟩; exact key α)
    exact fun s hs => hS hs
  have house_one_le_one_house_function_and_theta_polynomials : (1 : E) ∈ S := by
    refine Submodule.subset_span ⟨fun k => ⟨0, monic_root_in_nontrivial_ring_implies_positive_degree hg total_coeff_degree (hx k)⟩, ?_⟩
    simp [monomial_product_algebraic_integer_height_bounds]
  have nonvanishing_persists_on_closed_ball_valuation_transfer_conjugat : (Submonoid.closure (Set.range x) : Set E) ⊆ S := by
    intro z hz
    induction hz using Submonoid.closure_induction_left with
    | one => exact house_one_le_one_house_function_and_theta_polynomials
    | mul_left a ha b hb ih =>
      obtain ⟨k, rfl⟩ := ha
      exact hmul k _ ih
  have h : Subalgebra.toSubmodule (Algebra.adjoin ℚ (Set.range x)) ≤ S := by
    rw [Algebra.adjoin_eq_span]
    exact Submodule.span_le.2 nonvanishing_persists_on_closed_ball_valuation_transfer_conjugat
  rw [hgen, Algebra.top_toSubmodule] at h
  exact eq_top_iff.2 h

private lemma monomial_embedding_bound {E : Type*} [Field E] [NumberField E] {n m : ℕ}
    {g : Polynomial ℤ} {x : Fin m → E} {B : ℝ} (hg : g.Monic) (total_coeff_degree : g.natDegree = n)
    (hx : ∀ k, Polynomial.aeval (x k) g = 0) (hB0 : 0 ≤ B) (hB : ∀ i < n, |(g.coeff i : ℝ)| ≤ B)
    (σ : E →ₐ[ℚ] ℂ) (α : Fin m → Fin n) :
    ‖σ (monomial_product_algebraic_integer_height_bounds x α)‖ ≤ (1 + n * B) ^ (n * m) := by
  have h1 : (1 : ℝ) ≤ 1 + n * B := by
    have : (0 : ℝ) ≤ n * B := mul_nonneg (Nat.cast_nonneg n) hB0
    linarith
  have bounded_integral_power_and_root : ∀ k, ‖σ (x k)‖ ≤ 1 + n * B := fun k =>
    root_magnitude_bound_by_coefficients hg total_coeff_degree hB0 hB (by
      simpa [hx k] using Polynomial.aeval_algHom_apply (σ.restrictScalars ℤ) (x k) g)
  calc ‖σ (monomial_product_algebraic_integer_height_bounds x α)‖ = ∏ k, ‖σ (x k)‖ ^ (α k : ℕ) := by
        simp [monomial_product_algebraic_integer_height_bounds, map_prod, norm_prod, norm_pow]
    _ ≤ ∏ _k : Fin m, (1 + n * B) ^ n := by
        refine Finset.prod_le_prod₀ (fun k _ => by positivity) fun k _ => ?_
        exact (pow_le_pow_left₀ (norm_nonneg _) (bounded_integral_power_and_root k) _).trans
          (pow_le_pow_right₀ h1 (α k).isLt.le)
    _ = (1 + n * B) ^ (n * m) := by
        rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin, ← pow_mul]

private lemma discriminant_bound_by_integral_basis {E : Type*} [Field E] [NumberField E]
    {κ : Type*} [Fintype κ] [DecidableEq κ] (b : Basis κ ℚ E) (hb : ∀ i, IsIntegral ℤ (b i)) :
    |(discr E : ℚ)| ≤ |Algebra.discr ℚ b| := by
  classical
  let e := (integralBasis E).reindex ((integralBasis E).indexEquiv b)
  have he : Algebra.discr ℚ e = discr E := by
    rw [coe_discr, Basis.coe_reindex, Algebra.discr_reindex]
  have hd : Algebra.discr ℚ b = (e.toMatrix b).det ^ 2 * discr E := by
    rw [← he, ← Algebra.discr_of_matrix_vecMul]
    congr 1
    exact (e.toMatrix_map_vecMul b).symm
  have hint : ∀ i j, IsIntegral ℤ (e.toMatrix b i j) := by
    intro i j
    rw [Basis.toMatrix_apply, Basis.repr_reindex_apply]
    let y : 𝓞 E := ⟨b j, (mem_integralClosure_iff ℤ E).2 (hb j)⟩
    have hy : algebraMap (𝓞 E) E y = b j := rfl
    have key := integralBasis_repr_apply (K := E) y (((integralBasis E).indexEquiv b).symm i)
    rw [hy] at key
    rw [key]
    exact isIntegral_algebraMap
  obtain ⟨r, hr⟩ := IsIntegrallyClosed.isIntegral_iff.1 (IsIntegral.det hint)
  have kernel_nonzero : Algebra.discr ℚ b ≠ 0 := Algebra.discr_not_zero_of_basis ℚ b
  have hr0 : r ≠ 0 := by
    rintro rfl
    rw [hd, ← hr] at kernel_nonzero
    simp at kernel_nonzero
  have hr1 : (1 : ℚ) ≤ (r : ℚ) ^ 2 := by
    have : (1 : ℤ) ≤ r ^ 2 := by
      have := Int.one_le_abs hr0
      nlinarith [abs_mul_abs_self r, sq_abs r]
    exact_mod_cast this
  rw [hd, ← hr, abs_mul, algebraMap_int_eq, eq_intCast,
    abs_of_nonneg (by positivity : (0 : ℚ) ≤ (r : ℚ) ^ 2)]
  exact le_mul_of_one_le_left (abs_nonneg _) hr1

theorem degree_and_discriminant_bound_from_monic_poly {E : Type} [Field E] [NumberField E] {n m : ℕ} {g : Polynomial ℤ}
    {x : Fin m → E} {B : ℝ} (hg : g.Monic) (total_coeff_degree : g.natDegree = n)
    (hx : ∀ k, Polynomial.aeval (x k) g = 0) (hgen : Algebra.adjoin ℚ (Set.range x) = ⊤)
    (hB0 : 0 ≤ B) (hB : ∀ i < n, |(g.coeff i : ℝ)| ≤ B) :
    finrank ℚ E ≤ n ^ m ∧
      Real.log |(discr E : ℝ)| ≤
        2 * (n ^ m : ℝ) * (Real.log (n ^ m : ℝ) + n * m * Real.log (1 + n * B)) := by
  classical
  have h_deformation := monomials_span_full_algebra hg total_coeff_degree hx hgen
  have hrank : finrank ℚ E ≤ n ^ m := by
    have h := finrank_range_le_card (R := ℚ) (monomial_product_algebraic_integer_height_bounds (n := n) x)
    rw [Set.finrank, h_deformation, finrank_top] at h
    simpa using h
  refine ⟨hrank, ?_⟩
  obtain ⟨t, ht, height_one_spectrum_of_maximal, hli⟩ :=
    exists_linearIndependent ℚ (Set.range (monomial_product_algebraic_integer_height_bounds (n := n) x))
  have htop : ⊤ ≤ Submodule.span ℚ (Set.range ((↑) : t → E)) := by
    rw [Subtype.range_coe, height_one_spectrum_of_maximal, h_deformation]
  let b := Basis.mk hli htop
  have : Finite t := (Set.finite_range _).subset ht
  let _ : Fintype t := Fintype.ofFinite t
  have h_monomial_exists : ∀ i, ∃ α, monomial_product_algebraic_integer_height_bounds x α = b i := fun i => by
    obtain ⟨α, hα⟩ := ht i.2
    exact ⟨α, by rw [hα, Basis.mk_apply]⟩
  have h_is_integral_12 : ∀ k, IsIntegral ℤ (x k) := fun k =>
    ⟨g, hg, by rw [← Polynomial.aeval_def]; exact hx k⟩
  have h_linear_comb_integral : ∀ i, IsIntegral ℤ (b i) := by
    intro i
    obtain ⟨α, hα⟩ := h_monomial_exists i
    rw [← hα, monomial_product_algebraic_integer_height_bounds]
    exact IsIntegral.prod _ fun k _ => (h_is_integral_12 k).pow _
  set d := Fintype.card t with hd
  have d_le_e : finrank ℚ E = d := finrank_eq_card_basis b
  let e : t ≃ (E →ₐ[ℚ] ℂ) := Fintype.equivOfCardEq (by rw [AlgHom.card, d_le_e])
  have hdisc := Algebra.discr_eq_det_embeddingsMatrixReindex_pow_two ℚ ℂ b e
  set c : ℝ := (1 + n * B) ^ (n * m) with hc
  have h1 : (1 : ℝ) ≤ 1 + n * B := by
    have : (0 : ℝ) ≤ n * B := mul_nonneg (Nat.cast_nonneg n) hB0
    linarith
  have hc0 : 0 < c := pow_pos (by linarith) _
  let abv : AbsoluteValue ℂ ℝ := IsAbsoluteValue.toAbsoluteValue (norm : ℂ → ℝ)
  have hentry : ∀ i j, abv (Algebra.embeddingsMatrixReindex ℚ ℂ b e i j) ≤ c := by
    intro i j
    obtain ⟨α, hα⟩ := h_monomial_exists i
    simp only [abv, IsAbsoluteValue.toAbsoluteValue_apply, Algebra.embeddingsMatrixReindex,
      Algebra.embeddingsMatrix, Matrix.reindex_apply, Matrix.submatrix_apply, Equiv.refl_symm,
      Equiv.refl_apply, Equiv.symm_symm, Matrix.of_apply, ← hα]
    exact monomial_embedding_bound hg total_coeff_degree hx hB0 hB _ α
  have det_bound_divisibility := Matrix.det_le hentry
  simp only [abv, IsAbsoluteValue.toAbsoluteValue_apply, nsmul_eq_mul] at det_bound_divisibility
  rw [← hd] at det_bound_divisibility
  have h2 : ((|Algebra.discr ℚ b| : ℚ) : ℝ) =
      ‖(Algebra.embeddingsMatrixReindex ℚ ℂ b e).det‖ ^ 2 := by
    rw [← norm_pow, ← hdisc]
    simp
  have hD : |(discr E : ℝ)| ≤ ((d.factorial : ℝ) * c ^ d) ^ 2 := by
    have h := (Rat.cast_le (K := ℝ)).2 (discriminant_bound_by_integral_basis b h_linear_comb_integral)
    rw [h2] at h
    refine le_trans (by simpa using h) ?_
    exact pow_le_pow_left₀ (norm_nonneg _) det_bound_divisibility 2
  have hpos : 0 < |(discr E : ℝ)| := abs_pos.2 (Int.cast_ne_zero.2 (discr_ne_zero E))
  have nonvanishing_log_representation := Real.log_le_log hpos hD
  set L := Real.log (1 + n * B) with hL
  have l_pos : 0 ≤ L := Real.log_nonneg h1
  have log_smooth : Real.log (((d.factorial : ℝ) * c ^ d) ^ 2) =
      2 * (Real.log (d.factorial : ℝ) + d * (n * m * L)) := by
    rw [Real.log_pow, Real.log_mul (Nat.cast_pos.2 (Nat.factorial_pos _)).ne' (pow_pos hc0 _).ne',
      Real.log_pow, hc, Real.log_pow]
    push_cast
    ring
  have moller_column_decomposition : 1 ≤ d := d_le_e ▸ Module.finrank_pos
  have h_one_le_d : (1 : ℝ) ≤ d := by exact_mod_cast moller_column_decomposition
  have term_cwfaqo : (d : ℝ) ≤ (n : ℝ) ^ m := by
    have : d ≤ n ^ m := d_le_e ▸ hrank
    exact_mod_cast this
  have hfac : Real.log (d.factorial : ℝ) ≤ d * Real.log d := by
    rw [← Real.log_pow]
    refine Real.log_le_log (Nat.cast_pos.2 (Nat.factorial_pos _)) ?_
    exact_mod_cast Nat.factorial_le_pow d
  have iterated_deriv_eq : (d : ℝ) * Real.log d ≤ (n : ℝ) ^ m * Real.log ((n : ℝ) ^ m) :=
    mul_le_mul term_cwfaqo (Real.log_le_log (by linarith) term_cwfaqo) (Real.log_nonneg h_one_le_d) (by linarith)
  have hdm : (d : ℝ) * (n * m * L) ≤ (n : ℝ) ^ m * (n * m * L) :=
    mul_le_mul_of_nonneg_right term_cwfaqo (by positivity)
  rw [log_smooth] at nonvanishing_log_representation
  linarith

end bounded_height_framework_2.schneider_transcendence_height.algebraic_integer_height_bounds
