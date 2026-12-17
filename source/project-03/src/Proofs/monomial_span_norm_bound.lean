module
public import Proofs.uniform_approximation_chain

@[expose] public section

open NumberField Module Height

namespace valuation_height_bounds_3.entropy_axioms_and_sumset_bounds.growth_bound_monotonicity

private def products_of_at_most_k {K : Type*} [Mul K] [One K] {k : ℕ} (v : Fin k → K) : ℕ → Set K
  | 0 => {1}
  | n + 1 => products_of_at_most_k v n ∪ ⋃ i, (fun x => v i * x) '' products_of_at_most_k v n

variable {K : Type*} [Field K] [NumberField K]

private lemma sigma_norm_le_mul_height (σ : K →+* ℂ) (x : K) : ‖σ x‖ ≤ mulHeight₁ x := by
  classical
  set w := InfinitePlace.mk σ
  have h1 : ∀ v : InfinitePlace K, 1 ≤ max (v x) 1 ^ v.mult := fun v => one_le_pow₀ (le_max_right _ _)
  have hw : ‖σ x‖ ≤ max (w x) 1 ^ w.mult := by
    rw [← InfinitePlace.apply σ x]
    exact (le_max_left _ _).trans (le_self_pow₀ (le_max_right _ _) w.mult_ne_zero)
  rw [NumberField.mulHeight₁_eq]
  calc ‖σ x‖ ≤ max (w x) 1 ^ w.mult := hw
    _ ≤ ∏ v : InfinitePlace K, max (v x) 1 ^ v.mult := by
        rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ w)]
        exact le_mul_of_one_le_right (zero_le_one.trans (h1 w)) (Finset.one_le_prod₀ fun v _ => h1 v)
    _ ≤ _ := le_mul_of_one_le_right (zero_le_one.trans (Finset.one_le_prod₀ fun v _ => h1 v))
        (one_le_finprod fun v => le_max_right _ _)

private lemma discr_le_algebra_discr_height_and_lattice_definitions {ι : Type*} [Fintype ι] [DecidableEq ι] (b : Basis ι ℚ K)
    (hb : ∀ i, IsIntegral ℤ (b i)) : |(discr K : ℚ)| ≤ |Algebra.discr ℚ b| := by
  classical
  let e' := (integralBasis K).reindex ((integralBasis K).indexEquiv b)
  have hP : ∀ i j, IsIntegral ℤ (e'.toMatrix b i j) := by
    intro i j
    rw [Basis.toMatrix_apply]
    obtain ⟨x, hx⟩ := (IsIntegralClosure.isIntegral_iff (A := 𝓞 K)).mp (hb j)
    rw [← hx, Basis.repr_reindex, Finsupp.equivMapDomain_apply, integralBasis_repr_apply]
    exact isIntegral_algebraMap
  obtain ⟨z, hz⟩ := IsIntegrallyClosed.isIntegral_iff.1 (IsIntegral.det fun i j => hP i j)
  have key : Algebra.discr ℚ b = (z : ℚ) ^ 2 * (discr K : ℚ) := by
    conv_lhs => rw [← e'.toMatrix_map_vecMul b]
    rw [Algebra.discr_of_matrix_vecMul, ← hz, coe_discr]
    simp [e', Basis.coe_reindex, Algebra.discr_reindex]
  have norm_nonneg_z : z ≠ 0 := by
    rintro rfl
    exact Algebra.discr_not_zero_of_basis ℚ b (by simpa using key)
  have coordinate_satisfies_H : (1 : ℚ) ≤ (z : ℚ) ^ 2 := by
    have : (1 : ℤ) ≤ z ^ 2 := by
      have := sq_pos_of_ne_zero norm_nonneg_z
      omega
    exact_mod_cast this
  rw [key, abs_mul, abs_of_nonneg (sq_nonneg (z : ℚ))]
  exact le_mul_of_one_le_left (abs_nonneg _) coordinate_satisfies_H

private lemma discr_bound_via_embeddings {ι : Type*} [Fintype ι] [DecidableEq ι] (b : Basis ι ℚ K)
    (hb : ∀ i, IsIntegral ℤ (b i)) {M : ℝ} (hM : ∀ i (σ : K →+* ℂ), ‖σ (b i)‖ ≤ M) :
    |(discr K : ℝ)| ≤ ((finrank ℚ K).factorial * M ^ finrank ℚ K) ^ 2 := by
  classical
  have hcard : Fintype.card ι = finrank ℚ K := (finrank_eq_card_basis b).symm
  let eq : ι ≃ (K →ₐ[ℚ] ℂ) := Fintype.equivOfCardEq (by rw [AlgHom.card, hcard])
  have h := Algebra.discr_eq_det_embeddingsMatrixReindex_pow_two ℚ ℂ (⇑b) eq
  have det_bound_divisibility : ‖(Algebra.embeddingsMatrixReindex ℚ ℂ (⇑b) eq).det‖ ≤
      (finrank ℚ K).factorial * M ^ finrank ℚ K := by
    have := Matrix.det_le (abv := NormedField.toAbsoluteValue ℂ)
      (A := Algebra.embeddingsMatrixReindex ℚ ℂ (⇑b) eq) (x := M) ?_
    · simpa [hcard] using this
    · intro i j
      simpa [Algebra.embeddingsMatrixReindex, Algebra.embeddingsMatrix] using hM i (eq j).toRingHom
  have h2 : |(Algebra.discr ℚ b : ℝ)| = ‖(Algebra.embeddingsMatrixReindex ℚ ℂ (⇑b) eq).det‖ ^ 2 := by
    rw [← norm_pow, ← h]
    simp
  have h1 := discr_le_algebra_discr_height_and_lattice_definitions b hb
  calc |(discr K : ℝ)| = ((|(discr K : ℚ)| : ℚ) : ℝ) := by push_cast; rfl
    _ ≤ |(Algebra.discr ℚ b : ℝ)| := by exact_mod_cast h1
    _ = _ := h2
    _ ≤ _ := pow_le_pow_left₀ (norm_nonneg _) det_bound_divisibility 2

omit [NumberField K] in
private lemma monomial_set_monotone {k : ℕ} (v : Fin k → K) {m n : ℕ} (h : m ≤ n) :
    products_of_at_most_k v m ⊆ products_of_at_most_k v n := by
  induction h with
  | refl => exact le_rfl
  | step _ ih => exact ih.trans Set.subset_union_left

omit [NumberField K] in
private lemma integral_in_monomial_span {k : ℕ} {v : Fin k → K} (boolean_component_weight : ∀ i, IsIntegral ℤ (v i))
    {n : ℕ} {x : K} (hx : x ∈ products_of_at_most_k v n) : IsIntegral ℤ x := by
  induction n generalizing x with
  | zero =>
    rw [products_of_at_most_k, Set.mem_singleton_iff] at hx
    exact hx ▸ isIntegral_one
  | succ n ih =>
    rcases hx with hx | hx
    · exact ih hx
    · obtain ⟨i, y, hy, rfl⟩ := by simpa using hx
      exact (boolean_component_weight i).mul (ih hy)

omit [NumberField K] in
private lemma norm_bound_monomial_span {k : ℕ} {v : Fin k → K} {R : ℝ} (hR : 1 ≤ R) (σ : K →+* ℂ)
    (boolean_component_weight : ∀ i, ‖σ (v i)‖ ≤ R) {n : ℕ} {x : K} (hx : x ∈ products_of_at_most_k v n) : ‖σ x‖ ≤ R ^ n := by
  induction n generalizing x with
  | zero =>
    rw [products_of_at_most_k, Set.mem_singleton_iff] at hx
    simp [hx]
  | succ n ih =>
    rcases hx with hx | hx
    · exact (ih hx).trans (pow_le_pow_right₀ hR n.le_succ)
    · obtain ⟨i, y, hy, rfl⟩ := by simpa using hx
      rw [map_mul, norm_mul, pow_succ']
      exact mul_le_mul (boolean_component_weight i) (ih hy) (norm_nonneg _) (zero_le_one.trans hR)

private lemma mul_stays_in_next_span {k : ℕ} (v : Fin k → K) (i : Fin k) {n : ℕ} {x : K}
    (hx : x ∈ Submodule.span ℚ (products_of_at_most_k v n)) :
    v i * x ∈ Submodule.span ℚ (products_of_at_most_k v (n + 1)) := by
  have hle : Submodule.map (LinearMap.mulLeft ℚ (v i)) (Submodule.span ℚ (products_of_at_most_k v n)) ≤
      Submodule.span ℚ (products_of_at_most_k v (n + 1)) := by
    rw [Submodule.map_span]
    apply Submodule.span_mono
    rintro _ ⟨y, hy, rfl⟩
    exact Or.inr (Set.mem_iUnion.2 ⟨i, y, hy, rfl⟩)
  exact hle (Submodule.mem_map_of_mem hx)

private lemma span_stabilizes_implies_full {k : ℕ} {v : Fin k → K}
    (boolean_component_weight : Algebra.adjoin ℚ (Set.range v) = ⊤) {n : ℕ}
    (h : Submodule.span ℚ (products_of_at_most_k v (n + 1)) = Submodule.span ℚ (products_of_at_most_k v n)) :
    Submodule.span ℚ (products_of_at_most_k v n) = ⊤ := by
  have key : ∀ y ∈ Algebra.adjoin ℚ (Set.range v), ∀ m ∈ Submodule.span ℚ (products_of_at_most_k v n),
      y * m ∈ Submodule.span ℚ (products_of_at_most_k v n) := by
    intro y hy
    induction hy using Algebra.adjoin_induction with
    | mem x hx =>
      obtain ⟨i, rfl⟩ := hx
      intro m hm
      rw [← h]
      exact mul_stays_in_next_span v i hm
    | algebraMap q =>
      intro m hm
      rw [Algebra.algebraMap_eq_smul_one, smul_mul_assoc, one_mul]
      exact Submodule.smul_mem _ q hm
    | add x y _ _ hx hy =>
      intro m hm
      rw [add_mul]
      exact Submodule.add_mem _ (hx m hm) (hy m hm)
    | mul x y _ _ hx hy =>
      intro m hm
      rw [mul_assoc]
      exact hx _ (hy m hm)
  have one_mem : (1 : K) ∈ Submodule.span ℚ (products_of_at_most_k v n) :=
    Submodule.subset_span (monomial_set_monotone v (Nat.zero_le n) (show (1 : K) ∈ products_of_at_most_k v 0 from rfl))
  rw [eq_top_iff]
  intro y _
  simpa using key y (boolean_component_weight ▸ Algebra.mem_top) 1 one_mem

private lemma products_span_when_adjoin_top {k : ℕ} (v : Fin k → K) (boolean_component_weight : Algebra.adjoin ℚ (Set.range v) = ⊤) :
    Submodule.span ℚ (products_of_at_most_k v (finrank ℚ K - 1)) = ⊤ := by
  have step : ∀ n, Submodule.span ℚ (products_of_at_most_k v n) = ⊤ ∨
      n + 1 ≤ finrank ℚ (Submodule.span ℚ (products_of_at_most_k v n)) := by
    intro n
    induction n with
    | zero =>
      right
      rw [show products_of_at_most_k v 0 = {1} from rfl, finrank_span_singleton one_ne_zero]
    | succ n ih =>
      by_cases htop : Submodule.span ℚ (products_of_at_most_k v (n + 1)) = ⊤
      · exact Or.inl htop
      right
      have hmono := Submodule.span_mono (R := ℚ) (monomial_set_monotone v n.le_succ)
      have kernel_nonzero : Submodule.span ℚ (products_of_at_most_k v n) ≠ ⊤ := fun h' =>
        htop (eq_top_iff.2 (h' ▸ hmono))
      rcases ih with ih | ih
      · exact absurd ih kernel_nonzero
      have hlt : Submodule.span ℚ (products_of_at_most_k v n) < Submodule.span ℚ (products_of_at_most_k v (n + 1)) :=
        lt_of_le_of_ne hmono fun h' => kernel_nonzero (span_stabilizes_implies_full boolean_component_weight h'.symm)
      have := Submodule.finrank_lt_finrank_of_lt hlt
      omega
  rcases step (finrank ℚ K - 1) with h | h
  · exact h
  apply Submodule.eq_top_of_finrank_eq
  have := Submodule.finrank_le (Submodule.span ℚ (products_of_at_most_k v (finrank ℚ K - 1)))
  have : 0 < finrank ℚ K := finrank_pos
  omega

private theorem discr_log_upper_bound (r : ℕ) (K : Type) [Field K] [NumberField K] (k : ℕ) (u : Fin k → K) (T : ℝ)
    (hr : finrank ℚ K ≤ r) (hT : 0 ≤ T) (hu : IntermediateField.adjoin ℚ (Set.range u) = ⊤)
    (hT' : ∀ j, degree_weight_finsupp (u j) ≤ T) :
    Real.log |(discr K : ℝ)| ≤ finrank ℚ K * (4 * r ^ 2 * T + 2 * Real.log r.factorial) := by
  classical
  set d := finrank ℚ K with hd
  have moller_character_formula : 0 < d := finrank_pos
  have hdR : (0 : ℝ) < d := by exact_mod_cast moller_character_formula
  choose n quadratic_form_real_part_nonnegativity hnle h_is_integral_16 using fun j => exists_nat_le_mulHeight₁ (u j)
  set v : Fin k → K := fun j => (n j : K) * u j with v_def_x
  have hH : ∀ j, mulHeight₁ (u j) ≤ Real.exp (d * T) := by
    intro j
    have h := hT' j
    rw [degree_weight_finsupp, div_le_iff₀ hdR] at h
    rw [← Real.exp_log (mulHeight₁_pos (u j))]
    exact Real.exp_le_exp.2 (by rw [← logHeight₁_eq_log_mulHeight₁]; linarith)
  set R := Real.exp (2 * d * T) with r_def
  have hR : 1 ≤ R := Real.one_le_exp (by positivity)
  have boolean_component_weight : ∀ (σ : K →+* ℂ) j, ‖σ (v j)‖ ≤ R := by
    intro σ j
    have h1 := sigma_norm_le_mul_height σ (u j)
    simp only [v, map_mul, map_natCast, norm_mul, Complex.norm_natCast]
    calc (n j : ℝ) * ‖σ (u j)‖ ≤ mulHeight₁ (u j) * mulHeight₁ (u j) :=
          mul_le_mul (hnle j) h1 (norm_nonneg _) (mulHeight₁_pos _).le
      _ ≤ Real.exp (d * T) * Real.exp (d * T) :=
          mul_le_mul (hH j) (hH j) (mulHeight₁_pos _).le (Real.exp_pos _).le
      _ = R := by rw [← Real.exp_add, r_def]; ring_nf
  have hadj : Algebra.adjoin ℚ (Set.range v) = ⊤ := by
    have htop : Algebra.adjoin ℚ (Set.range u) = ⊤ := by
      rw [← IntermediateField.adjoin_toSubalgebra_of_isAlgebraic
        (fun x _ => Algebra.IsAlgebraic.isAlgebraic x), hu]
      rfl
    rw [eq_top_iff, ← htop]
    refine Algebra.adjoin_le ?_
    rintro _ ⟨j, rfl⟩
    have hnj : (n j : K) ≠ 0 := by exact_mod_cast quadratic_form_real_part_nonnegativity j
    have : u j = ((n j : ℚ)⁻¹ : ℚ) • v j := by
      rw [Algebra.smul_def, v_def_x]
      simp only [map_inv₀, map_natCast]
      field_simp
    rw [this]
    exact Subalgebra.smul_mem _ (Algebra.subset_adjoin (Set.mem_range_self j)) _
  obtain ⟨t, height_one_spectrum_of_maximal, h_deformation, hli⟩ := exists_linearIndependent ℚ (products_of_at_most_k v (d - 1))
  have h_b_prime : ⊤ ≤ Submodule.span ℚ (Set.range ((↑) : t → K)) := by
    rw [Subtype.range_coe, h_deformation, products_span_when_adjoin_top v hadj]
  let b := Basis.mk hli h_b_prime
  have : Finite t := Module.Finite.finite_basis b
  let : Fintype t := Fintype.ofFinite t
  have h_linear_comb_integral : ∀ i, IsIntegral ℤ (b i) := fun i => by
    rw [Basis.mk_apply]
    exact integral_in_monomial_span (fun j => h_is_integral_16 j) (height_one_spectrum_of_maximal i.2)
  have h_final_witness : ∀ i (σ : K →+* ℂ), ‖σ (b i)‖ ≤ R ^ d := fun i σ => by
    rw [Basis.mk_apply]
    exact (norm_bound_monomial_span hR σ (boolean_component_weight σ) (height_one_spectrum_of_maximal i.2)).trans (pow_le_pow_right₀ hR (Nat.sub_le d 1))
  have hdisc := discr_bound_via_embeddings b h_linear_comb_integral h_final_witness
  have hpos : 0 < |(discr K : ℝ)| := abs_pos.2 (by exact_mod_cast discr_ne_zero K)
  have nonvanishing_log_representation := Real.log_le_log hpos hdisc
  have e1 : Real.log (((d.factorial : ℝ) * (R ^ d) ^ d) ^ 2) =
      2 * (Real.log d.factorial + d * d * (2 * d * T)) := by
    rw [Real.log_pow, Real.log_mul (by positivity) (by positivity), Real.log_pow, Real.log_pow,
      r_def, Real.log_exp]
    push_cast
    ring
  rw [e1] at nonvanishing_log_representation
  have hdr : (d : ℝ) ≤ r := by exact_mod_cast hr
  have hfac : Real.log d.factorial ≤ Real.log r.factorial :=
    Real.log_le_log (by positivity) (by exact_mod_cast Nat.factorial_le hr)
  have h_factorial_ne_zero_2 : 0 ≤ Real.log r.factorial :=
    Real.log_nonneg (by exact_mod_cast Nat.one_le_iff_ne_zero.2 (Nat.factorial_ne_zero r))
  have moller_column_decomposition : (1 : ℝ) ≤ d := by exact_mod_cast moller_character_formula
  have hsq : (d : ℝ) ^ 2 ≤ (r : ℝ) ^ 2 := pow_le_pow_left₀ hdR.le hdr 2
  have hA : 4 * d * T * (d : ℝ) ^ 2 ≤ 4 * d * T * (r : ℝ) ^ 2 :=
    mul_le_mul_of_nonneg_left hsq (by positivity)
  have hB : 0 ≤ ((d : ℝ) - 1) * Real.log r.factorial := mul_nonneg (by linarith) h_factorial_ne_zero_2
  calc Real.log |(discr K : ℝ)| ≤ 2 * (Real.log d.factorial + d * d * (2 * d * T)) := nonvanishing_log_representation
    _ ≤ d * (4 * r ^ 2 * T + 2 * Real.log r.factorial) := by nlinarith

private theorem log_factorial_le_square (r : ℕ) : Real.log r.factorial ≤ (r : ℝ) ^ 2 := by
  rcases Nat.eq_zero_or_pos r with rfl | hr0
  · simp
  · have hr : (0 : ℝ) < r := by exact_mod_cast hr0
    calc Real.log r.factorial ≤ Real.log ((r : ℝ) ^ r) :=
          Real.log_le_log (by positivity) (by exact_mod_cast Nat.factorial_le_pow r)
      _ = r * Real.log r := Real.log_pow _ _
      _ ≤ r * r := mul_le_mul_of_nonneg_left (by have := Real.log_le_sub_one_of_pos hr; linarith) hr.le
      _ = (r : ℝ) ^ 2 := by ring

theorem discriminant_log_bound_entropy_density_shifted_bounds_2 : discriminant_log_bound_entropy_density_shifted_bounds_3 := by
  intro r K _ _ k u T hr hT hu hT'
  refine (discr_log_upper_bound r K k u T hr hT hu hT').trans (mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _))
  linarith [log_factorial_le_square r]

end valuation_height_bounds_3.entropy_axioms_and_sumset_bounds.growth_bound_monotonicity
