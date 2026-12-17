module
public import Proofs.transcendence_setup
public import Proofs.integral_extension
public import Proofs.poly_coefficient_norms

@[expose] public section

noncomputable section
namespace valuation_height_bounds_3.derivation_height_main.schur_vanishing_and_height_bounds
open MvPolynomial bounded_height_framework.V.algebraic_independence_bounding

private theorem aeval_map_int_compat {E K ι : Type} [CommRing E] [CommRing K] [Algebra E K] (v : ι → K)
    (p : MvPolynomial ι ℤ) : aeval v (MvPolynomial.map (algebraMap ℤ E) p) = aeval v p := by
  induction p using MvPolynomial.induction_on with
  | C n => simp
  | add p q hp hq => simp only [map_add, hp, hq]
  | mul_X p i hp => simp only [map_mul, hp, map_X, aeval_X]

theorem universal_property_witt {E Ω ι κ ν : Type} [Field E] [IsAlgClosed E] [Field Ω] [Algebra E Ω] [Finite ν]
    (W : ι → Ω) (x : ι → E) (hWx : def_specialization E W x) (a b : κ → MvPolynomial ι ℤ) (w : κ → Ω)
    (hb : ∀ j, aeval x (b j) ≠ 0) (hw : ∀ j, aeval W (b j) * w j = aeval W (a j)) (η : ν → Ω)
    (R : ν → Polynomial (MvPolynomial κ ℤ)) (hR : ∀ l, (R l).eval₂ (aeval w).toRingHom (η l) = 0)
    (hlead : ∀ l, aeval (fun j => aeval x (a j) / aeval x (b j)) (R l).leadingCoeff ≠ 0) :
    ∃ (A : Subalgebra E Ω) (φ : A →ₐ[E] E) (hW : ∀ i, W i ∈ A) (hw' : ∀ j, w j ∈ A) (hη : ∀ l, η l ∈ A),
      (∀ i, φ ⟨W i, hW i⟩ = x i) ∧ (∀ j, φ ⟨w j, hw' j⟩ = aeval x (a j) / aeval x (b j)) ∧
      ∀ l, (R l).eval₂ (aeval fun j => φ ⟨w j, hw' j⟩).toRingHom (φ ⟨η l, hη l⟩) = 0 := by
  classical
  let evaluate_bounded_monomials : MvPolynomial ι E →ₐ[E] E := aeval x
  let eval_witt_poly : MvPolynomial ι E →ₐ[E] Ω := aeval W
  let P : Ideal (MvPolynomial ι E) := RingHom.ker evaluate_bounded_monomials.toRingHom
  haveI : P.IsPrime := RingHom.ker_isPrime _
  have hxu : ∀ s : P.primeCompl, IsUnit (evaluate_bounded_monomials s) := fun s => Ne.isUnit fun h => s.2 (RingHom.mem_ker.2 h)
  have h_unique : ∀ s : P.primeCompl, IsUnit (eval_witt_poly s) := fun s => Ne.isUnit fun h => s.2 (RingHom.mem_ker.2 (hWx _ h))
  let Lp := Localization.AtPrime P
  let lift_p_exists : Lp →ₐ[E] Ω := IsLocalization.liftAlgHom h_unique
  let lx : Lp →ₐ[E] E := IsLocalization.liftAlgHom hxu
  have h_2l_le_w : ∀ (t : MvPolynomial ι E) (s : P.primeCompl) (v : Ω),
      lift_p_exists (IsLocalization.mk' Lp t s) = v ↔ eval_witt_poly t = eval_witt_poly s * v := fun t s v => IsLocalization.lift_mk'_spec _ _ _ _
  have rank_subset_le : ∀ (t : MvPolynomial ι E) (s : P.primeCompl) (v : E),
      lx (IsLocalization.mk' Lp t s) = v ↔ evaluate_bounded_monomials t = evaluate_bounded_monomials s * v := fun t s v => IsLocalization.lift_mk'_spec _ _ _ _
  let total_rank_sum : Subalgebra E Ω := lift_p_exists.range
  let rr : Lp →+* total_rank_sum := (lift_p_exists.rangeRestrict : Lp →+* total_rank_sum)
  have h_r_le_r_prime : Function.Surjective rr := lift_p_exists.rangeRestrict_surjective
  let ring_hom_lx : Lp →+* E := lx
  have existence_of_differentiable_determinant_function : RingHom.ker rr ≤ RingHom.ker ring_hom_lx := by
    intro z hz
    rw [RingHom.mem_ker] at hz ⊢
    obtain ⟨⟨t, s⟩, rfl⟩ := IsLocalization.mk'_surjective P.primeCompl z
    have h0 : lift_p_exists (IsLocalization.mk' Lp t s) = 0 := by
      have := congrArg Subtype.val hz
      exact this
    rw [h_2l_le_w, mul_zero] at h0
    exact (rank_subset_le t s 0).2 (by rw [mul_zero]; exact hWx _ h0)
  let lin_map_2 : total_rank_sum →+* E := rr.liftOfSurjective h_r_le_r_prime ⟨ring_hom_lx, existence_of_differentiable_determinant_function⟩
  have card_le_k : ∀ z, lin_map_2 (rr z) = lx z := fun z => rr.liftOfSurjective_comp_apply h_r_le_r_prime ⟨ring_hom_lx, existence_of_differentiable_determinant_function⟩ z
  have hunit : ∀ z : total_rank_sum, lin_map_2 z ≠ 0 → IsUnit z := by
    intro z hz
    obtain ⟨y, rfl⟩ := h_r_le_r_prime z
    obtain ⟨⟨t, s⟩, rfl⟩ := IsLocalization.mk'_surjective P.primeCompl y
    rw [card_le_k] at hz
    have ht : t ∈ P.primeCompl := fun ht =>
      hz ((rank_subset_le t s 0).2 (by rw [mul_zero]; exact RingHom.mem_ker.1 ht))
    exact ((IsLocalization.AtPrime.isUnit_mk'_iff Lp P t s).2 ht).map rr
  have h_next_component : ∀ p, (rr (algebraMap _ Lp p) : Ω) = eval_witt_poly p := fun p => IsLocalization.lift_eq _ _
  have lift_eq_eval_mono : ∀ p, lin_map_2 (rr (algebraMap _ Lp p)) = evaluate_bounded_monomials p := fun p => (card_le_k _).trans (IsLocalization.lift_eq _ _)
  have h_poly_eval : ∀ j, MvPolynomial.map (algebraMap ℤ E) (b j) ∈ P.primeCompl := fun j h =>
    hb j (by rw [← aeval_map_int_compat (E := E)]; exact RingHom.mem_ker.1 h)
  let choice_extension : κ → total_rank_sum := fun j => rr (IsLocalization.mk' Lp (MvPolynomial.map (algebraMap ℤ E) (a j)) ⟨_, h_poly_eval j⟩)
  have h_partial_choice : ∀ j, (choice_extension j : Ω) = w j := fun j => by
    show lift_p_exists _ = w j
    rw [h_2l_le_w]
    show aeval W (MvPolynomial.map (algebraMap ℤ E) (a j)) = aeval W (MvPolynomial.map (algebraMap ℤ E) (b j)) * w j
    rw [aeval_map_int_compat, aeval_map_int_compat]
    exact (hw j).symm
  have ratio_eq_aeval : ∀ j, lin_map_2 (choice_extension j) = aeval x (a j) / aeval x (b j) := fun j => by
    rw [card_le_k, rank_subset_le]
    have := hb j
    show aeval x (MvPolynomial.map (algebraMap ℤ E) (a j)) = aeval x (MvPolynomial.map (algebraMap ℤ E) (b j)) * _
    rw [aeval_map_int_compat, aeval_map_int_compat]
    field_simp
  let witt_vector_subring_of_subring : ι → total_rank_sum := fun i => rr (algebraMap (MvPolynomial ι E) Lp (X i))
  have noetherian_implies_local_constancy : ∀ i, (witt_vector_subring_of_subring i : Ω) = W i := fun i => (h_next_component _).trans (by simp [eval_witt_poly])
  have witt_vector_eval : ∀ i, lin_map_2 (witt_vector_subring_of_subring i) = x i := fun i => (lift_eq_eval_mono _).trans (by simp [evaluate_bounded_monomials])
  let ρ : MvPolynomial κ ℤ →+* total_rank_sum := (aeval choice_extension : MvPolynomial κ ℤ →ₐ[ℤ] total_rank_sum).toRingHom
  have hρ : (algebraMap total_rank_sum Ω).comp ρ = (aeval w).toRingHom :=
    MvPolynomial.ringHom_ext (fun n => by simp [ρ]) (fun j => by simp [ρ, h_partial_choice])
  have h_rho_prop_2 : lin_map_2.comp ρ = (aeval fun j => aeval x (a j) / aeval x (b j)).toRingHom :=
    MvPolynomial.ringHom_ext (fun n => by simp [ρ]) (fun j => by simp [ρ, ratio_eq_aeval])
  have hint : ∀ l, IsIntegral total_rank_sum (η l) := by
    intro l
    have hu0 : lin_map_2 (ρ (R l).leadingCoeff) ≠ 0 := by
      rw [← RingHom.comp_apply, h_rho_prop_2]; exact hlead l
    obtain ⟨u, hu⟩ := hunit _ hu0
    have kernel_nonzero : ρ (R l).leadingCoeff ≠ 0 := fun h => hu0 (by rw [h, map_zero])
    have hlc : ((R l).map ρ).leadingCoeff = ρ (R l).leadingCoeff :=
      Polynomial.leadingCoeff_map_of_leadingCoeff_ne_zero ρ kernel_nonzero
    refine ⟨Polynomial.C (↑u⁻¹ : total_rank_sum) * (R l).map ρ,
      Polynomial.monic_C_mul_of_mul_leadingCoeff_eq_one (by rw [hlc, ← hu, Units.inv_mul]), ?_⟩
    rw [Polynomial.eval₂_mul, Polynomial.eval₂_map, hρ, hR l, mul_zero]
  let S' : Subalgebra total_rank_sum Ω := Algebra.adjoin total_rank_sum (Set.range η)
  have hS' : ∀ y : S', IsIntegral total_rank_sum (y : Ω) := fun y =>
    (mem_integralClosure_iff total_rank_sum Ω).1 (Algebra.adjoin_le (Set.range_subset_iff.2 fun l =>
      (mem_integralClosure_iff total_rank_sum Ω).2 (hint l)) y.2)
  obtain ⟨ψ, hψ, -⟩ := valuation_height_bounds_3.derivation_height_main.def_main_prop_3.cast_succ_2 (R := total_rank_sum) (S := S') (F := Ω) (L := E)
    (fun _ _ h => Subtype.ext h) S'.val 1 one_ne_zero (fun y => ⟨0, by simpa using hS' y⟩) lin_map_2 (by simp)
  let A : Subalgebra E Ω := S'.restrictScalars E
  have hcomm : ∀ e : E, ψ (algebraMap total_rank_sum S' (algebraMap E total_rank_sum e)) = e := fun e => by
    rw [← RingHom.comp_apply, hψ]
    have : algebraMap E total_rank_sum e = rr (algebraMap _ Lp (C e)) := Subtype.ext (by rw [h_next_component]; simp [eval_witt_poly])
    rw [this, lift_eq_eval_mono]
    simp [evaluate_bounded_monomials]
  let f : A →+* S' := RingHom.codRestrict (A.val : A →+* Ω) S' fun z => (Subalgebra.mem_restrictScalars E).1 z.2
  have hf : ∀ z : A, (f z : Ω) = z := fun z => rfl
  have hermitian_matrix_eq : ∀ e : E, (ψ.comp f) (algebraMap E A e) = e := fun e => by
    have h : f (algebraMap E A e) = algebraMap total_rank_sum S' (algebraMap E total_rank_sum e) := Subtype.ext (by
      rw [hf, Subalgebra.coe_algebraMap, Subalgebra.coe_algebraMap]
      exact (IsScalarTower.algebraMap_apply E total_rank_sum Ω e))
    rw [RingHom.comp_apply, h]
    exact hcomm e
  obtain ⟨φ, hφψ⟩ : ∃ φ : A →ₐ[E] E, ∀ (v : Ω) (h : v ∈ A), φ ⟨v, h⟩ = ψ ⟨v, h⟩ :=
    ⟨{ toRingHom := ψ.comp f, commutes' := hermitian_matrix_eq }, fun v h => rfl⟩
  have hRS : ∀ r : total_rank_sum, (r : Ω) ∈ A := fun r => (Subalgebra.mem_restrictScalars E).2 (S'.algebraMap_mem r)
  have h_complexity_bound_2 : ∀ i, W i ∈ A := fun i => by rw [← noetherian_implies_local_constancy i]; exact hRS _
  have h_w_ne_zero : ∀ j, w j ∈ A := fun j => by rw [← h_partial_choice j]; exact hRS _
  have h_trace_eq : ∀ l, η l ∈ A := fun l => (Subalgebra.mem_restrictScalars E).2 (Algebra.subset_adjoin ⟨l, rfl⟩)
  have complex_sign_to_zmod2 : ∀ (v : Ω) (r : total_rank_sum), (r : Ω) = v → ∀ h : v ∈ A, φ ⟨v, h⟩ = lin_map_2 r := by
    rintro v r rfl h
    have e : (⟨r, h⟩ : S') = algebraMap total_rank_sum S' r := Subtype.ext (Subalgebra.coe_algebraMap S' r).symm
    exact (hφψ _ h).trans ((congrArg ψ e).trans (RingHom.congr_fun hψ r))
  have hφw : (fun j => φ ⟨w j, h_w_ne_zero j⟩) = fun j => aeval x (a j) / aeval x (b j) :=
    funext fun j => by rw [complex_sign_to_zmod2 (w j) (choice_extension j) (h_partial_choice j) (h_w_ne_zero j), ratio_eq_aeval j]
  refine ⟨A, φ, h_complexity_bound_2, h_w_ne_zero, h_trace_eq, fun i => by rw [complex_sign_to_zmod2 (W i) (witt_vector_subring_of_subring i) (noetherian_implies_local_constancy i) (h_complexity_bound_2 i), witt_vector_eval i],
    fun j => by rw [complex_sign_to_zmod2 (w j) (choice_extension j) (h_partial_choice j) (h_w_ne_zero j), ratio_eq_aeval j], fun l => ?_⟩
  rw [hφw, hφψ]
  let ρ' : MvPolynomial κ ℤ →+* S' := (algebraMap total_rank_sum S').comp ρ
  have h_sign : ∀ p, (ρ' p : Ω) = aeval w p := fun p => by
    rw [RingHom.comp_apply, Subalgebra.coe_algebraMap]
    exact RingHom.congr_fun hρ p
  have h0 : (R l).eval₂ ρ' ⟨η l, h_trace_eq l⟩ = 0 := by
    apply Subtype.ext
    have h1 := Polynomial.hom_eval₂ (R l) ρ' S'.val.toRingHom ⟨η l, h_trace_eq l⟩
    have hc : S'.val.toRingHom.comp ρ' = (aeval w).toRingHom := RingHom.ext fun p => h_sign p
    rw [hc] at h1
    exact h1.trans (hR l)
  have h2 := Polynomial.hom_eval₂ (R l) ρ' ψ ⟨η l, h_trace_eq l⟩
  have hc : ψ.comp ρ' = (aeval fun j => aeval x (a j) / aeval x (b j)).toRingHom :=
    RingHom.ext fun p => by
      have h3 := RingHom.congr_fun hψ (ρ p)
      have h4 := RingHom.congr_fun h_rho_prop_2 p
      rw [RingHom.comp_apply] at h3 h4
      rw [RingHom.comp_apply, ← h4, ← h3]
      rfl
  rw [h0, map_zero, hc] at h2
  exact h2.symm

private def complementary_finsupp {κ : Type} [Fintype κ] (d : ℕ) (m : κ →₀ ℕ) : κ ⊕ κ →₀ ℕ :=
  Finsupp.equivFunOnFinite.symm (Sum.elim (fun j => m j) fun j => d - m j)

private theorem split_exponent_left_eq_original {κ : Type} [Fintype κ] (d : ℕ) (m : κ →₀ ℕ) (j : κ) : complementary_finsupp d m (Sum.inl j) = m j :=
  rfl

private theorem split_exponent_right_eq_complement {κ : Type} [Fintype κ] (d : ℕ) (m : κ →₀ ℕ) (j : κ) :
    complementary_finsupp d m (Sum.inr j) = d - m j :=
  rfl

private theorem monomial_encoding_injective {κ : Type} [Fintype κ] (d : ℕ) : Function.Injective (complementary_finsupp (κ := κ) d) :=
  fun m m' h => Finsupp.ext fun j => by simpa [split_exponent_left_eq_original] using congrArg (fun s => s (Sum.inl j)) h

private def double_variable_polynomial_map {κ : Type} [Fintype κ] (d : ℕ) (f : MvPolynomial κ ℤ) : MvPolynomial (κ ⊕ κ) ℤ :=
  ∑ m ∈ f.support, monomial (complementary_finsupp d m) (f.coeff m)

private theorem monomial_encoding_coeff_preserved {κ : Type} [Fintype κ] (d : ℕ) (f : MvPolynomial κ ℤ) (m : κ →₀ ℕ) :
    (double_variable_polynomial_map d f).coeff (complementary_finsupp d m) = f.coeff m := by
  classical
  simp only [double_variable_polynomial_map, coeff_sum, coeff_monomial, (monomial_encoding_injective d).eq_iff]
  rw [Finset.sum_ite_eq']
  split_ifs with h
  · rfl
  · exact (notMem_support_iff.1 h).symm

private theorem monomial_encoding_support_covered {κ : Type} [Fintype κ] (d : ℕ) (f : MvPolynomial κ ℤ) :
    ∀ s ∈ (double_variable_polynomial_map d f).support, ∃ m ∈ f.support, complementary_finsupp d m = s := by
  classical
  intro s hs
  obtain ⟨m, hm, hs'⟩ := Finset.mem_biUnion.1 (support_sum hs)
  exact ⟨m, hm, (Finset.mem_singleton.1 (support_monomial_subset hs')).symm⟩

private theorem monomial_encoding_natabs_bound {κ : Type} [Fintype κ] (d : ℕ) (f : MvPolynomial κ ℤ) :
    ∑ s ∈ (double_variable_polynomial_map d f).support, ((double_variable_polynomial_map d f).coeff s).natAbs ≤ ∑ m ∈ f.support, (f.coeff m).natAbs := by
  calc ∑ s ∈ (double_variable_polynomial_map d f).support, ((double_variable_polynomial_map d f).coeff s).natAbs
      ≤ ∑ s ∈ f.support.image (complementary_finsupp d), ((double_variable_polynomial_map d f).coeff s).natAbs :=
        Finset.sum_le_sum_of_subset fun s hs => by
          obtain ⟨m, hm, rfl⟩ := monomial_encoding_support_covered d f s hs
          exact Finset.mem_image.2 ⟨m, hm, rfl⟩
    _ = ∑ m ∈ f.support, (f.coeff m).natAbs := by
        rw [Finset.sum_image fun m _ m' _ h => monomial_encoding_injective d h]
        simp only [monomial_encoding_coeff_preserved]

private theorem support_multidegree_bounded_by_total_degree {κ : Type} [Fintype κ] {d : ℕ} {f : MvPolynomial κ ℤ} (hf : f.totalDegree ≤ d)
    {m : κ →₀ ℕ} (hm : m ∈ f.support) : ∑ j, m j ≤ d := by
  have h := (le_totalDegree hm).trans hf
  rwa [Finsupp.sum_fintype _ _ fun _ => rfl] at h

private theorem monomial_encoding_degree_bound {κ : Type} [Fintype κ] {d : ℕ} {f : MvPolynomial κ ℤ} (hf : f.totalDegree ≤ d) :
    (double_variable_polynomial_map d f).totalDegree ≤ d + Fintype.card κ * d := by
  refine (totalDegree_finsetSum _ _).trans (Finset.sup_le fun m hm => (totalDegree_monomial_le _ _).trans ?_)
  rw [Finsupp.sum_fintype _ _ fun _ => rfl, Fintype.sum_sum_type]
  simp only [id, split_exponent_left_eq_original, split_exponent_right_eq_complement]
  refine Nat.add_le_add (support_multidegree_bounded_by_total_degree hf hm) ?_
  calc ∑ j, (d - m j) ≤ ∑ _j : κ, d := Finset.sum_le_sum fun j _ => Nat.sub_le _ _
    _ = Fintype.card κ * d := by simp

private theorem aeval_double_variable_splitting_identity {κ F : Type} [Fintype κ] [CommRing F] {d : ℕ} {f : MvPolynomial κ ℤ}
    (hf : f.totalDegree ≤ d) (A B u : κ → F) (hAB : ∀ j, A j = B j * u j) :
    aeval (Sum.elim A B) (double_variable_polynomial_map d f) = (∏ j, B j ^ d) * aeval u f := by
  conv_rhs => rw [f.as_sum]
  rw [double_variable_polynomial_map, map_sum, map_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun m hm => ?_
  have h_m_le_j : ∀ j, m j ≤ d := fun j =>
    (Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ j)).trans (support_multidegree_bounded_by_total_degree hf hm)
  rw [aeval_monomial, aeval_monomial, Finsupp.prod_fintype _ _ fun _ => pow_zero _,
    Finsupp.prod_fintype _ _ fun _ => pow_zero _, Fintype.prod_sum_type]
  simp only [split_exponent_left_eq_original, split_exponent_right_eq_complement, Sum.elim_inl, Sum.elim_inr, hAB]
  have : (∏ j, (B j * u j) ^ m j) * ∏ j, B j ^ (d - m j) = (∏ j, B j ^ d) * ∏ j, u j ^ m j := by
    rw [← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun j _ => ?_
    rw [mul_pow, mul_right_comm, ← pow_add, Nat.add_sub_cancel' (h_m_le_j j)]
  rw [this]
  ring

theorem schwarz_zippel_nonvanishing_ratio {E Ω ι κ : Type} [Field E] [Field Ω] [Algebra E Ω] [Fintype κ] {G : ℕ → ℕ} (hG : good_function_structure_probabilistic_independence_bounds G)
    {M g' g'' : ℕ} (hM : G (g' + g'' + Fintype.card κ) ≤ M) (W : ι → Ω) (x : ι → E)
    (h_subsolution : ∀ h : MvPolynomial ι ℤ, bounded_height_number_field_structure M h → aeval W h ≠ 0 → aeval x h ≠ 0) (a b : κ → MvPolynomial ι ℤ)
    (hab : ∀ j, bounded_height_number_field_structure g' (a j) ∧ bounded_height_number_field_structure g' (b j)) (w : κ → Ω) (hb : ∀ j, aeval W (b j) ≠ 0)
    (hw : ∀ j, aeval W (b j) * w j = aeval W (a j)) (f : MvPolynomial κ ℤ) (hf : bounded_height_number_field_structure g'' f)
    (hfw : aeval w f ≠ 0) : aeval (fun j => aeval x (a j) / aeval x (b j)) f ≠ 0 := by
  classical
  set c := Fintype.card κ
  set B := g' + g'' + c
  have h1 : B ≤ (B + 2) ^ B := by
    rcases Nat.eq_zero_or_pos B with h | h
    · rw [h]; exact Nat.zero_le _
    · exact (Nat.le_add_right B 2).trans (Nat.le_self_pow (by omega) _)
  have house_pow_le_pow_house : (B + 2) ^ (B + 2) = (B + 2) ^ B * ((B + 2) * (B + 2)) := by rw [pow_add, sq]
  have b_mul_m_eq_one : (B + 2) ^ (B + 2) ≤ M := (hG.2 B).trans hM
  have key : (g'' + c * g'') + (g'' + c * g'') * g' ≤ M := by
    refine le_trans ?_ b_mul_m_eq_one
    rw [house_pow_le_pow_house]
    calc (g'' + c * g'') + (g'' + c * g'') * g' = g'' * ((1 + c) * (1 + g')) := by ring
      _ ≤ B * ((B + 2) * (B + 2)) := Nat.mul_le_mul (by omega) (Nat.mul_le_mul (by omega) (by omega))
      _ ≤ (B + 2) ^ B * ((B + 2) * (B + 2)) := Nat.mul_le_mul h1 le_rfl
  have h_vec_mul_zero_2 : g' ≤ M := le_trans (by omega) (h1.trans ((Nat.pow_le_pow_right (by omega) (by omega)).trans b_mul_m_eq_one))
  have hbx : ∀ j, aeval x (b j) ≠ 0 := fun j =>
    h_subsolution (b j) ((bounded_poly_closure_properties_holds ι ι g' M (b j) (b j)).1 h_vec_mul_zero_2 (hab j).2) (hb j)
  have hF : bounded_height_number_field_structure (g'' + c * g'') (double_variable_polynomial_map g'' f) :=
    ⟨monomial_encoding_degree_bound hf.1, (monomial_encoding_natabs_bound g'' f).trans
      (hf.2.trans (Nat.pow_le_pow_right (by norm_num) (Nat.le_add_right _ _)))⟩
  have hsum : ∀ n, bounded_height_number_field_structure g' (Sum.elim a b n) := Sum.rec (fun j => (hab j).1) (fun j => (hab j).2)
  have hH := (bounded_poly_closure_properties_holds (κ ⊕ κ) ι (g'' + c * g'') g' (double_variable_polynomial_map g'' f) (double_variable_polynomial_map g'' f)).2.2.2.2.2.2.2.2.2.2.2.1
    hF (Sum.elim a b) hsum
  have hcomp : ∀ {F : Type} [CommRing F] (v : ι → F), aeval v (aeval (Sum.elim a b) (double_variable_polynomial_map g'' f)) =
      aeval (Sum.elim (fun j => aeval v (a j)) fun j => aeval v (b j)) (double_variable_polynomial_map g'' f) := by
    intro F _ v
    rw [← AlgHom.comp_apply, MvPolynomial.comp_aeval]
    have e : (fun n => aeval v (Sum.elim a b n)) = Sum.elim (fun j => aeval v (a j)) fun j => aeval v (b j) :=
      funext fun n => by cases n <;> rfl
    rw [e]
  have log_height_bound_6 : aeval W (aeval (Sum.elim a b) (double_variable_polynomial_map g'' f)) ≠ 0 := by
    rw [hcomp, aeval_double_variable_splitting_identity hf.1 _ _ w fun j => (hw j).symm]
    exact mul_ne_zero (Finset.prod_ne_zero_iff.2 fun j _ => pow_ne_zero _ (hb j)) hfw
  have hxH := h_subsolution _ ((bounded_poly_closure_properties_holds ι ι _ M (aeval (Sum.elim a b) (double_variable_polynomial_map g'' f)) (aeval (Sum.elim a b) (double_variable_polynomial_map g'' f))).1 key hH) log_height_bound_6
  rw [hcomp, aeval_double_variable_splitting_identity hf.1 _ _ (fun j => aeval x (a j) / aeval x (b j)) fun j => by
    have := hbx j; field_simp] at hxH
  exact right_ne_zero_of_mul hxH

end valuation_height_bounds_3.derivation_height_main.schur_vanishing_and_height_bounds
