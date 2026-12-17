module
public import Proofs.height_inequality_differential
public import Proofs.germ_formal_rationality

@[expose] public section

namespace bounded_height_framework.V.extended_scheme_height_properties

open AlgebraicGeometry NumberField Module MvPolynomial bounded_height_framework.V.algebraic_independence_bounding V_structure

private theorem poly_degree_monotone_algebraic_independence_bounding {g g' : ℕ} {σ : Type} {P : MvPolynomial σ ℤ} (h : g ≤ g')
    (hP : bounded_height_number_field_structure g P) : bounded_height_number_field_structure g' P :=
  ⟨hP.1.trans h, hP.2.trans (Nat.pow_le_pow_right (by norm_num) h)⟩

private theorem eval_vanishes_monotone {g g' : ℕ} {σ F : Type} [CommRing F] {t : σ → F} (h : g ≤ g')
    (ht : bounded_algebraic_dependence g t) : bounded_algebraic_dependence g' t := by
  obtain ⟨H, hH, hb, he⟩ := ht
  exact ⟨H, hH, poly_degree_monotone_algebraic_independence_bounding h hb, he⟩

private theorem approx_monotone_in_bound_v2 {g g' : ℕ} {τ K : Type} [CommRing K] {w : τ → K} {x : K}
    (h : g ≤ g') (hx : bounded_rational_expression g w x) : bounded_rational_expression g' w x := by
  obtain ⟨a, b, ha, hb, kernel_nonzero, he⟩ := hx
  exact ⟨a, b, poly_degree_monotone_algebraic_independence_bounding h ha, poly_degree_monotone_algebraic_independence_bounding h hb, kernel_nonzero, he⟩

private theorem pair_bound_monotone {g g' : ℕ} {P : diophantine_approximation_height_bounds.Pair} {T : Fin P.n → Fin (P.M + 1)}
    (h : g ≤ g') (hP : pair_good_condition g P T) : pair_good_condition g' P T :=
  ⟨hP.1.trans h, hP.2.1, fun b => eval_vanishes_monotone h (hP.2.2.1 b),
    fun j => poly_degree_monotone_algebraic_independence_bounding h (hP.2.2.2 j)⟩

private theorem monotone_in_g_preserves_property {k : Type} [Field k] [NumberField k] {V : V_structure k}
    {D : V.X.IdealSheafData} {g g' : ℕ} {d : V.pair_data_linear_recurrence_and_polynomial_bounds D} {T : Fin V.dim → Fin (V.M + 1)}
    {N : ℕ} {ω : Fin N → ⋀[V.K]^V.dim Ω[V.K⁄k]} (h : g ≤ g') (hs : differential_form_condition_kahler_differential_scheme_theory_3 g d T ω) :
    differential_form_condition_kahler_differential_scheme_theory_3 g' d T ω := by
  obtain ⟨h₁, h₂, ⟨t, ht, u, hu, hD⟩, h₄⟩ := hs
  refine ⟨pair_bound_monotone h h₁, h₂.trans h,
    ⟨t, ht.trans h, u, fun l => approx_monotone_in_bound_v2 h (hu l), hD⟩, fun i => ?_⟩
  obtain ⟨f, hf, he⟩ := h₄ i
  exact ⟨f, approx_monotone_in_bound_v2 h hf, he⟩

private theorem finite_set_of_polynomials_with_property (e : ℕ) (σ : Type) [Finite σ] :
    {H : MvPolynomial σ ℤ | bounded_height_number_field_structure e H}.Finite := by
  classical
  let f : MvPolynomial σ ℤ → (σ → Fin (e + 1)) → ℤ :=
    fun H m => H.coeff (Finsupp.equivFunOnFinite.symm fun i => (m i : ℕ))
  refine Set.Finite.of_finite_image (f := f)
    ((Set.Finite.pi (t := fun _ => Set.Icc (-(2 ^ e : ℤ)) (2 ^ e))
      fun _ => Set.finite_Icc _ _).subset ?_) ?_
  · rintro _ ⟨H, hH, rfl⟩
    rw [Set.mem_univ_pi]
    intro m
    set c := H.coeff (Finsupp.equivFunOnFinite.symm fun i => (m i : ℕ))
    have hc : c.natAbs ≤ 2 ^ e := by
      by_cases hm : (Finsupp.equivFunOnFinite.symm fun i => (m i : ℕ)) ∈ H.support
      · exact (Finset.single_le_sum (f := fun a => (H.coeff a).natAbs)
          (fun _ _ => Nat.zero_le _) hm).trans hH.2
      · simp [c, MvPolynomial.notMem_support_iff.mp hm]
    have habs : |c| ≤ 2 ^ e := by rw [Int.abs_eq_natAbs]; exact_mod_cast hc
    exact Set.mem_Icc.2 (abs_le.1 habs)
  · intro H₁ h₁ H₂ h₂ heq
    ext m
    by_cases hm : ∀ i, m i ≤ e
    · have := congrFun heq fun i => ⟨m i, Nat.lt_succ_of_le (hm i)⟩
      simpa [f] using this
    · push Not at hm
      obtain ⟨i, hi⟩ := hm
      have hlt : ∀ H : MvPolynomial σ ℤ, bounded_height_number_field_structure e H → H.coeff m = 0 := fun H hH =>
        coeff_eq_zero_of_totalDegree_lt (hH.1.trans_lt (hi.trans_le
          (Finset.single_le_sum (f := fun j => m j) (fun _ _ => Nat.zero_le _)
            (Finsupp.mem_support_iff.2 (by omega)))))
      rw [hlt _ h₁, hlt _ h₂]

private theorem alg_indep_aeval_nonzero_parametrized_height_bounds_2 {ι K : Type} [Field K] [CharZero K] {x : ι → K}
    (hx : AlgebraicIndependent ℚ x) {H : MvPolynomial ι ℤ} (hH : H ≠ 0) : aeval x H ≠ 0 := by
  intro h
  have is_unit_preserved_under_ring_map : H.map (algebraMap ℤ ℚ) = 0 :=
    (algebraicIndependent_iff.1 hx) _ (by rw [aeval_map_algebraMap]; exact h)
  exact hH (map_injective _ (algebraMap ℤ ℚ).injective_int (by rw [is_unit_preserved_under_ring_map]; simp))

private theorem ring_hom_commutes_with_aeval_derivation_aeval_identities {σ A B : Type} [CommRing A] [CommRing B] (f : A →+* B)
    (x : σ → A) (H : MvPolynomial σ ℤ) : f (aeval x H) = aeval (fun i => f (x i)) H := by
  induction H using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq => simp [hp, hq]
  | mul_X p i hp => simp [hp]

private theorem coord_ratio_identity {k : Type} [Field k] [NumberField k]
    {V : V_structure k} {D : V.X.IdealSheafData} (d : V.pair_data_linear_recurrence_and_polynomial_bounds D)
    (T : Fin V.dim → Fin (V.M + 1)) :
    (d.to_pair.x ∘ fun l => double_index_embedding (T l)) = fun l => V.coord (T l) / V.coord 0 := by
  funext l
  have h₁ : (⟨2 * (T l : ℕ) / 2, by omega⟩ : Fin (V.M + 1)) = T l :=
    Fin.ext (by change 2 * (T l : ℕ) / 2 = _; omega)
  have h₂ : 2 * (T l : ℕ) % 2 = 0 := by omega
  simp only [Function.comp, pair_data_linear_recurrence_and_polynomial_bounds.to_pair, evaluate_point, interleave_theta_powers, double_index_embedding, h₂, pow_zero, mul_one]
  rw [h₁]

theorem height_bound_implies_rothschild_kahler_differential_scheme_theory_3 : height_bound_implies_rothschild_kahler_differential_scheme_theory_2 := by
  classical
  intro hS G hG k _ _ V D hD a N ω hω r ε hε
  obtain ⟨g₀, d, T, h_fourth_component_12⟩ := hS k V D hD (N + 1) ω
  obtain ⟨n, hn⟩ := exists_nat_gt (1 / ε)
  set g := g₀ + a + n with hg
  have log_height_upper_bound_height_bounds_and_monotonicity : differential_form_condition_kahler_differential_scheme_theory_3 g d T ω := monotone_in_g_preserves_property (by omega) h_fourth_component_12
  set E : ℕ := ∑ j ∈ Finset.range (r + 1), G (g + j) with hE
  have hGE : ∀ j ≤ r, G (g + j) ≤ E := fun j hj =>
    Finset.single_le_sum (f := fun j => G (g + j)) (fun _ _ => Nat.zero_le _)
      (Finset.mem_range.2 (by omega))
  have hind : AlgebraicIndependent ℚ fun l => V.coord (T l) / V.coord 0 := by
    rw [← coord_ratio_identity d T]
    exact log_height_upper_bound_height_bounds_and_monotonicity.1.2.1
  set S := (finite_set_of_polynomials_with_property E (Fin V.dim)).toFinset.filter (· ≠ 0) with h_s_def_3
  set Φ : V.K := ∏ H ∈ S, aeval (fun l => V.coord (T l) / V.coord 0) H with mobius_periodicity_diff
  have hΦ : Φ ≠ 0 := Finset.prod_ne_zero_iff.2 fun H hH =>
    alg_indep_aeval_nonzero_parametrized_height_bounds_2 hind (Finset.mem_filter.1 hH).2
  set A : Set V.K := insert Φ⁻¹ (Set.range fun i => V.coord i / V.coord 0) with ha_def_2
  have h_adjoin_property : (Algebra.adjoin ℚ A).FG :=
    ⟨insert Φ⁻¹ (Finset.univ.image fun i => V.coord i / V.coord 0), by simp [ha_def_2]⟩
  obtain ⟨Z, morphism_evaluation_at_points, hreg⟩ := finitely_generated_subalgebra_avoidance_result k V _ h_adjoin_property
  refine ⟨Z, E, morphism_evaluation_at_points, ?_⟩
  intro F _ _ _ hr P h_poly_cond_2 h_product_bound_6 y z hy hz
  have r_le_a_prime : ∀ f ∈ A, formally_rational_at_point P.pt f := fun f hf => hreg P.pt h_poly_cond_2 f (Algebra.subset_adjoin hf)
  choose s hs using fun i => r_le_a_prime _ (Set.mem_insert_of_mem _ ⟨i, rfl⟩)
  obtain ⟨p, hp⟩ := r_le_a_prime Φ⁻¹ (Set.mem_insert _ _)
  obtain ⟨w, c, hw, hc, ⟨j, hj⟩, hyc⟩ := id hy
  have inj := IsFractionRing.injective (V.X.presheaf.stalk P.pt) V.K
  have hc₀ : algebraMap _ V.K (c 0) ≠ 0 := fun h => V.elem_map_nonzero 0 (by rw [hc 0, h, zero_smul])
  have hcs : ∀ i, c i = s i * c 0 := fun i => inj (by
    rw [map_mul, hs i]
    change _ = V.coord i / V.coord 0 * _
    rw [hc i, hc 0, smul_eq_mul, smul_eq_mul]
    field_simp)
  have h_u0_le_u : IsUnit (c 0) := isUnit_of_mul_isUnit_right (hcs j ▸ hj)
  set ψ : V.X.presheaf.stalk P.pt →+* F := P.iso.toRingHom.comp (V.X.residue P.pt).hom
    with h_cod_restrict
  have choose_witness_7 : ∀ i, y i = ψ (c i) := fun i => hyc i
  have hy₀ : y 0 ≠ 0 := by
    rw [choose_witness_7 0]
    exact (map_ne_zero P.iso).2 (h_u0_le_u.map (V.X.residue P.pt).hom).ne_zero
  have unique_derivation_implies_homogeneous_irreducibility : ∀ i, ψ (s i) = y i / y 0 := fun i => by
    rw [eq_div_iff hy₀, choose_witness_7 i, choose_witness_7 0, hcs i, map_mul]
  have hr₀ : 0 < finrank k F := Module.finrank_pos
  rcases hG g k V D d T a N ω hD hω (by omega) ⟨log_height_upper_bound_height_bounds_and_monotonicity.1, log_height_upper_bound_height_bounds_and_monotonicity.2.1, log_height_upper_bound_height_bounds_and_monotonicity.2.2.2⟩ F P h_product_bound_6 y z hy hz hy₀
    with hex | hle
  · exfalso
    obtain ⟨H, h_mem_ideal, h_second_component_24, h_coeff_degree_3⟩ := hex
    have h_diff_implies_strict : H ∈ S := Finset.mem_filter.2
      ⟨(finite_set_of_polynomials_with_property _ _).mem_toFinset.2 (poly_degree_monotone_algebraic_independence_bounding (hGE _ hr) h_second_component_24), h_mem_ideal⟩
    have phi_product_eq : Φ = algebraMap _ V.K (∏ H ∈ S, aeval (fun l => s (T l)) H) := by
      rw [map_prod]
      refine Finset.prod_congr rfl fun H _ => ?_
      rw [ring_hom_commutes_with_aeval_derivation_aeval_identities]
      simp only [hs]
    have hq : ψ (aeval (fun l => s (T l)) H) = 0 := by
      rw [ring_hom_commutes_with_aeval_derivation_aeval_identities]
      simp only [unique_derivation_implies_homogeneous_irreducibility]
      exact h_coeff_degree_3
    have hQ : ¬ IsUnit (∏ H ∈ S, aeval (fun l => s (T l)) H) := fun hu =>
      ((isUnit_of_dvd_unit (Finset.dvd_prod_of_mem _ h_diff_implies_strict) hu).map ψ).ne_zero hq
    apply hQ
    refine isUnit_iff_exists_inv.2 ⟨p, inj ?_⟩
    rw [map_mul, ← phi_product_eq, hp, mul_inv_cancel₀ hΦ, map_one]
  · beta_reduce at hle
    have hε' : (1 : ℝ) / (g + 1) ≤ ε := by
      have h₁ : 1 < (n : ℝ) * ε := by rwa [div_lt_iff₀ hε] at hn
      have h₂ : (n : ℝ) ≤ g + 1 := by exact_mod_cast (by omega : n ≤ g + 1)
      rw [div_le_iff₀ (by positivity)]
      nlinarith
    have hh : 0 ≤ Height.logHeight y / finrank k F :=
      div_nonneg (Height.logHeight_nonneg _) (Nat.cast_nonneg _)
    have h_extra_79 : (G (g + finrank k F) : ℝ) ≤ E := by exact_mod_cast hGE _ hr
    have := mul_le_mul_of_nonneg_right (add_le_add_left hε' (a : ℝ)) hh
    linarith

end bounded_height_framework.V.extended_scheme_height_properties
