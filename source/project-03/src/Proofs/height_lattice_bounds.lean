module
public import Proofs.height_bound_inequalities
public import Proofs.trivial_height_bound
public import Proofs.height_deletion_bounds

@[expose] public section

noncomputable section
namespace bounded_height_framework.diophantine_approximation_bounds_2.height_and_lattice_definitions
open NumberField Polynomial

def count_formula (d : ℕ) : ℕ := d * (2 * 6 ^ d + 1) ^ (d + 1) + 1

def doubled_count_formula (d : ℕ) : ℕ := 2 * d * count_formula d

variable {K : Type} [Field K] [NumberField K]

private theorem bounded_val_implies_integral (γ : K)
    (h : ∀ v : FinitePlace K, v γ ≤ 1) : IsIntegral ℤ γ := by
  have boolean_component_weight : ∀ v : IsDedekindDomain.HeightOneSpectrum (𝓞 K), v.valuation K γ ≤ 1 := by
    intro v
    have h1 := h (FinitePlace.mk v)
    rw [FinitePlace.mk_apply, FinitePlace.norm_embedding'] at h1
    have h2 : WithZeroMulInt.toNNReal (NumberField.HeightOneSpectrum.absNorm_ne_zero v)
        (v.valuation K γ) ≤ 1 := by exact_mod_cast h1
    exact (WithZeroMulInt.toNNReal_le_one_iff
      (NumberField.HeightOneSpectrum.one_lt_absNorm_nnreal v)).mp h2
  obtain ⟨y, hy⟩ := IsDedekindDomain.HeightOneSpectrum.mem_integers_of_valuation_le_one K γ boolean_component_weight
  rw [← hy, ← RingOfIntegers.coe_eq_algebraMap]
  exact RingOfIntegers.isIntegral_coe y

private theorem valuation_le_sup_norm_height_and_lattice_definitions (v : FinitePlace K) (γ : K) :
    v γ ≤ finite_place_sup_norm v (Fin.cons 1 ![γ] : Fin (1 + 1) → K) := by
  unfold finite_place_sup_norm
  exact le_ciSup_of_le (Set.finite_range _).bddAbove 1 (by simp)

private theorem sup_norm_le_global_bound (v : FinitePlace K) (γ : K) :
    finite_place_sup_norm v (Fin.cons 1 ![γ] : Fin (1 + 1) → K) ≤ height_product_height_and_lattice_definitions (Fin.cons 1 ![γ] : Fin (1 + 1) → K) := by
  classical
  have hs := finite_mul_support_cons (F := K) ![γ]
  have hfin : finite_place_sup_norm v (Fin.cons 1 ![γ] : Fin (1 + 1) → K) ≤
      ∏ᶠ u : FinitePlace K, finite_place_sup_norm u (Fin.cons 1 ![γ] : Fin (1 + 1) → K) := by
    rw [finprod_eq_prod_of_mulSupport_toFinset_subset _ hs (Finset.subset_insert v hs.toFinset),
      ← Finset.mul_prod_erase _ _ (Finset.mem_insert_self v _)]
    exact le_mul_of_one_le_right (zero_le_one.trans (finite_place_max_ge_one v ![γ]))
      (Finset.one_le_prod₀ fun u _ => finite_place_max_ge_one u ![γ])
  have hinf : 1 ≤ ∏ w : InfinitePlace K, infinite_place_sup_norm_height_and_lattice_definitions w (Fin.cons 1 ![γ] : Fin (1 + 1) → K) ^ w.mult :=
    Finset.one_le_prod₀ fun w _ => one_le_pow₀ (infinite_place_max_ge_one w ![γ])
  unfold height_product_height_and_lattice_definitions
  exact hfin.trans (le_mul_of_one_le_left
    (zero_le_one.trans ((finite_place_max_ge_one v ![γ]).trans hfin)) hinf)

private def bounded_coeff_polynomials (d C : ℕ) : Finset ℤ[X] :=
  (Fintype.piFinset fun _ : Fin (d + 1) => Finset.Icc (-(C : ℤ)) C).image
    fun c => ∑ i : Fin (d + 1), monomial (i : ℕ) (c i)

private theorem bounded_coeff_polynomials_card_bound (d C : ℕ) :
    (bounded_coeff_polynomials d C).card ≤ (2 * C + 1) ^ (d + 1) := by
  unfold bounded_coeff_polynomials
  refine Finset.card_image_le.trans (le_of_eq ?_)
  rw [Fintype.card_piFinset, Finset.prod_const, Finset.card_univ, Fintype.card_fin, Int.card_Icc]
  congr 1
  omega

private theorem bounded_coeff_polynomials_degree_bound {d C : ℕ} {p : ℤ[X]} (hp : p ∈ bounded_coeff_polynomials d C) :
    p.natDegree ≤ d := by
  unfold bounded_coeff_polynomials at hp
  obtain ⟨c, -, rfl⟩ := Finset.mem_image.mp hp
  refine natDegree_sum_le_of_forall_le _ _ fun i _ => (natDegree_monomial_le _).trans ?_
  exact Nat.lt_succ_iff.mp i.isLt

private theorem mem_bounded_int_poly_set {d C : ℕ} (p : ℤ[X]) (total_coeff_degree : p.natDegree ≤ d)
    (hc : ∀ i, |p.coeff i| ≤ C) : p ∈ bounded_coeff_polynomials d C := by
  unfold bounded_coeff_polynomials
  refine Finset.mem_image.mpr ⟨fun i => p.coeff i, ?_, ?_⟩
  · simp only [Fintype.mem_piFinset, Finset.mem_Icc]
    exact fun i => abs_le.mp (hc i)
  · rw [Fin.sum_univ_eq_sum_range (fun i => monomial i (p.coeff i)) (d + 1)]
    exact (p.as_sum_range' (d + 1) (Nat.lt_succ_of_le total_coeff_degree)).symm

open scoped Classical in
private def roots_of_bounded_int_polys (K : Type) [Field K] (d C : ℕ) : Finset K :=
  (bounded_coeff_polynomials d C).biUnion fun p => (p.map (algebraMap ℤ K)).roots.toFinset

private theorem card_roots_of_bounded_int_polys_bound (d C : ℕ) :
    (roots_of_bounded_int_polys K d C).card ≤ (2 * C + 1) ^ (d + 1) * d := by
  classical
  unfold roots_of_bounded_int_polys
  refine Finset.card_biUnion_le.trans ((Finset.sum_le_card_nsmul _ _ d fun p hp => ?_).trans ?_)
  · exact (Multiset.toFinset_card_le _).trans ((card_roots' _).trans
      (natDegree_map_le.trans (bounded_coeff_polynomials_degree_bound hp)))
  · rw [smul_eq_mul]
    exact Nat.mul_le_mul_right _ (bounded_coeff_polynomials_card_bound d C)

private theorem integral_element_with_bounded_embeddings_in_roots {x : K} (hx : IsIntegral ℤ x) (hφ : ∀ φ : K →+* ℂ, ‖φ x‖ ≤ 3) :
    x ∈ roots_of_bounded_int_polys K (Module.finrank ℚ K) (6 ^ Module.finrank ℚ K) := by
  classical
  have exists_orthogonal_nilpotent_element := minpoly.isIntegrallyClosed_eq_field_fractions' ℚ hx
  refine Finset.mem_biUnion.mpr ⟨minpoly ℤ x, mem_bounded_int_poly_set _ ?_ ?_, ?_⟩
  · rw [← (minpoly.monic hx).natDegree_map (algebraMap ℤ ℚ), ← exists_orthogonal_nilpotent_element]
    exact minpoly.natDegree_le x
  · intro i
    have hb := Embeddings.coeff_bdd_of_norm_le (A := ℂ) hφ i
    rw [exists_orthogonal_nilpotent_element, coeff_map, eq_intCast, Int.norm_cast_rat, Int.norm_eq_abs] at hb
    have h3 : max (3 : ℝ) 1 = 3 := by norm_num
    rw [h3] at hb
    have hch : (((Module.finrank ℚ K).choose (Module.finrank ℚ K / 2) : ℕ) : ℝ) ≤
        2 ^ Module.finrank ℚ K := by
      exact_mod_cast Nat.choose_le_two_pow _ _
    have hr : |((minpoly ℤ x).coeff i : ℝ)| ≤ ((6 ^ Module.finrank ℚ K : ℕ) : ℝ) := by
      calc |((minpoly ℤ x).coeff i : ℝ)|
          ≤ 3 ^ Module.finrank ℚ K * ((Module.finrank ℚ K).choose (Module.finrank ℚ K / 2) : ℝ) :=
            hb
        _ ≤ 3 ^ Module.finrank ℚ K * 2 ^ Module.finrank ℚ K := by gcongr
        _ = ((6 ^ Module.finrank ℚ K : ℕ) : ℝ) := by push_cast; rw [← mul_pow]; norm_num
    rw [← Int.cast_abs] at hr
    exact_mod_cast hr
  · rw [Multiset.mem_toFinset]
    refine (mem_roots ((minpoly.monic hx).map (algebraMap ℤ K)).ne_zero).mpr ?_
    rw [IsRoot.def, eval_map, ← aeval_def]
    exact minpoly.aeval ℤ x

private theorem cancel_power_eq_one {γ : K} (h0 : γ ≠ 0) {a b : ℕ} (hab : a < b)
    (h : γ ^ a = γ ^ b) : γ ^ (b - a) = 1 := by
  have h1 : γ ^ a * γ ^ (b - a) = γ ^ a * 1 := by
    rw [← pow_add, Nat.add_sub_cancel' hab.le, mul_one, h]
  exact mul_left_cancel₀ (pow_ne_zero _ h0) h1

theorem main_result_4 : multiplicative_order_height_bound doubled_count_formula := by
  classical
  intro K _ _ d hd γ h_diag_bound bounded_integral_power_and_root
  subst hd
  have finrank_pos_6 : (0 : ℝ) < (Module.finrank ℚ K : ℝ) := Nat.cast_pos.mpr Module.finrank_pos
  have height_bound_with_discriminant_height_and_lattice_definitions : 0 ≤ height_with_unity_prepended ![γ] := nonneg_quantity _
  have hE : (Module.finrank ℚ K : ℝ) * height_with_unity_prepended ![γ] =
      Real.log (height_product_height_and_lattice_definitions (Fin.cons 1 ![γ] : Fin (1 + 1) → K)) := by
    unfold height_with_unity_prepended degree_weight_finsupp
    rw [mul_div_cancel₀ _ finrank_pos_6.ne']
  have hN1 : (1 : ℝ) ≤ (count_formula (Module.finrank ℚ K) : ℝ) := by
    unfold count_formula; exact_mod_cast Nat.le_add_left 1 _
  have hC : (doubled_count_formula (Module.finrank ℚ K) : ℝ) * height_with_unity_prepended ![γ] =
      2 * ((count_formula (Module.finrank ℚ K) : ℝ) * ((Module.finrank ℚ K : ℝ) * height_with_unity_prepended ![γ])) := by
    unfold doubled_count_formula; push_cast; ring
  by_cases hint : ∀ v : FinitePlace K, v γ ≤ 1
  ·
    have h_lt_self := bounded_val_implies_integral γ hint
    by_contra hlt
    push_neg at hlt
    have h_nonneg_product_9 : 0 ≤ (Module.finrank ℚ K : ℝ) * height_with_unity_prepended ![γ] := mul_nonneg finrank_pos_6.le height_bound_with_discriminant_height_and_lattice_definitions
    have h_j_bound_2 : (count_formula (Module.finrank ℚ K) : ℝ) * ((Module.finrank ℚ K : ℝ) * height_with_unity_prepended ![γ])
        ≤ 1 := by
      have := mul_nonneg (zero_le_one.trans hN1) h_nonneg_product_9
      linarith
    have house_pow_le_pow_house : ∀ k : Fin (count_formula (Module.finrank ℚ K)), ∀ φ : K →+* ℂ,
        ‖φ (γ ^ ((k : ℕ) + 1))‖ ≤ 3 := by
      intro k φ
      have h1 := trivial_prop_implies_height_exp_bound K φ γ
      have hk : (((k : ℕ) + 1 : ℕ) : ℝ) ≤ (count_formula (Module.finrank ℚ K) : ℝ) := by
        exact_mod_cast k.isLt
      rw [map_pow, norm_pow]
      calc ‖φ γ‖ ^ ((k : ℕ) + 1)
          ≤ Real.exp ((Module.finrank ℚ K : ℝ) * height_with_unity_prepended ![γ]) ^ ((k : ℕ) + 1) :=
            pow_le_pow_left₀ (norm_nonneg _) ((le_max_right _ _).trans h1) _
        _ = Real.exp ((((k : ℕ) + 1 : ℕ) : ℝ) * ((Module.finrank ℚ K : ℝ) * height_with_unity_prepended ![γ])) := by
            rw [← Real.exp_nat_mul] <;> congr 1 <;> push_cast <;> ring
        _ ≤ Real.exp 1 := by
            refine Real.exp_le_exp.mpr ((mul_le_mul_of_nonneg_right hk h_nonneg_product_9).trans h_j_bound_2)
        _ ≤ 3 := Real.exp_one_lt_d9.le.trans (by norm_num)
    have hinj : Function.Injective
        fun k : Fin (count_formula (Module.finrank ℚ K)) => γ ^ ((k : ℕ) + 1) := by
      intro a b hab
      simp only at hab
      by_contra kernel_nonzero
      have hne' : (a : ℕ) ≠ b := fun h => kernel_nonzero (Fin.ext h)
      rcases lt_or_gt_of_ne hne' with hab' | hab'
      · exact bounded_integral_power_and_root _ (by omega) (cancel_power_eq_one h_diag_bound (by omega) hab)
      · exact bounded_integral_power_and_root _ (by omega) (cancel_power_eq_one h_diag_bound (by omega) hab.symm)
    have hcard : count_formula (Module.finrank ℚ K) ≤
        (roots_of_bounded_int_polys K (Module.finrank ℚ K) (6 ^ Module.finrank ℚ K)).card := by
      have := Finset.card_le_card_of_injOn (s := Finset.univ)
        (fun k : Fin (count_formula (Module.finrank ℚ K)) => γ ^ ((k : ℕ) + 1))
        (fun k _ => integral_element_with_bounded_embeddings_in_roots (h_lt_self.pow _) (house_pow_le_pow_house k)) hinj.injOn
      simpa using this
    have hle := card_roots_of_bounded_int_polys_bound (K := K) (Module.finrank ℚ K) (6 ^ Module.finrank ℚ K)
    unfold count_formula at hcard
    rw [Nat.mul_comm] at hle
    omega
  ·
    push_neg at hint
    obtain ⟨v, boolean_component_weight⟩ := hint
    have h2 : (2 : ℝ) ≤ v γ := by
      rw [← FinitePlace.norm_embedding_eq v γ] at boolean_component_weight ⊢
      exact FinitePlace.two_le_norm_of_one_lt_norm K _ boolean_component_weight
    have hR : (2 : ℝ) ≤ height_product_height_and_lattice_definitions (Fin.cons 1 ![γ] : Fin (1 + 1) → K) :=
      h2.trans ((valuation_le_sup_norm_height_and_lattice_definitions v γ).trans (sup_norm_le_global_bound v γ))
    have nonvanishing_log_representation : Real.log 2 ≤ (Module.finrank ℚ K : ℝ) * height_with_unity_prepended ![γ] := by
      rw [hE]
      exact Real.log_le_log (by norm_num) hR
    have h_nonneg_product_9 : 0 ≤ (Module.finrank ℚ K : ℝ) * height_with_unity_prepended ![γ] := mul_nonneg finrank_pos_6.le height_bound_with_discriminant_height_and_lattice_definitions
    have hm := mul_le_mul_of_nonneg_right hN1 h_nonneg_product_9
    rw [hC]
    linarith [Real.log_two_gt_d9]

end bounded_height_framework.diophantine_approximation_bounds_2.height_and_lattice_definitions
