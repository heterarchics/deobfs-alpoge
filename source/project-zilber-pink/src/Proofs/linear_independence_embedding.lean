import Mathlib
import Proofs.integral_closure_analytic

set_option autoImplicit false
noncomputable section
namespace almost_complex_lattice_automorphic.analytic_functions_and_graded_rings
open MvPolynomial

theorem linear_independence_preserved_under_embedding_analytic_functions_and_graded_rings {G ι : Type} [Fintype ι] (L : IntermediateField ℚ ℂ) (b : ι → G → L)
    (hb : LinearIndependent L b) : LinearIndependent ℂ (fun i g => ((b i g : L) : ℂ)) := by
  rw [Fintype.linearIndependent_iff] at hb ⊢
  intro z hz i
  let B := Module.Basis.ofVectorSpace L ℂ
  have key : ∀ β, ∀ i, B.repr (z i) β = 0 := by
    intro β
    apply hb (fun i => B.repr (z i) β)
    funext g
    have h1 := congrFun hz g
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at h1 ⊢
    have h3 : (∑ i, (b i g) • z i) = ∑ i, z i * ((b i g : L) : ℂ) := by
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Algebra.smul_def, IntermediateField.algebraMap_apply, mul_comm]
    have h2 : B.repr (∑ i, (b i g) • z i) β = ∑ i, B.repr (z i) β * b i g := by
      simp only [map_sum, LinearEquiv.map_smul, Finsupp.coe_finset_sum, Finset.sum_apply,
        Finsupp.smul_apply, smul_eq_mul, mul_comm]
    rw [← h2, h3, h1, map_zero, Finsupp.zero_apply]
  have : B.repr (z i) = 0 := Finsupp.ext fun β => key β i
  simpa using this

theorem finrank_span_inequality {G : Type} [Fintype G] (L : IntermediateField ℚ ℂ) (X : Set (G → L)) :
    Module.finrank L (Submodule.span L X) ≤
      Module.finrank ℂ (Submodule.span ℂ ((fun v g => ((v g : L) : ℂ)) '' X)) := by
  classical
  obtain ⟨b, b_bound_2, exists_integer_valued_element_sharing_kernel, hli⟩ := exists_linearIndependent L X
  have hfin : b.Finite := hli.setFinite
  letI := hfin.fintype
  rw [← exists_integer_valued_element_sharing_kernel, finrank_span_set_eq_card hli, Set.toFinset_card]
  have h_lin_indep_11 := linear_independence_preserved_under_embedding_analytic_functions_and_graded_rings L (fun v : b => (v : G → L)) hli
  rw [← finrank_span_eq_card h_lin_indep_11]
  apply Submodule.finrank_mono
  apply Submodule.span_mono
  rintro _ ⟨v, rfl⟩
  exact ⟨v, b_bound_2 v.2, rfl⟩

theorem finite_spanning_subset_for_vanishing {G W : Type} [Fintype G] [Finite W] (poly_bounded_at : W → G → ℂ) (ρ : ℕ)
    (T : (G → ℂ) →ₗ[ℂ] (Fin ρ → ℂ)) (hT : ∀ c, T c = 0 → ∀ w, ∑ g, poly_bounded_at w g * c g = 0) :
    ∃ (m' : ℕ) (ite_choice : Fin m' → W), m' ≤ ρ ∧ ∀ c : G → ℂ, (∀ i, ∑ g, poly_bounded_at (ite_choice i) g * c g = 0) →
      ∀ w, ∑ g, poly_bounded_at w g * c g = 0 := by
  classical
  obtain ⟨b, h_lin_indep_5, exists_integer_valued_element_sharing_kernel, hli⟩ := exists_linearIndependent ℂ (Set.range poly_bounded_at)
  have hfin : b.Finite := (Set.finite_range poly_bounded_at).subset h_lin_indep_5
  letI := hfin.fintype
  let u : Fin (Fintype.card b) → G → ℂ := fun i => ((Fintype.equivFin b).symm i : G → ℂ)
  have hu : ∀ i, ∃ w, poly_bounded_at w = u i := fun i => h_lin_indep_5 ((Fintype.equivFin b).symm i).2
  choose ite_choice generic_point_eq using hu
  refine ⟨Fintype.card b, ite_choice, ?_, ?_⟩
  · have h_lin_indep_9 : LinearIndependent ℂ u := hli.comp _ (Fintype.equivFin b).symm.injective
    let A : Matrix (Fin (Fintype.card b)) G ℂ := Matrix.of u
    have hr : A.rank = Fintype.card b := by
      rw [Matrix.rank_eq_finrank_span_row, show Set.range A.row = Set.range u from rfl,
        finrank_span_eq_card h_lin_indep_9, Fintype.card_fin]
    have existence_of_differentiable_determinant_function : LinearMap.ker T ≤ LinearMap.ker A.mulVecLin := by
      intro c hc
      rw [LinearMap.mem_ker] at hc ⊢
      funext i
      have := hT c hc (ite_choice i)
      rw [generic_point_eq i] at this
      simpa [A, Matrix.mulVec, dotProduct] using this
    have h1 := LinearMap.finrank_range_add_finrank_ker A.mulVecLin
    have h2 := LinearMap.finrank_range_add_finrank_ker T
    have h3 := Submodule.finrank_mono existence_of_differentiable_determinant_function
    have h4 : Module.finrank ℂ (LinearMap.range T) ≤ ρ := by
      have := Submodule.finrank_le (LinearMap.range T); simpa using this
    have h5 : A.rank = Module.finrank ℂ (LinearMap.range A.mulVecLin) := rfl
    omega
  · intro c hc w
    let φ : (G → ℂ) →ₗ[ℂ] ℂ := ∑ g, c g • LinearMap.proj g
    have hφ : ∀ v, φ v = ∑ g, v g * c g := by
      intro v; simp [φ, mul_comm]
    have hb : b ⊆ LinearMap.ker φ := by
      intro v boolean_component_weight
      have := hc ((Fintype.equivFin b) ⟨v, boolean_component_weight⟩)
      rw [generic_point_eq] at this
      simp only [u, Equiv.symm_apply_apply] at this
      rw [SetLike.mem_coe, LinearMap.mem_ker, hφ]; exact this
    have hw : poly_bounded_at w ∈ LinearMap.ker φ := by
      have h := Submodule.span_le.mpr hb
      rw [exists_integer_valued_element_sharing_kernel] at h
      exact h (Submodule.subset_span ⟨w, rfl⟩)
    rw [LinearMap.mem_ker, hφ] at hw; exact hw

theorem submodule_not_contained_in_comap {M G : Type} [AddCommGroup M] [Module ℂ M] [Fintype G]
    (π : (G → ℂ) →ₗ[ℂ] M) (U : Submodule ℂ (G → ℂ)) (E : Submodule ℂ M) (s : ℕ)
    (f : Fin (s + 1) → M) (hf : ∀ i, f i ∈ LinearMap.range π)
    (hfE : ∀ a : Fin (s + 1) → ℂ, ∑ i, a i • f i ∈ E → a = 0)
    (hU : Fintype.card G ≤ s + Module.finrank ℂ U) : ¬ U ≤ E.comap π := by
  intro hle
  choose c hc using hf
  have hπ : ∀ a : Fin (s + 1) → ℂ, π (∑ i, a i • c i) = ∑ i, a i • f i := by
    intro a; simp [map_sum, hc]
  have hli : LinearIndependent ℂ c := by
    rw [Fintype.linearIndependent_iff]; intro a ha
    have : ∑ i, a i • f i ∈ E := by rw [← hπ, ha, map_zero]; exact E.zero_mem
    exact congrFun (hfE a this)
  have hW : Module.finrank ℂ (Submodule.span ℂ (Set.range c)) = s + 1 := by
    rw [finrank_span_eq_card hli]; simp
  have hinf : U ⊓ Submodule.span ℂ (Set.range c) = ⊥ := by
    rw [eq_bot_iff]; intro v boolean_component_weight
    obtain ⟨hvU, h_t_sub⟩ := Submodule.mem_inf.mp boolean_component_weight
    rw [Submodule.mem_span_range_iff_exists_fun] at h_t_sub
    obtain ⟨a, rfl⟩ := h_t_sub
    have hE : ∑ i, a i • f i ∈ E := by
      have := hle hvU; rw [Submodule.mem_comap, hπ] at this; exact this
    have := hfE a hE; subst this; simp
  have := Submodule.finrank_sup_add_finrank_inf_eq U (Submodule.span ℂ (Set.range c))
  rw [hinf, finrank_bot, add_zero] at this
  have h2 := Submodule.finrank_le (U ⊔ Submodule.span ℂ (Set.range c))
  rw [Module.finrank_fintype_fun_eq_card] at h2
  omega

theorem nonmembership_linear_combination {M : Type} [AddCommGroup M] [Module ℂ M] (N : ℕ) (E : Fin N → Submodule ℂ M)
    (y : Fin N → M) (hy : ∀ t, y t ∉ E t) :
    ∃ a : Fin N → ℕ, (∀ t, a t ≤ N) ∧ ∀ t, ∑ s, (a s : ℂ) • y s ∉ E t := by
  classical
  have key : ∀ S : Finset (Fin N), ∃ a : Fin N → ℕ, (∀ t, a t ≤ N) ∧
      ∀ t, (∃ s ∈ S, y s ∉ E t) → ∑ s ∈ S, (a s : ℂ) • y s ∉ E t := by
    intro S
    induction S using Finset.induction_on with
    | empty => exact ⟨0, fun _ => Nat.zero_le _, fun t ⟨s, hs, _⟩ => absurd hs (Finset.notMem_empty s)⟩
    | insert s₀ S hs₀ ih =>
      obtain ⟨a, ha, hS⟩ := ih
      set z := ∑ s ∈ S, (a s : ℂ) • y s with hz
      let option_condition : Fin N → Finset ℕ := fun t =>
        (Finset.range (N + 1)).filter (fun n => z + (n : ℂ) • y s₀ ∈ E t)
      let rel : Finset (Fin N) := Finset.univ.filter (fun t => z ∉ E t ∨ y s₀ ∉ E t)
      have ht_result : ∀ t ∈ rel, (option_condition t).card ≤ 1 := by
        intro t ht
        simp only [rel, Finset.mem_filter, Finset.mem_univ, true_and] at ht
        rw [Finset.card_le_one]
        intro n₁ h₁ n₂ h₂
        simp only [option_condition, Finset.mem_filter] at h₁ h₂
        by_contra kernel_nonzero
        have hsub : ((n₁ : ℂ) - n₂) • y s₀ ∈ E t := by
          have := (E t).sub_mem h₁.2 h₂.2; rw [sub_smul]; convert this using 1; abel
        have hne' : ((n₁ : ℂ) - n₂) ≠ 0 := by rw [sub_ne_zero]; exact_mod_cast kernel_nonzero
        have hy0 : y s₀ ∈ E t := by
          have := (E t).smul_mem ((n₁ : ℂ) - n₂)⁻¹ hsub
          rwa [smul_smul, inv_mul_cancel₀ hne', one_smul] at this
        have norm_nonneg_z : z ∈ E t := by
          have := (E t).sub_mem h₁.2 ((E t).smul_mem (n₁ : ℂ) hy0); simpa using this
        rcases ht with h | h <;> contradiction
      have hcard : (rel.biUnion option_condition).card < (Finset.range (N + 1)).card := by
        calc (rel.biUnion option_condition).card ≤ ∑ t ∈ rel, (option_condition t).card := Finset.card_biUnion_le
          _ ≤ ∑ t ∈ rel, 1 := Finset.sum_le_sum ht_result
          _ = rel.card := by simp
          _ ≤ N := by simpa using Finset.card_le_univ rel
          _ < _ := by simp
      obtain ⟨n, hn, hnb⟩ := Finset.exists_mem_notMem_of_card_lt_card hcard
      refine ⟨Function.update a s₀ n, ?_, ?_⟩
      · intro t
        by_cases h : t = s₀
        · subst h; simp only [Function.update_self]; exact Nat.lt_succ_iff.mp (Finset.mem_range.mp hn)
        · simp only [Function.update_of_ne h]; exact ha t
      · intro t ht
        rw [Finset.sum_insert hs₀]
        have hsum : ∑ s ∈ S, ((Function.update a s₀ n s : ℕ) : ℂ) • y s = z := by
          rw [hz]
          exact Finset.sum_congr rfl fun s hs => by
            rw [Function.update_of_ne (by rintro rfl; exact hs₀ hs)]
        rw [hsum, Function.update_self, add_comm]
        have pred_trace : t ∈ rel := by
          simp only [rel, Finset.mem_filter, Finset.mem_univ, true_and]
          obtain ⟨s, hs, hsy⟩ := ht
          rcases Finset.mem_insert.mp hs with rfl | hs
          · exact Or.inr hsy
          · exact Or.inl (hS t ⟨s, hs, hsy⟩)
        intro hmem
        apply hnb
        rw [Finset.mem_biUnion]
        exact ⟨t, pred_trace, Finset.mem_filter.mpr ⟨hn, hmem⟩⟩
  obtain ⟨a, ha, h⟩ := key Finset.univ
  exact ⟨a, ha, fun t => h t ⟨t, Finset.mem_univ _, hy t⟩⟩

theorem field_embedding_extension_to_complex (L : IntermediateField ℚ ℂ) [FiniteDimensional ℚ L] (ψ : L →+* ℂ) :
    ∃ τ : ℂ ≃+* ℂ, ∀ a : L, τ a = ψ a := by
  classical
  let ψ' : L →ₐ[ℚ] ℂ := ψ.toRatAlgHom
  let S : IntermediateField ℚ ℂ := ψ'.fieldRange
  let e0 : L ≃ₐ[ℚ] S := AlgEquiv.ofInjectiveField ψ'
  haveI : FiniteDimensional ℚ S := LinearEquiv.finiteDimensional e0.toLinearEquiv
  obtain ⟨s, hs⟩ := exists_isTranscendenceBasis L ℂ
  have h_s_q_le_eta : IsTranscendenceBasis ℚ ((↑) : s → ℂ) :=
    (Algebra.IsAlgebraic.isTranscendenceBasis_iff ℚ L).mpr hs
  have hsS : IsTranscendenceBasis S ((↑) : s → ℂ) :=
    (Algebra.IsAlgebraic.isTranscendenceBasis_iff ℚ S).mp h_s_q_le_eta
  letI := IsAlgClosed.isAlgClosure_of_transcendence_basis ((↑) : s → ℂ) hs
  letI := IsAlgClosed.isAlgClosure_of_transcendence_basis ((↑) : s → ℂ) hsS
  let e : Algebra.adjoin L (Set.range ((↑) : s → ℂ)) ≃+* Algebra.adjoin S (Set.range ((↑) : s → ℂ)) :=
    hs.1.aevalEquiv.symm.toRingEquiv.trans
      ((MvPolynomial.mapEquiv s e0.toRingEquiv).trans hsS.1.aevalEquiv.toRingEquiv)
  refine ⟨IsAlgClosure.equivOfEquiv ℂ ℂ e, fun a => ?_⟩
  have h := IsAlgClosure.equivOfEquiv_algebraMap ℂ ℂ e (algebraMap L _ a)
  have h2 : e (algebraMap L _ a) = algebraMap S _ (e0 a) := by
    show hsS.1.aevalEquiv (MvPolynomial.mapEquiv s e0.toRingEquiv
      (hs.1.aevalEquiv.symm (algebraMap L _ a))) = _
    rw [AlgEquiv.commutes, MvPolynomial.algebraMap_eq, MvPolynomial.mapEquiv_apply,
      MvPolynomial.map_C, ← MvPolynomial.algebraMap_eq, AlgEquiv.commutes]
    rfl
  rw [h2] at h
  have h3 : (algebraMap (Algebra.adjoin L (Set.range ((↑) : s → ℂ))) ℂ (algebraMap L _ a)) = (a : ℂ) := rfl
  rw [h3] at h
  rw [h]
  show ((e0 a : S) : ℂ) = ψ a
  rfl

theorem log_height_bound_analytic_functions_and_graded_rings (K : Type) [Field K] [NumberField K] {ι : Type} [Fintype ι] (y : ι → K) (B : ℝ)
    (hB : 0 ≤ B) (hint : ∀ i, IsIntegral ℤ (y i)) (hle : ∀ (φ : K →+* ℂ) i, ‖φ (y i)‖ ≤ Real.exp B) :
    Height.logHeight y ≤ B * Module.finrank ℚ K := by
  classical
  by_cases hy : y = 0
  · subst hy; simp only [Height.logHeight_zero]; positivity
  obtain ⟨i₀, _⟩ : ∃ i, y i ≠ 0 := by
    by_contra h; push_neg at h; exact hy (funext h)
  haveI : Nonempty ι := ⟨i₀⟩
  have hfin : (∏ᶠ v : NumberField.FinitePlace K, ⨆ i, v (y i)) ≤ 1 := by
    have h1 : ∀ v : NumberField.FinitePlace K, (⨆ i, v (y i)) ≤ 1 := by
      intro v
      refine ciSup_le fun i => ?_
      rw [← NumberField.FinitePlace.norm_embedding_eq]
      exact NumberField.FinitePlace.norm_le_one (K := K) (v := v.maximalIdeal)
        (x := (⟨y i, hint i⟩ : NumberField.RingOfIntegers K))
    have h0 : ∀ v : NumberField.FinitePlace K, 0 ≤ (⨆ i, v (y i)) :=
      fun v => le_ciSup_of_le (Set.finite_range _).bddAbove i₀ (by positivity)
    by_cases H : (fun v : NumberField.FinitePlace K => ⨆ i, v (y i)).HasFiniteMulSupport
    · calc (∏ᶠ v : NumberField.FinitePlace K, ⨆ i, v (y i)) ≤ ∏ᶠ _ : NumberField.FinitePlace K, (1 : ℝ) :=
            finprod_le_finprod₀ H h0 (by fun_prop) h1
        _ = 1 := finprod_one
    · rw [finprod_of_not_hasFiniteMulSupport H]
  have h_coeff_zero_7 : ∀ v : NumberField.InfinitePlace K, 0 ≤ (⨆ i, v (y i)) :=
    fun v => le_ciSup_of_le (Set.finite_range _).bddAbove i₀ (by positivity)
  have hinf : (∏ v : NumberField.InfinitePlace K, (⨆ i, v (y i)) ^ v.mult) ≤
      Real.exp B ^ (Module.finrank ℚ K) := by
    rw [← NumberField.totalWeight_eq_finrank, NumberField.totalWeight_eq_sum_mult,
      ← Finset.prod_pow_eq_pow_sum]
    refine Finset.prod_le_prod₀ (fun v _ => pow_nonneg (h_coeff_zero_7 v) _) fun v _ => ?_
    refine pow_le_pow_left₀ (h_coeff_zero_7 v) (ciSup_le fun i => ?_) _
    rw [← NumberField.InfinitePlace.norm_embedding_eq]
    exact hle _ i
  have hpos := Height.mulHeight_pos y
  rw [Height.logHeight_eq_log_mulHeight]
  have hm : Height.mulHeight y ≤ Real.exp B ^ (Module.finrank ℚ K) := by
    rw [NumberField.mulHeight_eq hy]
    have hA : 0 ≤ ∏ v : NumberField.InfinitePlace K, (⨆ i, v (y i)) ^ v.mult :=
      Finset.prod_nonneg fun v _ => pow_nonneg (h_coeff_zero_7 v) _
    calc _ ≤ (∏ v : NumberField.InfinitePlace K, (⨆ i, v (y i)) ^ v.mult) * 1 :=
          mul_le_mul_of_nonneg_left hfin hA
      _ ≤ _ := by rw [mul_one]; exact hinf
  calc Real.log (Height.mulHeight y) ≤ Real.log (Real.exp B ^ (Module.finrank ℚ K)) :=
        Real.log_le_log hpos hm
    _ = B * Module.finrank ℚ K := by rw [Real.log_pow, Real.log_exp, mul_comm]

theorem log_linear_upper_bound_analytic_functions_and_graded_rings (A : ℝ) (hA : 0 ≤ A) (k : ℕ) :
    A * Real.log (k + 1) ≤ k + 1 + (A + 1) * Real.log (A + 1) := by
  have hA1 : 0 < A + 1 := by linarith
  have hk : (0 : ℝ) < k + 1 := by positivity
  have h1 := Real.log_le_sub_one_of_pos (div_pos hk hA1)
  rw [Real.log_div hk.ne' hA1.ne'] at h1
  have hl : 0 ≤ Real.log ((k : ℝ) + 1) :=
    Real.log_nonneg (by linarith [(Nat.cast_nonneg k : (0 : ℝ) ≤ k)])
  have h2 : (A + 1) * (Real.log (k + 1) - Real.log (A + 1)) ≤ (A + 1) * ((k + 1) / (A + 1) - 1) :=
    mul_le_mul_of_nonneg_left h1 hA1.le
  rw [mul_sub, mul_sub, mul_div_cancel₀ _ hA1.ne', mul_one] at h2
  nlinarith

theorem exponential_product_upper_bound (c₀ e m D N norm_squared_bound k j q d : ℕ) (C P η Δ : ℝ) (hP : 0 ≤ P) (hη : 0 ≤ η) (hq : 0 < q)
    (hn : norm_squared_bound ≤ m * (k + 1) ^ (e + 1)) :
    (norm_squared_bound : ℝ) * ((N : ℝ) + 1) ^ 2 * (((D : ℝ) + norm_squared_bound + 2) ^ c₀ *
      Real.exp (c₀ * Δ / D + (|C| + (k + j) * P + (k + j * d) * η) / q)) * Real.exp (C + k * P) ≤
    Real.exp ((C + |C| + 2 * Real.log (N + 1) + c₀ * Δ / D + (c₀ + 1) * Real.log (D + m + 2) + 1 +
      ((c₀ + 1) * (e + 1) + 1) * Real.log ((c₀ + 1) * (e + 1) + 1)) + k * (P + 1) +
      (k + j) * (P + (d + 1) * η) / q) := by
  set X : ℝ := (D : ℝ) + norm_squared_bound + 2 with hX
  have hD0 : (0 : ℝ) ≤ D := Nat.cast_nonneg D
  have transition_matrix_existence : (0 : ℝ) ≤ k := Nat.cast_nonneg k
  have hj0 : (0 : ℝ) ≤ j := Nat.cast_nonneg j
  have moller_character_formula : (0 : ℝ) ≤ d := Nat.cast_nonneg d
  have h_log_height_nonneg_3 : 0 < X := by positivity
  have h_n_le_x_2 : (norm_squared_bound : ℝ) ≤ X := by rw [hX]; linarith
  have h1 : (norm_squared_bound : ℝ) * X ^ c₀ ≤ X ^ (c₀ + 1) := by
    rw [pow_succ, mul_comm]; exact mul_le_mul_of_nonneg_left h_n_le_x_2 (by positivity)
  have h_max_bound_3 : X ≤ ((D : ℝ) + m + 2) * ((k : ℝ) + 1) ^ (e + 1) := by
    have hn' : (norm_squared_bound : ℝ) ≤ m * ((k : ℝ) + 1) ^ (e + 1) := by exact_mod_cast hn
    have from_membership : (1 : ℝ) ≤ ((k : ℝ) + 1) ^ (e + 1) := one_le_pow₀ (by linarith)
    rw [hX]; nlinarith
  have h2 : X ^ (c₀ + 1) ≤ Real.exp ((c₀ + 1) * Real.log (D + m + 2) +
      ((c₀ + 1) * (e + 1)) * Real.log (k + 1)) := by
    rw [← Real.exp_log (pow_pos h_log_height_nonneg_3 _)]
    apply Real.exp_le_exp.mpr
    rw [Real.log_pow]
    have := Real.log_le_log h_log_height_nonneg_3 h_max_bound_3
    rw [Real.log_mul (by positivity) (by positivity), Real.log_pow] at this
    push_cast at this ⊢
    have hc : (0 : ℝ) ≤ c₀ + 1 := by positivity
    nlinarith [mul_le_mul_of_nonneg_left this hc]
  have h3 : ((N : ℝ) + 1) ^ 2 = Real.exp (2 * Real.log (N + 1)) := by
    rw [show (2 : ℝ) * Real.log (N + 1) = Real.log (((N : ℝ) + 1) ^ 2) by rw [Real.log_pow]; norm_num,
      Real.exp_log (by positivity)]
  have h4 := log_linear_upper_bound_analytic_functions_and_graded_rings ((c₀ + 1) * (e + 1)) (by positivity) k
  have h5 : (|C| + (k + j) * P + (k + j * d) * η) / q ≤ |C| + (k + j) * (P + (d + 1) * η) / q := by
    have integral_valued_implies_bounded_denominator : (1 : ℝ) ≤ q := by exact_mod_cast hq
    have zero_character_bounded_denominator : (0 : ℝ) < q := by linarith
    rw [add_assoc, add_div]
    have : |C| / q ≤ |C| := div_le_self (abs_nonneg C) integral_valued_implies_bounded_denominator
    have : ((k + j) * P + (k + j * d) * η) / q ≤ (k + j) * (P + (d + 1) * η) / q := by
      apply div_le_div_of_nonneg_right _ zero_character_bounded_denominator.le
      nlinarith [mul_nonneg (mul_nonneg transition_matrix_existence moller_character_formula) hη, mul_nonneg hj0 hη]
    linarith
  calc (norm_squared_bound : ℝ) * ((N : ℝ) + 1) ^ 2 * (X ^ c₀ *
        Real.exp (c₀ * Δ / D + (|C| + (k + j) * P + (k + j * d) * η) / q)) * Real.exp (C + k * P)
      = ((norm_squared_bound : ℝ) * X ^ c₀) * (((N : ℝ) + 1) ^ 2 * (Real.exp (c₀ * Δ / D +
          (|C| + (k + j) * P + (k + j * d) * η) / q) * Real.exp (C + k * P))) := by ring
    _ ≤ X ^ (c₀ + 1) * (((N : ℝ) + 1) ^ 2 * (Real.exp (c₀ * Δ / D +
          (|C| + (k + j) * P + (k + j * d) * η) / q) * Real.exp (C + k * P))) :=
        mul_le_mul_of_nonneg_right h1 (by positivity)
    _ ≤ Real.exp ((c₀ + 1) * Real.log (D + m + 2) + ((c₀ + 1) * (e + 1)) * Real.log (k + 1)) *
        (((N : ℝ) + 1) ^ 2 * (Real.exp (c₀ * Δ / D +
          (|C| + (k + j) * P + (k + j * d) * η) / q) * Real.exp (C + k * P))) :=
        mul_le_mul_of_nonneg_right h2 (by positivity)
    _ = Real.exp ((c₀ + 1) * Real.log (D + m + 2) + ((c₀ + 1) * (e + 1)) * Real.log (k + 1) +
        (2 * Real.log (N + 1) + ((c₀ * Δ / D + (|C| + (k + j) * P + (k + j * d) * η) / q) +
          (C + k * P)))) := by
        rw [h3]; simp only [Real.exp_add]
    _ ≤ _ := by
        apply Real.exp_le_exp.mpr
        nlinarith

theorem integral_element_preservation {σ R : Type} [CommRing R] [Algebra ℂ R] (x : σ → R) (χ : R →ₐ[ℂ] ℂ)
    (hx : ∀ i, IsIntegral ℤ (χ (x i))) (r : R) (hr : integral_matrix x combined_structural_conditions_analytic_coordinate_subalgebra r) : IsIntegral ℤ (χ r) := by
  obtain ⟨p, pm_intertwining, hp⟩ := hr
  let h : MvPolynomial σ combined_structural_conditions_analytic_coordinate_subalgebra →+* ℂ := χ.toRingHom.comp (eval2_hom_from_subring x combined_structural_conditions_analytic_coordinate_subalgebra)
  have hint : ∀ q, h q ∈ integralClosure ℤ ℂ := by
    intro q
    induction q using MvPolynomial.induction_on with
    | C a =>
      have : h (MvPolynomial.C a) = (a : ℂ) := by simp [h, eval2_hom_from_subring]; rfl
      rw [this]; exact a.2
    | add p q hp hq => rw [map_add]; exact add_mem hp hq
    | mul_X p i hp =>
      rw [map_mul]; refine mul_mem hp ?_
      have : h (MvPolynomial.X i) = χ (x i) := by simp [h, eval2_hom_from_subring]
      rw [this]; exact hx i
  let h' : MvPolynomial σ combined_structural_conditions_analytic_coordinate_subalgebra →+* integralClosure ℤ ℂ := h.codRestrict (integralClosure ℤ ℂ) hint
  have hI : IsIntegral (integralClosure ℤ ℂ) (χ r) := by
    refine ⟨p.map h', pm_intertwining.map h', ?_⟩
    rw [Polynomial.eval₂_map]
    have e1 : (algebraMap (integralClosure ℤ ℂ) ℂ).comp h' = h := by ext q <;> rfl
    rw [e1]
    have := Polynomial.hom_eval₂ p (eval2_hom_from_subring x combined_structural_conditions_analytic_coordinate_subalgebra) χ.toRingHom r
    rw [hp, map_zero] at this
    exact this.symm
  exact isIntegral_trans (χ r) hI

theorem main_condition_implication_analytic_functions_and_graded_rings_3 : main_condition_implication_analytic_functions_and_graded_rings_2 := by
  intro term_xgtxjx h_intro_98 e
  obtain ⟨c₀, hS⟩ := term_xgtxjx
  obtain ⟨_, hK⟩ := h_intro_98 e
  refine ⟨0, ?_⟩
  intro R _ _ V x δ 𝔇 d h_integrally_closed m φ κ n P C K A ev O Ξ η N h_open_bound hJt hP hη h_stabilizer_15
  classical
  obtain ⟨_, _, h_bound_26, h_sum_eq_4⟩ := hK R V x δ 𝔇 d h_integrally_closed
  have j_plus_one_le_t := h_sum_eq_4 A ev O hJt
  have hx1 : ∀ i, x i ∈ V 1 := h_integrally_closed.to_onnf_abbrev.2.1
  have quadratic_form_bound_by_rank : ∀ b ∈ Ξ, ∃ s : ℂ, s ≠ 0 ∧ ∀ i, W.bounded_integral_element_conjecture_hypothesis_coercions η (s * ev b 1 (x i)) := by
    intro b hb
    obtain ⟨_, s, hs0, hs⟩ := (h_stabilizer_15 b hb).2
    exact ⟨s, hs0, hs⟩
  choose! block_extract_lower_right h_eval_sum_ne_zero h_eval_2 using quadratic_form_bound_by_rank
  have existence_special_eigenvector : ∀ b i, ev b (block_extract_lower_right b) (x i) = block_extract_lower_right b * ev b 1 (x i) := by
    intro b i; rw [hJt.hom b (block_extract_lower_right b) 1 (x i) (hx1 i), pow_one]
  have h_is_integral_7 : ∀ b ∈ Ξ, ∀ i, IsIntegral ℤ (ev b (block_extract_lower_right b) (x i)) := by
    intro b hb i; rw [existence_special_eigenvector]; exact (h_eval_2 b hb i).1
  have h_alg_hom : ∀ b ∈ Ξ, ∀ a, IsIntegral ℤ (ev b (block_extract_lower_right b) (φ a)) :=
    fun b hb a => integral_element_preservation x (ev b (block_extract_lower_right b)) (h_is_integral_7 b hb) _ (h_open_bound.pos.2.2 a)
  let S0 : Finset ℂ := (Ξ ×ˢ (Finset.univ : Finset (Fin (e + 1)))).image
      (fun p => ev p.1 (block_extract_lower_right p.1) (x p.2)) ∪
    (Ξ ×ˢ (Finset.univ : Finset (Fin m))).image (fun p => ev p.1 (block_extract_lower_right p.1) (φ p.2))
  have hS0 : ∀ z ∈ (S0 : Set ℂ), IsIntegral ℚ z := by
    intro z hz
    simp only [S0, Finset.coe_union, Finset.coe_image, Set.mem_union, Set.mem_image,
      Finset.mem_coe, Finset.mem_product, Finset.mem_univ, and_true] at hz
    rcases hz with ⟨⟨b, i⟩, hb, rfl⟩ | ⟨⟨b, a⟩, hb, rfl⟩
    · exact (h_is_integral_7 b hb i).tower_top
    · exact (h_alg_hom b hb a).tower_top
  let L : IntermediateField ℚ ℂ := K ⊔ IntermediateField.adjoin ℚ (S0 : Set ℂ)
  haveI : FiniteDimensional ℚ K := h_open_bound.pos.2.1
  haveI : FiniteDimensional ℚ (IntermediateField.adjoin ℚ (S0 : Set ℂ)) :=
    IntermediateField.finiteDimensional_adjoin hS0
  haveI : FiniteDimensional ℚ L := IntermediateField.finiteDimensional_sup _ _
  haveI : NumberField L := @NumberField.mk _ _ inferInstance inferInstance
  have hKL : ∀ z ∈ K, z ∈ L := fun z hz => (le_sup_left : K ≤ L) hz
  have mem_s0_subset_l : ∀ z ∈ S0, z ∈ L := fun z hz =>
    (le_sup_right : IntermediateField.adjoin ℚ (S0 : Set ℂ) ≤ L)
      (IntermediateField.subset_adjoin ℚ _ (Finset.mem_coe.mpr hz))
  have hxL : ∀ b ∈ Ξ, ∀ i, ev b (block_extract_lower_right b) (x i) ∈ L := fun b hb i => mem_s0_subset_l _ (by
    simp only [S0, Finset.mem_union, Finset.mem_image, Finset.mem_product, Finset.mem_univ, and_true]
    exact Or.inl ⟨(b, i), hb, rfl⟩)
  have h_phi_eq_i : ∀ b ∈ Ξ, ∀ a, ev b (block_extract_lower_right b) (φ a) ∈ L := fun b hb a => mem_s0_subset_l _ (by
    simp only [S0, Finset.mem_union, Finset.mem_image, Finset.mem_product, Finset.mem_univ, and_true]
    exact Or.inr ⟨(b, a), hb, rfl⟩)
  have ev_in_l : ∀ b ∈ Ξ, ∀ k' r, TransferData x φ κ K k' r → ev b (block_extract_lower_right b) r ∈ L := by
    intro b hb k' r hr
    let M : AddSubmonoid R :=
      { carrier := {r | ev b (block_extract_lower_right b) r ∈ L}
        add_mem' := fun {u v} hu boolean_component_weight => by
          simp only [Set.mem_setOf_eq, map_add] at *; exact add_mem hu boolean_component_weight
        zero_mem' := by simp only [Set.mem_setOf_eq, map_zero]; exact zero_mem _ }
    refine (AddSubmonoid.closure_le (S := M)).mpr ?_ hr
    rintro _ ⟨c, hc, g, ⟨a, μ, _, rfl⟩, rfl⟩
    show ev b (block_extract_lower_right b) (c • (aeval x (monomial μ (1 : ℂ)) * φ a)) ∈ L
    rw [map_smul, map_mul, smul_eq_mul]
    refine mul_mem (hKL c hc) (mul_mem ?_ (h_phi_eq_i b hb a))
    rw [← AlgHom.comp_apply, MvPolynomial.comp_aeval, MvPolynomial.aeval_monomial, map_one, one_mul,
      Finsupp.prod]
    exact prod_mem fun i _ => pow_mem (hxL b hb i) _
  set D : ℕ := Module.finrank ℚ L with hD
  set Δ : ℝ := Real.log |(NumberField.discr L : ℝ)| with hΔ
  refine ⟨C + |C| + 2 * Real.log (N + 1) + c₀ * Δ / D + (c₀ + 1) * Real.log (D + m + 2) + 1 +
      ((c₀ + 1) * (e + 1) + 1) * Real.log ((c₀ + 1) * (e + 1) + 1), ?_⟩
  intro k j q ρ Λ E hq h_k_upper_2 hΛ hE
  let G := {p : Fin m × (Fin (e + 1) → Fin (k + 1)) // ∑ i, ((p.2 i : ℕ)) + κ p.1 = k}
  let e2_product_positive : G → R := fun p => (∏ i, x i ^ ((p.1.2 i : ℕ))) * φ p.1.1
  have coeff_eval_eq : ∀ p, e2_product_positive p ∈ def_dense_subspace_set x φ κ k := by
    intro p
    refine ⟨p.1.1, Finsupp.equivFunOnFinite.symm (fun i => (p.1.2 i : ℕ)), ?_, ?_⟩
    · rw [Finsupp.degree_eq_sum]; simpa using p.2
    · simp only [e2_product_positive, MvPolynomial.aeval_monomial, map_one, one_mul]
      rw [Finsupp.prod_fintype _ _ (fun i => pow_zero _)]
      simp
  have h_support_le_iter : ∀ g ∈ def_dense_subspace_set x φ κ k, ∃ p, e2_product_positive p = g := by
    rintro _ ⟨a, μ, hμ, rfl⟩
    have hle : ∀ i, μ i < k + 1 := fun i =>
      Nat.lt_succ_of_le ((Finsupp.le_degree i μ).trans (by omega))
    refine ⟨⟨(a, fun i => ⟨μ i, hle i⟩), ?_⟩, ?_⟩
    · simp only; rw [← Finsupp.degree_eq_sum]; exact hμ
    · simp only [e2_product_positive, MvPolynomial.aeval_monomial, map_one, one_mul]
      rw [Finsupp.prod_fintype _ _ (fun i => pow_zero _)]
  have cont_diff_composed : Fintype.card G ≤ m * (k + 1) ^ (e + 1) := by
    calc Fintype.card G ≤ Fintype.card (Fin m × (Fin (e + 1) → Fin (k + 1))) :=
          Fintype.card_subtype_le _
      _ = m * (k + 1) ^ (e + 1) := by simp [Fintype.card_prod, Fintype.card_fun]
  set norm_squared_bound := Fintype.card G with h_card_eq
  let gb_result := Fintype.equivFin G
  let eqv_scaling : Fin norm_squared_bound → R := fun pair_element => e2_product_positive (gb_result.symm pair_element)
  let π : (Fin norm_squared_bound → ℂ) →ₗ[ℂ] R := Fintype.linearCombination ℂ eqv_scaling
  have hπ : ∀ c, π c = ∑ pair_element, c pair_element • eqv_scaling pair_element := fun c => Fintype.linearCombination_apply ℂ eqv_scaling c
  have hgen : ∀ pair_element, smul_degree_class V x δ 𝔇 d n P (C + k * P) k (eqv_scaling pair_element) := fun pair_element =>
    ((h_open_bound.gen k).2 _ (coeff_eval_eq _)).1
  have h_le_add : ∀ pair_element (l : List (Fin (e + 1))), TransferData x φ κ K (k + l.length * d) (def_root_group_frobenius x δ 𝔇 l (eqv_scaling pair_element)) :=
    fun pair_element l => ((h_open_bound.gen k).2 _ (coeff_eval_eq _)).2 l
  have h_covering_structure : ∀ c, π c ∈ V k := fun c => by
    rw [hπ]; exact Submodule.sum_mem _ fun pair_element _ => Submodule.smul_mem _ _ (hgen pair_element).1
  have h_covering_4 : ∀ r ∈ V k, r ∈ LinearMap.range π := by
    intro r hr
    refine (Submodule.span_le.mpr ?_) (h_k_upper_2 hr)
    rintro r' ⟨h_pair_4, hsplit_result⟩
    have hG := (h_open_bound.gen k).1 r' h_pair_4 hsplit_result
    refine (AddSubmonoid.closure_le (S := (LinearMap.range π).toAddSubmonoid)).mpr ?_ hG
    rintro _ ⟨c, -, g, hg, rfl⟩
    obtain ⟨p, rfl⟩ := h_support_le_iter g hg
    refine ⟨Pi.single (gb_result p) c, ?_⟩
    rw [hπ]
    simp [eqv_scaling, Pi.single_apply, ite_smul]
  have base_result_concludes_main_package : ∀ (l : List (Fin (e + 1))) (c : Fin norm_squared_bound → ℂ),
      graph_is_open x δ 𝔇 n l (π c) = ∑ pair_element, c pair_element • graph_is_open x δ 𝔇 n l (eqv_scaling pair_element) := by
    intro l c
    simp only [graph_is_open]
    rw [hπ, map_sum, Finset.smul_sum]
    refine Finset.sum_congr rfl fun pair_element _ => ?_
    rw [map_smul, smul_comm]

  let p_adic_condition := Ξ × (Σ i : Fin j, Fin i → Fin (e + 1))
  let lw : p_adic_condition → List (Fin (e + 1)) := fun w => List.ofFn w.2.2
  let poly_bounded_at : p_adic_condition → Fin norm_squared_bound → ℂ := fun w pair_element => ev w.1.1 (block_extract_lower_right w.1.1) (graph_is_open x δ 𝔇 n (lw w) (eqv_scaling pair_element))
  have h_linear_map : ∀ w (c : Fin norm_squared_bound → ℂ), ∑ pair_element, poly_bounded_at w pair_element * c pair_element =
      ev w.1.1 (block_extract_lower_right w.1.1) (graph_is_open x δ 𝔇 n (lw w) (π c)) := by
    intro w c; rw [base_result_concludes_main_package, map_sum]
    refine Finset.sum_congr rfl fun pair_element _ => ?_
    rw [map_smul, smul_eq_mul, mul_comm]
  have h_log_height_7 : ∀ w, (lw w).length < j := fun w => by simp [lw]
  have h_homogeneous_in_set : ∀ b ∈ Ξ, ∀ r ∈ V k, r ∈ O b j → ∀ l : List (Fin (e + 1)), l.length < j →
      ev b (block_extract_lower_right b) (graph_is_open x δ 𝔇 n l r) = 0 := by
    intro b hb r hr hO l hl
    have h1 := (j_plus_one_le_t b k (j - l.length) r hr).1 l (by rwa [Nat.sub_add_cancel hl.le])
    have h2 : ev b 1 (def_root_group_frobenius x δ 𝔇 l r) = 0 :=
      ((hJt.ord b).2 (j - l.length - 1) (def_root_group_frobenius x δ 𝔇 l r) (by rwa [Nat.sub_add_cancel (by omega)])).2
    simp only [graph_is_open, map_smul, smul_eq_mul]
    rw [hJt.hom b (block_extract_lower_right b) _ _ (h_bound_26 k l r hr), h2, mul_zero, mul_zero]
  have hT : ∀ c, (Λ ∘ₗ π) c = 0 → ∀ w, ∑ pair_element, poly_bounded_at w pair_element * c pair_element = 0 := by
    intro c hc w
    rw [h_linear_map]
    exact h_homogeneous_in_set w.1.1 w.1.2 _ (h_covering_structure c) (hΛ _ (h_covering_structure c) hc _ w.1.2) _ (h_log_height_7 w)
  obtain ⟨m', ite_choice, hm', generic_point_eq⟩ := finite_spanning_subset_for_vanishing poly_bounded_at ρ (Λ ∘ₗ π) hT
  have h_alg_indep_basis : ∀ w pair_element, poly_bounded_at w pair_element ∈ L := by
    intro w pair_element
    simp only [poly_bounded_at, graph_is_open, map_smul, smul_eq_mul]
    refine mul_mem ?_ (ev_in_l w.1.1 w.1.2 _ _ (h_le_add pair_element _))
    exact div_mem (pow_mem (natCast_mem L n) _) (natCast_mem L (and_for_large_k (lw w)))
  have hBi : ∀ w pair_element, IsIntegral ℤ (poly_bounded_at w pair_element) := fun w pair_element =>
    integral_element_preservation x (ev w.1.1 (block_extract_lower_right w.1.1)) (h_is_integral_7 w.1.1 w.1.2) _ ((hgen pair_element).2 (lw w)).1
  set H : ℝ := |C| + (k + j) * P + (k + j * d) * η with h_height_def
  have transition_matrix_existence : (0 : ℝ) ≤ k := Nat.cast_nonneg k
  have hj0 : (0 : ℝ) ≤ j := Nat.cast_nonneg j
  have moller_character_formula : (0 : ℝ) ≤ d := Nat.cast_nonneg d
  have h_alg_indep_apply : 0 ≤ H := add_nonneg (add_nonneg (abs_nonneg C) (mul_nonneg (by positivity) hP))
    (mul_nonneg (by positivity) hη)
  have h_in_weight_submodule_2 : ∀ (τ : ℂ ≃+* ℂ) w pair_element, ‖τ (poly_bounded_at w pair_element)‖ ≤ Real.exp H := by
    intro τ w pair_element
    have h_twenty_over_r_lt_a := ((hgen pair_element).2 (lw w)).2 τ (τ.toRingHom.comp (ev w.1.1 (block_extract_lower_right w.1.1)).toRingHom)
      (fun c => by simp)
    have hxb : ‖(τ.toRingHom.comp (ev w.1.1 (block_extract_lower_right w.1.1)).toRingHom) ∘ x‖ ≤ Real.exp η := by
      refine (pi_norm_le_iff_of_nonneg (Real.exp_pos η).le).mpr fun i => ?_
      simp only [Function.comp_apply, RingHom.coe_comp, AlgHom.toRingHom_eq_coe, RingHom.coe_coe,
        RingEquiv.toRingHom_eq_coe, RingEquiv.coe_toRingHom]
      rw [existence_special_eigenvector]; exact (h_eval_2 _ w.1.2 i).2 τ
    have hl : ((lw w).length : ℝ) ≤ j := by exact_mod_cast (h_log_height_7 w).le
    calc ‖τ (poly_bounded_at w pair_element)‖ ≤ Real.exp (C + k * P + (lw w).length * P) *
          ‖(τ.toRingHom.comp (ev w.1.1 (block_extract_lower_right w.1.1)).toRingHom) ∘ x‖ ^ (k + (lw w).length * d) := h_twenty_over_r_lt_a
      _ ≤ Real.exp (C + k * P + (lw w).length * P) * Real.exp η ^ (k + (lw w).length * d) := by
          gcongr
      _ = Real.exp (C + k * P + (lw w).length * P + (k + (lw w).length * d) * η) := by
          rw [← Real.exp_nat_mul, ← Real.exp_add]; push_cast; ring_nf
      _ ≤ Real.exp H := Real.exp_le_exp.mpr (by
          have := le_abs_self C
          nlinarith [mul_le_mul_of_nonneg_right hl hP,
            mul_nonneg (mul_nonneg (sub_nonneg.mpr hl) moller_character_formula) hη])
  let matrix_entrywise_analytic_analytic_matrix_implicit_function : Matrix (Fin m') (Fin norm_squared_bound) L := fun i pair_element => ⟨poly_bounded_at (ite_choice i) pair_element, h_alg_indep_basis _ _⟩
  have hint' : ∀ w pair_element, IsIntegral ℤ (⟨poly_bounded_at w pair_element, h_alg_indep_basis w pair_element⟩ : L) := fun w pair_element =>
    (isIntegral_algHom_iff ((L.val : L →+* ℂ).toIntAlgHom) Subtype.val_injective).mp (hBi w pair_element)
  have hrows : ∀ i, Height.logHeight (matrix_entrywise_analytic_analytic_matrix_implicit_function i) ≤ H * Module.finrank ℚ L := by
    intro i
    refine log_height_bound_analytic_functions_and_graded_rings L (matrix_entrywise_analytic_analytic_matrix_implicit_function i) H h_alg_indep_apply (fun pair_element => hint' _ _) fun ψ pair_element => ?_
    obtain ⟨τ, hτ⟩ := field_embedding_extension_to_complex L ψ
    rw [← hτ]; exact h_in_weight_submodule_2 τ _ _
  have hdim := hS L m' norm_squared_bound q matrix_entrywise_analytic_analytic_matrix_implicit_function H hrows h_alg_indep_apply hq
  obtain ⟨is_bounded_element_bounded_integer_matrix_constructions, hXs, dim_formula⟩ : ∃ is_bounded_element_bounded_integer_matrix_constructions : Set (Fin norm_squared_bound → L), (∀ y ∈ is_bounded_element_bounded_integer_matrix_constructions, Matrix.mulVec matrix_entrywise_analytic_analytic_matrix_implicit_function y = 0 ∧ ∀ pair_element,
      IsIntegral ℤ (y pair_element) ∧ NumberField.house (y pair_element) ≤ ((D : ℝ) + norm_squared_bound + 2) ^ c₀ * Real.exp (c₀ * Δ / D + H / q)) ∧
      norm_squared_bound ≤ (q + 1) * m' + Module.finrank L (Submodule.span L is_bounded_element_bounded_integer_matrix_constructions) := ⟨_, fun y hy => hy, hdim⟩

  have hwit : ∀ t, ∃ y ∈ is_bounded_element_bounded_integer_matrix_constructions, π (fun pair_element => ((y pair_element : L) : ℂ)) ∉ E t := by
    intro t
    by_contra hcon
    push_neg at hcon
    obtain ⟨f, h_f_property, hfE⟩ := hE t
    have hU : Submodule.span ℂ ((fun v g => ((v g : L) : ℂ)) '' is_bounded_element_bounded_integer_matrix_constructions) ≤ (E t).comap π := by
      rw [Submodule.span_le]; rintro _ ⟨y, hy, rfl⟩; exact hcon y hy
    refine submodule_not_contained_in_comap π _ (E t) ((q + 1) * ρ) f (fun i => h_covering_4 _ (h_f_property i)) hfE ?_ hU
    have h1 := finrank_span_inequality L is_bounded_element_bounded_integer_matrix_constructions
    have h2 : (q + 1) * m' ≤ (q + 1) * ρ := Nat.mul_le_mul_left _ hm'
    rw [Fintype.card_fin]
    exact dim_formula.trans (add_le_add h2 h1)
  choose opaque_satisfies_relation_at_tau specialization_transfer_preservation_polynomial_evaluation_and_n specialization_transfer using hwit
  obtain ⟨a, ha, hFE⟩ := nonmembership_linear_combination N E (fun t => π (fun pair_element => ((opaque_satisfies_relation_at_tau t pair_element : L) : ℂ))) specialization_transfer
  let cF : Fin norm_squared_bound → L := ∑ s, (a s : L) • opaque_satisfies_relation_at_tau s
  have hcF : ∀ pair_element, ((cF pair_element : L) : ℂ) = ∑ s, (a s : ℂ) * ((opaque_satisfies_relation_at_tau s pair_element : L) : ℂ) := by
    intro pair_element; simp [cF, Finset.sum_apply]
  let F := π (fun pair_element => ((cF pair_element : L) : ℂ))
  have sum_deg_log_bound : F = ∑ s, (a s : ℂ) • π (fun pair_element => ((opaque_satisfies_relation_at_tau s pair_element : L) : ℂ)) := by
    simp only [F, ← map_smul, ← map_sum]
    congr 1; funext pair_element; rw [hcF]; simp [Finset.sum_apply]
  set height_bound_condition_valuation_equivalence_asymptotics : ℝ := ((D : ℝ) + norm_squared_bound + 2) ^ c₀ * Real.exp (c₀ * Δ / D + H / q) with h_second_component_17
  have height_nonneg : 0 ≤ height_bound_condition_valuation_equivalence_asymptotics := by positivity
  have integral_over_complex : ∀ pair_element, IsIntegral ℤ ((cF pair_element : L) : ℂ) := by
    intro pair_element; rw [hcF]
    refine IsIntegral.sum _ fun s _ => IsIntegral.mul ?_ ?_
    · simpa using (isIntegral_algebraMap (R := ℤ) (A := ℂ) (x := ((a s : ℕ) : ℤ)))
    · exact (isIntegral_algHom_iff ((L.val : L →+* ℂ).toIntAlgHom) Subtype.val_injective).mpr
        ((hXs _ (specialization_transfer_preservation_polynomial_evaluation_and_n s)).2 pair_element).1
  have h_tau_norm_bound : ∀ τ : ℂ ≃+* ℂ, ∀ pair_element, ‖τ ((cF pair_element : L) : ℂ)‖ ≤ ((N : ℝ) + 1) ^ 2 * height_bound_condition_valuation_equivalence_asymptotics := by
    intro τ pair_element
    rw [hcF, map_sum]
    have hs : ∀ s, ‖τ ((a s : ℂ) * ((opaque_satisfies_relation_at_tau s pair_element : L) : ℂ))‖ ≤ N * height_bound_condition_valuation_equivalence_asymptotics := by
      intro s
      rw [map_mul, map_natCast, norm_mul, Complex.norm_natCast]
      have h1 : ‖τ ((opaque_satisfies_relation_at_tau s pair_element : L) : ℂ)‖ ≤ height_bound_condition_valuation_equivalence_asymptotics :=
        (NumberField.norm_embedding_le_house (opaque_satisfies_relation_at_tau s pair_element) (τ.toRingHom.comp (L.val : L →+* ℂ))).trans
          ((hXs _ (specialization_transfer_preservation_polynomial_evaluation_and_n s)).2 pair_element).2
      have h2 : (a s : ℝ) ≤ N := by exact_mod_cast ha s
      exact mul_le_mul h2 h1 (norm_nonneg _) (by positivity)
    calc ‖∑ s, τ ((a s : ℂ) * ((opaque_satisfies_relation_at_tau s pair_element : L) : ℂ))‖ ≤ ∑ s, ‖τ ((a s : ℂ) * ((opaque_satisfies_relation_at_tau s pair_element : L) : ℂ))‖ :=
          norm_sum_le _ _
      _ ≤ ∑ _s : Fin N, (N : ℝ) * height_bound_condition_valuation_equivalence_asymptotics := Finset.sum_le_sum fun s _ => hs s
      _ = (N : ℝ) * (N * height_bound_condition_valuation_equivalence_asymptotics) := by simp
      _ ≤ ((N : ℝ) + 1) ^ 2 * height_bound_condition_valuation_equivalence_asymptotics := by
          have hN : (0 : ℝ) ≤ N := Nat.cast_nonneg N
          nlinarith [mul_nonneg hN height_nonneg, mul_nonneg (mul_nonneg hN hN) height_nonneg]
  have cf_log_nonneg : Matrix.mulVec matrix_entrywise_analytic_analytic_matrix_implicit_function cF = 0 := by
    show matrix_entrywise_analytic_analytic_matrix_implicit_function.mulVecLin cF = 0
    simp only [cF, map_sum, map_smul]
    refine Finset.sum_eq_zero fun s _ => ?_
    rw [Matrix.mulVecLin_apply, (hXs _ (specialization_transfer_preservation_polynomial_evaluation_and_n s)).1, smul_zero]
  have hF' : ∀ l, graph_is_open x δ 𝔇 n l F = ∑ pair_element, ((cF pair_element : L) : ℂ) • graph_is_open x δ 𝔇 n l (eqv_scaling pair_element) := fun l => base_result_concludes_main_package l _
  refine ⟨F, ⟨h_covering_structure _, fun l => ⟨?_, ?_⟩⟩, ?_, ?_⟩
  · rw [hF' l]
    refine Finset.sum_induction _ (fun r => (eval2_hom_from_subring x combined_structural_conditions_analytic_coordinate_subalgebra).IsIntegralElem r)
      (fun _ _ h1 h2 => RingHom.IsIntegralElem.add _ h1 h2)
      (by simpa using (eval2_hom_from_subring x combined_structural_conditions_analytic_coordinate_subalgebra).isIntegralElem_map (x := 0)) fun pair_element _ => ?_
    have hc : ((cF pair_element : L) : ℂ) ∈ combined_structural_conditions_analytic_coordinate_subalgebra := integral_over_complex pair_element
    have : ((cF pair_element : L) : ℂ) • graph_is_open x δ 𝔇 n l (eqv_scaling pair_element) =
        eval2_hom_from_subring x combined_structural_conditions_analytic_coordinate_subalgebra (MvPolynomial.C ⟨_, hc⟩) * graph_is_open x δ 𝔇 n l (eqv_scaling pair_element) := by
      rw [Algebra.smul_def]; simp [eval2_hom_from_subring]; rfl
    rw [this]
    exact RingHom.IsIntegralElem.mul _ ((eval2_hom_from_subring x combined_structural_conditions_analytic_coordinate_subalgebra).isIntegralElem_map) ((hgen pair_element).2 l).1
  · intro τ χ hχ
    rw [hF' l, map_sum]
    have log_height_bound_2 : ∀ pair_element, ‖χ (((cF pair_element : L) : ℂ) • graph_is_open x δ 𝔇 n l (eqv_scaling pair_element))‖ ≤
        (((N : ℝ) + 1) ^ 2 * height_bound_condition_valuation_equivalence_asymptotics) * (Real.exp (C + k * P + l.length * P) * ‖χ ∘ x‖ ^ (k + l.length * d)) := by
      intro pair_element
      rw [Algebra.smul_def, map_mul, hχ, norm_mul]
      exact mul_le_mul (h_tau_norm_bound τ pair_element) (((hgen pair_element).2 l).2 τ χ hχ) (norm_nonneg _) (by positivity)
    have finrank_eq_3 := exponential_product_upper_bound c₀ e m D N norm_squared_bound k j q d C P η Δ hP hη hq cont_diff_composed
    calc ‖∑ pair_element, χ (((cF pair_element : L) : ℂ) • graph_is_open x δ 𝔇 n l (eqv_scaling pair_element))‖
        ≤ ∑ pair_element, ‖χ (((cF pair_element : L) : ℂ) • graph_is_open x δ 𝔇 n l (eqv_scaling pair_element))‖ := norm_sum_le _ _
      _ ≤ ∑ idx_sum : Fin norm_squared_bound, (((N : ℝ) + 1) ^ 2 * height_bound_condition_valuation_equivalence_asymptotics) *
            (Real.exp (C + k * P + l.length * P) * ‖χ ∘ x‖ ^ (k + l.length * d)) :=
          Finset.sum_le_sum fun pair_element _ => log_height_bound_2 pair_element
      _ = ((norm_squared_bound : ℝ) * ((N : ℝ) + 1) ^ 2 * height_bound_condition_valuation_equivalence_asymptotics * Real.exp (C + k * P)) *
            (Real.exp (l.length * P) * ‖χ ∘ x‖ ^ (k + l.length * d)) := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, Real.exp_add]; ring
      _ ≤ _ * (Real.exp (l.length * P) * ‖χ ∘ x‖ ^ (k + l.length * d)) :=
          mul_le_mul_of_nonneg_right finrank_eq_3 (by positivity)
      _ = _ := by rw [← mul_assoc, ← Real.exp_add]
  · intro b hb
    apply (j_plus_one_le_t b k j F (h_covering_structure _)).2 (h_stabilizer_15 b hb).1
    intro l hl
    let w : p_adic_condition := (⟨b, hb⟩, ⟨⟨l.length, hl⟩, l.get⟩)
    have hw : lw w = l := List.ofFn_get l
    have h0 : ∑ pair_element, poly_bounded_at w pair_element * ((cF pair_element : L) : ℂ) = 0 := by
      apply generic_point_eq _ _ w
      intro i
      have := congrArg (fun z : L => (z : ℂ)) (congrFun cf_log_nonneg i)
      simpa [Matrix.mulVec, dotProduct, matrix_entrywise_analytic_analytic_matrix_implicit_function] using this
    rw [h_linear_map, hw] at h0
    simp only [graph_is_open, map_smul, smul_eq_mul] at h0
    rw [hJt.hom b (block_extract_lower_right b) _ _ (h_bound_26 k l F (h_covering_structure _))] at h0
    have bilinear_form_add_left_pointwise_product_bilinear_shift : and_for_large_k l ≠ 0 := Finset.prod_ne_zero_iff.mpr fun i _ => Nat.factorial_ne_zero _
    have eval2_homogeneous_scaling_compatible_embedding_lifting : ((n : ℂ) ^ (2 * l.length) / (and_for_large_k l : ℂ)) ≠ 0 :=
      div_ne_zero (pow_ne_zero _ (Nat.cast_ne_zero.mpr h_open_bound.pos.1.ne')) (Nat.cast_ne_zero.mpr bilinear_form_add_left_pointwise_product_bilinear_shift)
    have exists_integer_valued_element_sharing_kernel : block_extract_lower_right b ^ (k + l.length * d) ≠ 0 := pow_ne_zero _ (h_eval_sum_ne_zero b hb)
    rcases mul_eq_zero.mp h0 with h | h
    · exact absurd h eval2_homogeneous_scaling_compatible_embedding_lifting
    rcases mul_eq_zero.mp h with h | h
    · exact absurd h exists_integer_valued_element_sharing_kernel
    exact h
  · intro t; rw [sum_deg_log_bound]; exact hFE t

end almost_complex_lattice_automorphic.analytic_functions_and_graded_rings
