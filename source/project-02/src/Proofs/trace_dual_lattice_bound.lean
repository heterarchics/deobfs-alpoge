import Proofs.minkowski_house_bound_2

noncomputable section
namespace bounded_height_framework.algebraic_number_theory_minkowski
open NumberField Module

variable {F : Type} [Field F] [NumberField F]

private theorem trace_dual_implies_linear_independent {v w : Fin (finrank ℚ F) → F}
    (h : ∀ i j, Algebra.trace ℚ F (v i * w j) = if i = j then 1 else 0) :
    LinearIndependent ℚ v := by
  rw [Fintype.linearIndependent_iff]
  intro c hc j
  have := congrArg (fun x => Algebra.trace ℚ F (x * w j)) hc
  simpa [Finset.sum_mul, map_sum, smul_mul_assoc, h] using this

private theorem trace_dual_repr_formula (v : Basis (Fin (finrank ℚ F)) ℚ F)
    (w : Fin (finrank ℚ F) → F)
    (h : ∀ i j, Algebra.trace ℚ F (v i * w j) = if i = j then 1 else 0)
    (x : F) (i : Fin (finrank ℚ F)) : v.repr x i = Algebra.trace ℚ F (x * w i) := by
  have key : Algebra.trace ℚ F ((∑ j, v.repr x j • v j) * w i) = v.repr x i := by
    simp only [Finset.sum_mul, map_sum, smul_mul_assoc, map_smul, h, smul_eq_mul, mul_ite,
      mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  rw [v.sum_repr] at key
  exact key.symm

private theorem integral_trace_on_additive_closure {ι : Type} (c : ι → 𝓞 F) {S : Set F}
    (hS : ∀ x ∈ S, integral_trace_condition_algebraic_number_theory_minkowski_2 c x) {g : F} (hg : g ∈ AddSubgroup.closure S) : integral_trace_condition_algebraic_number_theory_minkowski_2 c g := by
  unfold integral_trace_condition_algebraic_number_theory_minkowski_2 at hS ⊢
  induction hg using AddSubgroup.closure_induction with
  | mem x hx => exact hS x hx
  | zero =>
    intro i
    exact ⟨0, by simp⟩
  | add x y _ _ hx hy =>
    intro i
    obtain ⟨m, hm⟩ := hx i
    obtain ⟨n, hn⟩ := hy i
    exact ⟨m + n, by rw [add_mul, map_add, hm, hn]; push_cast; ring⟩
  | neg x _ hx =>
    intro i
    obtain ⟨m, hm⟩ := hx i
    exact ⟨-m, by rw [neg_mul, map_neg, hm]; push_cast; ring⟩

private theorem valuative_in_span_implies_lattice (v : Basis (Fin (finrank ℚ F)) ℚ F)
    (w : Fin (finrank ℚ F) → 𝓞 F)
    (h : ∀ i j, Algebra.trace ℚ F (v i * (w j : F)) = if i = j then 1 else 0) {g : F}
    (hg : integral_trace_condition_algebraic_number_theory_minkowski_2 w g) : g ∈ AddSubgroup.closure (Set.range v) := by
  rw [← v.sum_repr g]
  refine AddSubgroup.sum_mem _ fun i _ => ?_
  obtain ⟨m, hm⟩ := hg i
  rw [trace_dual_repr_formula v (fun j => (w j : F)) h g i, hm, Int.cast_smul_eq_zsmul]
  exact AddSubgroup.zsmul_mem _ (AddSubgroup.subset_closure (Set.mem_range_self i)) m

private theorem trace_bound_by_house (x : F) :
    |((Algebra.trace ℚ F x : ℚ) : ℝ)| ≤ finrank ℚ F * house x := by
  classical
  have h2 : ((Algebra.trace ℚ F x : ℚ) : ℂ) = ∑ σ : F →ₐ[ℚ] ℂ, σ x := by
    rw [← trace_eq_sum_embeddings (K := ℚ) (L := F) (E := ℂ), eq_ratCast]
  calc |((Algebra.trace ℚ F x : ℚ) : ℝ)| = ‖((Algebra.trace ℚ F x : ℚ) : ℂ)‖ :=
        (Complex.norm_ratCast _).symm
    _ = ‖∑ σ : F →ₐ[ℚ] ℂ, σ x‖ := by rw [h2]
    _ ≤ ∑ σ : F →ₐ[ℚ] ℂ, ‖σ x‖ := norm_sum_le _ _
    _ ≤ ∑ _σ : F →ₐ[ℚ] ℂ, house x :=
        Finset.sum_le_sum fun σ _ => norm_embedding_le_house x σ.toRingHom
    _ = finrank ℚ F * house x := by
        rw [Finset.sum_const, Finset.card_univ, AlgHom.card, nsmul_eq_mul]

private theorem abs_discr_le_factorial_bound (b : Fin (finrank ℚ F) → 𝓞 F) (G : ℝ)
    (hb : ∀ i, house ((b i : 𝓞 F) : F) ≤ 2 * G) (hG : 0 ≤ G) :
    |((Algebra.discr ℚ (fun i => (b i : F)) : ℚ) : ℝ)| ≤
      (finrank ℚ F).factorial * (finrank ℚ F * (2 * G) ^ 2) ^ finrank ℚ F := by
  have hentry : ∀ i j, |((Algebra.traceMatrix ℚ (fun i => (b i : F))).map
      (Rat.castHom ℝ) i j)| ≤ finrank ℚ F * (2 * G) ^ 2 := by
    intro i j
    rw [Matrix.map_apply, Algebra.traceMatrix_apply, Algebra.traceForm_apply, Rat.coe_castHom]
    refine (trace_bound_by_house _).trans ?_
    gcongr
    calc house ((b i : F) * b j) ≤ house (b i : F) * house (b j : F) := house_mul_le _ _
      _ ≤ (2 * G) * (2 * G) := mul_le_mul (hb i) (hb j) (house_nonneg _) (by linarith)
      _ = (2 * G) ^ 2 := (sq _).symm
  have det_bound_divisibility := Matrix.det_le (abv := AbsoluteValue.abs) hentry
  rw [Fintype.card_fin, nsmul_eq_mul] at det_bound_divisibility
  rw [Algebra.discr_def, ← Rat.coe_castHom, RingHom.map_det]
  exact det_bound_divisibility

theorem finite_net_existence_algebraic_number_theory_minkowski_2 : finite_net_existence_algebraic_number_theory_minkowski_3 := by
  classical
  intro F _ _ b G hb
  obtain ⟨h_coeff_bound_2, b', h_matrix_identity_2, -⟩ := hb
  have hd : 0 < finrank ℚ F := finrank_pos
  have : Nonempty (Fin (finrank ℚ F)) := ⟨⟨0, hd⟩⟩
  have hG : 0 ≤ G := by
    have := h_coeff_bound_2 ⟨0, hd⟩
    linarith [house_nonneg ((b ⟨0, hd⟩ : 𝓞 F) : F)]
  have hcard : Fintype.card (Fin (finrank ℚ F)) = finrank ℚ F := Fintype.card_fin _
  have h_trace_orth : ∀ i j, Algebra.trace ℚ F ((b i : F) * b' j) = if i = j then 1 else 0 := by
    intro i j
    rw [mul_comm, h_matrix_identity_2 j i]
    simp [eq_comm]
  let tower_function_growth_tower_construction : Basis (Fin (finrank ℚ F)) ℚ F :=
    basisOfLinearIndependentOfCardEqFinrank (trace_dual_implies_linear_independent h_matrix_identity_2) hcard
  let monomial_power_basis : Basis (Fin (finrank ℚ F)) ℚ F :=
    basisOfLinearIndependentOfCardEqFinrank (trace_dual_implies_linear_independent h_trace_orth) hcard
  have h_place_height_2 : ∀ i, tower_function_growth_tower_construction i = b' i := fun i => by simp [tower_function_growth_tower_construction]
  have hbf : ⇑monomial_power_basis = fun i => (b i : F) := by ext i; simp [monomial_power_basis]
  have h_trace_orthogonality : ∀ i j, Algebra.trace ℚ F (tower_function_growth_tower_construction i * (b j : F)) = if i = j then 1 else 0 := by
    intro i j
    rw [h_place_height_2]
    exact h_matrix_identity_2 i j
  let matrix_entrywise_norm_bound_p_adic_valuation_galois_2 : Basis (Fin (finrank ℚ F)) ℚ F :=
    (integralBasis F).reindex ((integralBasis F).indexEquiv tower_function_growth_tower_construction)
  let bounded_by_m : Basis (Fin (finrank ℚ F)) ℚ F :=
    (Algebra.traceForm ℚ F).dualBasis (traceForm_nondegenerate ℚ F) matrix_entrywise_norm_bound_p_adic_valuation_galois_2
  have h_l1_norm_height : ∀ i j, Algebra.trace ℚ F (matrix_entrywise_norm_bound_p_adic_valuation_galois_2 i * bounded_by_m j) = if i = j then 1 else 0 := by
    intro i j
    have := LinearMap.BilinForm.apply_dualBasis_left (traceForm_nondegenerate ℚ F) matrix_entrywise_norm_bound_p_adic_valuation_galois_2 j i
    rw [Algebra.traceForm_apply, mul_comm] at this
    exact this
  have integral_trace_shift : ∀ j, integral_trace_condition_algebraic_number_theory_minkowski_2 (id : 𝓞 F → 𝓞 F) (bounded_by_m j) := by
    intro j y
    refine ⟨(RingOfIntegers.basis F).repr y (((integralBasis F).indexEquiv tower_function_growth_tower_construction).symm j), ?_⟩
    change Algebra.trace ℚ F (bounded_by_m j * (y : F)) = _
    rw [mul_comm, ← trace_dual_repr_formula matrix_entrywise_norm_bound_p_adic_valuation_galois_2 bounded_by_m h_l1_norm_height]
    simp [matrix_entrywise_norm_bound_p_adic_valuation_galois_2]
  set L₁ : AddSubgroup F := AddSubgroup.closure (Set.range bounded_by_m) with l1_def
  set L₂ : AddSubgroup F := AddSubgroup.closure (Set.range tower_function_growth_tower_construction) with h_l2_def
  have hmem : ∀ g, integral_trace_condition_algebraic_number_theory_minkowski_2 b g → g ∈ L₂ := fun g hg =>
    valuative_in_span_implies_lattice tower_function_growth_tower_construction b h_trace_orthogonality hg
  have opaque_X_property_from_group_data : ∀ g ∈ L₂, integral_trace_condition_algebraic_number_theory_minkowski_2 b g := fun g hg => integral_trace_on_additive_closure b (by
    rintro _ ⟨i, rfl⟩ j
    exact ⟨if i = j then 1 else 0, by rw [h_trace_orthogonality]; split_ifs <;> simp⟩) hg
  have h_integral_trace_condition : ∀ g ∈ L₁, integral_trace_condition_algebraic_number_theory_minkowski_2 (id : 𝓞 F → 𝓞 F) g := fun g hg =>
    integral_trace_on_additive_closure id (by rintro _ ⟨j, rfl⟩; exact integral_trace_shift j) hg
  have hL : L₁ ≤ L₂ := (AddSubgroup.closure_le _).2 (by
    rintro _ ⟨j, rfl⟩
    exact hmem _ fun i => integral_trace_shift j (b i))
  have hidx := AddSubgroup.relIndex_eq_abs_det L₁ L₂ hL bounded_by_m tower_function_growth_tower_construction rfl rfl
  have hA : Matrix.mulVec ((tower_function_growth_tower_construction.toMatrix bounded_by_m).map (algebraMap ℚ F)) ⇑matrix_entrywise_norm_bound_p_adic_valuation_galois_2 = fun i => (b i : F) := by
    funext i
    conv_rhs => rw [← matrix_entrywise_norm_bound_p_adic_valuation_galois_2.sum_repr (b i : F)]
    simp only [Matrix.mulVec, dotProduct, Matrix.map_apply, Basis.toMatrix_apply,
      Algebra.smul_def]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [trace_dual_repr_formula tower_function_growth_tower_construction (fun j => (b j : F)) h_trace_orthogonality, trace_dual_repr_formula matrix_entrywise_norm_bound_p_adic_valuation_galois_2 bounded_by_m h_l1_norm_height,
      mul_comm (bounded_by_m k)]
  have hdisc : Algebra.discr ℚ (fun i => (b i : F)) =
      (tower_function_growth_tower_construction.toMatrix bounded_by_m).det ^ 2 * (discr F : ℚ) := by
    rw [← hA, Algebra.discr_of_matrix_mulVec, coe_discr, Basis.coe_reindex,
      Algebra.discr_reindex]
  have kernel_nonzero : Algebra.discr ℚ (fun i => (b i : F)) ≠ 0 := by
    rw [← hbf]
    exact Algebra.discr_not_zero_of_basis ℚ monomial_power_basis
  have hD : (tower_function_growth_tower_construction.toMatrix bounded_by_m).det ≠ 0 := by
    intro h0
    rw [h0, zero_pow two_ne_zero, zero_mul] at hdisc
    exact kernel_nonzero hdisc
  have hD' : |((tower_function_growth_tower_construction.toMatrix bounded_by_m).det : ℝ)| ≤ (2 * finrank ℚ F * G) ^ finrank ℚ F := by
    have h1 : (1 : ℝ) ≤ |(discr F : ℝ)| := by
      exact_mod_cast Int.one_le_abs (discr_ne_zero F)
    have h2 := abs_discr_le_factorial_bound b G h_coeff_bound_2 hG
    rw [hdisc, Rat.cast_mul, Rat.cast_pow, Rat.cast_intCast, abs_mul, abs_pow] at h2
    have h3 : |((tower_function_growth_tower_construction.toMatrix bounded_by_m).det : ℝ)| ^ 2 ≤
        ((2 * finrank ℚ F * G) ^ finrank ℚ F) ^ 2 := by
      have hf : ((finrank ℚ F).factorial : ℝ) ≤ (finrank ℚ F : ℝ) ^ finrank ℚ F := by
        exact_mod_cast Nat.factorial_le_pow _
      calc |((tower_function_growth_tower_construction.toMatrix bounded_by_m).det : ℝ)| ^ 2
          ≤ |((tower_function_growth_tower_construction.toMatrix bounded_by_m).det : ℝ)| ^ 2 * |(discr F : ℝ)| :=
            le_mul_of_one_le_right (by positivity) h1
        _ ≤ (finrank ℚ F).factorial * (finrank ℚ F * (2 * G) ^ 2) ^ finrank ℚ F := h2
        _ ≤ (finrank ℚ F : ℝ) ^ finrank ℚ F *
              (finrank ℚ F * (2 * G) ^ 2) ^ finrank ℚ F :=
            mul_le_mul_of_nonneg_right hf (by positivity)
        _ = ((finrank ℚ F * (2 * G)) ^ finrank ℚ F) ^ 2 := by
            generalize 2 * G = a
            ring
        _ = ((2 * finrank ℚ F * G) ^ finrank ℚ F) ^ 2 := by ring_nf
    exact (sq_le_sq₀ (abs_nonneg _) (by positivity)).1 h3
  have hrel : L₁.relIndex L₂ ≠ 0 := by
    intro h0
    rw [h0, Nat.cast_zero, eq_comm, abs_eq_zero, Basis.det_apply] at hidx
    exact hD hidx
  have : Finite (↥L₂ ⧸ L₁.addSubgroupOf L₂) := Nat.finite_of_card_ne_zero hrel
  let _ : Fintype (↥L₂ ⧸ L₁.addSubgroupOf L₂) := Fintype.ofFinite _
  refine ⟨Finset.univ.image
    (fun q : ↥L₂ ⧸ L₁.addSubgroupOf L₂ => ((Quotient.out q : ↥L₂) : F)), ?_, ?_, ?_⟩
  · have h1 : (Finset.univ.image
        (fun q : ↥L₂ ⧸ L₁.addSubgroupOf L₂ => ((Quotient.out q : ↥L₂) : F))).card ≤
        L₁.relIndex L₂ :=
      Finset.card_image_le.trans (by rw [Finset.card_univ, Fintype.card_eq_nat_card]; rfl)
    have h2 : (L₁.relIndex L₂ : ℝ) = |((tower_function_growth_tower_construction.toMatrix bounded_by_m).det : ℝ)| := by
      rw [← Basis.det_apply, ← Rat.cast_abs, ← hidx, Rat.cast_natCast]
    calc _ ≤ (L₁.relIndex L₂ : ℝ) := by exact_mod_cast h1
      _ = |((tower_function_growth_tower_construction.toMatrix bounded_by_m).det : ℝ)| := h2
      _ ≤ _ := hD'
  · intro t ht
    obtain ⟨q, -, rfl⟩ := Finset.mem_image.1 ht
    exact opaque_X_property_from_group_data _ (Quotient.out q).2
  · intro g hg
    set q : ↥L₂ ⧸ L₁.addSubgroupOf L₂ := QuotientAddGroup.mk ⟨g, hmem g hg⟩
    refine ⟨((Quotient.out q : ↥L₂) : F), Finset.mem_image_of_mem _ (Finset.mem_univ q), ?_⟩
    have hq : (QuotientAddGroup.mk (Quotient.out q) : ↥L₂ ⧸ L₁.addSubgroupOf L₂) =
        QuotientAddGroup.mk ⟨g, hmem g hg⟩ := QuotientAddGroup.out_eq' q
    rw [QuotientAddGroup.eq, AddSubgroup.mem_addSubgroupOf] at hq
    apply h_integral_trace_condition
    convert hq using 1
    push_cast
    abel

end bounded_height_framework.algebraic_number_theory_minkowski
