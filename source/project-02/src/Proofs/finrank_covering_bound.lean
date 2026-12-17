module
public import Proofs.bounded_degree_polynomials_2
public import Proofs.embedding_height_iteration

@[expose] public section

noncomputable section
namespace valuation_height_bounds_3.derivation_height_main
open NumberField Module bounded_height_framework.V.algebraic_independence_bounding

theorem finrank_le_discriminant (F : Type) [Field F] [NumberField F] : finrank ℚ F ≤ (discr F).natAbs := by
  rcases Nat.lt_or_ge 1 (finrank ℚ F) with h | h
  · have key : ∀ n : ℕ, 2 ≤ n → (n : ℝ) ≤ 4 / 9 * (9 / 4) ^ n := by
      intro n hn
      induction n, hn using Nat.le_induction with
      | base => norm_num
      | succ n hn ih =>
        rw [pow_succ]
        have : (2 : ℝ) ≤ n := by exact_mod_cast hn
        push_cast
        nlinarith
    have hπ : (9 / 4 : ℝ) ≤ 3 * Real.pi / 4 := by have := Real.pi_gt_three; linarith
    have h1 : (finrank ℚ F : ℝ) ≤ ((|discr F| : ℤ) : ℝ) :=
      calc (finrank ℚ F : ℝ) ≤ 4 / 9 * (9 / 4) ^ finrank ℚ F := key _ h
        _ ≤ 4 / 9 * (3 * Real.pi / 4) ^ finrank ℚ F := by gcongr
        _ ≤ ((|discr F| : ℤ) : ℝ) := abs_discr_ge (K := F) h
    rw [Int.abs_eq_natAbs] at h1
    exact_mod_cast h1
  · have : 1 ≤ (discr F).natAbs := Int.natAbs_pos.2 (discr_ne_zero F)
    omega

theorem mulHeight_bound_from_logHeight {K : Type} [Field K] [NumberField K] {n : ℕ} (y : Fin n → K) {x : ℝ}
    {M c is_clearable_by_scaling : ℕ} (h_clearable_product : 1 ≤ is_clearable_by_scaling) (hx : x ≤ M) (h : Height.logHeight y ≤ x + c * (1 + Real.log is_clearable_by_scaling)) :
    Height.mulHeight y ≤ ((3 ^ M * (3 * is_clearable_by_scaling) ^ c : ℕ) : ℝ) := by
  have hpos := Height.mulHeight_pos y
  have hD : (0 : ℝ) < is_clearable_by_scaling := by exact_mod_cast h_clearable_product
  have he : Real.exp 1 ≤ 3 := by have := Real.exp_one_lt_d9; linarith
  rw [← Real.exp_log hpos, ← Height.logHeight_eq_log_mulHeight]
  calc Real.exp (Height.logHeight y) ≤ Real.exp (M * 1 + c * (1 + Real.log is_clearable_by_scaling)) :=
        Real.exp_le_exp.2 (by linarith)
    _ = Real.exp 1 ^ M * (Real.exp 1 * is_clearable_by_scaling) ^ c := by
        rw [Real.exp_add, Real.exp_nat_mul, Real.exp_nat_mul, Real.exp_add, Real.exp_log hD]
    _ ≤ 3 ^ M * (3 * is_clearable_by_scaling) ^ c := by gcongr
    _ = _ := by push_cast; ring

theorem existence_of_bounded_covering_set {Γ : ℕ → ℕ} (hΓ : good_function_structure_probabilistic_independence_bounds Γ) {k : Type} [Field k] [CharZero k] {r : ℕ} {ι ι' : Type}
    {ρ : ι → MvPolynomial (Fin (r + 1)) k} {ω : gluing_data_structure_derivation_height_main ρ} (G : ω.group_structure_data) (σ : ι' → MvPolynomial (Fin (r + 1)) k)
    {a : ℕ} (hr : r + 1 ≤ a) (F E : Type) [Field F] [Field E] [Algebra k E] [Algebra F E] (D B : ℕ) :
    ∃ s : Finset (G.pointed_stalk_hom E × AddSubgroup (G.pointed_stalk_hom E)), s.card ≤ Γ^[9] a * Γ^[9] (D + B) ^ (r + 1) ∧
      (∀ c ∈ s, ∀ b ∈ c.2, (c.1 + b).is_pull_family σ) ∧
      ∀ (H : AddSubgroup (G.pointed_stalk_hom E)) (Q : G.pointed_stalk_hom E) (F' : IntermediateField F E) (_ : NumberField F')
        (y : Fin (r + 1) → F'), G.subgroup_transfer_condition a H → Q.compatibility_condition_extension_data_boundedness (fun l => (y l : E)) → (∀ b ∈ H, (Q + b).is_pull_family σ) →
        finrank ℚ F' ≤ D → Height.mulHeight y ≤ B → (Q, H) ∈ s := by
  classical
  haveI : CharZero E := charZero_of_injective_algebraMap (algebraMap k E).injective
  obtain ⟨lattice_reindexing_linear_maps, hHs, h_bound_86⟩ := additive_subgroup_finite_generation hΓ G hr E
  obtain ⟨S, hS, s_in_sublattice⟩ := finite_set_bounded_height hΓ E D B
  let pt : (Fin (r + 1) → E) → G.pointed_stalk_hom E := fun v => if h : ∃ Q : G.pointed_stalk_hom E, Q.compatibility_condition_extension_data_boundedness v then h.choose else 0
  let complex_points_of_subalgebra := (Fintype.piFinset fun _ : Fin (r + 1) => S).image pt
  refine ⟨(complex_points_of_subalgebra ×ˢ lattice_reindexing_linear_maps).filter (fun c => ∀ b ∈ c.2, (c.1 + b).is_pull_family σ), ?_, fun c hc => (Finset.mem_filter.1 hc).2, ?_⟩
  · calc _ ≤ (complex_points_of_subalgebra ×ˢ lattice_reindexing_linear_maps).card := Finset.card_filter_le _ _
      _ = complex_points_of_subalgebra.card * lattice_reindexing_linear_maps.card := Finset.card_product _ _
      _ ≤ S.card ^ (r + 1) * Γ^[9] a := by
          gcongr
          exact Finset.card_image_le.trans (by simp)
      _ ≤ Γ^[9] a * Γ^[9] (D + B) ^ (r + 1) := by
          rw [mul_comm]
          gcongr
  · intro H Q F' _ y hH hQ hon hD hB
    refine Finset.mem_filter.2 ⟨Finset.mem_product.2 ⟨?_, h_bound_86 H hH⟩, hon⟩
    obtain ⟨o, ho⟩ : ∃ o, y o ≠ 0 := by
      by_contra h
      push_neg at h
      exact hQ.map_ne_zero_2 (funext fun l => by simp [h l])
    let v : Fin (r + 1) → E := fun l => ((y l / y o : F') : E)
    have frame_derivative_formula : Q.compatibility_condition_extension_data_boundedness v := by
      have := hQ.smul (u := ((y o : F') : E)⁻¹) (inv_ne_zero (by exact_mod_cast ho))
      convert this using 1
      funext l
      simp [v, div_eq_mul_inv, mul_comm]
    refine Finset.mem_image.2 ⟨v, Fintype.mem_piFinset.2 fun l => ?_, ?_⟩
    · have hle : Height.mulHeight₁ (y l / y o) ≤ B := by
        rw [Height.mulHeight₁_div_eq_mulHeight]
        refine le_trans ?_ hB
        have := Height.mulHeight_comp_le ![l, o] y
        convert this using 2
        funext i
        fin_cases i <;> rfl
      simpa [v] using s_in_sublattice F' (y l / y o) hD hle
    · have h : ∃ Q' : G.pointed_stalk_hom E, Q'.compatibility_condition_extension_data_boundedness v := ⟨Q, frame_derivative_formula⟩
      simp only [pt, dif_pos h]
      exact gluing_data_structure_derivation_height_main.pointed_stalk_hom.compatibility_condition_extension_data_boundedness.ext h.choose_spec frame_derivative_formula

end valuation_height_bounds_3.derivation_height_main
