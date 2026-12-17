module
public import Proofs.valuation_aeval_commutes

@[expose] public section

noncomputable section
namespace valuation_height_bounds_3.derivation_height_main.schanuel_main_existence_2
open NumberField MvPolynomial Module bounded_height_framework.V bounded_height_framework.V.algebraic_independence_bounding

section Values
variable {K F : Type} [Field K] [Field F] (z : pointed_stalk_hom K F)

theorem val_agrees_with_phi_height_bound_roth_theorem_2 {x : K} (h : x ∈ z.A) : z.val x = z.φ ⟨x, h⟩ := dif_pos h

theorem valuation_zero_at_zero_valuation_residue_field_approximation : z.val 0 = 0 := by
  rw [val_agrees_with_phi_height_bound_roth_theorem_2 z (zero_mem _)]; exact map_zero z.φ

theorem val_add_height_bound_valuation_framework {x y : K} (hx : x ∈ z.A) (hy : y ∈ z.A) : z.val (x + y) = z.val x + z.val y := by
  rw [val_agrees_with_phi_height_bound_roth_theorem_2 z (add_mem hx hy), val_agrees_with_phi_height_bound_roth_theorem_2 z hx, val_agrees_with_phi_height_bound_roth_theorem_2 z hy, ← map_add]; rfl

theorem valuation_val_mul {x y : K} (hx : x ∈ z.A) (hy : y ∈ z.A) : z.val (x * y) = z.val x * z.val y := by
  rw [val_agrees_with_phi_height_bound_roth_theorem_2 z (mul_mem hx hy), val_agrees_with_phi_height_bound_roth_theorem_2 z hx, val_agrees_with_phi_height_bound_roth_theorem_2 z hy, ← map_mul]; rfl

theorem val_nat (k : ℕ) : z.val (k : K) = k := by
  have hk : (⟨(k : K), natCast_mem _ k⟩ : z.A) = (k : z.A) := Subtype.ext (by simp)
  rw [val_agrees_with_phi_height_bound_roth_theorem_2 z (natCast_mem _ k), hk, map_natCast]

theorem ring_hom_preserves_one_discriminant_height_main : z.val 1 = 1 := by simpa using val_nat z 1

theorem val_sum_on_A {ι : Type} (s : Finset ι) (f : ι → K) (h : ∀ i ∈ s, f i ∈ z.A) :
    z.val (∑ i ∈ s, f i) = ∑ i ∈ s, z.val (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using valuation_zero_at_zero_valuation_residue_field_approximation z
  | insert i s hi ih =>
    rw [Finset.sum_insert hi, Finset.sum_insert hi,
      val_add_height_bound_valuation_framework z (h i (Finset.mem_insert_self _ _)) (sum_mem fun t ht => h t (Finset.mem_insert_of_mem ht)),
      ih fun t ht => h t (Finset.mem_insert_of_mem ht)]

theorem val_preserves_finite_product {ι : Type} (s : Finset ι) (f : ι → K) (h : ∀ i ∈ s, f i ∈ z.A) :
    z.val (∏ i ∈ s, f i) = ∏ i ∈ s, z.val (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using ring_hom_preserves_one_discriminant_height_main z
  | insert i s hi ih =>
    rw [Finset.prod_insert hi, Finset.prod_insert hi,
      valuation_val_mul z (h i (Finset.mem_insert_self _ _)) (prod_mem fun t ht => h t (Finset.mem_insert_of_mem ht)),
      ih fun t ht => h t (Finset.mem_insert_of_mem ht)]

theorem ring_hom_preserves_pow_discriminant_height_main {x : K} (hx : x ∈ z.A) (k : ℕ) : z.val (x ^ k) = z.val x ^ k := by
  simpa using val_preserves_finite_product z (Finset.univ : Finset (Fin k)) (fun _ => x) fun _ _ => hx

theorem val_inv_nat [CharZero F] (k : ℕ) (hk : 0 < k) (h : (k : K)⁻¹ ∈ z.A) : z.val ((k : K)⁻¹) = (k : F)⁻¹ := by
  have hK : (k : K) ≠ 0 := by
    intro h0
    have := congrArg z.val h0
    rw [val_nat, valuation_zero_at_zero_valuation_residue_field_approximation] at this
    exact (Nat.cast_ne_zero.2 hk.ne') this
  have h1 := valuation_val_mul z (natCast_mem _ k) h
  rw [mul_inv_cancel₀ hK, ring_hom_preserves_one_discriminant_height_main, val_nat] at h1
  exact (eq_inv_of_mul_eq_one_right h1.symm)

end Values

theorem bounded_linear_combination_bound_schanuel_main_existence {F : Type} [Field F] [NumberField F] (w : FinitePlace F) {Θ ι : Type} [Fintype Θ]
    [Nonempty Θ] (f : ι → F) (a : ι → Θ → F) (L : Θ → F) (B : ℝ) (hB : 0 ≤ B) (ha : ∀ s θ, w (a s θ) ≤ B)
    (hf : ∀ s, f s = ∑ θ, a s θ * L θ) : ∃ θ, ∀ s, w (f s) ≤ B * w (L θ) := by
  obtain ⟨lattice_height_bound_2, -, hθ₀⟩ := Finset.exists_max_image Finset.univ (fun θ => w (L θ)) Finset.univ_nonempty
  refine ⟨lattice_height_bound_2, fun s => ?_⟩
  rw [hf s]
  refine number_theoretic_property_implies_schwarz_lemma.finite_place_sum_le_bound w _ _ (mul_nonneg hB (apply_nonneg w _)) fun θ _ => ?_
  rw [map_mul]
  exact mul_le_mul (ha s θ) (hθ₀ θ (Finset.mem_univ _)) (apply_nonneg w _) hB

variable (S : number_field_setup) {C : Type} [Field C] [CharZero C] [Algebra S.k C] [Algebra S.E C] [IsScalarTower S.k S.E C]
  {N p : ℕ} (θ : S.k) (lam : Fin p × Fin S.ω.g → S.E) (y : Fin N × Fin (S.r + 1) → C)

open Classical in
theorem elem_in_val_set_eps (hθ : IntermediateField.adjoin ℚ {θ} = ⊤) (n : Fin N → ℕ) {d : ℕ}
    (shift_deriv : Basis (Fin d) (gen (combined_field_map θ lam y)) (Derivation ℚ (gen (combined_field_map θ lam y)) (gen (combined_field_map θ lam y))))
    (j : Fin N) (b l : Fin (S.r + 1)) (ε : Fin 2) : var_inr S θ lam y j b l ε ∈ specialization_set S θ lam y hθ n shift_deriv := by
  simp only [specialization_set, ratio_map, Finset.mem_union]
  exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Finset.mem_image.2 ⟨(j, b, l, ε), Finset.mem_univ _, rfl⟩)))))

open Classical in
theorem elem_in_val_set_indexed (hθ : IntermediateField.adjoin ℚ {θ} = ⊤) (n : Fin N → ℕ) {d : ℕ}
    (shift_deriv : Basis (Fin d) (gen (combined_field_map θ lam y)) (Derivation ℚ (gen (combined_field_map θ lam y)) (gen (combined_field_map θ lam y))))
    (j : Fin N) (b : Fin (S.r + 1)) (i : Fin p) (l : Fin (S.r + 1)) :
    generated_ring_element_from_sum S θ lam y hθ j b i l ∈ specialization_set S θ lam y hθ n shift_deriv := by
  simp only [specialization_set, Finset.mem_union]
  exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr (Finset.mem_image.2 ⟨(j, b, i, l), Finset.mem_univ _, rfl⟩)))))

open Classical in
theorem inverse_in_val_set (hθ : IntermediateField.adjoin ℚ {θ} = ⊤) (n : Fin N → ℕ) {d : ℕ}
    (shift_deriv : Basis (Fin d) (gen (combined_field_map θ lam y)) (Derivation ℚ (gen (combined_field_map θ lam y)) (gen (combined_field_map θ lam y))))
    (j : Fin N) : ((n j : gen (combined_field_map θ lam y)))⁻¹ ∈ specialization_set S θ lam y hθ n shift_deriv := by
  simp only [specialization_set, Finset.mem_union]
  exact Or.inl (Or.inl (Or.inl (Or.inr (Finset.mem_image.2 ⟨j, Finset.mem_univ _, rfl⟩))))

open Classical in
theorem beta_in_frames_and_target_set (hθ : IntermediateField.adjoin ℚ {θ} = ⊤) (n : Fin N → ℕ) {d : ℕ}
    (shift_deriv : Basis (Fin d) (gen (combined_field_map θ lam y)) (Derivation ℚ (gen (combined_field_map θ lam y)) (gen (combined_field_map θ lam y))))
    (β : Fin d → gen (combined_field_map θ lam y)) (hβ : ∀ i, β i ∈ ratio_map S θ lam y)
    (h0 : determinant_via_basis S θ lam y shift_deriv β ≠ 0) : β ∈ frames S θ lam y shift_deriv ∧
      determinant_via_basis S θ lam y shift_deriv β ∈ specialization_set S θ lam y hθ n shift_deriv := by
  have hF : β ∈ frames S θ lam y shift_deriv := Finset.mem_filter.2 ⟨Fintype.mem_piFinset.2 hβ, h0⟩
  refine ⟨hF, ?_⟩
  simp only [specialization_set, Finset.mem_union]
  exact Or.inr (Finset.mem_image.2 ⟨β, hF, rfl⟩)

theorem val_formula (hθ : IntermediateField.adjoin ℚ {θ} = ⊤) (n : Fin N → ℕ) {d : ℕ}
    (shift_deriv : Basis (Fin d) (gen (combined_field_map θ lam y)) (Derivation ℚ (gen (combined_field_map θ lam y)) (gen (combined_field_map θ lam y))))
    {F : Type} [Field F] (z : pointed_stalk_hom (gen (combined_field_map θ lam y)) F) (hA : ∀ t ∈ specialization_set S θ lam y hθ n shift_deriv, t ∈ z.A)
    (hx : ∀ b, pad_with_one (combined_field_map θ lam y) b ∈ z.A) (j : Fin N) (b l : Fin (S.r + 1)) (ε : Fin 2)
    (hb : z.val (evaluation_2 S θ lam y j b) ≠ 0) :
    z.val (var_inr S θ lam y j b l ε) =
      z.val (evaluation_2 S θ lam y j l) / z.val (evaluation_2 S θ lam y j b) + ((ε : ℕ) : F) := by
  have h_witness_85 := hA _ (elem_in_val_set_eps S θ lam y hθ n shift_deriv j b l ε)
  have intertwining_structured_decomposition_partition_3 := generator_membership_in_admissible_set S θ lam y z hx j l
  have hpb := generator_membership_in_admissible_set S θ lam y z hx j b
  have hyb : evaluation_2 S θ lam y j b ≠ 0 := fun h0 => hb (by rw [h0, valuation_zero_at_zero_valuation_residue_field_approximation])
  have hq : var_inr S θ lam y j b l ε - ((ε : ℕ) : gen (combined_field_map θ lam y)) ∈ z.A := sub_mem h_witness_85 (natCast_mem _ _)
  have hK : (var_inr S θ lam y j b l ε - ((ε : ℕ) : gen (combined_field_map θ lam y))) * evaluation_2 S θ lam y j b =
      evaluation_2 S θ lam y j l := by
    simp [var_inr, div_mul_cancel₀ _ hyb]
  have h1 := valuation_val_mul z hq hpb
  rw [hK] at h1
  have h2 : z.val (var_inr S θ lam y j b l ε) =
      z.val (var_inr S θ lam y j b l ε - ((ε : ℕ) : gen (combined_field_map θ lam y))) + ((ε : ℕ) : F) := by
    rw [← val_nat z (K := gen (combined_field_map θ lam y)) (ε : ℕ), ← val_add_height_bound_valuation_framework z hq (natCast_mem _ _), sub_add_cancel]
  rw [h2, h1, mul_div_cancel_right₀ _ hb]

open Classical in
theorem valuation_sum_expansion_schanuel_main_existence (hθ : IntermediateField.adjoin ℚ {θ} = ⊤) (n : Fin N → ℕ) (o : Fin N → Fin (S.r + 1))
    (w : Derivation S.E C C → Fin p → C)
    (hy : ∀ j, 0 < n j ∧ S.ω.base_point_condition (o j) (fun l => y (j, l)) ∧ ∀ (D : Derivation S.E C C) i,
      ∑ b, lam (i, b) • S.ω.gen_element_of_index_schanuel_main_existence b (o j) (fun l => y (j, l)) D = n j • w D i)
    (j₀ : Fin N) {d : ℕ}
    (shift_deriv : Basis (Fin d) (gen (combined_field_map θ lam y)) (Derivation ℚ (gen (combined_field_map θ lam y)) (gen (combined_field_map θ lam y))))
    (J : Fin d → Fin p) {F : Type} [Field F] [CharZero F] (z : pointed_stalk_hom (gen (combined_field_map θ lam y)) F)
    (hA : ∀ t ∈ specialization_set S θ lam y hθ n shift_deriv, t ∈ z.A) (j : Fin N) (b : Fin (S.r + 1))
    (hb : z.val (evaluation_2 S θ lam y j b) ≠ 0) (ε : Fin (S.r + 1) → Fin 2) (hε0 : ∀ l ∈ S.ω.Λ b, ε l = 0)
    (hε : ∀ l ∉ S.ω.Λ b, z.val (var_inr S θ lam y j b l (ε l)) ≠ 0) :
    z.val (reindexed_matrix_det S θ lam y hθ n o j₀ shift_deriv J) = ∑ τ : Fin d → Fin (S.r + 1),
      ((n j : F)⁻¹ ^ d * ∏ i, z.val (generated_ring_element_from_sum S θ lam y hθ j b (J i) (τ i)) *
        (if τ i ∈ S.ω.Λ b then 1 else z.val (var_inr S θ lam y j b (τ i) (ε (τ i))))) *
        z.val (determinant_via_basis S θ lam y shift_deriv fun i => var_inr S θ lam y j b (τ i) (ε (τ i))) := by
  have hyb : y (j, b) ≠ 0 := fun h0 => hb (by
    rw [show evaluation_2 S θ lam y j b = 0 from Subtype.ext h0, valuation_zero_at_zero_valuation_residue_field_approximation])
  have lebesgue_cover : ∀ l ∉ S.ω.Λ b, var_inr S θ lam y j b l (ε l) ≠ 0 := fun l hl h0 => hε l hl (by rw [h0, valuation_zero_at_zero_valuation_residue_field_approximation])
  rw [main_expansion_formula S θ lam y hθ n o w hy j₀ shift_deriv J j b hyb ε hε0 lebesgue_cover]
  have hc : ∀ i l, generated_ring_element_from_sum S θ lam y hθ j b i l ∈ z.A := fun i l =>
    hA _ (elem_in_val_set_indexed S θ lam y hθ n shift_deriv j b i l)
  have hg : ∀ l, (if l ∈ S.ω.Λ b then 1 else var_inr S θ lam y j b l (ε l)) ∈ z.A := by
    intro l
    split_ifs
    · exact one_mem _
    · exact hA _ (elem_in_val_set_eps S θ lam y hθ n shift_deriv j b l (ε l))
  have coeff_eval_eq : ∀ l, z.val (if l ∈ S.ω.Λ b then 1 else var_inr S θ lam y j b l (ε l)) =
      if l ∈ S.ω.Λ b then 1 else z.val (var_inr S θ lam y j b l (ε l)) := by
    intro l
    split_ifs
    · exact ring_hom_preserves_one_discriminant_height_main z
    · rfl
  have hlj : ∀ τ : Fin d → Fin (S.r + 1),
      determinant_via_basis S θ lam y shift_deriv (fun i => var_inr S θ lam y j b (τ i) (ε (τ i))) ∈ z.A := by
    intro τ
    by_cases h0 : determinant_via_basis S θ lam y shift_deriv (fun i => var_inr S θ lam y j b (τ i) (ε (τ i))) = 0
    · rw [h0]; exact zero_mem _
    · exact hA _ (beta_in_frames_and_target_set S θ lam y hθ n shift_deriv _
        (fun i => Finset.mem_image.2 ⟨(j, b, τ i, ε (τ i)), Finset.mem_univ _, rfl⟩) h0).2
  have hinv := hA _ (inverse_in_val_set S θ lam y hθ n shift_deriv j)
  have hp : ∀ τ : Fin d → Fin (S.r + 1), ∏ i, generated_ring_element_from_sum S θ lam y hθ j b (J i) (τ i) *
      (if τ i ∈ S.ω.Λ b then 1 else var_inr S θ lam y j b (τ i) (ε (τ i))) ∈ z.A := fun τ =>
    prod_mem fun i _ => mul_mem (hc _ _) (hg _)
  have log_height_bound : ∀ τ : Fin d → Fin (S.r + 1), (∏ i, generated_ring_element_from_sum S θ lam y hθ j b (J i) (τ i) *
      (if τ i ∈ S.ω.Λ b then 1 else var_inr S θ lam y j b (τ i) (ε (τ i)))) *
      determinant_via_basis S θ lam y shift_deriv (fun i => var_inr S θ lam y j b (τ i) (ε (τ i))) ∈ z.A := fun τ =>
    mul_mem (hp τ) (hlj τ)
  rw [valuation_val_mul z (pow_mem hinv _) (sum_mem fun τ _ => log_height_bound τ), ring_hom_preserves_pow_discriminant_height_main z hinv,
    val_inv_nat z _ (hy j).1 hinv, val_sum_on_A z _ _ fun τ _ => log_height_bound τ, Finset.mul_sum]
  refine Finset.sum_congr rfl fun τ _ => ?_
  rw [valuation_val_mul z (hp τ) (hlj τ), val_preserves_finite_product z _ _ fun i _ => mul_mem (hc _ _) (hg _)]
  rw [Finset.prod_congr rfl fun i _ => by rw [valuation_val_mul z (hc _ _) (hg _), coeff_eval_eq]]
  ring

end valuation_height_bounds_3.derivation_height_main.schanuel_main_existence_2
