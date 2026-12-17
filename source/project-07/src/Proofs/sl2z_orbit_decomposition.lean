module
public import Proofs.j_invariant_analytic_order
public import Proofs.analytic_order_modular_bound

@[expose] public section

namespace valuation_height_bounds_4

open UpperHalfPlane Matrix Real Function.Periodic
open scoped MatrixGroups Manifold

variable {p : ℕ} [Fact p.Prime] {t : ZMod p} {N₀ m₀ : ℕ} {c : cocycle_type p}
  {F : mat2_zmod_p p → mat2_zmod_p p → ℍ → ℂ} {ψ : mat2_zmod_p p}

variable {A r n : ℕ} {b : Fin r → ℍ → ℂ} {β : Fin r → ℕ → cyclotomic_subring p}
  {m : mat2_zmod_p p → Fin r → Fin r → cyclotomic_subring p} {R : mat2_zmod_p p → ℍ → ℍ → ℂ}

private theorem half_set_selection (S : Finset SL(2, ℤ)) (hS : ∀ g ∈ S, -g ∈ S) :
    ∃ H ⊆ S, 2 * H.card = S.card ∧ ∀ g ∈ H, -g ∉ H := by
  classical
  let P : SL(2, ℤ) → Prop := fun g => 0 < g.1 1 0 ∨ g.1 1 0 = 0 ∧ 0 < g.1 1 1
  have hP : ∀ g, P (-g) ↔ ¬ P g := by
    intro g
    have det_bound_divisibility := g.2
    rw [Matrix.det_fin_two] at det_bound_divisibility
    have kernel_nonzero : g.1 1 0 ≠ 0 ∨ g.1 1 1 ≠ 0 := by
      by_contra hc
      push Not at hc
      rw [hc.1, hc.2] at det_bound_divisibility
      simp at det_bound_divisibility
    simp only [P, Matrix.SpecialLinearGroup.coe_neg, Matrix.neg_apply]
    omega
  refine ⟨S.filter P, Finset.filter_subset _ _, ?_, fun g hg hng =>
    (hP g).mp (Finset.mem_filter.mp hng).2 (Finset.mem_filter.mp hg).2⟩
  have hcard : (S.filter fun g => ¬ P g).card = (S.filter P).card := by
    refine Finset.card_nbij' (fun g => -g) (fun g => -g) ?_ ?_ (fun g _ => neg_neg g)
      (fun g _ => neg_neg g)
    · intro g hg
      have hg' := Finset.mem_filter.mp (Finset.mem_coe.mp hg)
      exact Finset.mem_coe.mpr (Finset.mem_filter.mpr ⟨hS g hg'.1, (hP g).mpr hg'.2⟩)
    · intro g hg
      have hg' := Finset.mem_filter.mp (Finset.mem_coe.mp hg)
      exact Finset.mem_coe.mpr (Finset.mem_filter.mpr ⟨hS g hg'.1, fun h => (hP g).mp h hg'.2⟩)
  have hsplit := Finset.card_filter_add_card_filter_not (s := S) P
  omega

private theorem orbit_representative_finset (left_kernel_of_one_minus_eps : j_invariant_surjective_equiv) (hS : stabilizer_cardinality_formula) (τ w : ℍ) :
    ∃ G : Finset SL(2, ℤ), (∀ g ∈ G, g • τ = w ∧ -g ∉ G) ∧
      G.card = if modular_j_invariant_ratio w = modular_j_invariant_ratio τ then j_invariant_order τ else 0 := by
  classical
  split_ifs with hj
  swap
  · exact ⟨∅, by simp, rfl⟩
  obtain ⟨g₀, hg₀⟩ := (left_kernel_of_one_minus_eps.2 τ w).mp hj.symm
  have hcard : Nat.card {g : SL(2, ℤ) // g • τ = τ} = 2 * j_invariant_order τ := hS τ
  have hfin : Finite {g : SL(2, ℤ) // g • τ = τ} := by
    refine Nat.finite_of_card_ne_zero ?_
    rw [hcard]
    unfold j_invariant_order
    split_ifs <;> simp
  have h_frobenius : {g : SL(2, ℤ) | g • τ = τ}.Finite := hfin
  obtain ⟨H, h_diff_implies_strict, hH, hneg⟩ := half_set_selection h_frobenius.toFinset fun g hg => by
    rw [Set.Finite.mem_toFinset, Set.mem_ofPred_eq] at hg ⊢
    rwa [ModularGroup.SL_neg_smul]
  have h_antidiag_card_bound : h_frobenius.toFinset.card = 2 * j_invariant_order τ := by
    rw [← hcard, ← Set.ncard_eq_toFinset_card _ h_frobenius]
    rfl
  refine ⟨H.image (g₀ * ·), ?_, ?_⟩
  · intro g hg
    obtain ⟨u, hu, rfl⟩ := Finset.mem_image.mp hg
    refine ⟨?_, fun hc => ?_⟩
    · have : u • τ = τ := by simpa using h_diff_implies_strict hu
      rw [mul_smul, this, hg₀]
    · obtain ⟨v, boolean_component_weight, hvu⟩ := Finset.mem_image.mp hc
      rw [← mul_neg, mul_right_inj] at hvu
      exact hneg u hu (hvu ▸ boolean_component_weight)
  · rw [Finset.card_image_of_injective _ (mul_right_injective g₀)]
    omega

private def matrix_from_triple_valuation_height_bounds_5 (x : ℕ × ℕ × ℕ) : Matrix (Fin 2) (Fin 2) ℤ :=
  !![(x.2.2 : ℤ), -x.2.1; 0, x.1]

private theorem matrix_action_relation {τ₁ τ₂ : ℍ} {x : ℕ × ℕ × ℕ} (ha : 0 < x.1) (hd : 0 < x.2.2)
    {g : SL(2, ℤ)} (hg : g • τ₁ = ofComplex ((x.1 * (τ₂ : ℂ) + x.2.1) / x.2.2)) :
    perm_preserves_agreement_sets (matrix_from_triple_valuation_height_bounds_5 x * g.1) τ₁ τ₂ := by
  have hasFDeriv_im_of_hasDerivAt : 0 < ((x.1 * (τ₂ : ℂ) + x.2.1) / x.2.2).im := by
    have := τ₂.im_pos
    suffices 0 < (x.1 : ℝ) * τ₂.im / x.2.2 by simpa [Complex.div_natCast_im]
    positivity
  have hw := congrArg (fun z : ℍ => (z : ℂ)) hg
  simp only [ofComplex_apply_of_im_pos hasFDeriv_im_of_hasDerivAt, coe_specialLinearGroup_apply, algebraMap_int_eq,
    eq_intCast, Complex.ofReal_intCast] at hw
  have hden : (g.1 1 0 : ℂ) * τ₁ + g.1 1 1 ≠ 0 := by
    intro h0
    rw [← hw, h0, div_zero, Complex.zero_im] at hasFDeriv_im_of_hasDerivAt
    exact lt_irrefl _ hasFDeriv_im_of_hasDerivAt
  have hd' : (x.2.2 : ℂ) ≠ 0 := by exact_mod_cast hd.ne'
  rw [div_eq_div_iff hden hd'] at hw
  refine ⟨?_, ?_⟩
  · rw [Matrix.det_mul, g.2, matrix_from_triple_valuation_height_bounds_5, Matrix.det_fin_two_of, mul_one, mul_zero, sub_zero]
    positivity
  · suffices (((x.2.2 : ℂ) * g.1 0 0 - x.2.1 * g.1 1 0) * τ₁ + (x.2.2 * g.1 0 1 - x.2.1 * g.1 1 1) =
        (x.1 * g.1 1 0 * τ₁ + x.1 * g.1 1 1) * τ₂) by
      simpa [matrix_from_triple_valuation_height_bounds_5, Matrix.mul_apply, Fin.sum_univ_two, sub_eq_add_neg]
    linear_combination hw

private theorem decomposition_uniqueness_valuation_height_bounds_5 {x x' : ℕ × ℕ × ℕ} (ha : 0 < x.1) (hb : x.2.1 < x.2.2)
    (hb' : x'.2.1 < x'.2.2) {g g' : SL(2, ℤ)} (h : matrix_from_triple_valuation_height_bounds_5 x * g.1 = matrix_from_triple_valuation_height_bounds_5 x' * g'.1) :
    x = x' ∧ g = g' := by
  have hu : matrix_from_triple_valuation_height_bounds_5 x * (g * g'⁻¹).1 = matrix_from_triple_valuation_height_bounds_5 x' := by
    rw [Matrix.SpecialLinearGroup.coe_mul, ← Matrix.mul_assoc, h, Matrix.mul_assoc,
      ← Matrix.SpecialLinearGroup.coe_mul, mul_inv_cancel, Matrix.SpecialLinearGroup.coe_one,
      Matrix.mul_one]
  rw [← mul_inv_eq_one (a := g)]
  generalize g * g'⁻¹ = u at hu
  have block_matrix_product_first_entry : x.2.2 * u.1 0 0 + -(x.2.1 * u.1 1 0) = x'.2.2 := by
    simpa [matrix_from_triple_valuation_height_bounds_5, Matrix.mul_apply] using congrFun (congrFun hu 0) 0
  have h_upper_unipotent_apply : x.2.2 * u.1 0 1 + -(x.2.1 * u.1 1 1) = -x'.2.1 := by
    simpa [matrix_from_triple_valuation_height_bounds_5, Matrix.mul_apply] using congrFun (congrFun hu 0) 1
  have frame_e1_minus_e0_nonzero_frame_lambda_nonzero_and_j_invariant : u.1 1 0 = 0 := by
    simpa [matrix_from_triple_valuation_height_bounds_5, Matrix.mul_apply, ha.ne'] using congrFun (congrFun hu 1) 0
  have h_block_one : x.1 * u.1 1 1 = x'.1 := by
    simpa [matrix_from_triple_valuation_height_bounds_5, Matrix.mul_apply] using congrFun (congrFun hu 1) 1
  have det_bound_divisibility := u.2
  rw [Matrix.det_fin_two, frame_e1_minus_e0_nonzero_frame_lambda_nonzero_and_j_invariant, mul_zero, sub_zero] at det_bound_divisibility
  have ha' : (0 : ℤ) < x.1 := by exact_mod_cast ha
  have u_one_one_eq_one : u.1 1 1 = 1 := by
    have h0 : (0 : ℤ) ≤ x'.1 := by positivity
    rcases Int.eq_one_or_neg_one_of_mul_eq_one' det_bound_divisibility with h1 | h1
    · exact h1.2
    · rw [h1.2] at h_block_one
      omega
  rw [u_one_one_eq_one, mul_one] at det_bound_divisibility h_block_one h_upper_unipotent_apply
  rw [det_bound_divisibility, frame_e1_minus_e0_nonzero_frame_lambda_nonzero_and_j_invariant] at block_matrix_product_first_entry
  have u_zero_one_zero : u.1 0 1 = 0 := by
    have h1 : (x.2.1 : ℤ) < x.2.2 := by exact_mod_cast hb
    have h2 : (x'.2.1 : ℤ) < x'.2.2 := by exact_mod_cast hb'
    have h3 : (0 : ℤ) ≤ x.2.1 := by positivity
    have h4 : (0 : ℤ) ≤ x'.2.1 := by positivity
    rcases lt_trichotomy (u.1 0 1) 0 with hn | hz | hpos
    · nlinarith
    · exact hz
    · nlinarith
  rw [u_zero_one_zero] at h_upper_unipotent_apply
  refine ⟨Prod.ext (by omega) (Prod.ext (by omega) (by omega)), ?_⟩
  ext i j
  fin_cases i <;> fin_cases j <;> simp [u_one_one_eq_one, u_zero_one_zero, frame_e1_minus_e0_nonzero_frame_lambda_nonzero_and_j_invariant, det_bound_divisibility]

private theorem sl2_invariance_valuation_height_bounds_5_4 (H : poincare_series_coefficient_conditions t N₀ m₀ c F) (hψ : ψ.det = t)
    (X : Matrix (Fin 2) (Fin 2) ℤ) (g : SL(2, ℤ)) :
    modified_coefficient c (ψ * g.1.map ((↑) : ℤ → ZMod p)) (X * g.1) = modified_coefficient c ψ X := by
  classical
  have hiff : (∃ (k : ℤ) (u : SL(2, ℤ)), X * g.1 = (p * k) • u.1) ↔
      ∃ (k : ℤ) (u : SL(2, ℤ)), X = (p * k) • u.1 := by
    constructor
    · rintro ⟨k, u, hu⟩
      refine ⟨k, u * g⁻¹, ?_⟩
      rw [Matrix.SpecialLinearGroup.coe_mul, ← Matrix.smul_mul, ← hu, Matrix.mul_assoc,
        ← Matrix.SpecialLinearGroup.coe_mul, mul_inv_cancel, Matrix.SpecialLinearGroup.coe_one,
        Matrix.mul_one]
    · rintro ⟨k, u, rfl⟩
      exact ⟨k, u * g, by rw [Matrix.SpecialLinearGroup.coe_mul, Matrix.smul_mul]⟩
  obtain ⟨-, -, -, -, -, -, -, hinv, -⟩ := H.2.2 ψ hψ
  have h1 := hinv 1 (Matrix.SpecialLinearGroup.map (Int.castRingHom (ZMod p)) g) (-X.det)
    (X.map ((↑) : ℤ → ZMod p))
  simp only [Matrix.SpecialLinearGroup.coe_one, Matrix.one_mul] at h1
  have is_unit_preserved_under_ring_map : (X * g.1).map ((↑) : ℤ → ZMod p) =
      X.map ((↑) : ℤ → ZMod p) * g.1.map ((↑) : ℤ → ZMod p) :=
    Matrix.map_mul (f := Int.castRingHom (ZMod p))
  unfold modified_coefficient
  rw [Matrix.det_mul, g.2, mul_one, is_unit_preserved_under_ring_map]
  exact if_congr hiff rfl h1

private theorem sum_over_determinant_t (H : poincare_series_coefficient_conditions t N₀ m₀ c F) (x : ℕ × ℕ × ℕ)
    (g : SL(2, ℤ)) :
    ∑ ψ ∈ Finset.univ.filter (fun ψ : mat2_zmod_p p => ψ.det = t), modified_coefficient c ψ (matrix_from_triple_valuation_height_bounds_5 x * g.1) =
      determinant_sum c t !![(x.1 : ℤ), x.2.1; 0, x.2.2] := by
  have hadj : (!![(x.1 : ℤ), x.2.1; 0, x.2.2] : Matrix (Fin 2) (Fin 2) ℤ).adjugate =
      matrix_from_triple_valuation_height_bounds_5 x := by
    simp [matrix_from_triple_valuation_height_bounds_5, Matrix.adjugate_fin_two_of]
  let u : SL(2, ZMod p) := Matrix.SpecialLinearGroup.map (Int.castRingHom (ZMod p)) g
  unfold determinant_sum
  rw [hadj]
  symm
  refine Finset.sum_nbij' (fun ψ => ψ * u.1) (fun ψ => ψ * (u⁻¹).1) ?_ ?_ ?_ ?_ ?_
  · intro ψ hψ
    simpa [Matrix.det_mul, u.2] using hψ
  · intro ψ hψ
    simpa [Matrix.det_mul, (u⁻¹).2, -Matrix.SpecialLinearGroup.coe_inv] using hψ
  · intro ψ _
    rw [Matrix.mul_assoc, ← Matrix.SpecialLinearGroup.coe_mul, mul_inv_cancel,
      Matrix.SpecialLinearGroup.coe_one, Matrix.mul_one]
  · intro ψ _
    rw [Matrix.mul_assoc, ← Matrix.SpecialLinearGroup.coe_mul, inv_mul_cancel,
      Matrix.SpecialLinearGroup.coe_one, Matrix.mul_one]
  · intro ψ hψ
    exact (sl2_invariance_valuation_height_bounds_5_4 H (Finset.mem_filter.mp hψ).2 _ g).symm

private theorem nonneg_and_vanishing (H : poincare_series_coefficient_conditions t N₀ m₀ c F) (hψ : ψ.det = t)
    {X : Matrix (Fin 2) (Fin 2) ℤ} (hX : 0 < X.det) :
    0 ≤ modified_coefficient c ψ X ∧ (¬ ideal_supported_on_set ψ X → modified_coefficient c ψ X = 0) := by
  obtain ⟨-, -, -, ideal_restriction_norm_bound, -, -, hw, -⟩ := H.2.2 ψ hψ
  unfold modified_coefficient
  split_ifs
  · simp
  rcases lt_or_ge (m₀ : ℤ) X.det with hm | hm
  · simp [ideal_restriction_norm_bound _ _ (neg_lt_neg hm)]
  obtain ⟨k, hk⟩ := Int.eq_ofNat_of_zero_le hX.le
  have det_bound_divisibility : ((k : ℕ) : ZMod p) = (X.map ((↑) : ℤ → ZMod p)).det := by
    have := (Int.castRingHom (ZMod p)).map_det X
    rw [hk] at this
    simpa using this
  obtain ⟨h1, h2⟩ := hw k _ (by omega) (by omega) det_bound_divisibility
  rw [hk]
  have h0 : 0 ≤ orbital_integral_weight ψ (X.map ((↑) : ℤ → ZMod p)) k := by
    unfold orbital_integral_weight
    positivity
  have hc : 0 ≤ c ψ (-(k : ℤ)) (X.map ((↑) : ℤ → ZMod p)) := by
    have : (0 : ℝ) ≤ c ψ (-(k : ℤ)) (X.map ((↑) : ℤ → ZMod p)) := le_trans (by positivity) h1
    exact_mod_cast this
  refine ⟨hc, fun hM => le_antisymm ?_ hc⟩
  rw [ideal_supported_on_set, not_or] at hM
  have hM1 : ¬ matrix_trace_product_adjugate (X.map ((↑) : ℤ → ZMod p)) ψ = 0 := hM.1
  rw [orbital_integral_weight, ite_eq_right hM1, ite_eq_right hM.2, add_zero, mul_zero] at h2
  exact_mod_cast h2

private theorem double_sum_equality (left_kernel_of_one_minus_eps : j_invariant_surjective_equiv) (hS : stabilizer_cardinality_formula) (H : poincare_series_coefficient_conditions t N₀ m₀ c F)
    (τ₁ τ₂ : ℍ) :
    ∃ s : Finset (Matrix (Fin 2) (Fin 2) ℤ), (∀ X ∈ s, perm_preserves_agreement_sets X τ₁ τ₂ ∧ -X ∉ s) ∧
      ∑ k ∈ Finset.Icc 1 m₀, ∑ x ∈ factorization_triples k,
        (24 * determinant_sum c t !![(x.1 : ℤ), x.2.1; 0, x.2.2]).toNat *
          (if modular_j_invariant_ratio (ofComplex ((x.1 * (τ₂ : ℂ) + x.2.1) / x.2.2)) = modular_j_invariant_ratio τ₁ then j_invariant_order τ₁ else 0) =
      ∑ ψ ∈ Finset.univ.filter (fun ψ : mat2_zmod_p p => ψ.det = t),
        (24 * ∑ X ∈ s, modified_coefficient c ψ X).toNat := by
  classical
  choose G hG hcard using fun x : ℕ × ℕ × ℕ =>
    orbit_representative_finset left_kernel_of_one_minus_eps hS τ₁ (ofComplex ((x.1 * (τ₂ : ℂ) + x.2.1) / x.2.2))
  let I : Finset (Σ _ : ℕ, Σ _ : ℕ × ℕ × ℕ, SL(2, ℤ)) :=
    (Finset.Icc 1 m₀).sigma fun k => (factorization_triples k).sigma G
  let f : (Σ _ : ℕ, Σ _ : ℕ × ℕ × ℕ, SL(2, ℤ)) → Matrix (Fin 2) (Fin 2) ℤ :=
    fun i => matrix_from_triple_valuation_height_bounds_5 i.2.1 * i.2.2.1
  have hI : ∀ i ∈ I, 0 < i.2.1.1 ∧ i.2.1.2.1 < i.2.1.2.2 ∧ i.2.1.1 * i.2.1.2.2 = i.1 ∧
      i.2.2 ∈ G i.2.1 := by
    intro i hi
    simp only [I, Finset.mem_sigma, factorization_triples, Finset.mem_filter, Finset.mem_Icc] at hi
    obtain ⟨⟨hk, -⟩, ⟨-, hx, hb⟩, hg⟩ := hi
    exact ⟨Nat.pos_of_ne_zero fun h0 => by simp [h0] at hx; omega, hb, hx, hg⟩
  have h_apply_2 : ∀ i ∈ I, perm_preserves_agreement_sets (f i) τ₁ τ₂ := fun i hi =>
    matrix_action_relation (hI i hi).1 (Nat.zero_lt_of_lt (hI i hi).2.1) (hG _ _ (hI i hi).2.2.2).1
  have hinj : Set.InjOn f I := by
    rintro ⟨k, x, g⟩ hi ⟨k', x', g'⟩ hi' h
    obtain ⟨ha, hb, hk, -⟩ := hI _ hi
    obtain ⟨-, hb', hk', -⟩ := hI _ hi'
    obtain ⟨rfl, rfl⟩ := decomposition_uniqueness_valuation_height_bounds_5 ha hb hb' h
    obtain rfl : k = k' := hk.symm.trans hk'
    rfl
  refine ⟨I.image f, fun X hX => ?_, ?_⟩
  · obtain ⟨⟨k, x, g⟩, hi, rfl⟩ := Finset.mem_image.mp hX
    refine ⟨h_apply_2 _ hi, fun hc => ?_⟩
    obtain ⟨⟨k', x', g'⟩, hi', h⟩ := Finset.mem_image.mp hc
    obtain ⟨-, hb, -, hg⟩ := hI _ hi
    obtain ⟨ha', hb', -, hg'⟩ := hI _ hi'
    have h' : matrix_from_triple_valuation_height_bounds_5 x' * g'.1 = matrix_from_triple_valuation_height_bounds_5 x * (-g).1 := by
      rw [Matrix.SpecialLinearGroup.coe_neg, Matrix.mul_neg]
      exact h
    obtain ⟨rfl, rfl⟩ := decomposition_uniqueness_valuation_height_bounds_5 ha' hb' hb h'
    exact (hG _ _ hg).2 hg'
  have hpos : ∀ ψ : mat2_zmod_p p, ψ.det = t → ∀ i ∈ I, 0 ≤ modified_coefficient c ψ (f i) := fun ψ hψ i hi =>
    (nonneg_and_vanishing H hψ (h_apply_2 i hi).1).1
  apply Nat.cast_injective (R := ℤ)
  have hR : ∀ ψ ∈ Finset.univ.filter (fun ψ : mat2_zmod_p p => ψ.det = t),
      ((24 * ∑ X ∈ I.image f, modified_coefficient c ψ X).toNat : ℤ) =
        ∑ i ∈ I, 24 * modified_coefficient c ψ (f i) := by
    intro ψ hψ
    rw [Finset.sum_image hinj, Int.toNat_of_nonneg (mul_nonneg (by norm_num)
      (Finset.sum_nonneg (hpos ψ (Finset.mem_filter.mp hψ).2))), Finset.mul_sum]
  rw [Nat.cast_sum, Nat.cast_sum, Finset.sum_congr rfl hR, Finset.sum_comm, Finset.sum_sigma]
  refine Finset.sum_congr rfl fun k hk => ?_
  rw [Nat.cast_sum, Finset.sum_sigma]
  refine Finset.sum_congr rfl fun x hx => ?_
  have log_height_bound_2 : ∀ g ∈ G x, ∑ ψ ∈ Finset.univ.filter (fun ψ : mat2_zmod_p p => ψ.det = t),
      24 * modified_coefficient c ψ (f ⟨k, x, g⟩) =
        ((24 * determinant_sum c t !![(x.1 : ℤ), x.2.1; 0, x.2.2]).toNat : ℤ) := by
    intro g hg
    have hi : (⟨k, x, g⟩ : Σ _ : ℕ, Σ _ : ℕ × ℕ × ℕ, SL(2, ℤ)) ∈ I := by
      simp only [I, Finset.mem_sigma]
      exact ⟨hk, hx, hg⟩
    rw [← sum_over_determinant_t H x g, Int.toNat_of_nonneg (mul_nonneg (by norm_num)
      (Finset.sum_nonneg fun ψ hψ => hpos ψ (Finset.mem_filter.mp hψ).2 _ hi)), Finset.mul_sum]
  rw [Finset.sum_congr rfl log_height_bound_2, Finset.sum_const, hcard, nsmul_eq_mul, Nat.cast_mul, mul_comm]

theorem modular_form_approximation_structure.ne_zero_of_equiv (hF : fourier_analytic_identities) (left_kernel_of_one_minus_eps : j_invariant_surjective_equiv) (hO : j_invariant_ramification_order_valuation_height_bounds_5_2) (hS : stabilizer_cardinality_formula)
    (H : poincare_series_coefficient_conditions t N₀ m₀ c F) (ht : t ≠ 0)
    (h : modular_form_approximation_structure c m₀ N₀ t A r b β n m R) (ψ : mat2_zmod_p p) (τ₁ τ₂ : ℍ) (hψ : ψ.det = t)
    (hX : ∀ X, perm_preserves_agreement_sets X τ₁ τ₂ → ideal_supported_on_set ψ X → ∃ (k : ℤ) (g : SL(2, ℤ)), X = (p * k) • g.1) :
    R ψ τ₁ τ₂ ≠ 0 := by
  obtain ⟨s, hs, hsum⟩ := double_sum_equality left_kernel_of_one_minus_eps hS H τ₁ τ₂
  have hp0 : (p : ℂ) ≠ 0 := by exact_mod_cast (Fact.out : p.Prime).ne_zero
  have H_product_rule := analytic_order_product (Finset.univ.filter fun ψ : mat2_zmod_p p => ψ.det = t)
    (fun ψ (z : ℂ) => R ψ τ₁ (ofComplex z)) τ₂
    fun ψ hψ => h.analytic_at_R_psi (Finset.mem_filter.mp hψ).2 τ₁ τ₂
  simp only [h.prod_eq left_kernel_of_one_minus_eps H ht τ₁] at H_product_rule
  rw [analytic_order_product_j_differences hO τ₁ τ₂ (pow_ne_zero _ hp0), hsum] at H_product_rule
  have hle := bounded_order_implies_individual_bound _ _ (fun ψ => (24 * ∑ X ∈ s, modified_coefficient c ψ X).toNat)
    (Finset.mem_filter.mpr ⟨Finset.mem_univ ψ, hψ⟩)
    (fun ψ' hψ' => h.analytic_order_lower_bound_valuation_height_bounds_5_5 hF H (Finset.mem_filter.mp hψ').2 τ₁ τ₂ s hs)
    H_product_rule.ge
  have house_zero_eq_zero_house_function_and_theta_polynomials : ∑ X ∈ s, modified_coefficient c ψ X = 0 := by
    refine Finset.sum_eq_zero fun X hXs => ?_
    by_cases hM : ideal_supported_on_set ψ X
    · exact ite_eq_left (hX X (hs X hXs).1 hM)
    · exact (nonneg_and_vanishing H hψ (hs X hXs).1.1).2 hM
  simp only [house_zero_eq_zero_house_function_and_theta_polynomials, mul_zero, Int.toNat_zero, Nat.cast_zero, nonpos_iff_eq_zero] at hle
  simpa using ((h.analytic_at_R_psi hψ τ₁ τ₂).analyticOrderAt_eq_zero).mp hle

end valuation_height_bounds_4
