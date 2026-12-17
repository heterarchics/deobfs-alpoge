module
public import Proofs.torsion_height_bound_3

@[expose] public section

namespace valuation_height_bounds_4.galois_torsion_height

open diophantine_approximation_height_bounds IsDedekindDomain NumberField Real Module Matrix WeierstrassCurve
open scoped MatrixGroups Classical

variable {F : Type} [Field F] [NumberField F]

omit [NumberField F] in
theorem gal_action_mul_composition_galois_torsion_height (W : WeierstrassCurve F)
    (σ τ : AlgebraicClosure F ≃ₐ[F] AlgebraicClosure F) (P : weierstrass_points_algebraic_closure W) :
    galois_action_on_weierstrass_points W (σ * τ) P = galois_action_on_weierstrass_points W σ (galois_action_on_weierstrass_points W τ P) := by
  change Affine.Point.map _ P = Affine.Point.map _ (Affine.Point.map _ P)
  rw [Affine.Point.map_map]
  rfl

omit [NumberField F] in
theorem galois_action_cubed_matrix_power (W : WeierstrassCurve F) (p : ℕ)
    (e : (Fin 2 → ZMod p) →+ weierstrass_points_algebraic_closure W) (τ : AlgebraicClosure F ≃ₐ[F] AlgebraicClosure F)
    (g : GL (Fin 2) (ZMod p)) (hg : ∀ v, galois_action_on_weierstrass_points W τ (e v) = e (g.1 *ᵥ v)) (v : Fin 2 → ZMod p) :
    galois_action_on_weierstrass_points W (τ ^ 3) (e v) = e ((g ^ 3).1 *ᵥ v) := by
  simp only [pow_succ, pow_zero, one_mul, gal_action_mul_composition_galois_torsion_height, hg, Units.val_mul, ← mulVec_mulVec]

theorem matrix_cube_entry_01 {K : Type} [Field K] (g : Matrix (Fin 2) (Fin 2) K) :
    (g ^ 3) 0 1 = g 0 1 * (g 0 0 ^ 2 + g 0 0 * g 1 1 + g 1 1 ^ 2 + g 0 1 * g 1 0) := by
  simp only [pow_succ, pow_zero, one_mul, mul_apply, Fin.sum_univ_two]
  ring

theorem matrix_cube_entry_10 {K : Type} [Field K] (g : Matrix (Fin 2) (Fin 2) K) :
    (g ^ 3) 1 0 = g 1 0 * (g 0 0 ^ 2 + g 0 0 * g 1 1 + g 1 1 ^ 2 + g 0 1 * g 1 0) := by
  simp only [pow_succ, pow_zero, one_mul, mul_apply, Fin.sum_univ_two]
  ring

theorem eigenvector_exists_when_cube_offdiag_zero {K : Type} [Field K] (ω : K) (hω : ω ^ 2 + ω + 1 = 0)
    (g : Matrix (Fin 2) (Fin 2) K) (height_zero_one_bound : (g ^ 3) 0 1 = 0) (eval_sum_result : (g ^ 3) 1 0 = 0) :
    ∃ v : Fin 2 → K, v ≠ 0 ∧ ∃ c : K, g *ᵥ v = c • v := by
  rw [matrix_cube_entry_01] at height_zero_one_bound
  rw [matrix_cube_entry_10] at eval_sum_result
  by_cases hq : g 0 0 ^ 2 + g 0 0 * g 1 1 + g 1 1 ^ 2 + g 0 1 * g 1 0 = 0
  · set c := (g 0 0 + g 1 1) * (1 + ω)
    have det_bound_divisibility : (g - c • (1 : Matrix (Fin 2) (Fin 2) K)).det = 0 := by
      rw [det_fin_two]
      simp only [Matrix.sub_apply, Matrix.smul_apply, one_apply_eq,
        one_apply_ne (by decide : (0 : Fin 2) ≠ 1), one_apply_ne (by decide : (1 : Fin 2) ≠ 0),
        smul_eq_mul, mul_one, mul_zero, sub_zero, c]
      linear_combination (-1 : K) * hq + (g 0 0 + g 1 1) ^ 2 * hω
    obtain ⟨v, boolean_component_weight, cons_le_sum_pairs⟩ := exists_mulVec_eq_zero_iff.mpr det_bound_divisibility
    refine ⟨v, boolean_component_weight, c, ?_⟩
    rw [sub_mulVec, smul_mulVec, one_mulVec, sub_eq_zero] at cons_le_sum_pairs
    exact cons_le_sum_pairs
  · have hb : g 0 1 = 0 := by
      rcases mul_eq_zero.mp height_zero_one_bound with h | h
      · exact h
      · exact absurd h hq
    have hc : g 1 0 = 0 := by
      rcases mul_eq_zero.mp eval_sum_result with h | h
      · exact h
      · exact absurd h hq
    refine ⟨![1, 0], by simp, g 0 0, ?_⟩
    ext i
    fin_cases i <;> simp [mulVec, dotProduct, Fin.sum_univ_two, hb, hc]

theorem primitive_cube_root_mod_p_exists (p : ℕ) [Fact p.Prime] (hp3 : p % 3 = 1) :
    ∃ ω : ZMod p, ω ^ 2 + ω + 1 = 0 := by
  have h3 : 3 ∣ Fintype.card (ZMod p)ˣ := by
    rw [ZMod.card_units]
    omega
  have : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  obtain ⟨u, hu⟩ := exists_prime_orderOf_dvd_card 3 h3
  refine ⟨(u : ZMod p), ?_⟩
  have h1 : (u : ZMod p) ^ 3 = 1 := by
    rw [← Units.val_pow_eq_pow_val, ← hu, pow_orderOf_eq_one, Units.val_one]
  have kernel_nonzero : (u : ZMod p) ≠ 1 := by
    intro h
    have hu1 : u = 1 := Units.ext h
    rw [hu1, orderOf_one] at hu
    norm_num at hu
  have hmul : ((u : ZMod p) - 1) * ((u : ZMod p) ^ 2 + u + 1) = 0 := by
    linear_combination h1
  rcases mul_eq_zero.mp hmul with h | h
  · exact absurd (sub_eq_zero.mp h) kernel_nonzero
  · exact h

omit [NumberField F] in
theorem galois_cubed_fixes_x_implies_offdiag_zero (W : WeierstrassCurve F) (p : ℕ) [Fact p.Prime]
    (e : (Fin 2 → ZMod p) →+ weierstrass_points_algebraic_closure W) (he : full_p_torsion_embedding W p e)
    (τ : AlgebraicClosure F ≃ₐ[F] AlgebraicClosure F) (g : GL (Fin 2) (ZMod p))
    (hg : ∀ v, galois_action_on_weierstrass_points W τ (e v) = e (g.1 *ᵥ v))
    (hx : ∀ R : weierstrass_points_algebraic_closure W, p • R = 0 → (galois_action_on_weierstrass_points W (τ ^ 3) R).xRep = R.xRep) :
    (g.1 ^ 3) 0 1 = 0 ∧ (g.1 ^ 3) 1 0 = 0 := by
  have key : ∀ v, (g ^ 3).1 *ᵥ v = v ∨ (g ^ 3).1 *ᵥ v = -v := by
    intro v
    have h_selector_def : p • e v = 0 := by
      have boolean_component_weight : p • v = 0 := by
        ext i
        simp
      rw [← map_nsmul, boolean_component_weight, map_zero]
    have hxv := hx (e v) h_selector_def
    rw [galois_action_cubed_matrix_power W p e τ g hg v, Affine.Point.xRep_eq_xRep_iff, ← map_neg] at hxv
    rcases hxv with h | h
    · exact Or.inl (he.1 h)
    · exact Or.inr (he.1 h)
  have h1 := key ![0, 1]
  have h2 := key ![1, 0]
  rw [Units.val_pow_eq_pow_val] at h1 h2
  constructor
  · rcases h1 with h | h
    · simpa [mulVec, dotProduct, Fin.sum_univ_two] using congrFun h 0
    · simpa [mulVec, dotProduct, Fin.sum_univ_two] using congrFun h 0
  · rcases h2 with h | h
    · simpa [mulVec, dotProduct, Fin.sum_univ_two] using congrFun h 1
    · simpa [mulVec, dotProduct, Fin.sum_univ_two] using congrFun h 1

def eigenvector_set {p : ℕ} (A : Matrix (Fin 2) (Fin 2) (ZMod p)) : Set (Fin 2 → ZMod p) :=
  {v | v ≠ 0 ∧ ∃ c : ZMod p, A *ᵥ v = c • v}

theorem eigenvector_set_scalar_invariant {p : ℕ} [Fact p.Prime] (A : Matrix (Fin 2) (Fin 2) (ZMod p))
    (μ : ZMod p) (hμ : μ ≠ 0) : eigenvector_set (A * scalar (Fin 2) μ) = eigenvector_set A := by
  have hA : ∀ v, (A * scalar (Fin 2) μ) *ᵥ v = μ • (A *ᵥ v) := by
    intro v
    ext i
    fin_cases i <;> simp [mulVec, dotProduct, Fin.sum_univ_two, scalar_apply, mul_apply,
      diagonal_apply] <;> ring
  ext v
  simp only [eigenvector_set, Set.mem_ofPred_eq, hA]
  constructor
  · rintro ⟨boolean_component_weight, c, h⟩
    refine ⟨boolean_component_weight, μ⁻¹ * c, ?_⟩
    calc A *ᵥ v = μ⁻¹ • (μ • (A *ᵥ v)) := by rw [smul_smul, inv_mul_cancel₀ hμ, one_smul]
      _ = (μ⁻¹ * c) • v := by rw [h, smul_smul]
  · rintro ⟨boolean_component_weight, c, h⟩
    exact ⟨boolean_component_weight, μ * c, by rw [h, smul_smul]⟩

noncomputable def choose_eigenvector {p : ℕ} (A : Matrix (Fin 2) (Fin 2) (ZMod p)) :
    Fin 2 → ZMod p :=
  if h : (eigenvector_set A).Nonempty then h.some else 0

theorem choose_eigenvector_is_eigenvector {p : ℕ} {A : Matrix (Fin 2) (Fin 2) (ZMod p)}
    (h : (eigenvector_set A).Nonempty) : choose_eigenvector A ∈ eigenvector_set A := by
  simp only [choose_eigenvector, h, ↓reduceDIte]
  exact h.some_mem

omit [NumberField F] in
theorem galois_action_on_eigenvector_is_zmultiple (W : WeierstrassCurve F) (p : ℕ) [Fact p.Prime]
    (e : (Fin 2 → ZMod p) →+ weierstrass_points_algebraic_closure W) (τ : AlgebraicClosure F ≃ₐ[F] AlgebraicClosure F)
    (g : GL (Fin 2) (ZMod p)) (hg : ∀ v, galois_action_on_weierstrass_points W τ (e v) = e (g.1 *ᵥ v))
    (v : Fin 2 → ZMod p) (c : ZMod p) (boolean_component_weight : g.1 *ᵥ v = c • v) :
    galois_action_on_weierstrass_points W τ (e v) ∈ AddSubgroup.zmultiples (e v) := by
  rw [hg, boolean_component_weight]
  have hc : c • v = c.val • v := by
    rw [← Nat.cast_smul_eq_nsmul (ZMod p), ZMod.natCast_zmod_val]
  rw [hc, map_nsmul]
  exact (AddSubgroup.zmultiples (e v)).nsmul_mem (AddSubgroup.mem_zmultiples _) _

omit [NumberField F] in
theorem torsion_point_order_p (W : WeierstrassCurve F) (p : ℕ) [Fact p.Prime]
    (e : (Fin 2 → ZMod p) →+ weierstrass_points_algebraic_closure W) (he : full_p_torsion_embedding W p e) (v : Fin 2 → ZMod p)
    (boolean_component_weight : v ≠ 0) : addOrderOf (e v) = p := by
  refine addOrderOf_eq_prime ?_ ?_
  · have h_selector_def : p • v = 0 := by
      ext i
      simp
    rw [← map_nsmul, h_selector_def, map_zero]
  · intro h
    apply boolean_component_weight
    apply he.1
    rw [h, map_zero]

omit [NumberField F] in
theorem bounded_torsion_set_for_galois_action (W : WeierstrassCurve F) (p : ℕ) [Fact p.Prime] (prime_ge_five : 5 ≤ p)
    (hp3 : p % 3 = 1) (e : (Fin 2 → ZMod p) →+ weierstrass_points_algebraic_closure W) (he : full_p_torsion_embedding W p e)
    (G : Subgroup (GL (Fin 2) (ZMod p)))
    (hG : ∀ σ, ∃ g ∈ G, ∀ v, galois_action_on_weierstrass_points W σ (e v) = e (g.1 *ᵥ v))
    (hidx : (Subgroup.center (GL (Fin 2) (ZMod p))).relIndex G ∈ ({12, 24, 60} : Finset ℕ)) :
    ∃ s : Finset (weierstrass_points_algebraic_closure W), s.card ≤ 59 ∧ (∀ T ∈ s, addOrderOf T = p) ∧
      ∀ τ : AlgebraicClosure F ≃ₐ[F] AlgebraicClosure F,
        (∀ R : weierstrass_points_algebraic_closure W, p • R = 0 → (galois_action_on_weierstrass_points W (τ ^ 3) R).xRep = R.xRep) →
        (∃ R : weierstrass_points_algebraic_closure W, p • R = 0 ∧ (galois_action_on_weierstrass_points W τ R).xRep ≠ R.xRep) →
          ∃ T ∈ s, galois_action_on_weierstrass_points W τ T ∈ AddSubgroup.zmultiples T := by
  classical
  obtain ⟨ω, hω⟩ := primitive_cube_root_mod_p_exists p hp3
  set K := (Subgroup.center (GL (Fin 2) (ZMod p))).subgroupOf G with hK
  let : Fintype (↥G ⧸ K) := Fintype.ofFinite _
  have hcard : Fintype.card (↥G ⧸ K) ≤ 60 := by
    rw [← Nat.card_eq_fintype_card]
    have hrel : Nat.card (↥G ⧸ K) = (Subgroup.center (GL (Fin 2) (ZMod p))).relIndex G := rfl
    rw [hrel]
    simp only [Finset.mem_insert, Finset.mem_singleton] at hidx
    omega
  set s0 : Finset (weierstrass_points_algebraic_closure W) :=
    ((Finset.univ.erase (1 : ↥G ⧸ K)).filter
      (fun q => (eigenvector_set ((q.out : ↥G) : GL (Fin 2) (ZMod p)).1).Nonempty)).image
      (fun q => e (choose_eigenvector ((q.out : ↥G) : GL (Fin 2) (ZMod p)).1)) with hs0
  have eigenvector_decomposition : ∀ T ∈ s0, ∃ v ∈ eigenvector_set (1 : Matrix (Fin 2) (Fin 2) (ZMod p)) , T = e v := by
    intro T hT
    rw [hs0, Finset.mem_image] at hT
    obtain ⟨q, hq, rfl⟩ := hT
    rw [Finset.mem_filter] at hq
    have hm := choose_eigenvector_is_eigenvector hq.2
    exact ⟨_, ⟨hm.1, 1, by simp⟩, rfl⟩
  set s : Finset (weierstrass_points_algebraic_closure W) := if s0.Nonempty then s0 else {e ![1, 0]} with hs
  have orthogonal_bracket_yields_scalar : ∀ T ∈ s, ∃ v ∈ eigenvector_set (1 : Matrix (Fin 2) (Fin 2) (ZMod p)), T = e v := by
    intro T hT
    rw [hs] at hT
    split_ifs at hT with h
    · exact eigenvector_decomposition T hT
    · rw [Finset.mem_singleton] at hT
      exact ⟨![1, 0], ⟨by simp, 1, by simp⟩, hT⟩
  refine ⟨s, ?_, ?_, ?_⟩
  · rw [hs]
    split_ifs
    · calc s0.card ≤ _ := Finset.card_image_le
        _ ≤ (Finset.univ.erase (1 : ↥G ⧸ K)).card := Finset.card_filter_le _ _
        _ = Fintype.card (↥G ⧸ K) - 1 := by
          rw [Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ]
        _ ≤ 59 := by omega
    · simp
  · intro T hT
    obtain ⟨v, boolean_component_weight, rfl⟩ := orthogonal_bracket_yields_scalar T hT
    exact torsion_point_order_p W p e he v boolean_component_weight.1
  · intro τ hx _
    obtain ⟨g, h_g_dominates, hg⟩ := hG τ
    obtain ⟨height_zero_one_bound, eval_sum_result⟩ := galois_cubed_fixes_x_implies_offdiag_zero W p e he τ g hg hx
    obtain ⟨v, cons_le_sum_pairs, c, hvc⟩ := eigenvector_exists_when_cube_offdiag_zero ω hω g.1 height_zero_one_bound eval_sum_result
    by_cases hz : g ∈ Subgroup.center (GL (Fin 2) (ZMod p))
    · obtain ⟨μ, hμ⟩ := Matrix.GeneralLinearGroup.mem_center_iff_val_mem_range_scalar.mp hz
      have cubic_diophantine_bound_for_helper_fn : ∀ w, g.1 *ᵥ w = μ • w := by
        intro w
        rw [← hμ]
        ext i
        fin_cases i <;> simp [mulVec, dotProduct, scalar_apply, diagonal_apply]
      have kernel_nonzero : s.Nonempty := by
        rw [hs]
        split_ifs with h
        · exact h
        · exact Finset.singleton_nonempty _
      obtain ⟨T, hT⟩ := kernel_nonzero
      obtain ⟨w, -, rfl⟩ := orthogonal_bracket_yields_scalar T hT
      exact ⟨e w, hT, galois_action_on_eigenvector_is_zmultiple W p e τ g hg w μ (cubic_diophantine_bound_for_helper_fn w)⟩
    · set g' : ↥G := ⟨g, h_g_dominates⟩
      set q : ↥G ⧸ K := (g' : ↥G ⧸ K)
      have integral_valued_implies_bounded_denominator : q ≠ 1 := by
        intro h
        apply hz
        have hmem : g' ∈ K := (QuotientGroup.eq_one_iff g').mp h
        rw [hK, Subgroup.mem_subgroupOf] at hmem
        exact hmem
      obtain ⟨z, h_witness_46⟩ := QuotientGroup.mk_out_eq_mul K g'
      have coeff_complex_height_bound : ((z : ↥G) : GL (Fin 2) (ZMod p)) ∈ Subgroup.center (GL (Fin 2) (ZMod p)) := by
        exact Subgroup.mem_subgroupOf.mp z.2
      obtain ⟨μ, hμ⟩ := Matrix.GeneralLinearGroup.mem_center_iff_val_mem_range_scalar.mp coeff_complex_height_bound
      have hμ0 : μ ≠ 0 := by
        intro h0
        apply Units.ne_zero ((z : ↥G) : GL (Fin 2) (ZMod p))
        rw [← hμ, h0, map_zero]
      have eigenvalue_lower_bound : eigenvector_set ((q.out : ↥G) : GL (Fin 2) (ZMod p)).1 = eigenvector_set g.1 := by
        rw [h_witness_46, Subgroup.coe_mul, Units.val_mul, ← hμ]
        exact eigenvector_set_scalar_invariant g.1 μ hμ0
      have kernel_nonzero : (eigenvector_set ((q.out : ↥G) : GL (Fin 2) (ZMod p)).1).Nonempty := by
        rw [eigenvalue_lower_bound]
        exact ⟨v, cons_le_sum_pairs, c, hvc⟩
      have h_in_hyp : e (choose_eigenvector ((q.out : ↥G) : GL (Fin 2) (ZMod p)).1) ∈ s0 := by
        rw [hs0, Finset.mem_image]
        exact ⟨q, Finset.mem_filter.mpr ⟨Finset.mem_erase.mpr ⟨integral_valued_implies_bounded_denominator, Finset.mem_univ _⟩, kernel_nonzero⟩, rfl⟩
      have hsn : s = s0 := by
        simp only [hs, show s0.Nonempty from ⟨_, h_in_hyp⟩, ↓reduceIte]
      have hm := choose_eigenvector_is_eigenvector kernel_nonzero
      rw [eigenvalue_lower_bound] at hm
      obtain ⟨-, c', hc'⟩ := hm
      refine ⟨_, hsn ▸ h_in_hyp, ?_⟩
      exact galois_action_on_eigenvector_is_zmultiple W p e τ g hg _ c' hc'

end valuation_height_bounds_4.galois_torsion_height
