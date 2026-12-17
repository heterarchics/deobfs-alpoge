module
public import Proofs.modular_invariant_axioms

@[expose] public section

namespace valuation_height_bounds_4

open diophantine_approximation_height_bounds IsDedekindDomain NumberField Real Module UpperHalfPlane Matrix
open scoped MatrixGroups

private lemma extend_number_field_to_hit_finite_set {L : Type} [Field L] [NumberField L] (ι : L →+* ℂ)
    (S : Finset ℂ) (hS : ∀ s ∈ S, IsAlgebraic ℚ s) :
    ∃ (M : Type) (_ : Field M) (_ : NumberField M) (_ : Algebra L M) (ιM : M →+* ℂ),
      ιM.comp (algebraMap L M) = ι ∧ ∀ s ∈ S, ∃ x : M, ιM x = s := by
  classical
  set P : Polynomial ℚ := ∏ s ∈ S, minpoly ℚ s with h_p_def_3
  have hP : P ≠ 0 := Finset.prod_ne_zero_iff.2 fun s hs => minpoly.ne_zero (hS s hs).isIntegral
  set q : Polynomial L := P.map (algebraMap ℚ L) with hq_def
  let : Algebra L ℂ := ι.toAlgebra
  have : NumberField q.SplittingField := NumberField.of_module_finite L q.SplittingField
  have : Algebra.IsAlgebraic L q.SplittingField := Algebra.IsAlgebraic.of_finite _ _
  let f : q.SplittingField →ₐ[L] ℂ := IsAlgClosed.lift
  refine ⟨q.SplittingField, inferInstance, inferInstance, inferInstance, f.toRingHom, ?_,
    fun s hs => ?_⟩
  · ext x
    exact f.commutes x
  · have kernel_nonzero : q.map (algebraMap L q.SplittingField) ≠ 0 :=
      Polynomial.map_ne_zero (Polynomial.map_ne_zero hP)
    obtain ⟨x, hx⟩ := (Polynomial.SplittingField.splits q).mem_range_of_isRoot kernel_nonzero (i := f.toRingHom)
      (x := s) (by
        have key : (f.toRingHom.comp (algebraMap L q.SplittingField)).comp (algebraMap ℚ L) =
            algebraMap ℚ ℂ := RingHom.ext_rat _ _
        change Polynomial.eval s (Polynomial.map f.toRingHom (Polynomial.map
          (algebraMap L q.SplittingField) (P.map (algebraMap ℚ L)))) = 0
        rw [Polynomial.map_map, Polynomial.map_map, key, Polynomial.eval_map,
          ← Polynomial.aeval_def, h_p_def_3, map_prod]
        exact Finset.prod_eq_zero hs (minpoly.aeval ℚ s))
    exact ⟨x, hx⟩

private lemma is_algebraic_j_invariant_torsion (p : ℕ) [Fact p.Prime] : IsAlgebraic ℚ (std_add_char_zmod p) := by
  refine IsAlgebraic.of_pow (Fact.out : p.Prime).pos ?_
  rw [std_add_char_zmod, ← AddChar.map_nsmul_eq_pow, nsmul_eq_mul, mul_one, ZMod.natCast_self,
    AddChar.map_zero_eq_one]
  exact isAlgebraic_one

private lemma primitive_roots_have_bounded_valuation (p : ℕ) [Fact p.Prime] :
    ∀ x ∈ cyclotomic_subring p, x ∈ algebraicClosure ℚ ℂ := by
  intro x hx
  have hζ : IsAlgebraic ℚ ((ZMod.stdAddChar (1 : ZMod p) : ℂ)) := is_algebraic_j_invariant_torsion p
  have hle : cyclotomic_subring p ≤ (algebraicClosure ℚ ℂ).toSubalgebra.toSubring := by
    rw [cyclotomic_subring, Subring.closure_le, Set.singleton_subset_iff]
    exact mem_algebraicClosure_iff.2 hζ
  exact hle hx

private lemma sl2z_mod_p_mulVec_composition {p : ℕ} (g h : SL(2, ℤ)) (v : Fin 2 → ZMod p) :
    (g.1.map ((↑) : ℤ → ZMod p)).mulVec ((h.1.map ((↑) : ℤ → ZMod p)).mulVec v) =
      ((g * h).1.map ((↑) : ℤ → ZMod p)).mulVec v := by
  rw [Matrix.mulVec_mulVec]
  congr 1
  have := (Matrix.map_mul (L := g.1) (M := h.1) (f := Int.castRingHom (ZMod p))).symm
  simpa using this

private lemma sl2z_mod_p_inverse_left {p : ℕ} (g : SL(2, ℤ)) (v : Fin 2 → ZMod p) :
    (g.1.map ((↑) : ℤ → ZMod p)).mulVec (((g⁻¹).1.map ((↑) : ℤ → ZMod p)).mulVec v) = v := by
  have h : g.1 * (g⁻¹).1 = 1 := by
    rw [Matrix.SpecialLinearGroup.coe_inv, Matrix.mul_adjugate, g.2, one_smul]
  rw [sl2z_mod_p_mulVec_composition]
  change ((g.1 * (g⁻¹).1).map ((↑) : ℤ → ZMod p)).mulVec v = v
  rw [h]
  simp

private lemma sl2z_mod_p_inverse_right {p : ℕ} (g : SL(2, ℤ)) (v : Fin 2 → ZMod p) :
    ((g⁻¹).1.map ((↑) : ℤ → ZMod p)).mulVec ((g.1.map ((↑) : ℤ → ZMod p)).mulVec v) = v := by
  have h : (g⁻¹).1 * g.1 = 1 := by
    rw [Matrix.SpecialLinearGroup.coe_inv, Matrix.adjugate_mul, g.2, one_smul]
  rw [sl2z_mod_p_mulVec_composition]
  change (((g⁻¹).1 * g.1).map ((↑) : ℤ → ZMod p)).mulVec v = v
  rw [h]
  simp

private lemma algebraicity_of_modular_transformed_value (hT : axiom_bundle_for_modular_invariant_program) (p : ℕ) [Fact p.Prime] (k : Fin 3)
    (v : Fin 2 → ZMod p) (fatou_component : v ≠ 0) (τ : ℍ) (hj : IsAlgebraic ℚ (modular_j_invariant_ratio τ)) :
    IsAlgebraic ℚ ((power_of_twelve_p k p : ℂ) * scaled_weierstrass_triple k p v τ) := by
  classical
  set E := algebraicClosure ℚ ℂ
  let ι' := {w : Fin 2 → ZMod p // w ≠ 0}
  let F : ι' → ℍ → ℂ := fun i σ => (power_of_twelve_p k p : ℂ) * scaled_weierstrass_triple k p i.1 σ
  have exp_nilpotent_intertiner := fun i : ι' => hT.beta_seq_height_bound_5 k p i.1 i.2
  choose β h_beta_in_f h_nilpotent_cond using exp_nilpotent_intertiner
  let c : ι' → ℕ → E := fun i n => ⟨β i n, primitive_roots_have_bounded_valuation p _ (h_beta_in_f i n)⟩
  have hact : ∀ (g : SL(2, ℤ)) (w : Fin 2 → ZMod p), w ≠ 0 →
      (g.1.map ((↑) : ℤ → ZMod p)).mulVec w ≠ 0 := by
    intro g w hw h0
    apply hw
    rw [← sl2z_mod_p_inverse_right g w, h0, Matrix.mulVec_zero]
  have dg_deg_bot_eq : ∀ γ : SL(2, ℤ), ∃ e : Equiv.Perm ι', ∀ i (σ : ℍ), F i (γ • σ) = F (e i) σ := by
    intro γ
    refine ⟨⟨fun i => ⟨((γ⁻¹).1.map ((↑) : ℤ → ZMod p)).mulVec i.1, hact _ _ i.2⟩,
      fun i => ⟨(γ.1.map ((↑) : ℤ → ZMod p)).mulVec i.1, hact _ _ i.2⟩, fun i => ?_,
      fun i => ?_⟩, fun i σ => ?_⟩
    · ext1
      exact sl2z_mod_p_inverse_left γ i.1
    · ext1
      exact sl2z_mod_p_inverse_right γ i.1
    · simp only [F, Equiv.coe_fn_mk]
      rw [← hT.theta_covariance k p γ (((γ⁻¹).1.map ((↑) : ℤ → ZMod p)).mulVec i.1) σ,
        sl2z_mod_p_inverse_left]
  have hsum : ∀ i (σ : ℍ), HasSum (fun n => algebraMap E ℂ (c i n) *
      Function.Periodic.qParam p σ ^ n) (Function.Periodic.qParam p σ ^ p * F i σ) :=
    fun i σ => (h_nilpotent_cond i).2 σ
  have hesymm : ∀ n, (Finset.univ.val.map fun i => F i τ).esymm n ∈ E := by
    intro n
    obtain ⟨P, -, -, hP⟩ := hT.q_expansion_val E ⊤ ι' F p p c (Fact.out : p.Prime).pos dg_deg_bot_eq
      (fun _ _ => Submodule.mem_top) hsum n
    rw [hP τ]
    have h_j_le_e : modular_j_invariant_ratio τ = algebraMap E ℂ ⟨modular_j_invariant_ratio τ, mem_algebraicClosure_iff.2 hj⟩ := rfl
    rw [h_j_le_e, Polynomial.aeval_algebraMap_apply]
    exact SetLike.coe_mem _
  set s := Finset.univ.val.map fun i => F i τ
  set Q := (s.map fun t => Polynomial.X - Polynomial.C t).prod
  have q_is_lift : Q ∈ Polynomial.lifts (algebraMap E ℂ) := by
    rw [Polynomial.lifts_iff_coeff_lifts]
    intro n
    by_cases hn : n ≤ Multiset.card s
    · rw [Multiset.prod_X_sub_C_coeff s hn]
      exact ⟨⟨(-1) ^ (Multiset.card s - n) * s.esymm (Multiset.card s - n),
        mul_mem (pow_mem (neg_mem (one_mem E)) (Multiset.card s - n)) (hesymm _)⟩, rfl⟩
    · rw [Polynomial.coeff_eq_zero_of_natDegree_lt (by
        rw [Polynomial.natDegree_multiset_prod_X_sub_C_eq_card]; omega)]
      exact ⟨0, map_zero _⟩
  obtain ⟨Q', hQ'⟩ := Polynomial.mem_lifts Q |>.1 q_is_lift
  have hy : F ⟨v, fatou_component⟩ τ ∈ Q.roots := by
    rw [Polynomial.roots_multiset_prod_X_sub_C]
    exact Multiset.mem_map_of_mem _ (Finset.mem_univ_val _)
  obtain ⟨h_log_height_nonneg_2, bounded_integral_power_and_root⟩ := Polynomial.mem_roots'.1 hy
  have halg : IsAlgebraic E (F ⟨v, fatou_component⟩ τ) := by
    refine ⟨Q', fun h => h_log_height_nonneg_2 ?_, ?_⟩
    · rw [← hQ', h, Polynomial.map_zero]
    · rw [Polynomial.aeval_def, Polynomial.eval₂_eq_eval_map, hQ']
      exact bounded_integral_power_and_root
  exact halg.restrictScalars ℚ

private lemma exists_sl2z_mapping_tau {τ₀ : ℍ} {A : Matrix (Fin 2) (Fin 2) ℤ} {l : ℕ}
    (hl : 0 < l) (det_bound_divisibility : A.det = l) (hA : perm_preserves_agreement_sets A τ₀ τ₀) :
    ∃ x ∈ factorization_triples l, ∃ g : SL(2, ℤ),
      ((g • τ₀ : ℍ) : ℂ) = (x.1 * τ₀ + x.2.1) / x.2.2 := by
  obtain ⟨-, hfix⟩ := hA
  set a := A 0 0
  set b := A 0 1
  set c := A 1 0
  set d := A 1 1
  have hdet' : a * d - b * c = l := by rw [← det_bound_divisibility, Matrix.det_fin_two]
  set degree_bound_s : ℤ := (Int.gcd a c : ℤ) with hg0
  have adjoin_algebraic_2 : degree_bound_s ≠ 0 := by
    intro h
    have h' : Int.gcd a c = 0 := by omega
    obtain ⟨ha, hc⟩ := Int.gcd_eq_zero_iff.1 h'
    rw [ha, hc] at hdet'
    simp at hdet'
    omega
  have g_at_base_pos : 0 < degree_bound_s := lt_of_le_of_ne (by positivity) (Ne.symm adjoin_algebraic_2)
  obtain ⟨α, hα⟩ : degree_bound_s ∣ a := Int.gcd_dvd_left ..
  obtain ⟨h_gamma_continuous, hγ⟩ : degree_bound_s ∣ c := Int.gcd_dvd_right ..
  set s := Int.gcdA a c
  set t' := Int.gcdB a c
  have h_bezout : degree_bound_s = a * s + c * t' := Int.gcd_eq_gcd_ab a c
  have hunit : α * s + h_gamma_continuous * t' = 1 := by
    apply mul_left_cancel₀ adjoin_algebraic_2
    linear_combination -h_bezout - s * hα - t' * hγ
  set e := α * d - b * h_gamma_continuous
  have hle : (l : ℤ) = degree_bound_s * e := by rw [← hdet', hα, hγ]; ring
  have h_exp_pos : 0 < e := by
    have : (0 : ℤ) < degree_bound_s * e := by rw [← hle]; exact_mod_cast hl
    exact pos_of_mul_pos_right this g_at_base_pos.le
  set m := s * b + t' * d
  set t := -(m / e)
  set r := m % e
  have hr : r = m + t * e := by rw [show r = m % e from rfl, Int.emod_def]; ring
  have hr0 : 0 ≤ r := Int.emod_nonneg _ h_exp_pos.ne'
  have hasFDeriv_re_of_hasDerivAt : r < e := Int.emod_lt_of_pos _ h_exp_pos
  let g : SL(2, ℤ) := ⟨!![s - t * h_gamma_continuous, t' + t * α; -h_gamma_continuous, α], by
    rw [Matrix.det_fin_two_of]; linear_combination hunit⟩
  have heN : ((e.toNat : ℕ) : ℤ) = e := Int.toNat_of_nonneg h_exp_pos.le
  have hrN : ((r.toNat : ℕ) : ℤ) = r := Int.toNat_of_nonneg hr0
  have hmul : Int.gcd a c * e.toNat = l := by
    have : ((Int.gcd a c * e.toNat : ℕ) : ℤ) = l := by
      push_cast
      rw [heN, hle]
    exact_mod_cast this
  refine ⟨(Int.gcd a c, r.toNat, e.toNat), ?_, g, ?_⟩
  · have h1 : Int.gcd a c ≤ l := Nat.le_of_dvd hl ⟨_, hmul.symm⟩
    have h2 : e.toNat ≤ l := Nat.le_of_dvd hl ⟨_, by rw [mul_comm] at hmul; exact hmul.symm⟩
    have h3 : r.toNat < e.toNat := by omega
    simp only [factorization_triples, Finset.mem_filter, Finset.mem_product, Finset.mem_range]
    exact ⟨⟨by omega, by omega, by omega⟩, hmul, h3⟩
  · rw [coe_specialLinearGroup_apply]
    have alpha_zero_outside : (a : ℂ) = degree_bound_s * α := by exact_mod_cast hα
    have gamma_vanishing : (c : ℂ) = degree_bound_s * h_gamma_continuous := by exact_mod_cast hγ
    have h_g_at_base : (degree_bound_s : ℂ) = a * s + c * t' := by exact_mod_cast h_bezout
    have h_r_ne_zero : (r : ℂ) = (s * b + t' * d : ℤ) + t * (α * d - b * h_gamma_continuous : ℤ) := by exact_mod_cast hr
    have h_unit_comb : (α : ℂ) * s + h_gamma_continuous * t' = 1 := by exact_mod_cast hunit
    have heC : ((e.toNat : ℕ) : ℂ) = (α * d - b * h_gamma_continuous : ℤ) := by
      rw [← Int.cast_natCast, heN]
    have h_finite_place : ((r.toNat : ℕ) : ℂ) = (r : ℂ) := by rw [← Int.cast_natCast, hrN]
    have g_plus_two_le_error : ((Int.gcd a c : ℕ) : ℂ) = (degree_bound_s : ℂ) := by rw [hg0, Int.cast_natCast]
    have h_fixed_point : (a : ℂ) * τ₀ + b = (c * τ₀ + d) * τ₀ := hfix
    simp only [g, algebraMap_int_eq, eq_intCast, Complex.ofReal_intCast, Matrix.of_apply,
      Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.empty_val',
      Matrix.cons_val_fin_one]
    rw [heC, h_finite_place, g_plus_two_le_error, h_r_ne_zero]
    push_cast
    have h_algebraic_identity : ((α : ℂ) * d - b * h_gamma_continuous) = (c * τ₀ + d) * (-h_gamma_continuous * τ₀ + α) := by
      linear_combination (-(h_gamma_continuous : ℂ)) * h_fixed_point + (τ₀ : ℂ) * h_gamma_continuous * alpha_zero_outside - (τ₀ : ℂ) * α * gamma_vanishing
    have h_e_eq : (e : ℂ) = α * d - b * h_gamma_continuous := by simp only [e]; push_cast; ring
    have coroot_commutes_with_other_e : (e : ℂ) ≠ 0 := by exact_mod_cast h_exp_pos.ne'
    have hden : (-(h_gamma_continuous : ℂ)) * τ₀ + α ≠ 0 := by
      intro h0
      apply coroot_commutes_with_other_e
      rw [h_e_eq, h_algebraic_identity, h0, mul_zero]
    have alpha_d_minus_b_ne_zero : ((α : ℂ) * d - b * h_gamma_continuous) ≠ 0 := by rw [← h_e_eq]; exact coroot_commutes_with_other_e
    rw [div_eq_div_iff hden alpha_d_minus_b_ne_zero]
    have h_prod_bound_2 : (degree_bound_s : ℂ) * τ₀ + ((s * b + t' * d) + t * (α * d - b * h_gamma_continuous)) =
        (c * τ₀ + d) * ((s - t * h_gamma_continuous) * τ₀ + (t' + t * α)) := by
      linear_combination (s - t * (h_gamma_continuous : ℂ)) * h_fixed_point + (τ₀ : ℂ) * h_g_at_base + t * τ₀ * h_gamma_continuous * alpha_zero_outside
        - t * τ₀ * α * gamma_vanishing
    linear_combination ((s - t * (h_gamma_continuous : ℂ)) * τ₀ + (t' + t * α)) * h_algebraic_identity - (-(h_gamma_continuous : ℂ) * τ₀ + α) * h_prod_bound_2

theorem number_field_extension_with_algebraic_points (hT : axiom_bundle_for_modular_invariant_program) {L : Type} [Field L] [NumberField L] (ι : L →+* ℂ)
    (p l : ℕ) [Fact p.Prime] (hl : l.Prime) :
    ∃ (M : Type) (_ : Field M) (_ : NumberField M) (_ : Algebra L M) (ιM : M →+* ℂ),
      ιM.comp (algebraMap L M) = ι ∧ (∃ z : M, ιM z = std_add_char_zmod p) ∧
      ∀ (τ₀ : ℍ) (A : Matrix (Fin 2) (Fin 2) ℤ), A.det = l →
        perm_preserves_agreement_sets A τ₀ τ₀ → (∃ x : M, ιM x = modular_j_invariant_ratio τ₀) ∧ ∀ (k : Fin 3) (v : Fin 2 → ZMod p), v ≠ 0 →
          ∃ x : M, ιM x = power_of_twelve_p k p * scaled_weierstrass_triple k p v τ₀ := by
  classical
  obtain ⟨F, -, h_f_exists_3, -, field_ext⟩ := hT.pocklington_condition l hl
  have hF0 : F.map (Int.castRingHom ℂ) ≠ 0 := by
    rw [Polynomial.map_ne_zero_iff (Int.castRingHom ℂ).injective_int]
    intro h
    rw [h, Polynomial.leadingCoeff_zero] at h_f_exists_3
    exact absurd h_f_exists_3 (by norm_num)
  set dual_pair_separation := (F.map (Int.castRingHom ℂ)).roots.toFinset
  have h_is_algebraic_3 : ∀ z ∈ dual_pair_separation, IsAlgebraic ℚ z := by
    intro z hz
    rw [Multiset.mem_toFinset, Polynomial.mem_roots hF0, Polynomial.IsRoot] at hz
    have morphism_evaluation_at_points : IsAlgebraic ℤ z := by
      refine ⟨F, fun h => hF0 (by rw [h, Polynomial.map_zero]), ?_⟩
      rw [Polynomial.aeval_def, Polynomial.eval₂_eq_eval_map, algebraMap_int_eq]
      exact hz
    exact morphism_evaluation_at_points.extendScalars (algebraMap ℤ ℚ).injective_int
  have hj : ∀ (τ₀ : ℍ) (A : Matrix (Fin 2) (Fin 2) ℤ), A.det = l → perm_preserves_agreement_sets A τ₀ τ₀ →
      modular_j_invariant_ratio τ₀ ∈ dual_pair_separation := by
    intro τ₀ A det_bound_divisibility hA
    obtain ⟨x₀, hx₀, g, hg⟩ := exists_sl2z_mapping_tau hl.pos det_bound_divisibility hA
    let pt : ℕ × ℕ × ℕ → ℍ := fun x => ofComplex ((x.1 * τ₀ + x.2.1) / x.2.2)
    have existence_special_eigenvector : ∀ x ∈ factorization_triples l, (pt x : ℂ) = (x.1 * τ₀ + x.2.1) / x.2.2 := by
      intro x hx
      simp only [factorization_triples, Finset.mem_filter] at hx
      have ha : 0 < x.1 := Nat.pos_of_ne_zero fun h => by
        rw [h, zero_mul] at hx; exact hl.ne_zero hx.2.1.symm
      have hd : 0 < x.2.2 := by omega
      have hasFDeriv_im_of_hasDerivAt : 0 < ((x.1 * τ₀ + x.2.1) / x.2.2 : ℂ).im := by
        rw [Complex.div_natCast_im]
        simp only [Complex.add_im, Complex.mul_im, Complex.natCast_re, Complex.natCast_im,
          zero_mul, add_zero, coe_im]
        positivity
      simp only [pt, ofComplex_apply_of_im_pos hasFDeriv_im_of_hasDerivAt]
    rw [Multiset.mem_toFinset, Polynomial.mem_roots hF0, Polynomial.IsRoot, field_ext τ₀ pt existence_special_eigenvector]
    refine Finset.prod_eq_zero hx₀ ?_
    have : pt x₀ = g • τ₀ := UpperHalfPlane.ext (by rw [existence_special_eigenvector x₀ hx₀, hg])
    rw [this, sub_eq_zero]
    exact (hT.fiber_cardinality_bound_weierstrass_curve_lattice_embedding.2 τ₀ (g • τ₀)).2 ⟨g, rfl⟩
  choose τr imag_part_lower_bound using hT.fiber_cardinality_bound_weierstrass_curve_lattice_embedding.1
  set W : Finset ℂ := ((dual_pair_separation ×ˢ (Finset.univ : Finset (Fin 3 × (Fin 2 → ZMod p)))).filter
    (fun t => t.2.2 ≠ 0)).image
      (fun t => (power_of_twelve_p t.2.1 p : ℂ) * scaled_weierstrass_triple t.2.1 p t.2.2 (τr t.1))
  have h_integral_6 : ∀ z ∈ W, IsAlgebraic ℚ z := by
    intro z hz
    obtain ⟨t, ht, rfl⟩ := Finset.mem_image.1 hz
    obtain ⟨height_eq_one_when_in_ring, algebraic_integral_closure_valuation_characterization⟩ := Finset.mem_filter.1 ht
    refine algebraicity_of_modular_transformed_value hT p t.2.1 t.2.2 algebraic_integral_closure_valuation_characterization _ ?_
    rw [imag_part_lower_bound]
    exact h_is_algebraic_3 _ (Finset.mem_product.1 height_eq_one_when_in_ring).1
  obtain ⟨M, hM, h_power_ineq_3, h_extend_scalars_2, ιM, incl_mem, hS⟩ := extend_number_field_to_hit_finite_set ι
    (insert (std_add_char_zmod p) (dual_pair_separation ∪ W)) (by
    intro z hz
    rcases Finset.mem_insert.1 hz with rfl | hz
    · exact is_algebraic_j_invariant_torsion p
    rcases Finset.mem_union.1 hz with hz | hz
    · exact h_is_algebraic_3 z hz
    · exact h_integral_6 z hz)
  refine ⟨M, hM, h_power_ineq_3, h_extend_scalars_2, ιM, incl_mem, hS _ (Finset.mem_insert_self _ _),
    fun τ₀ A det_bound_divisibility hA => ⟨hS _ (Finset.mem_insert_of_mem (Finset.mem_union_left _
    (hj τ₀ A det_bound_divisibility hA))), fun k v fatou_component => hS _ (Finset.mem_insert_of_mem
    (Finset.mem_union_right _ ?_))⟩⟩
  obtain ⟨g, hg⟩ := (hT.fiber_cardinality_bound_weierstrass_curve_lattice_embedding.2 (τr (modular_j_invariant_ratio τ₀)) τ₀).1 (imag_part_lower_bound _)
  have kernel_nonzero : ((g⁻¹).1.map ((↑) : ℤ → ZMod p)).mulVec v ≠ 0 := by
    intro h0
    apply fatou_component
    rw [← sl2z_mod_p_inverse_left g v, h0, Matrix.mulVec_zero]
  refine Finset.mem_image.2 ⟨(modular_j_invariant_ratio τ₀, k, ((g⁻¹).1.map ((↑) : ℤ → ZMod p)).mulVec v),
    Finset.mem_filter.2 ⟨Finset.mem_product.2 ⟨hj τ₀ A det_bound_divisibility hA, Finset.mem_univ _⟩, kernel_nonzero⟩, ?_⟩
  simp only
  rw [← hT.theta_covariance k p g (((g⁻¹).1.map ((↑) : ℤ → ZMod p)).mulVec v) (τr (modular_j_invariant_ratio τ₀)),
    sl2z_mod_p_inverse_left, hg]

end valuation_height_bounds_4
