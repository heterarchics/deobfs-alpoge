import Proofs.linear_independence_preservation
import Proofs.valuation_ring_compat

namespace number_field_discriminant_height_bounds.valuative_field_extensions

open Polynomial Module IntermediateField

variable {Ω Ω' : Type} [Field Ω] [Field Ω'] {P : Subfield Ω} {P' : Subfield Ω'}
  {O : ValuationSubring P} {O' : ValuationSubring P'}

theorem valuation_compatible_data.is_scalar_tower_map (S : valuation_compatible_data O O') {ι κ : Type} {b : ι → S.A} (hb : LinearIndependent S.k b)
    {c : κ → Ω} (hc : LinearIndependent S.K c) :
    LinearIndependent P fun x : ι × κ => S.a (b x.1) * c x.2 :=
  linearIndependent_smul (b := fun i => (⟨S.a (b i), S.mem_K _⟩ : S.K))
    (LinearIndependent.of_comp S.K.val.toLinearMap (S.disjoint_spans_preserved _ _ hb)) hc

theorem basis_image_in_extension (S : valuation_compatible_data O O') {T κ : Type} [CommRing T] [Algebra S.A T] [Countable κ]
    (c : Basis κ S.A T) {τ : T →+* Ω} {τ' : T →+* Ω'}
    (h : ∀ y, τ (algebraMap S.A T y) = S.a y) (h' : ∀ y, τ' (algebraMap S.A T y) = S.a' y)
    (hc : LinearIndependent S.K fun i => τ (c i))
    (hc' : LinearIndependent S.symm.K fun i => τ' (c i)) (t : T) :
    ∃ S₁ φ, Le S S₁ φ ∧ τ t ∈ Set.range S₁.a := by
  let _ : Algebra S.k T := ((algebraMap S.A T).comp (algebraMap S.k S.A)).toAlgebra
  have : IsScalarTower S.k S.A T := IsScalarTower.of_algebraMap_eq fun _ => rfl
  let b := Basis.ofVectorSpace S.k S.A
  obtain ⟨S₁, ψ, h1, h2, -⟩ := exists_valuation_compatible_data S.mat (τ := τ) (τ' := τ')
    (fun c => (h _).trans (S.comm c)) (fun c => (h' _).trans (S.comm' c)) (b.smulTower c)
    (by simpa only [Basis.smulTower_apply, Algebra.smul_def, map_mul, h] using!
      S.is_scalar_tower_map b.linearIndependent hc)
    (by simpa only [Basis.smulTower_apply, Algebra.smul_def, map_mul, h'] using!
      S.symm.is_scalar_tower_map b.linearIndependent hc')
  exact ⟨S₁, ψ.comp (algebraMap S.A T), ⟨fun y => (h1 _).trans (h y), fun y => (h2 _).trans (h' y)⟩,
    ψ t, h1 t⟩

theorem transcendental_powers_independent {K : Type} [Field K] [Algebra K Ω] {x : Ω} (hx : Transcendental K x) :
    LinearIndependent K fun i : ℕ => x ^ i := by
  exact linear_independent_congr_valuative_field_extensions ((basisMonomials K).linearIndependent.map' (aeval x).toLinearMap
    (LinearMap.ker_eq_bot.2 (transcendental_iff_injective.1 hx))) fun i => by simp

theorem transcendental_element_in_extension (S : valuation_compatible_data O O') {x : Ω} (hx : Transcendental S.K x) {x' : Ω'}
    (hx' : Transcendental S.symm.K x') : ∃ S₁ φ, Le S S₁ φ ∧ x ∈ Set.range S₁.a := by
  simpa using basis_image_in_extension S (basisMonomials S.A) (τ := eval₂RingHom S.a x)
    (τ' := eval₂RingHom S.a' x') (by simp) (by simp) (by simpa using transcendental_powers_independent hx)
    (by simpa using transcendental_powers_independent hx') X

theorem valuation_compatible_data.intermediate_bound (S : valuation_compatible_data O O') {x : Ω} (hx : IsIntegral S.K x) {g g' : S.A[X]}
    (h : (g * g').map S.a = (minpoly S.K x).map (algebraMap S.K Ω)) (h0 : g.natDegree ≠ 0) :
    g'.natDegree = 0 := by
  let a : S.A →+* S.K := S.a.codRestrict S.K S.mem_K
  have h1 : minpoly S.K x = g.map a * g'.map a :=
    map_injective _ (algebraMap S.K Ω).injective (by
      rw [← h, ← Polynomial.map_mul, Polynomial.map_map]; rfl)
  rcases (minpoly.irreducible hx).isUnit_or_isUnit h1 with h2 | h2
  · exact absurd ((natDegree_map a).symm.trans (natDegree_eq_zero_of_isUnit h2)) h0
  · exact (natDegree_map a).symm.trans (natDegree_eq_zero_of_isUnit h2)

variable {p : ℕ} [Fact p.Prime] (h : henselian_valuation_ring p O) (h' : henselian_valuation_ring p O') (hr : tarski_check_condition O) (hr' : tarski_check_condition O')
include h h' hr hr'

theorem integral_element_in_extension_alg_closed [IsAlgClosed Ω'] (S₀ : valuation_compatible_data O O') {x : Ω} (hx : IsIntegral S₀.K x) :
    ∃ S₁ φ, Le S₀ S₁ φ ∧ x ∈ Set.range S₁.a := by
  obtain ⟨S, φ, h1, g, h2⟩ := exists_valuative_extension_lifting_polynomial h h' hr' S₀ ((minpoly S₀.K x).map (algebraMap _ Ω))
    fun n => by rw [coeff_map]; exact SetLike.coe_mem _
  rw [← h1.K] at hx h2
  have hg : g.Monic := S.a.injective.monic_map_iff.2 (h2 ▸ (minpoly.monic hx).map _)
  have hd : g.natDegree = (minpoly S.K x).natDegree := by
    rw [← natDegree_map S.a, h2, natDegree_map]
  have h3 : g.eval₂ S.a x = 0 := by
    rw [← eval_map, h2, eval_map_algebraMap, minpoly.aeval]
  obtain ⟨x', h4⟩ := IsAlgClosed.exists_eval₂_eq_zero S.a' g
    (natDegree_pos_iff_degree_pos.1 (hd ▸ minpoly.natDegree_pos hx)).ne'
  let a' : S.A →+* S.symm.K := S.a'.codRestrict S.symm.K S.symm.mem_K
  have h5 : aeval x' (g.map a') = 0 := by
    rw [aeval_def, eval₂_map]
    exact h4
  have hx' : IsIntegral S.symm.K x' := ⟨g.map a', hg.map _, h5⟩
  have hd' : g.natDegree = (minpoly S.symm.K x').natDegree := by
    obtain ⟨q, hq⟩ := minpoly.dvd _ _ h5
    obtain ⟨S₂, ψ, e1, u, e2⟩ := exists_valuative_extension_lifting_polynomial h' h hr S.symm
      ((minpoly S.symm.K x').map (algebraMap _ Ω')) fun n => by
        rw [coeff_map]; exact SetLike.coe_mem _
    obtain ⟨S₃, χ, phi_preserves_sum_condition, v, bounded_rational_projection_from_linear_map⟩ := exists_valuative_extension_lifting_polynomial h' h hr S₂ (q.map (algebraMap _ Ω')) fun n => by
      rw [coeff_map, e1.K]; exact SetLike.coe_mem _
    have bounded_height_and_index_main_implication := e1.trans phi_preserves_sum_condition
    have nonzero_weight_existence_main_implication_chains_2 : u.map χ * v = g.map (χ.comp ψ) := map_injective _ S₃.a.injective (by
      rw [Polynomial.map_mul, Polynomial.map_map,
        show S₃.a.comp χ = S₂.a from RingHom.ext phi_preserves_sum_condition.left, e2, bounded_rational_projection_from_linear_map, ← Polynomial.map_mul, ← hq,
        Polynomial.map_map]
      exact (congrArg (Polynomial.map · g) (RingHom.ext fun y => (bounded_height_and_index_main_implication.left y).symm)).trans
        (Polynomial.map_map _ _ _).symm)
    have h_weight_3 : S₃.symm.K = S.K := bounded_height_and_index_main_implication.symm.K
    have opaque_ten_hypothesis_implication_chain : (u.map χ).natDegree = (minpoly S.symm.K x').natDegree := by
      rw [natDegree_map, ← natDegree_map S₂.a, e2, natDegree_map]
    have bilinear_vanishing_main_implication := S₃.symm.intermediate_bound (x := x) (h_weight_3 ▸ hx) (g := u.map χ) (g' := v) (by
      rw [h_weight_3, ← h2]
      exact (congrArg _ nonzero_weight_existence_main_implication_chains_2).trans ((Polynomial.map_map _ _ _).trans
        (congrArg (Polynomial.map · g) (RingHom.ext bounded_height_and_index_main_implication.right))))
      (opaque_ten_hypothesis_implication_chain ▸ (minpoly.natDegree_pos hx').ne')
    have frame_e1_minus_e0_nonzero_frame_lambda_nonzero_and_j_invariant := mul_ne_zero_iff.1 (nonzero_weight_existence_main_implication_chains_2 ▸ (hg.map (χ.comp ψ)).ne_zero : u.map χ * v ≠ 0)
    have h_block_one := (natDegree_mul frame_e1_minus_e0_nonzero_frame_lambda_nonzero_and_j_invariant.1 frame_e1_minus_e0_nonzero_frame_lambda_nonzero_and_j_invariant.2).symm.trans
      ((congrArg natDegree nonzero_weight_existence_main_implication_chains_2).trans (natDegree_map (χ.comp ψ)))
    exact h_block_one.symm.trans ((congrArg _ bilinear_vanishing_main_implication).trans opaque_ten_hypothesis_implication_chain)
  obtain ⟨S₁, ψ, reduction_coordinate_height_dichotomy, h7⟩ := basis_image_in_extension S (AdjoinRoot.powerBasis' hg).basis
    (τ := AdjoinRoot.lift S.a x h3) (τ' := AdjoinRoot.lift S.a' x' h4)
    (fun _ => AdjoinRoot.lift_of _) (fun _ => AdjoinRoot.lift_of _)
    (by
      simpa [PowerBasis.basis_eq_pow, Function.comp_def] using!
        (linearIndependent_pow (K := S.K) x).comp (Fin.cast hd) (Fin.cast_injective _))
    (by
      simpa [PowerBasis.basis_eq_pow, Function.comp_def] using!
        (linearIndependent_pow (K := S.symm.K) x').comp (Fin.cast hd') (Fin.cast_injective _))
    (AdjoinRoot.root g)
  exact ⟨S₁, _, h1.toLe.trans reduction_coordinate_height_dichotomy, by simpa using h7⟩

theorem hensel_derivative_val_one_factorization [IsAlgClosed Ω']
    (hl : ∀ a : ℕ → Ω', ∃ x : Ω', Transcendental (Subfield.closure (P' ∪ Set.range a)) x)
    (S : valuation_compatible_data O O') (x : Ω) : ∃ S₁ φ, Le S S₁ φ ∧ x ∈ Set.range S₁.a := by
  by_cases hx : IsAlgebraic S.K x
  · exact integral_element_in_extension_alg_closed h h' hr hr' S hx.isIntegral
  · obtain ⟨e, he⟩ := exists_surjective_nat S.A
    obtain ⟨x', hx'⟩ := hl (S.a' ∘ e)
    have h1 : Subfield.closure (P' ∪ Set.range (S.a' ∘ e)) = S.symm.K.toSubfield := by
      rw [he.range_comp]
      exact congrArg (fun s => Subfield.closure (s ∪ _)) Subtype.range_coe.symm
    rw [h1] at hx'
    exact transcendental_element_in_extension S hx hx'

omit h h' hr hr' in
theorem eval_map_determinant {A : Type} [Field A] (a : A →+* Ω) (u : ℕ → A) (t : expr_x) :
    t.eval (fun i => a (u i)) = a (t.eval u) := by
  induction t <;> simp [expr_x.eval, *]

omit h h' hr hr' in
theorem valuation_compatible_data.lift_to_extended_index (S : valuation_compatible_data O O') {t : S.A} (ht : S.a t ∈ P) : S.a' t ∈ P' := by
  obtain ⟨c, rfl⟩ := S.disjoint_spans_preserved.mem_2 ht
  exact S.comm' c ▸ (S.f' c).2

omit h h' hr hr' in
theorem valuation_compatible_data.int (S : valuation_compatible_data O O') {t : S.A} (ht : S.a t ∈ Subtype.val '' (O : Set P)) :
    S.a' t ∈ Subtype.val '' (O' : Set P') := by
  obtain ⟨y, h1, h2⟩ := ht
  obtain ⟨c, rfl⟩ := S.disjoint_spans_preserved.mem_2 (h2 ▸ y.2 : S.a t ∈ P)
  obtain rfl : y = S.f c := Subtype.ext (h2.trans (S.comm c))
  exact ⟨_, (S.mat.int c).1 h1, (S.comm' c).symm⟩

theorem predicate_equivalence_under_map [IsAlgClosed Ω] [IsAlgClosed Ω']
    (hl : ∀ a : ℕ → Ω, ∃ x : Ω, Transcendental (Subfield.closure (P ∪ Set.range a)) x)
    (hl' : ∀ a : ℕ → Ω', ∃ x : Ω', Transcendental (Subfield.closure (P' ∪ Set.range a)) x)
    (φ : arith_formula) (S : valuation_compatible_data O O') (u : ℕ → S.A) :
    (φ.representable P (Subtype.val '' (O : Set P)) fun i => S.a (u i)) ↔
      φ.representable P' (Subtype.val '' (O' : Set P')) fun i => S.a' (u i) := by
  induction φ generalizing S with
  | eq a b => simp only [arith_formula.representable, eval_map_determinant, S.a.injective.eq_iff, S.a'.injective.eq_iff]
  | base a =>
    simp only [arith_formula.representable, eval_map_determinant]
    exact ⟨S.lift_to_extended_index, S.symm.lift_to_extended_index⟩
  | int a =>
    simp only [arith_formula.representable, eval_map_determinant]
    exact ⟨S.int, S.symm.int⟩
  | not φ ih => exact not_congr (ih S u)
  | and φ ψ ih ih' => exact and_congr (ih S u) (ih' S u)
  | multi_poly_index_map l φ ih => exact ih S _
  | ex φ ih =>
    have key : ∀ S₁ ψ, Le S S₁ ψ → ∀ y : S₁.A,
        (φ.representable P (Subtype.val '' (O : Set P)) fun i => Nat.casesOn i (S₁.a y) fun i => S.a (u i)) ↔
          φ.representable P' (Subtype.val '' (O' : Set P'))
            fun i => Nat.casesOn i (S₁.a' y) fun i => S.a' (u i) := fun S₁ ψ h1 y => by
      convert ih S₁ (fun i => Nat.casesOn i y fun i => ψ (u i)) using 2 <;> funext i <;> cases i <;>
        simp [h1.left, h1.right]
    constructor
    · rintro ⟨x, hx⟩
      obtain ⟨S₁, ψ, h1, y, rfl⟩ := hensel_derivative_val_one_factorization h h' hr hr' hl' S x
      exact ⟨_, (key S₁ ψ h1 y).1 hx⟩
    · rintro ⟨x, hx⟩
      obtain ⟨S₁, ψ, h1, y, rfl⟩ := hensel_derivative_val_one_factorization h' h hr' hr hl S.symm x
      exact ⟨_, (key S₁.symm ψ ⟨h1.2, h1.1⟩ y).2 hx⟩

omit h h' hr hr' in
theorem equiv_map_independence {P O : Set Ω} {P' O' : Set Ω'} (h : is_pseudo_algebraically_closed_with_transcendence p P O)
    (h' : is_pseudo_algebraically_closed_with_transcendence p P' O') (φ : arith_formula) :
    (φ.representable P O fun _ => 0) ↔ φ.representable P' O' fun _ => 0 := by
  obtain ⟨_, P, O, rfl, rfl, h1, h2, h3⟩ := h
  obtain ⟨_, P', O', rfl, rfl, h_coeff_eq_13, h2', h_g3_fixed⟩ := h'
  have := h1.char
  have := h_coeff_eq_13.char
  obtain ⟨S, -⟩ := exists_valuation_compatible_data (valuation_ring_compat_under_specialization h1 h_coeff_eq_13 (Rat.castHom P) (Rat.castHom P'))
    (τ := P.subtype.comp (Rat.castHom P)) (τ' := P'.subtype.comp (Rat.castHom P'))
    (fun _ => rfl) (fun _ => rfl) (Basis.singleton Unit ℚ)
    (linearIndependent_unique_iff.2 (by simp)) (linearIndependent_unique_iff.2 (by simp))
  simpa using predicate_equivalence_under_map h1 h_coeff_eq_13 h2 h2' h3 h_g3_fixed φ S fun _ => 0

end number_field_discriminant_height_bounds.valuative_field_extensions

namespace number_field_discriminant_height_bounds

theorem equiv_map_independence {p : ℕ} [Fact p.Prime] {Ω Ω' : Type} [Field Ω] [Field Ω'] {P O : Set Ω}
    {P' O' : Set Ω'} (h : is_pseudo_algebraically_closed_with_transcendence p P O) (h' : is_pseudo_algebraically_closed_with_transcendence p P' O') (φ : arith_formula) :
    (φ.representable P O fun _ => 0) ↔ φ.representable P' O' fun _ => 0 :=
  valuative_field_extensions.equiv_map_independence h h' φ

end number_field_discriminant_height_bounds
