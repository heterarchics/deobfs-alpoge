module
public import Proofs.unit_option_evaluation
public import Mathlib.RingTheory.MvPolynomial.Homogeneous
public import Mathlib.RingTheory.Polynomial.Basic
public import Mathlib.RingTheory.Localization.Away.Basic
public import Mathlib.Tactic.LinearCombination

@[expose] public section

noncomputable section
namespace valuation_height_bounds_3.derivation_height_main
open Module MvPolynomial TrivSqZeroExt
variable {k : Type} [Field k] {r : ℕ} {ι : Type} {ρ : ι → MvPolynomial (Fin (r + 1)) k}

private theorem aeval_homogeneous_scaling_valuation_subring_evaluation_bounds {σ : Type} [Fintype σ] {R : Type} [CommRing R] [Algebra k R]
    {q : MvPolynomial σ k} {n : ℕ} (hq : q.IsHomogeneous n) (a : R) (z : σ → R) :
    aeval (fun l => a * z l) q = a ^ n * aeval z q := by
  simp only [aeval_eq_eval₂Hom, coe_eval₂Hom, eval₂_eq', Finset.mul_sum]
  refine Finset.sum_congr rfl fun d hd => ?_
  have hn : ∑ i, d i = n := by
    rw [← Finsupp.degree_eq_sum, Finsupp.degree_eq_weight_one]
    exact hq (mem_support_iff.mp hd)
  simp only [mul_pow, Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum, hn]
  ring

private def homogenize_by_variable {σ τ : Type} (c : τ) (w : σ → τ) (p : MvPolynomial σ k) : MvPolynomial τ k :=
  ∑ n ∈ Finset.range (p.totalDegree + 1), X c ^ (p.totalDegree - n) * rename w (homogeneousComponent n p)

private theorem homogenized_is_homogeneous_derivation_height_main {σ τ : Type} (c : τ) (w : σ → τ) (p : MvPolynomial σ k) :
    (homogenize_by_variable c w p).IsHomogeneous p.totalDegree := by
  refine IsHomogeneous.sum _ _ _ fun n hn => ?_
  have hn' : n ≤ p.totalDegree := Nat.lt_succ_iff.mp (Finset.mem_range.mp hn)
  have h := (isHomogeneous_X_pow (R := k) c (p.totalDegree - n)).mul
    ((homogeneousComponent_isHomogeneous n p).rename_isHomogeneous (f := w))
  rwa [Nat.sub_add_cancel hn'] at h

private theorem aeval_homogenized_scaling {σ τ : Type} [Fintype σ] {R : Type} [CommRing R] [Algebra k R] (c : τ)
    (w : σ → τ) (p : MvPolynomial σ k) (y : τ → R) (a : R) (z : σ → R) (hw : ∀ l, y (w l) = a * z l)
    (hc : y c = a) : aeval y (homogenize_by_variable c w p) = a ^ p.totalDegree * aeval z p := by
  have hz : aeval z p = ∑ n ∈ Finset.range (p.totalDegree + 1), aeval z (homogeneousComponent n p) := by
    conv_lhs => rw [← sum_homogeneousComponent p]
    rw [map_sum]
  rw [hz, Finset.mul_sum, homogenize_by_variable, map_sum]
  refine Finset.sum_congr rfl fun n hn => ?_
  have hn' : n ≤ p.totalDegree := Nat.lt_succ_iff.mp (Finset.mem_range.mp hn)
  rw [map_mul, map_pow, aeval_X, hc, aeval_rename, show y ∘ w = fun l => a * z l from funext hw,
    aeval_homogeneous_scaling_valuation_subring_evaluation_bounds (homogeneousComponent_isHomogeneous n p), ← mul_assoc, ← pow_add,
    Nat.sub_add_cancel hn']

private theorem finite_subset_controls_range (ρ : ι → MvPolynomial (Fin (r + 1)) k) :
    ∃ S : Finset (MvPolynomial (Fin (r + 1)) k), ↑S ⊆ Set.range ρ ∧
      ∀ (R : Type) [CommRing R] [Algebra k R] (x : Fin (r + 1) → R), (∀ q ∈ S, aeval x q = 0) →
        ∀ i, aeval x (ρ i) = 0 := by
  classical
  obtain ⟨S, hS, h_deformation⟩ := (Submodule.fg_span_iff_fg_span_finset_subset (Set.range ρ)).1
    (IsNoetherian.noetherian (Submodule.span (MvPolynomial (Fin (r + 1)) k) (Set.range ρ)))
  refine ⟨S, hS, fun R _ _ x hx i => ?_⟩
  have hle : Submodule.span (MvPolynomial (Fin (r + 1)) k) (↑S : Set (MvPolynomial (Fin (r + 1)) k)) ≤
      RingHom.ker (aeval x : MvPolynomial (Fin (r + 1)) k →ₐ[k] R) :=
    Submodule.span_le.2 fun q hq => hx q hq
  exact hle (h_deformation ▸ Submodule.subset_span ⟨i, rfl⟩)

namespace functor_with_localization_lift
variable {T : functor_structure ρ} {t : ℕ} {E : functor_with_localization_lift T t}

private def variable_polynomial_from_index (k : Type) [Field k] {r t : ℕ} (c : index_type_resolution_approximation_system r t) : MvPolynomial (Fin (card_minus_one r t + 1)) k :=
  X ((index r t).symm c)

private theorem derivative_evaluation_formula_neighborhood_homogeneous_units (D : E.auxiliary_structure_neighborhood_homogeneous_units) (b : Fin (r + 1)) {R : Type} [CommRing R] [Algebra k R]
    (x : Fin (r + 1) → R) (u : Fin t → Rˣ) (b'' l : Fin (r + 1)) (ε : Option (Fin t × Bool)) :
    D.pad_with_one b x u ((index r t).symm (b'', l, ε)) = x l * aeval x (D.H b b'' ε) * eval_unit_option u ε := by
  simp [auxiliary_structure_neighborhood_homogeneous_units.pad_with_one]

private theorem aeval_with_epsilon (D : E.auxiliary_structure_neighborhood_homogeneous_units) (b : Fin (r + 1)) {R : Type} [CommRing R] [Algebra k R]
    (x : Fin (r + 1) → R) (u : Fin t → Rˣ) (b'' l : Fin (r + 1)) (ε : Option (Fin t × Bool)) :
    aeval (D.pad_with_one b x u) (variable_polynomial_from_index k (b'', l, ε)) = x l * aeval x (D.H b b'' ε) * eval_unit_option u ε := by
  simp [variable_polynomial_from_index, auxiliary_structure_neighborhood_homogeneous_units.pad_with_one]

private theorem aeval_none (D : E.auxiliary_structure_neighborhood_homogeneous_units) (b : Fin (r + 1)) {R : Type} [CommRing R] [Algebra k R]
    (x : Fin (r + 1) → R) (u : Fin t → Rˣ) (b'' l : Fin (r + 1)) :
    aeval (D.pad_with_one b x u) (variable_polynomial_from_index k (b'', l, none)) = x l * x b'' ^ D.N := by
  rw [aeval_with_epsilon, D.h_none_eq_x_pow, map_pow, aeval_X, eval_unit_option_none_equals_one, mul_one]

private def discriminant_like_poly_neighborhood_homogeneous_units (k : Type) [Field k] {r t : ℕ} (b' : Fin (r + 1)) (j : Fin t) :
    MvPolynomial (Fin (card_minus_one r t + 1)) k :=
  variable_polynomial_from_index k (b', b', some (j, true)) * variable_polynomial_from_index k (b', b', some (j, false)) - variable_polynomial_from_index k (b', b', none) ^ 2

private def cross_relation_poly (D : E.auxiliary_structure_neighborhood_homogeneous_units) (b' b'' l : Fin (r + 1)) (ε : Option (Fin t × Bool)) :
    MvPolynomial (Fin (card_minus_one r t + 1)) k :=
  variable_polynomial_from_index k (b'', l, ε) * variable_polynomial_from_index k (b', b', none) ^ ((D.H b' b'' ε).totalDegree + 1) -
    variable_polynomial_from_index k (b', l, none) *
      homogenize_by_variable ((index r t).symm (b', b', none)) (fun l' => (index r t).symm (b', l', none)) (D.H b' b'' ε) *
      variable_polynomial_from_index k (b', b', ε)

private def rename_to_expanded_vars_neighborhood_homogeneous_units (k : Type) [Field k] {r t : ℕ} (b : Fin (r + 1)) (q : MvPolynomial (Fin (r + 1)) k) :
    MvPolynomial (Fin (card_minus_one r t + 1)) k :=
  rename (fun l => (index r t).symm (b, l, none)) q

private theorem existence_of_units_for_H (hT : ∀ j, T.good_parametrization_structure j) (D : E.auxiliary_structure_neighborhood_homogeneous_units) {R : Type} [CommRing R]
    [Algebra k R] {b b' : Fin (r + 1)} {x : Fin (r + 1) → R} {v : R} (hb : x b = 1)
    (hx : ∀ i, aeval x (ρ i) = 0) (frame_derivative_formula : v * x b' = 1) :
    ∃ s : Fin t → Rˣ, (∀ b'' ε, aeval x (D.H b b'' ε) = x b' ^ D.N * aeval (v • x) (D.H b' b'' ε) * eval_unit_option s ε) ∧
      ∀ ε, aeval (v • x) (D.H b' b' ε) = 1 := by
  obtain ⟨Q, hQ⟩ := T.existence_of_specialization_graded_lifts_homogeneous (hT b) hb hx
  have hQ' := T.smul (hT b') hQ frame_derivative_formula
  have h1 : E.proj (D.sec b R ⟨x, T.valuation_condition_equiv_invariance hQ⟩) = Q := T.ext (D.shift_le_proj b R _) hQ
  have h2 : E.proj (D.sec b' R ⟨v • x, T.valuation_condition_equiv_invariance hQ'⟩) = Q := T.ext (D.shift_le_proj b' R _) hQ'
  obtain ⟨w, hw⟩ := (E.exact (D.sec b R ⟨x, T.valuation_condition_equiv_invariance hQ⟩ - D.sec b' R ⟨v • x, T.valuation_condition_equiv_invariance hQ'⟩)).1
    (by rw [map_sub, h1, h2, sub_self])
  exact ⟨w.toMul, fun b'' ε => D.h_valuation_property b b' R Q x (v • x) hQ hQ' w.toMul hw.symm b'' ε,
    fun ε => D.shift_le_implies b' R Q _ hQ' ε⟩

private theorem discriminant_poly_vanishes (hT : ∀ j, T.good_parametrization_structure j) (D : E.auxiliary_structure_neighborhood_homogeneous_units) {R : Type} [CommRing R] [Algebra k R]
    {b b' : Fin (r + 1)} {x : Fin (r + 1) → R} (u : Fin t → Rˣ) {v : R} (j : Fin t) (hb : x b = 1)
    (hx : ∀ i, aeval x (ρ i) = 0) (frame_derivative_formula : v * x b' = 1) : aeval (D.pad_with_one b x u) (discriminant_like_poly_neighborhood_homogeneous_units k b' j) = 0 := by
  obtain ⟨s, hs, homogeneous_component_id⟩ := existence_of_units_for_H hT D hb hx frame_derivative_formula
  have hu : eval_unit_option u (some (j, true)) * eval_unit_option u (some (j, false)) = 1 := by simp [eval_unit_option]
  have hs1 : eval_unit_option s (some (j, true)) * eval_unit_option s (some (j, false)) = 1 := by simp [eval_unit_option]
  simp only [discriminant_like_poly_neighborhood_homogeneous_units, map_sub, map_mul, map_pow, aeval_none]
  simp only [aeval_with_epsilon, hs, homogeneous_component_id]
  linear_combination ((x b' * x b' ^ D.N) ^ 2 * eval_unit_option s (some (j, true)) * eval_unit_option s (some (j, false))) * hu +
    (x b' * x b' ^ D.N) ^ 2 * hs1

private theorem cross_relation_poly_vanishes (hT : ∀ j, T.good_parametrization_structure j) (D : E.auxiliary_structure_neighborhood_homogeneous_units) {R : Type} [CommRing R]
    [Algebra k R] {b b' : Fin (r + 1)} {x : Fin (r + 1) → R} (u : Fin t → Rˣ) {v : R} (b'' l : Fin (r + 1))
    (ε : Option (Fin t × Bool)) (hb : x b = 1) (hx : ∀ i, aeval x (ρ i) = 0) (frame_derivative_formula : v * x b' = 1) :
    aeval (D.pad_with_one b x u) (cross_relation_poly D b' b'' l ε) = 0 := by
  obtain ⟨s, hs, homogeneous_component_id⟩ := existence_of_units_for_H hT D hb hx frame_derivative_formula
  have hh := aeval_homogenized_scaling ((index r t).symm (b', b', none)) (fun l' => (index r t).symm (b', l', none))
    (D.H b' b'' ε) (D.pad_with_one b x u) (x b' * x b' ^ D.N) (v • x)
    (fun l' => by
      rw [derivative_evaluation_formula_neighborhood_homogeneous_units, D.h_none_eq_x_pow, map_pow, aeval_X, eval_unit_option_none_equals_one, mul_one, Pi.smul_apply, smul_eq_mul]
      linear_combination (-(x l' * x b' ^ D.N)) * frame_derivative_formula)
    (by rw [derivative_evaluation_formula_neighborhood_homogeneous_units, D.h_none_eq_x_pow, map_pow, aeval_X, eval_unit_option_none_equals_one, mul_one])
  simp only [cross_relation_poly, map_sub, map_mul, map_pow, aeval_none, hh]
  simp only [aeval_with_epsilon, hs, homogeneous_component_id]
  ring

private theorem aeval_commutes_with_alg_hom_neighborhood_homogeneous_units (D : E.auxiliary_structure_neighborhood_homogeneous_units) (b : Fin (r + 1)) {R S : Type} [CommRing R] [Algebra k R]
    [CommRing S] [Algebra k S] (f : R →ₐ[k] S) (x : Fin (r + 1) → R) (u : Fin t → Rˣ)
    (p : MvPolynomial (Fin (card_minus_one r t + 1)) k) :
    aeval (D.pad_with_one b (fun l => f (x l)) fun j => Units.map (f : R →* S) (u j)) p =
      f (aeval (D.pad_with_one b x u) p) := by
  have hc : (D.pad_with_one b (fun l => f (x l)) fun j => Units.map (f : R →* S) (u j)) =
      fun c => f (D.pad_with_one b x u c) := by
    funext c
    have hH : ∀ q : MvPolynomial (Fin (r + 1)) k, aeval (fun l => f (x l)) q = f (aeval x q) := fun q =>
      (AlgHom.congr_fun (comp_aeval x f) q).symm
    have hU : ∀ ε, eval_unit_option (fun j => Units.map (f : R →* S) (u j)) ε = f (eval_unit_option u ε) := by
      rintro (_ | ⟨j, _ | _⟩) <;> simp [eval_unit_option]
    simp only [auxiliary_structure_neighborhood_homogeneous_units.pad_with_one, hH, hU, map_mul]
  rw [hc]
  exact (AlgHom.congr_fun (comp_aeval (D.pad_with_one b x u) f) p).symm

private theorem uniform_power_annihilation (D : E.auxiliary_structure_neighborhood_homogeneous_units) (b b' : Fin (r + 1))
    (p : MvPolynomial (Fin (card_minus_one r t + 1)) k)
    (hp : ∀ (R : Type) [CommRing R] [Algebra k R] (x : Fin (r + 1) → R) (u : Fin t → Rˣ) (v : R), x b = 1 →
      (∀ i, aeval x (ρ i) = 0) → v * x b' = 1 → aeval (D.pad_with_one b x u) p = 0) :
    ∃ M : ℕ, ∀ (R : Type) [CommRing R] [Algebra k R] (x : Fin (r + 1) → R) (u : Fin t → Rˣ), x b = 1 →
      (∀ i, aeval x (ρ i) = 0) → x b' ^ M * aeval (D.pad_with_one b x u) p = 0 := by
  classical
  let G : Set (MvPolynomial (Fin (r + 1) ⊕ (Fin t × Bool)) k) := Set.range (fun i => rename Sum.inl (ρ i)) ∪
    Set.range (fun j : Fin t => X (Sum.inr (j, true)) * X (Sum.inr (j, false)) - 1)
  let J : Ideal (MvPolynomial (Fin (r + 1) ⊕ (Fin t × Bool)) k) := Ideal.span (insert (X (Sum.inl b) - 1) G)
  let A := MvPolynomial (Fin (r + 1) ⊕ (Fin t × Bool)) k ⧸ J
  have hG : ∀ q ∈ G, Ideal.Quotient.mk J q = 0 := fun q hq =>
    Ideal.Quotient.eq_zero_iff_mem.2 (Ideal.subset_span (Set.mem_insert_of_mem _ hq))
  have main_conjunction_third_group_holds : ∀ q, aeval (fun s => Ideal.Quotient.mk J (X s)) q = Ideal.Quotient.mk J q := fun q => by
    have h := AlgHom.congr_fun (comp_aeval (R := k) (X : _ → MvPolynomial (Fin (r + 1) ⊕ (Fin t × Bool)) k)
      (Ideal.Quotient.mkₐ k J)) q
    rw [AlgHom.comp_apply, aeval_X_left_apply] at h
    simpa [Ideal.Quotient.mkₐ_eq_mk] using h.symm
  let xA : Fin (r + 1) → A := fun l => Ideal.Quotient.mk J (X (Sum.inl l))
  have hinv : ∀ j : Fin t,
      Ideal.Quotient.mk J (X (Sum.inr (j, true))) * Ideal.Quotient.mk J (X (Sum.inr (j, false))) = 1 := fun j => by
    rw [← map_mul, ← sub_eq_zero, ← map_one (Ideal.Quotient.mk J), ← map_sub]
    exact hG _ (Or.inr ⟨j, rfl⟩)
  let pi_pow_mem_A : Fin t → Aˣ := fun j => ⟨_, _, hinv j, by rw [mul_comm]; exact hinv j⟩
  have hxb : xA b = 1 := by
    show Ideal.Quotient.mk J (X (Sum.inl b)) = 1
    rw [← map_one (Ideal.Quotient.mk J), Ideal.Quotient.eq]
    exact Ideal.subset_span (Set.mem_insert _ _)
  have h_fun_eq : ∀ i, aeval xA (ρ i) = 0 := fun i => by
    have h : aeval xA (ρ i) = Ideal.Quotient.mk J (rename Sum.inl (ρ i)) := by
      rw [← main_conjunction_third_group_holds, aeval_rename]; rfl
    rw [h]
    exact hG _ (Or.inl ⟨i, rfl⟩)
  let L := Localization.Away (xA b')
  let g : A →ₐ[k] L := IsScalarTower.toAlgHom k A L
  have hgx : ∀ q, aeval (fun l => g (xA l)) q = g (aeval xA q) := fun q =>
    (AlgHom.congr_fun (comp_aeval xA g) q).symm
  have hL := hp L (fun l => g (xA l)) (fun j => Units.map (g : A →* L) (pi_pow_mem_A j)) (IsLocalization.Away.invSelf (xA b'))
    (by show g (xA b) = 1; rw [hxb, map_one]) (fun i => by rw [hgx, h_fun_eq, map_zero])
    (by rw [mul_comm]; exact IsLocalization.Away.mul_invSelf (S := L) (xA b'))
  rw [aeval_commutes_with_alg_hom_neighborhood_homogeneous_units] at hL
  have hL' : algebraMap A L (aeval (D.pad_with_one b xA pi_pow_mem_A) p) = 0 := hL
  obtain ⟨⟨_, n, rfl⟩, hn⟩ := (IsLocalization.map_eq_zero_iff (Submonoid.powers (xA b')) L _).1 hL'
  have hn' : xA b' ^ n * aeval (D.pad_with_one b xA pi_pow_mem_A) p = 0 := hn
  refine ⟨n, fun R _ _ x u hb hx => ?_⟩
  let e : Fin (r + 1) ⊕ (Fin t × Bool) → R :=
    Sum.elim x fun valuation_discriminant_bound_in_char_zero => if valuation_discriminant_bound_in_char_zero.2 then (u valuation_discriminant_bound_in_char_zero.1 : R) else ((u valuation_discriminant_bound_in_char_zero.1)⁻¹ : Rˣ)
  have existence_of_differentiable_determinant_function : J ≤ RingHom.ker (aeval e : MvPolynomial (Fin (r + 1) ⊕ (Fin t × Bool)) k →ₐ[k] R) := by
    rw [Ideal.span_le]
    rintro q (rfl | ⟨i, rfl⟩ | ⟨j, rfl⟩)
    · simp [e, hb]
    · simp [e, aeval_rename, hx]
    · simp [e]
  let φ : A →ₐ[k] R := Ideal.Quotient.liftₐ J (aeval e) fun q hq => existence_of_differentiable_determinant_function hq
  have hφ : ∀ q, φ (Ideal.Quotient.mk J q) = aeval e q := fun q => rfl
  have h_phi_eval_eq : ∀ l, φ (xA l) = x l := fun l => by
    show φ (Ideal.Quotient.mk J (X (Sum.inl l))) = x l
    rw [hφ, aeval_X]
    rfl
  have hx' : (fun l => φ (xA l)) = x := funext h_phi_eval_eq
  have hu' : (fun j => Units.map (φ : A →* R) (pi_pow_mem_A j)) = u := funext fun j => Units.ext (by
    show φ (Ideal.Quotient.mk J (X (Sum.inr (j, true)))) = u j
    rw [hφ, aeval_X]
    rfl)
  have h := congrArg φ hn'
  rw [map_mul, map_pow, map_zero, ← aeval_commutes_with_alg_hom_neighborhood_homogeneous_units D b φ xA pi_pow_mem_A p, h_phi_eval_eq b', hx', hu'] at h
  exact h

private theorem power_annihilation_without_invertibility (D : E.auxiliary_structure_neighborhood_homogeneous_units) (b' : Fin (r + 1))
    (G : MvPolynomial (Fin (card_minus_one r t + 1)) k)
    (hG : ∀ (b : Fin (r + 1)) (R : Type) [CommRing R] [Algebra k R] (x : Fin (r + 1) → R) (u : Fin t → Rˣ)
      (v : R), x b = 1 → (∀ i, aeval x (ρ i) = 0) → v * x b' = 1 → aeval (D.pad_with_one b x u) G = 0) :
    ∃ m : ℕ, ∀ (b : Fin (r + 1)) (R : Type) [CommRing R] [Algebra k R] (x : Fin (r + 1) → R) (u : Fin t → Rˣ),
      x b = 1 → (∀ i, aeval x (ρ i) = 0) → aeval (D.pad_with_one b x u) (variable_polynomial_from_index k (b', b', none) ^ m * G) = 0 := by
  choose M hM using fun b => uniform_power_annihilation D b b' G (hG b)
  refine ⟨∑ b, M b, fun b R _ _ x u hb hx => ?_⟩
  have hle : M b ≤ (D.N + 1) * ∑ b, M b :=
    (Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ b)).trans
      (Nat.le_mul_of_pos_left _ (Nat.succ_pos _))
  obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le hle
  rw [map_mul, map_pow, aeval_none, ← pow_succ', ← pow_mul, hd, pow_add, mul_comm (x b' ^ M b),
    mul_assoc, hM b R x u hb hx, mul_zero]

def auxiliary_structure_neighborhood_homogeneous_units.vanishing_at_points (D : E.auxiliary_structure_neighborhood_homogeneous_units) {n : ℕ} (ρ' : Fin n → MvPolynomial (Fin (card_minus_one r t + 1)) k) : Prop :=
  ∀ (R : Type) [CommRing R] [Algebra k R] (b : Fin (r + 1)) (x : Fin (r + 1) → R) (u : Fin t → Rˣ), x b = 1 →
    (∀ i, aeval x (ρ i) = 0) → ∀ i, aeval (D.pad_with_one b x u) (ρ' i) = 0

def auxiliary_structure_neighborhood_homogeneous_units.is_data_bundle (D : E.auxiliary_structure_neighborhood_homogeneous_units) {n : ℕ} (ρ' : Fin n → MvPolynomial (Fin (card_minus_one r t + 1)) k) : Prop :=
  ∀ (R : Type) [CommRing R] [Algebra k R] (b : Fin (r + 1)) (y : Fin (card_minus_one r t + 1) → R),
    y ((index r t).symm (b, b, none)) = 1 → (∀ i, aeval y (ρ' i) = 0) →
    ∃ (x : Fin (r + 1) → R) (u : Fin t → Rˣ), x b = 1 ∧ (∀ i, aeval x (ρ i) = 0) ∧ y = D.pad_with_one b x u

theorem auxiliary_structure_neighborhood_homogeneous_units.spec_map_zero_factorization (hρ : abelian_function_data ρ) (hT : ∀ j, T.good_parametrization_structure j) (D : E.auxiliary_structure_neighborhood_homogeneous_units) :
    ∃ (n : ℕ) (ρ' : Fin n → MvPolynomial (Fin (card_minus_one r t + 1)) k), abelian_function_data ρ' ∧ D.vanishing_at_points ρ' ∧ D.is_data_bundle ρ' := by
  classical
  obtain ⟨S, h_witness_55, hS⟩ := finite_subset_controls_range ρ
  choose mU h_mem_nhds using fun (b' : Fin (r + 1)) (j : Fin t) => power_annihilation_without_invertibility D b' (discriminant_like_poly_neighborhood_homogeneous_units k b' j)
    fun b R _ _ x u v hb hx frame_derivative_formula => discriminant_poly_vanishes hT D u j hb hx frame_derivative_formula
  choose image_in_domain h_applied_14 using fun (b' : Fin (r + 1)) (c : index_type_resolution_approximation_system r t) =>
    power_annihilation_without_invertibility D b' (cross_relation_poly D b' c.1 c.2.1 c.2.2)
      fun b R _ _ x u v hb hx frame_derivative_formula => cross_relation_poly_vanishes hT D u c.1 c.2.1 c.2.2 hb hx frame_derivative_formula
  let φ : (Fin (r + 1) × S) ⊕ (Fin (r + 1) × Fin t) ⊕ (Fin (r + 1) × index_type_resolution_approximation_system r t) →
      MvPolynomial (Fin (card_minus_one r t + 1)) k := fun f => match f with
    | .inl (b, q) => rename_to_expanded_vars_neighborhood_homogeneous_units k b q.1
    | .inr (.inl (b', j)) => variable_polynomial_from_index k (b', b', none) ^ mU b' j * discriminant_like_poly_neighborhood_homogeneous_units k b' j
    | .inr (.inr (b', c)) => variable_polynomial_from_index k (b', b', none) ^ image_in_domain b' c * cross_relation_poly D b' c.1 c.2.1 c.2.2
  have hX : ∀ c : index_type_resolution_approximation_system r t, (variable_polynomial_from_index k c).IsHomogeneous 1 := fun c => isHomogeneous_X k _
  have hhom : ∀ f, ∃ e, (φ f).IsHomogeneous e := by
    rintro (⟨b, q, hq⟩ | ⟨b', j⟩ | ⟨b', c⟩)
    · obtain ⟨i, rfl⟩ := h_witness_55 hq
      obtain ⟨e, he⟩ := hρ i
      exact ⟨e, he.rename_isHomogeneous⟩
    · have h2 : (variable_polynomial_from_index k (b', b', none) ^ 2).IsHomogeneous (1 + 1) := (hX _).pow 2
      exact ⟨_, ((hX _).pow _).mul (((hX _).mul (hX _)).sub h2)⟩
    · have h1 := (hX (c.1, c.2.1, c.2.2)).mul ((hX (b', b', none)).pow ((D.H b' c.1 c.2.2).totalDegree + 1))
      have h2 := ((hX (b', c.2.1, none)).mul (homogenized_is_homogeneous_derivation_height_main ((index r t).symm (b', b', none))
        (fun l' => (index r t).symm (b', l', none)) (D.H b' c.1 c.2.2))).mul (hX (b', b', c.2.2))
      rw [show 1 + 1 * ((D.H b' c.1 c.2.2).totalDegree + 1) = 1 + (D.H b' c.1 c.2.2).totalDegree + 1 by ring] at h1
      exact ⟨_, ((hX _).pow _).mul (h1.sub h2)⟩
  have h_homogeneous_in_set : ∀ (R : Type) [CommRing R] [Algebra k R] (b : Fin (r + 1)) (x : Fin (r + 1) → R) (u : Fin t → Rˣ),
      x b = 1 → (∀ i, aeval x (ρ i) = 0) → ∀ f, aeval (D.pad_with_one b x u) (φ f) = 0 := by
    intro R _ _ b x u hb hx f
    rcases f with ⟨b', q, hq⟩ | ⟨b', j⟩ | ⟨b', c⟩
    · obtain ⟨i, rfl⟩ := h_witness_55 hq
      obtain ⟨e, he⟩ := hρ i
      have h : (D.pad_with_one b x u ∘ fun l => (index r t).symm (b', l, none)) = fun l => x b' ^ D.N * x l :=
        funext fun l => by
          rw [Function.comp_apply, derivative_evaluation_formula_neighborhood_homogeneous_units, D.h_none_eq_x_pow, map_pow, aeval_X, eval_unit_option_none_equals_one, mul_one, mul_comm]
      show aeval (D.pad_with_one b x u) (rename_to_expanded_vars_neighborhood_homogeneous_units k b' (ρ i)) = 0
      rw [rename_to_expanded_vars_neighborhood_homogeneous_units, aeval_rename, h, aeval_homogeneous_scaling_valuation_subring_evaluation_bounds he, hx i, mul_zero]
    · exact h_mem_nhds b' j b R x u hb hx
    · exact h_applied_14 b' c b R x u hb hx
  have h_k_g_snd : ∀ (R : Type) [CommRing R] [Algebra k R] (b : Fin (r + 1)) (y : Fin (card_minus_one r t + 1) → R),
      y ((index r t).symm (b, b, none)) = 1 → (∀ f, aeval y (φ f) = 0) →
      ∃ (x : Fin (r + 1) → R) (u : Fin t → Rˣ), x b = 1 ∧ (∀ i, aeval x (ρ i) = 0) ∧ y = D.pad_with_one b x u := by
    intro R _ _ b y hy h
    have hY : ∀ c, aeval y (variable_polynomial_from_index k c) = y ((index r t).symm c) := fun c => aeval_X _ _
    let x : Fin (r + 1) → R := fun l => y ((index r t).symm (b, l, none))
    have hU : ∀ j, y ((index r t).symm (b, b, some (j, true))) * y ((index r t).symm (b, b, some (j, false))) = 1 :=
      fun j => by
        have h' := h (.inr (.inl (b, j)))
        simp only [φ, discriminant_like_poly_neighborhood_homogeneous_units, map_mul, map_sub, map_pow, hY, hy, one_pow, one_mul] at h'
        exact sub_eq_zero.1 h'
    let u : Fin t → Rˣ := fun j => ⟨_, _, hU j, by rw [mul_comm]; exact hU j⟩
    have hx : ∀ i, aeval x (ρ i) = 0 := hS R x fun q hq => by
      have h' := h (.inl (b, ⟨q, hq⟩))
      simp only [φ, rename_to_expanded_vars_neighborhood_homogeneous_units, aeval_rename] at h'
      exact h'
    have hu : ∀ ε, y ((index r t).symm (b, b, ε)) = eval_unit_option u ε := by
      rintro (_ | ⟨j, _ | _⟩)
      · rw [eval_unit_option_none_equals_one]; exact hy
      · rfl
      · rfl
    have key : ∀ b'' l ε, y ((index r t).symm (b'', l, ε)) =
        y ((index r t).symm (b, l, none)) * aeval x (D.H b b'' ε) * eval_unit_option u ε := by
      intro b'' l ε
      have h' := h (.inr (.inr (b, (b'', l, ε))))
      have hh := aeval_homogenized_scaling ((index r t).symm (b, b, none)) (fun l' => (index r t).symm (b, l', none))
        (D.H b b'' ε) y 1 x (fun l' => (one_mul _).symm) hy
      simp only [φ, cross_relation_poly, map_mul, map_sub, map_pow, hY, hh, hu, eval_unit_option_none_equals_one, one_pow, one_mul,
        mul_one] at h'
      linear_combination h'
    refine ⟨x, u, hy, hx, funext fun c => ?_⟩
    have hc := key (index r t c).1 (index r t c).2.1 (index r t c).2.2
    simp only [Prod.mk.eta, Equiv.symm_apply_apply] at hc
    rw [hc]
    rfl
  let e := Fintype.equivFin ((Fin (r + 1) × S) ⊕ (Fin (r + 1) × Fin t) ⊕ (Fin (r + 1) × index_type_resolution_approximation_system r t))
  refine ⟨_, fun i => φ (e.symm i), fun i => hhom _, fun R _ _ b x u hb hx i => h_homogeneous_in_set R b x u hb hx _,
    fun R _ _ b y hy h => h_k_g_snd R b y hy fun f => ?_⟩
  simpa only [Equiv.symm_apply_apply] using h (e f)

end functor_with_localization_lift
end valuation_height_bounds_3.derivation_height_main
