module
public import Proofs.germ_derivations_valuation
public import Proofs.mv_poly_l1_norm

@[expose] public section

noncomputable section
namespace bounded_height_framework.V.height_bound_roth_theorem
open MvPolynomial Matrix
open bounded_height_framework.height_bound_implications.algebraic_height_bounds_4 (choice_admissibility mv_polynomial_height_axioms mv_polynomial_coefficient_sum_abs)
open Fintype (card)

theorem size_monotone_inductive_step_arithmetic {L L' : ℕ} (h : L ≤ L') : size L ≤ size L' :=
  Nat.pow_le_pow_right (by norm_num) (Nat.pow_le_pow_right (by norm_num) h)

theorem size_positive_height_bound_roth_theorem (L : ℕ) : 0 < size L := by unfold size; positivity

theorem floor_exp_lower_bound (L : ℕ) : 2 ≤ size L := by
  unfold size
  calc 2 = 2 ^ 1 := by norm_num
    _ ≤ 2 ^ 2 ^ L := Nat.pow_le_pow_right (by norm_num) Nat.one_le_two_pow

theorem tower_below_size {a L : ℕ} (h : a ≤ L) : 2 ^ 2 ^ a ≤ size L := size_monotone_inductive_step_arithmetic h

theorem leq_two_pow {n a : ℕ} (h : n ≤ a) : n ≤ 2 ^ a := h.trans Nat.lt_two_pow_self.le

theorem L_le_size_L (L : ℕ) : L ≤ size L :=
  (leq_two_pow le_rfl).trans (leq_two_pow le_rfl)

@[simp] theorem tower_base_zero (a : ℕ) : threshold_power a 0 = 1 := by simp [threshold_power]

theorem tower_succ_step_height_bound_roth_theorem (a k : ℕ) : threshold_power a (k + 1) = 1000 * (a + 1) * threshold_power a k := by
  simp only [threshold_power, pow_succ]; ring

theorem tower_add_split (a k k' : ℕ) : threshold_power a (k + k') = threshold_power a k * threshold_power a k' := by
  simp only [threshold_power, pow_add]

theorem binomial_coefficient_positivity (a k : ℕ) : 0 < threshold_power a k := by unfold threshold_power; positivity

theorem function_monotone_in_k (a : ℕ) {k k' : ℕ} (h : k ≤ k') : threshold_power a k ≤ threshold_power a k' :=
  Nat.pow_le_pow_right (by omega) h

theorem tower_monotone_base {a a' : ℕ} (k : ℕ) (h : a ≤ a') : threshold_power a k ≤ threshold_power a' k :=
  Nat.pow_le_pow_left (by omega) k

theorem binom_mono {a a' k k' : ℕ} (ha : a ≤ a') (hk : k ≤ k') : threshold_power a k ≤ threshold_power a' k' :=
  (tower_monotone_base k ha).trans (function_monotone_in_k a' hk)

theorem binom_a_lt_one (a : ℕ) : a < threshold_power a 1 := by simp [threshold_power]; omega

theorem binom_a_lt_k {a k : ℕ} (hk : 0 < k) : a < threshold_power a k :=
  (binom_a_lt_one a).trans_le (function_monotone_in_k a hk)

theorem binom_double_le_succ (a k : ℕ) : 2 * threshold_power a k ≤ threshold_power a (k + 1) := by
  rw [tower_succ_step_height_bound_roth_theorem]; exact Nat.mul_le_mul_right _ (by omega)

theorem property_monotone_in_b {X X' b b' : ℕ} {σ : Type} {P : MvPolynomial σ ℤ} (hX : 1 ≤ X) (h_idempotent_eq : X ≤ X')
    (hb : b ≤ b') (h : choice_admissibility X b P) : choice_admissibility X' b' P :=
  ⟨h.1.trans hb, h.2.trans ((Nat.pow_le_pow_right hX hb).trans (Nat.pow_le_pow_left h_idempotent_eq _))⟩

theorem monotone_in_L {X X' L L' : ℕ} {σ K : Type} [CommRing K] {y : σ → K} {f : K} (hX : 1 ≤ X)
    (h_idempotent_eq : X ≤ X') (hL : L ≤ L') (h : conditions X L y f) : conditions X' L' y f := by
  obtain ⟨P, hP, hs, he⟩ := h
  exact ⟨P, hP, property_monotone_in_b hX h_idempotent_eq (size_monotone_inductive_step_arithmetic hL) hs, he⟩

theorem bounded_poly_X {σ : Type} {N : ℕ} (hN : 1 ≤ N) (i : σ) :
    choice_admissibility N 1 (MvPolynomial.X i : MvPolynomial σ ℤ) := by
  refine ⟨by simp [totalDegree_X], ?_⟩
  rw [show (MvPolynomial.X i : MvPolynomial σ ℤ) = monomial (Finsupp.single i 1) 1 from rfl,
    bounded_height_framework.height_bound_implications.algebraic_height_bounds_4.l1_norm_and_coefficient_bounds.mv_polynomial_l1_norm_monomial]
  simpa using hN

theorem bounded_poly_C {σ : Type} {N b : ℕ} (hb : 1 ≤ b) (n : ℤ) (hn : n.natAbs ≤ N) :
    choice_admissibility N b (C n : MvPolynomial σ ℤ) := by
  refine ⟨by rw [totalDegree_C]; exact Nat.zero_le _, ?_⟩
  rw [show (C n : MvPolynomial σ ℤ) = monomial 0 n from rfl,
    bounded_height_framework.height_bound_implications.algebraic_height_bounds_4.l1_norm_and_coefficient_bounds.mv_polynomial_l1_norm_monomial]
  exact hn.trans (by simpa using Nat.le_self_pow (by omega) N)

section Point
variable {K F : Type} [Field K] [Field F] (z : bounded_height_framework.V.pointed_stalk_hom K F)

theorem val_equals_phi (y : z.A) : z.val y = z.φ y := by
  unfold bounded_height_framework.V.pointed_stalk_hom.val; simp [y.2]

theorem add_preserves_val {x y : K} (hx : x ∈ z.A) (hy : y ∈ z.A) : z.val (x + y) = z.val x + z.val y := by
  have := val_equals_phi z (⟨x, hx⟩ + ⟨y, hy⟩)
  rw [map_add, ← val_equals_phi z ⟨x, hx⟩, ← val_equals_phi z ⟨y, hy⟩] at this
  exact this

theorem valuation_preserves_multiplication_valuation_ring_hom_and_derivations {x y : K} (hx : x ∈ z.A) (hy : y ∈ z.A) : z.val (x * y) = z.val x * z.val y := by
  have := val_equals_phi z (⟨x, hx⟩ * ⟨y, hy⟩)
  rw [map_mul, ← val_equals_phi z ⟨x, hx⟩, ← val_equals_phi z ⟨y, hy⟩] at this
  exact this

theorem ring_hom_preserves_neg {x : K} (hx : x ∈ z.A) : z.val (-x) = -z.val x := by
  have := val_equals_phi z (-⟨x, hx⟩)
  rw [map_neg, ← val_equals_phi z ⟨x, hx⟩] at this
  exact this

theorem val_sub_on_carrier {x y : K} (hx : x ∈ z.A) (hy : y ∈ z.A) : z.val (x - y) = z.val x - z.val y := by
  rw [sub_eq_add_neg, add_preserves_val z hx (z.A.neg_mem hy), ring_hom_preserves_neg z hy, sub_eq_add_neg]

theorem val_int_eq_int (n : ℤ) : z.val (n : K) = n := by
  have := val_equals_phi z (n : z.A)
  rw [map_intCast] at this
  exact this

theorem val_nat_cast_valuation_derivation_defect (n : ℕ) : z.val (n : K) = n := by exact_mod_cast val_int_eq_int z n

theorem valuation_maps_one_to_one_valuation_ring_hom_and_derivations : z.val (1 : K) = 1 := by exact_mod_cast val_nat_cast_valuation_derivation_defect z 1

theorem valuation_maps_zero_to_zero_valuation_ring_hom_and_derivations : z.val (0 : K) = 0 := by exact_mod_cast val_nat_cast_valuation_derivation_defect z 0

theorem valuation_preserves_finite_sum {ι : Type} (s : Finset ι) (g : ι → K) (h : ∀ i ∈ s, g i ∈ z.A) :
    (∑ i ∈ s, g i) ∈ z.A ∧ z.val (∑ i ∈ s, g i) = ∑ i ∈ s, z.val (g i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using valuation_maps_zero_to_zero_valuation_ring_hom_and_derivations z
  | insert i s hi ih =>
    have hg : g i ∈ z.A := h i (Finset.mem_insert_self i s)
    obtain ⟨h1, h2⟩ := ih fun j hj => h j (Finset.mem_insert_of_mem hj)
    rw [Finset.sum_insert hi, Finset.sum_insert hi, add_preserves_val z hg h1, h2]
    exact ⟨z.A.add_mem hg h1, rfl⟩

theorem val_finprod {ι : Type} (s : Finset ι) (g : ι → K) (h : ∀ i ∈ s, g i ∈ z.A) :
    (∏ i ∈ s, g i) ∈ z.A ∧ z.val (∏ i ∈ s, g i) = ∏ i ∈ s, z.val (g i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using valuation_maps_one_to_one_valuation_ring_hom_and_derivations z
  | insert i s hi ih =>
    have hg : g i ∈ z.A := h i (Finset.mem_insert_self i s)
    obtain ⟨h1, h2⟩ := ih fun j hj => h j (Finset.mem_insert_of_mem hj)
    rw [Finset.prod_insert hi, Finset.prod_insert hi, valuation_preserves_multiplication_valuation_ring_hom_and_derivations z hg h1, h2]
    exact ⟨z.A.mul_mem hg h1, rfl⟩

theorem aeval_val_commutes {ι : Type} (y : ι → K) (hy : ∀ i, y i ∈ z.A) (P : MvPolynomial ι ℤ) :
    aeval y P ∈ z.A ∧ z.val (aeval y P) = aeval (z.val ∘ y) P := by
  have e1 : aeval y P = ((aeval (fun i => (⟨y i, hy i⟩ : z.A)) P : z.A) : K) := by
    exact (MvPolynomial.comp_aeval_apply (fun i => (⟨y i, hy i⟩ : z.A))
      z.A.subtype.toIntAlgHom P).symm
  have e2 : z.val ∘ y = z.φ ∘ fun i => (⟨y i, hy i⟩ : z.A) := by
    funext i; exact val_equals_phi z ⟨y i, hy i⟩
  refine ⟨e1 ▸ Subtype.coe_prop _, ?_⟩
  rw [e1, val_equals_phi, e2]
  exact MvPolynomial.comp_aeval_apply _ z.φ.toIntAlgHom P

theorem val_determinant {μ : Type} [Fintype μ] [DecidableEq μ] (M : Matrix μ μ K) (h : ∀ i j, M i j ∈ z.A) :
    M.det ∈ z.A ∧ z.val M.det = (M.map z.val).det := by
  have e1 : M.det = ((Matrix.of fun i j => (⟨M i j, h i j⟩ : z.A)).det : K) := by
    exact ((RingHom.map_det z.A.subtype (Matrix.of fun i j => (⟨M i j, h i j⟩ : z.A))).trans
      (congrArg Matrix.det (Matrix.ext fun i j => rfl))).symm
  refine ⟨e1 ▸ Subtype.coe_prop _, ?_⟩
  rw [e1, val_equals_phi, RingHom.map_det]
  congr 1
  ext i j
  exact (val_equals_phi z ⟨M i j, h i j⟩).symm

end Point

namespace Germ
variable {F : Type} [Field F] (𝒢 : Germ F)

theorem germ_monotone_in_L {X X' L L' : ℕ} {f : 𝒢.K} (hX : 1 ≤ X) (h_idempotent_eq : X ≤ X') (hL : L ≤ L')
    (h : 𝒢.constrained_simplex X L f) : 𝒢.constrained_simplex X' L' f :=
  ⟨h.1, monotone_in_L hX h_idempotent_eq hL h.2⟩

theorem germ_deriv_approx_monotone {X X' L L' : ℕ} {κ : Type} {v : κ → Derivation ℚ 𝒢.K 𝒢.K} (hX : 1 ≤ X)
    (h_idempotent_eq : X ≤ X') (hL : L ≤ L') (h : 𝒢.independent_pair_structure X L v) : 𝒢.independent_pair_structure X' L' v :=
  ⟨h.1, fun a i => 𝒢.germ_monotone_in_L hX h_idempotent_eq hL (h.2 a i)⟩

theorem germ_two_deriv_approx_monotone {X X' L L' : ℕ} {κ β : Type} [Fintype κ] [Fintype β]
    {v : κ → Derivation ℚ 𝒢.K 𝒢.K} {u : β → Derivation ℚ 𝒢.K 𝒢.K} (hX : 1 ≤ X) (h_idempotent_eq : X ≤ X')
    (hL : L ≤ L') (h : 𝒢.is_t_function_of_n X L v u) : 𝒢.is_t_function_of_n X' L' v u :=
  ⟨𝒢.germ_deriv_approx_monotone hX h_idempotent_eq hL h.1, h.2⟩

theorem finite_set_monotone {a a' X X' L L' : ℕ} {ι : Type} [Fintype ι] {f : ι → 𝒢.K} (ha : a ≤ a')
    (hX : 1 ≤ X) (h_idempotent_eq : X ≤ X') (hL : L ≤ L') (h : 𝒢.galois_divisor_group a X L f) : 𝒢.galois_divisor_group a' X' L' f :=
  ⟨h.1.trans ha, fun l => ⟨𝒢.germ_monotone_in_L hX h_idempotent_eq hL (h.2 l).1, (h.2 l).2⟩⟩

theorem germ_monotone {a X L k k' : ℕ} (hk : k' ≤ k) (h : 𝒢.valuation_compatibility_state_machine_expansion a X L k) : 𝒢.valuation_compatibility_state_machine_expansion a X L k' := by
  refine ⟨h.1, h.2.1, h.2.2.1, fun H hH hs => h.2.2.2 H hH ?_⟩
  exact property_monotone_in_b (by have := h.2.2.1; omega) le_rfl
    (size_monotone_inductive_step_arithmetic (Nat.add_le_add_left (function_monotone_in_k a hk) L)) hs

theorem germ_matrix_deriv_wronskian {κ μ ι : Type} [Fintype μ] (P : Matrix κ μ 𝒢.K)
    (v : μ → Derivation ℚ 𝒢.K 𝒢.K) (f : ι → 𝒢.K) (hP : ∀ a b, P a b ∈ 𝒢.z.A)
    (boolean_component_weight : ∀ b l, v b (f l) ∈ 𝒢.z.A) :
    𝒢.prodLift_x (fun a => ∑ b, P a b • v b) f = P.map 𝒢.z.val * 𝒢.prodLift_x v f := by
  ext a l
  simp only [prodLift_x, Matrix.of_apply, Matrix.mul_apply, Matrix.map_apply]
  rw [show (∑ b, P a b • v b) (f l) = ∑ b, P a b * v b (f l) by simp,
    (valuation_preserves_finite_sum 𝒢.z _ _ fun b _ => 𝒢.z.A.mul_mem (hP a b) (boolean_component_weight b l)).2]
  exact Finset.sum_congr rfl fun b _ => valuation_preserves_multiplication_valuation_ring_hom_and_derivations 𝒢.z (hP a b) (boolean_component_weight b l)

end Germ

theorem Germ.germ_real_approx_monotone (𝒢 : Germ ℚ) {a a' X X' L L' : ℕ} {J : ℝ} {ι : Type} [Fintype ι]
    {f : ι → 𝒢.K} (ha : a ≤ a') (hX : 1 ≤ X) (h_idempotent_eq : X ≤ X') (hL : L ≤ L') (left_kernel_of_one_minus_eps : 0 ≤ J)
    (h : 𝒢.iterate_bound_arithmetic a X L J f) : 𝒢.iterate_bound_arithmetic a' X' L' J f :=
  ⟨𝒢.finite_set_monotone ha hX h_idempotent_eq hL h.1, h.2.trans (by gcongr)⟩

theorem mvpolynomial_size_bound {σ : Type} {N L : ℕ} (hN : 1 ≤ N) (P : MvPolynomial σ ℤ)
    (hP : choice_admissibility N 2 P) : choice_admissibility N (size L) P :=
  property_monotone_in_b hN le_rfl (floor_exp_lower_bound L) hP

section section_main_2
variable {F : Type} [Field F] (𝒢 : Germ F) {a X L : ℕ}
  (coefficients_realizable_as_mvpolynomials : ∀ (ι : Type) [Fintype ι] (y : ι → 𝒢.K) (P : MvPolynomial ι ℤ), 𝒢.s ≤ a → a ≤ L → 2 ≤ X →
    card ι ≤ 2 ^ a → (∀ l, 𝒢.constrained_simplex X L (y l)) → choice_admissibility X (size L) P →
      𝒢.constrained_simplex X (L + threshold_power a 1) (aeval y P))
include coefficients_realizable_as_mvpolynomials

theorem germ_approx_add (hs : 𝒢.s ≤ a) (ha : 0 < a) (h_a_le_l : a ≤ L) (hX : 2 ≤ X) {f g : 𝒢.K}
    (hf : 𝒢.constrained_simplex X L f) (hg : 𝒢.constrained_simplex X L g) : 𝒢.constrained_simplex X (L + threshold_power a 1) (f + g) := by
  have hS := bounded_height_framework.height_bound_implications.algebraic_height_bounds_4.mv_polynomial_height_axioms_instance
  have h := coefficients_realizable_as_mvpolynomials (Fin 2) ![f, g] (MvPolynomial.X 0 + MvPolynomial.X 1) hs h_a_le_l hX
    (by rw [Fintype.card_fin]; simpa using Nat.pow_le_pow_right (show 0 < 2 by norm_num) ha)
    (fun l => by fin_cases l <;> simpa) (mvpolynomial_size_bound (by omega) _
      ((hS (Fin 2) X 1 1 _ _ hX).2.2.1 (bounded_poly_X (by omega) 0) (bounded_poly_X (by omega) 1)))
  simpa using h

theorem size_bound_mul (hs : 𝒢.s ≤ a) (ha : 0 < a) (h_a_le_l : a ≤ L) (hX : 2 ≤ X) {f g : 𝒢.K}
    (hf : 𝒢.constrained_simplex X L f) (hg : 𝒢.constrained_simplex X L g) : 𝒢.constrained_simplex X (L + threshold_power a 1) (f * g) := by
  have hS := bounded_height_framework.height_bound_implications.algebraic_height_bounds_4.mv_polynomial_height_axioms_instance
  have h := coefficients_realizable_as_mvpolynomials (Fin 2) ![f, g] (MvPolynomial.X 0 * MvPolynomial.X 1) hs h_a_le_l hX
    (by rw [Fintype.card_fin]; simpa using Nat.pow_le_pow_right (show 0 < 2 by norm_num) ha)
    (fun l => by fin_cases l <;> simpa) (mvpolynomial_size_bound (by omega) _
      ((hS (Fin 2) X 1 1 _ _ hX).2.2.2.1 (bounded_poly_X (by omega) 0) (bounded_poly_X (by omega) 1)))
  simpa using h

theorem germ_approx_neg (hs : 𝒢.s ≤ a) (h_a_le_l : a ≤ L) (hX : 2 ≤ X) {f : 𝒢.K} (hf : 𝒢.constrained_simplex X L f) :
    𝒢.constrained_simplex X (L + threshold_power a 1) (-f) := by
  have hS := bounded_height_framework.height_bound_implications.algebraic_height_bounds_4.mv_polynomial_height_axioms_instance
  have h := coefficients_realizable_as_mvpolynomials (Fin 1) ![f] (-MvPolynomial.X 0) hs h_a_le_l hX
    (by rw [Fintype.card_fin]; exact Nat.one_le_two_pow)
    (fun l => by fin_cases l; simpa)
    (property_monotone_in_b (by omega) le_rfl (by have := floor_exp_lower_bound L; omega)
      ((hS (Fin 1) X 1 1 (MvPolynomial.X 0) 0 hX).2.1 (bounded_poly_X (by omega) 0)))
  simpa using h

theorem size_bound_sub (hs : 𝒢.s ≤ a) (ha : 0 < a) (h_a_le_l : a ≤ L) (hX : 2 ≤ X) {f g : 𝒢.K}
    (hf : 𝒢.constrained_simplex X L f) (hg : 𝒢.constrained_simplex X L g) : 𝒢.constrained_simplex X (L + threshold_power a 1) (f - g) := by
  have hS := bounded_height_framework.height_bound_implications.algebraic_height_bounds_4.mv_polynomial_height_axioms_instance
  have h := coefficients_realizable_as_mvpolynomials (Fin 2) ![f, g] (MvPolynomial.X 0 + -MvPolynomial.X 1) hs h_a_le_l hX
    (by rw [Fintype.card_fin]; simpa using Nat.pow_le_pow_right (show 0 < 2 by norm_num) ha)
    (fun l => by fin_cases l <;> simpa) (mvpolynomial_size_bound (by omega) _
      ((hS (Fin 2) X 1 1 _ _ hX).2.2.1 (bounded_poly_X (by omega) 0)
        ((hS (Fin 2) X 1 1 (MvPolynomial.X 1) 0 hX).2.1 (bounded_poly_X (by omega) 1))))
  simpa [sub_eq_add_neg] using h

end section_main_2

end bounded_height_framework.V.height_bound_roth_theorem
