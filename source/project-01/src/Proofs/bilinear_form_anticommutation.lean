import Proofs.spectral_sl2_analytic_2

noncomputable section

open Complex
open Matrix hiding vec
open scoped ComplexOrder

namespace ideal_saturation_main_theorems.spectral_sl2_analytic
namespace form_preservation_diophantine
section ring
variable {R : Type} [Ring R] [Algebra ℂ R] {n : ℕ} {T x y z : R}

def symmetric_bilinear_form (M : sq_matrix n) (x y : Fin n → R) : R := ∑ j, ∑ k, M j k • (x j * y k)

theorem bilinear_form_identity_bilinear_form_and_anticommutation_algebra (x y : Fin n → R) : symmetric_bilinear_form 1 x y = ∑ j, x j * y j := by simp [symmetric_bilinear_form, one_apply]

theorem bilinear_form_expand_right (M : sq_matrix n) (x y : Fin n → R) : symmetric_bilinear_form M x y = ∑ j, x j * ∑ k, M j k • y k := by
  simp only [symmetric_bilinear_form, Finset.mul_sum, mul_smul_comm]

theorem bilinear_form_expand_left (M : sq_matrix n) (x y : Fin n → R) : symmetric_bilinear_form M x y = ∑ k, (∑ j, M j k • x j) * y k := by
  rw [symmetric_bilinear_form, Finset.sum_comm]
  simp only [Finset.sum_mul, smul_mul_assoc]

theorem matrix_patch (P Q : sq_matrix n) (y : Fin n → R) (j : Fin n) : ∑ k, P j k • ∑ m, Q k m • y m = ∑ m, (P * Q) j m • y m := by
  simp only [Finset.smul_sum, smul_smul, mul_apply, Finset.sum_smul]
  exact Finset.sum_comm

theorem iterated_power_tower_bounded_height_finiteness (P M Q : sq_matrix n) (x y : Fin n → R) :
    symmetric_bilinear_form M (fun j => ∑ l, P j l • x l) (fun k => ∑ m, Q k m • y m) = symmetric_bilinear_form (Pᵀ * M * Q) x y := by
  rw [bilinear_form_expand_right]
  simp only [matrix_patch]
  refine ((bilinear_form_expand_left Pᵀ x fun j => ∑ m, (M * Q) j m • y m).symm.trans (bilinear_form_expand_right _ _ _)).trans ?_
  simp only [matrix_patch, bilinear_form_expand_right, Matrix.mul_assoc]

theorem wt {x y : Fin n → R} {c d : ℂ} (h : ∀ j, weight_data T (x j) c) (h' : ∀ j, weight_data T (y j) d) (M : sq_matrix n) (s : ℂ) :
    weight_data T (s • symmetric_bilinear_form M x y) (c + d) := by
  have k : ∀ j k, T * (x j * y k) - x j * y k * T = (c + d) • (x j * y k) := fun j k => by
    rw [add_smul, ← smul_mul_assoc, ← mul_smul_comm, ← h j, ← h' k]
    noncomm_ring
  rw [weight_data, mul_smul_comm, smul_mul_assoc, ← smul_sub, smul_comm (c + d)]
  simp only [symmetric_bilinear_form, Finset.mul_sum, Finset.sum_mul, mul_smul_comm, smul_mul_assoc, ← Finset.sum_sub_distrib, ← smul_sub, k]
  simp only [Finset.smul_sum, smul_comm (c + d)]

omit [Algebra ℂ R] in
theorem lift_mv_poly (h : x * z + z * x = 0) (h' : y * z + z * y = 0) : Commute (x * y) z := by
  show x * y * z = z * (x * y)
  rw [mul_assoc, eq_neg_of_add_eq_zero_left h', mul_neg, ← mul_assoc, eq_neg_of_add_eq_zero_left h, neg_mul, neg_neg, mul_assoc]

theorem algebraic_closure_restricted {x : Fin n → R} {c : Fin n → ℂ} (h : ∀ j, x j * z + z * x j = c j • 1) (d : Fin n → ℂ) :
    (∑ j, d j • x j) * z + z * ∑ j, d j • x j = (∑ j, d j * c j) • 1 := by
  simp only [Finset.sum_mul, Finset.mul_sum, mul_smul_comm, smul_mul_assoc, ← Finset.sum_add_distrib, ← smul_add, h, smul_smul, Finset.sum_smul]

theorem linear_combination_anticommutes {x : Fin n → R} (h : ∀ j, x j * z + z * x j = 0) (d : Fin n → ℂ) : (∑ j, d j • x j) * z + z * ∑ j, d j • x j = 0 := by
  simpa using algebraic_closure_restricted (c := 0) (fun j => (h j).trans (zero_smul _ _).symm) d

theorem independent_family_Z {a b a' b' : Fin n → R} (enumerate_c_and_d : ∀ j k, a j * a' k + a' k * a j = (1 : sq_matrix n) j k • 1) (local_pairing_log : ∀ j k, b j * b' k + b' k * b j = (1 : sq_matrix n) j k • 1)
    (a_anticommutes_with_b : ∀ j k, b' k * a j + a j * b' k = 0) (b_prime_anticommutes_with_a : ∀ j k, b j * a' k + a' k * b j = 0) {g g' : sq_matrix n} (h : g * g' = 1) :
    symmetric_bilinear_form g a b * symmetric_bilinear_form g' b' a' - symmetric_bilinear_form g' b' a' * symmetric_bilinear_form g a b = ∑ j, (a j * a' j + b j * b' j - 1) := by
  have e : ∑ j, (∑ k, g' k j • b' k) * ∑ k, g j k • b k = ∑ j, b' j * b j := by
    have := iterated_power_tower_bounded_height_finiteness g'ᵀ 1 g b' b
    rwa [transpose_transpose, Matrix.mul_one, mul_eq_one_comm.1 h, bilinear_form_identity_bilinear_form_and_anticommutation_algebra, bilinear_form_identity_bilinear_form_and_anticommutation_algebra] at this
  have k : ∀ j l, (∑ k, g j k • b k) * (∑ k, g' k l • b' k) + (∑ k, g' k l • b' k) * ∑ k, g j k • b k = (1 : sq_matrix n) j l • 1 := fun j l => by
    rw [← h, mul_apply]
    refine algebraic_closure_restricted (fun k => (add_comm _ _).trans ((algebraic_closure_restricted (fun m => (add_comm _ _).trans (local_pairing_log k m)) _).trans ?_)) _
    simp [one_apply]
  have nat_index_eq := fun j l => linear_combination_anticommutes (a_anticommutes_with_b j) fun k => g' k l
  have pair_two_eq_add := fun j l => linear_combination_anticommutes (fun k => b_prime_anticommutes_with_a k l) (g j)
  rw [bilinear_form_expand_right, bilinear_form_expand_left]
  generalize hβ : (fun j => ∑ k, g j k • b k) = β at k
  generalize hβ' : (fun j => ∑ k, g' k j • b' k) = β' at k
  simp only [congrFun hβ, congrFun hβ'] at e k nat_index_eq pair_two_eq_add ⊢
  have t : ∀ j l, a j * β j * (β' l * a' l) - β' l * a' l * (a j * β j) = (1 : sq_matrix n) j l • (a j * a' l - β' l * β j) := fun j l => by
    calc _ = a j * (β j * β' l + β' l * β j) * a' l - β' l * (a j * a' l + a' l * a j) * β j
        - (β' l * a j + a j * β' l) * (β j * a' l) + β' l * a j * (β j * a' l + a' l * β j) := by noncomm_ring
      _ = _ := by simp only [k, enumerate_c_and_d, nat_index_eq, pair_two_eq_add, mul_smul_comm, smul_mul_assoc, mul_one, zero_mul, mul_zero, sub_zero, add_zero, smul_sub]
  rw [Finset.sum_mul_sum, Finset.sum_mul_sum, Finset.sum_comm (f := fun l j => β' l * a' l * (a j * β j))]
  simp only [← Finset.sum_sub_distrib, t, one_apply, ite_smul, one_smul, zero_smul, Finset.sum_ite_eq, Finset.mem_univ, ite_true]
  rw [Finset.sum_sub_distrib, e, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  have := local_pairing_log j j
  rw [one_apply_eq, one_smul] at this
  rw [← this]
  abel

theorem nil_list {a b : Fin n → R} (enumerate_c_and_d : ∀ j k, a j * a k + a k * a j = 0) (local_pairing_log : ∀ j k, b j * b k + b k * b j = 0)
    (a_anticommutes_with_b : ∀ j k, a j * b k + b k * a j = 0) (M : sq_matrix n) : IsNilpotent (symmetric_bilinear_form M a b) := by
  have mv_poly_add_coeff : ∀ j k l, Commute (a j * b k) (a l) := fun j k l => lift_mv_poly (enumerate_c_and_d j l) ((add_comm _ _).trans (a_anticommutes_with_b l k))
  rw [symmetric_bilinear_form, ← Fintype.sum_prod_type']
  refine Commute.isNilpotent_sum (fun p _ => IsNilpotent.smul ⟨2, ?_⟩ _) fun p q _ _ =>
    (((mv_poly_add_coeff _ _ _).mul_right (lift_mv_poly (a_anticommutes_with_b _ _) (local_pairing_log _ _))).smul_left _).smul_right _
  have : b p.2 * b p.2 = 0 := by
    rw [← one_smul ℂ (b p.2 * b p.2), ← add_halves (1 : ℂ), add_smul, ← smul_add, local_pairing_log, smul_zero]
  rw [sq, ← mul_assoc, (mv_poly_add_coeff _ _ _).eq, mul_assoc, mul_assoc, this, mul_zero, mul_zero]

theorem padic_alg_cl_nat_cast (sl : no_intermediate_weight) {L Λ L' Λ' h P P' : R} (s : sl2_triple_structure_spectral_sl2_analytic L Λ h) (s' : sl2_triple_structure_spectral_sl2_analytic L' Λ' h) (p : P * P' = 1) (p' : P' * P = 1)
    (hL : P * L = L' * P) (hh : P * h = h * P) : P * Λ = Λ' * P := by
  have i : ∀ {X Y : R}, P * X = Y * P → P' * Y = X * P' := fun {X Y} e => by
    rw [← mul_one (P' * Y), ← p, mul_assoc, ← mul_assoc Y, ← e, ← mul_assoc, ← mul_assoc, p', one_mul]
  have c : ∀ {X Y : R}, P * X = Y * P → Y * (P * Λ * P') - P * Λ * P' * Y = P * (X * Λ - Λ * X) * P' := fun {X Y} e => by
    rw [← mul_assoc, ← mul_assoc, ← e, mul_assoc (P * Λ), i e]
    noncomm_ring
  have := sl R L' Λ' h (P * Λ * P' - Λ') 1 s' (sub_eq_zero.1 (by
    rw [mul_sub, sub_mul, sub_sub_sub_comm, c hL, s.commutator_eq_h, s'.commutator_eq_h, hh, mul_assoc, p, mul_one, sub_self])) (by
    rw [weight_data, mul_sub, sub_mul, sub_sub_sub_comm, c hh, s.hΛ, s'.hΛ, mul_smul_comm, smul_mul_assoc, ← smul_sub]
    norm_num)
  rw [← sub_eq_zero.1 this, mul_assoc (P * Λ), p', mul_one]
end ring

variable {n : ℕ} {V : Type} [NormedAddCommGroup V] [NormedSpace ℂ V] (G : clifford_module_structure n V)

theorem hermitian_bilinear_form_pure {x y : Fin n → V →L[ℂ] V} (h : ∀ j, G.adjoint_relation (x j) (y j)) {M : sq_matrix n} (hM : M.IsHermitian) {s : ℂ} (hs : starRingEnd ℂ s = -s) :
    G.adjoint_relation (s • symmetric_bilinear_form M x y) (-(s • symmetric_bilinear_form M x y)) := fun u v => by
  have h' : ∀ j u v, G.q (y j u) v = G.q u (x j v) := fun j u v => by rw [← G.star_q_symm v, ← h j, G.star_q_symm]
  have m : ∀ j k, starRingEnd ℂ (M j k) = M k j := fun j k => hM.apply k j
  simp only [symmetric_bilinear_form, _root_.neg_apply, _root_.smul_apply, _root_.sum_apply, mul_apply_eq_comp,
    map_neg, map_sum, ContinuousLinearMap.map_smulₛₗ, RingHom.id_apply, h _ _ v, h', hs, m, neg_smul]
  rw [Finset.sum_comm]

theorem imaginary_unit_anticommutation (c c' d d' : ℂ) (w w' x x' : E n) : (c • (G.i w + d • G.i x)) * (c' • (G.i w' + d' • G.i x')) +
    (c' • (G.i w' + d' • G.i x')) * (c • (G.i w + d • G.i x)) = 0 := by
  have : _ = (c * c') • (G.i w * G.i w' + G.i w' * G.i w + d' • (G.i w * G.i x' + G.i x' * G.i w) + d • (G.i x * G.i w' + G.i w' * G.i x) +
    (d * d') • (G.i x * G.i x' + G.i x' * G.i x)) := rfl
  conv_lhs at this => simp only [G.ii, smul_zero, add_zero]
  rw [this]
  simp only [mul_add, add_mul, mul_smul_comm, smul_mul_assoc]
  module

theorem generator_L_formula (g : sq_matrix n) : G.L g = I • symmetric_bilinear_form g G.a G.b := rfl
theorem generator_Lambda_formula (g : sq_matrix n) : G.Λ g = -I • symmetric_bilinear_form g⁻¹ G.b' G.a' := by rw [clifford_module_structure.Λ, symmetric_bilinear_form, Finset.sum_comm]
theorem a_prime_decomposition (j : Fin n) : G.a' j = (1 / 2 : ℂ) • (G.i (Pi.single j 1) + -I • G.i (I • Pi.single j 1)) := by
  rw [neg_smul, ← sub_eq_add_neg, clifford_module_structure.a', clifford_module_structure.term_inv]
theorem b_prime_decomposition (j : Fin n) : G.b' j = (1 / 2 : ℂ) • (G.i (Pi.single j 1) + I • G.i (I • Pi.single j 1)) := rfl
theorem enumerate_c_and_d (j k : Fin n) : G.a' j * G.a' k + G.a' k * G.a' j = 0 := by rw [a_prime_decomposition, a_prime_decomposition, imaginary_unit_anticommutation]
theorem b_prime_anticommutes_with_a (j k : Fin n) : G.b' j * G.a' k + G.a' k * G.b' j = 0 := by rw [a_prime_decomposition, b_prime_decomposition, imaginary_unit_anticommutation]
theorem local_pairing_log (j k : Fin n) : G.b' j * G.b' k + G.b' k * G.b' j = 0 := by rw [b_prime_decomposition, b_prime_decomposition, imaginary_unit_anticommutation]
theorem a_anticommutes_with_b (j k : Fin n) : G.a j * G.b k + G.b k * G.a j = 0 := G.e_anticommutation _ _

theorem power_product_in (M : sq_matrix n) {x y : Fin n → V →L[ℂ] V} (h : ∀ j k, x j * y k + y k * x j = 0) {u : V} (h' : ∀ j, x j u = 0) : symmetric_bilinear_form M x y u = 0 := by
  simp [symmetric_bilinear_form, fun j k => eq_neg_of_add_eq_zero_left (h j k), h']

theorem gamma_intertwines_L_and_pull {A : E n →L[ℝ] E n} (l : ∀ w, A w = to_matrix A *ᵥ w) (g : sq_matrix n) : G.Γ A * G.L g = G.L (pull A g) * G.Γ A := by
  have f1 : ∀ j, eval_composed_with_w_is_zero j ∘L A = ∑ l, to_matrix A j l • eval_composed_with_w_is_zero l := fun j => ContinuousLinearMap.ext fun w => by simp [eval_composed_with_w_is_zero, l w, mulVec, dotProduct]
  have f2 : ∀ j, conjugate_clm (eval_composed_with_w_is_zero j) ∘L A = ∑ l, (to_matrix A).map (starRingEnd ℂ) j l • conjugate_clm (eval_composed_with_w_is_zero l) := fun j => ContinuousLinearMap.ext fun w => by
    simp [eval_composed_with_w_is_zero, conjugate_clm, l w, mulVec, dotProduct]
  have e1 : ∀ j, G.Γ A * G.a j = (∑ l, to_matrix A j l • G.a l) * G.Γ A := fun j => by simp only [clifford_module_structure.a, G.h_gamma_equivariant, f1, map_sum, map_smul]
  have e2 : ∀ j, G.Γ A * G.b j = (∑ l, (to_matrix A).map (starRingEnd ℂ) j l • G.b l) * G.Γ A := fun j => by simp only [clifford_module_structure.b, G.h_gamma_equivariant, f2, map_sum, map_smul]
  rw [generator_L_formula, generator_L_formula, pull, ← iterated_power_tower_bounded_height_finiteness, mul_smul_comm, smul_mul_assoc, symmetric_bilinear_form, symmetric_bilinear_form, Finset.mul_sum, Finset.sum_mul]
  refine congrArg _ (Finset.sum_congr rfl fun j _ => ?_)
  rw [Finset.mul_sum, Finset.sum_mul]
  exact Finset.sum_congr rfl fun k _ => by rw [mul_smul_comm, smul_mul_assoc, ← mul_assoc, e1, mul_assoc, e2, mul_assoc]

variable [FiniteDimensional ℂ V] (shift_deriv : clifford_module_axioms)
include shift_deriv

theorem eval_shift_hom (j k : Fin n) : G.a j * G.a' k + G.a' k * G.a j = (1 : sq_matrix n) j k • 1 ∧ G.b j * G.b' k + G.b' k * G.b j = (1 : sq_matrix n) j k • 1 ∧
    G.a j * G.b' k + G.b' k * G.a j = 0 ∧ G.b j * G.a' k + G.a' k * G.b j = 0 := by
  have d := (shift_deriv n V G).1
  rw [clifford_module_structure.a, clifford_module_structure.b, clifford_module_structure.a', clifford_module_structure.b', (d _ _).1, (d _ _).1, (d _ _).2.1, (d _ _).2.1]
  rcases eq_or_ne j k with rfl | e
  · simp [eval_composed_with_w_is_zero, conjugate_clm]
    norm_num
  · simp [eval_composed_with_w_is_zero, conjugate_clm, e]

theorem positive_definite_implies_bilinear_form_and_anticommutation_algebra {g : sq_matrix n} (hg : g.PosDef) : sl2_triple_structure_spectral_sl2_analytic (G.L g) (G.Λ g) G.h := by
  have downward_map := (shift_deriv n V G).2.2.2.2.2.2.1
  have period_matrix_col0 := wt (fun j => (downward_map j).2.2.2.2.1) (fun j => (downward_map j).2.2.2.2.2.1) g I
  have period_matrix_col1 := wt (fun j => (downward_map j).2.2.2.2.2.2.2) (fun j => (downward_map j).2.2.2.2.2.2.1) g⁻¹ (-I)
  rw [one_add_one_eq_two] at period_matrix_col0
  rw [← neg_add, one_add_one_eq_two] at period_matrix_col1
  rw [generator_L_formula, generator_Lambda_formula]
  refine ⟨?_, period_matrix_col0, period_matrix_col1, (nil_list (local_pairing_log G) (enumerate_c_and_d G) (b_prime_anticommutes_with_a G) _).smul _⟩
  rw [smul_mul_smul_comm, smul_mul_smul_comm, mul_comm (-I), mul_neg, I_mul_I, neg_neg, one_smul, one_smul, clifford_module_structure.h]
  exact independent_family_Z (fun j k => (eval_shift_hom G shift_deriv j k).1) (fun j k => (eval_shift_hom G shift_deriv j k).2.1) (fun j k => (add_comm _ _).trans (eval_shift_hom G shift_deriv j k).2.2.1)
    (fun j k => (eval_shift_hom G shift_deriv j k).2.2.2) (mul_nonsing_inv g ((isUnit_iff_isUnit_det g).1 hg.isUnit))

end form_preservation_diophantine

open form_preservation_diophantine in
theorem main_implication_chain_spectral_sl2_analytic_16 : spectral_decomposition_axioms → no_intermediate_weight → complex_structure_axioms → Gamma_properties → clifford_module_axioms → positive_definite_compatibility_axioms := by
  intro coproduct_left_inclusion sl lin norm_tuple shift_deriv n V _ _ _ G g hg
  obtain ⟨d1, -, -, two_le_W3_two_pow_2, fourier_transform_of_N, polynomial_hom_add_variable, downward_map, -, dt, -, d0, -⟩ := shift_deriv n V G
  have period_matrix_col0 := wt (fun j => (downward_map j).1) (fun j => (downward_map j).2.1) g I
  have period_matrix_col1 := wt (fun j => (downward_map j).2.2.2.1) (fun j => (downward_map j).2.2.1) g⁻¹ (-I)
  rw [weight_data, add_neg_cancel, zero_smul, sub_eq_zero] at period_matrix_col0 period_matrix_col1
  rw [← generator_L_formula] at period_matrix_col0
  rw [← generator_Lambda_formula] at period_matrix_col1
  refine ⟨positive_definite_implies_bilinear_form_and_anticommutation_algebra G shift_deriv hg, period_matrix_col0, period_matrix_col1, fun ξ => ?_, ?_, ?_, ?_, fun A hA a0 => ?_⟩
  · rw [clifford_module_structure.L]
    refine Commute.smul_left (Commute.sum_left _ _ _ fun j _ => Commute.sum_left _ _ _ fun k _ => Commute.smul_left ?_ _) _
    exact lift_mv_poly (G.e_anticommutation (eval_composed_with_w_is_zero j) ξ) (G.e_anticommutation (conjugate_clm (eval_composed_with_w_is_zero k)) ξ)
  · rw [generator_L_formula]
    exact hermitian_bilinear_form_pure G (fun j => G.root_of_unity_map (eval_composed_with_w_is_zero j)) hg.isHermitian conj_I
  · rw [generator_Lambda_formula]
    refine hermitian_bilinear_form_pure G (fun j u v => ?_) hg.isHermitian.inv (by rw [map_neg, conj_I])
    rw [← G.star_q_symm v, clifford_module_structure.b', ← (d1 0 _).2.2.1 v u, G.star_q_symm, clifford_module_structure.a']
  · rw [clifford_module_structure.T, generator_L_formula, generator_Lambda_formula]
    simp only [_root_.add_apply, _root_.sub_apply, _root_.smul_apply, power_product_in g (a_anticommutes_with_b G) fun j => (d0 j).1, power_product_in g⁻¹ (b_prime_anticommutes_with_a G) fun j => (d0 j).2, dt,
      smul_zero, sub_zero, add_zero]
  obtain ⟨-, sum_type_cardinality_bound, -, -, -, height_plus_one_le_two_pow_bit⟩ := (lin n).1 A hA
  obtain ⟨g1, g2, -⟩ := norm_tuple n V G
  have pd := (height_plus_one_le_two_pow_bit g).2.2.2 hg a0
  have hL := gamma_intertwines_L_and_pull G sum_type_cardinality_bound g
  obtain ⟨B, box_power, box_scalar_multiple⟩ : ∃ B : E n →L[ℝ] E n, B ∘L A = .id ℝ _ ∧ A ∘L B = .id ℝ _ :=
    ⟨_, (A.toContinuousLinearEquivOfDetNeZero a0).coe_symm_comp_coe, (A.toContinuousLinearEquivOfDetNeZero a0).coe_comp_coe_symm⟩
  have hΛ : G.Γ A * G.Λ g = G.Λ (pull A g) * G.Γ A := by
    refine padic_alg_cl_nat_cast sl (positive_definite_implies_bilinear_form_and_anticommutation_algebra G shift_deriv hg) (positive_definite_implies_bilinear_form_and_anticommutation_algebra G shift_deriv pd) (P' := G.Γ B) (by rw [← g2, box_power, g1]) (by rw [← g2, box_scalar_multiple, g1]) hL ?_
    rw [polynomial_hom_add_variable, mul_sub, sub_mul, (two_le_W3_two_pow_2 A (.id ℝ _) (.id ℝ _) (by simp)).1, mul_smul_comm, smul_mul_assoc, mul_one, one_mul]
  refine ⟨pd, (height_plus_one_le_two_pow_bit g).2.2.1, hL, hΛ, ((coproduct_left_inclusion _ n (G.T g)).1 (G.T (pull A g)) (G.Γ A) ?_).2.symm⟩
  rw [clifford_module_structure.T, clifford_module_structure.T, mul_add, add_mul, mul_smul_comm, smul_mul_assoc, mul_sub, sub_mul, hL, hΛ, fourier_transform_of_N, mul_smul_comm, smul_mul_assoc,
    (two_le_W3_two_pow_2 A (complex_structure_I n) (complex_structure_I n) (ContinuousLinearMap.ext fun y => (hA y).symm)).1]

end ideal_saturation_main_theorems.spectral_sl2_analytic
