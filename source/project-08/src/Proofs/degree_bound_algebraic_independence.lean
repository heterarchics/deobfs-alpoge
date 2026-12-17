module
public import Proofs.height_bound_conjecture
public import Proofs.specialization_height_bound

@[expose] public section

noncomputable section
namespace bounded_height_framework.V.algebraic_independence_bounding.constructible_set_conclusion_bundle
open diophantine_approximation_height_bounds NumberField MvPolynomial bounded_height_framework.V.algebraic_independence_bounding bounded_height_framework.V.height_bound_specialization bounded_height_framework.V.height_bound_specialization.weak_weight_structure

namespace auxiliary_nonvanishing_statement

theorem integrality_degree_monotone_polynomial_homogenization_lift {σ : Type} {g g' : ℕ} {p : MvPolynomial σ ℤ} (h : main_estimates_and_descent g p) (hg : g ≤ g') :
    main_estimates_and_descent g' p :=
  ⟨h.1.trans hg, h.2.trans (Nat.pow_le_pow_right two_pos hg)⟩

theorem approximation_monotone_in_degree_approximation_ring_operations {τ K : Type} [CommRing K] {y : τ → K} {x : K} {g g' : ℕ} (h : bounded_dependence_with_constant g y x)
    (hg : g ≤ g') : bounded_dependence_with_constant g' y x := by
  obtain ⟨H, hH, hb, he⟩ := h
  exact ⟨H, hH, integrality_degree_monotone_polynomial_homogenization_lift hb hg, he⟩

theorem pred_holds_for_one {σ : Type} (g : ℕ) : main_estimates_and_descent g (1 : MvPolynomial σ ℤ) := by
  refine ⟨by rw [totalDegree_one]; exact Nat.zero_le _, ?_⟩
  simp [support_one, Nat.one_le_two_pow]

theorem eval_degree_bound_at_infinite_place {σ : Type} {g : ℕ} {p : MvPolynomial σ ℤ} (hp : main_estimates_and_descent g p) {F : Type} [Field F]
    [NumberField F] (w : InfinitePlace F) (ξ : σ → F) (hξ : ∀ j, w (ξ j) ≤ 1) : w (aeval ξ p) ≤ (2 ^ g : ℕ) := by
  have log_height_bound : ∀ v, w (aeval ξ (monomial v (p.coeff v))) ≤ ((p.coeff v).natAbs : ℝ) := by
    intro v
    rw [aeval_monomial, map_mul, algebraMap_int_eq, eq_intCast, infinite_place_int_eq_abs]
    have h1 : w (v.prod fun n e => ξ n ^ e) ≤ 1 := by
      rw [Finsupp.prod, map_prod]
      exact Finset.prod_le_one₀ (fun _ _ => apply_nonneg _ _) fun n _ => by
        rw [map_pow]; exact pow_le_one₀ (apply_nonneg _ _) (hξ n)
    calc |((p.coeff v : ℤ) : ℝ)| * w (v.prod fun n e => ξ n ^ e) ≤ |((p.coeff v : ℤ) : ℝ)| * 1 :=
          mul_le_mul_of_nonneg_left h1 (abs_nonneg _)
      _ = ((p.coeff v).natAbs : ℝ) := by rw [mul_one, Nat.cast_natAbs, Int.cast_abs]
  calc w (aeval ξ p) = w (∑ v ∈ p.support, aeval ξ (monomial v (p.coeff v))) := by
        conv_lhs => rw [p.as_sum]
        rw [map_sum]
    _ ≤ ∑ v ∈ p.support, w (aeval ξ (monomial v (p.coeff v))) := w.1.sum_le _ _
    _ ≤ ∑ v ∈ p.support, ((p.coeff v).natAbs : ℝ) := Finset.sum_le_sum fun v _ => log_height_bound v
    _ ≤ (2 ^ g : ℕ) := by rw [← Nat.cast_sum]; exact_mod_cast hp.2

abbrev mk_indep_data (P : Pair) (T : Fin P.n → Fin (P.M + 1)) (h : AlgebraicIndependent ℚ (P.x ∘ T)) : alg_indep_data_algebraic_independence_bounding :=
  { K := P.K, τ := Fin P.n, y := P.x ∘ T, indep := h }

theorem zero_level_eval_is_aeval (P : Pair) (p : MvPolynomial (Fin (P.M + 1)) ℤ) : eval_ratio_polynomial P 0 p = aeval P.x p := by
  simp only [eval_ratio_polynomial, P.x_zero, div_one]

theorem nonzero_denominator_exists {P : Pair} {m k N : ℕ} {f : Fin N → P.K} (C : height_bound_specialization.auxiliary_decomposition_data_height_bound_specialization P m k f) :
    ∃ t, C.adjoin_subalgebra t = 0 ∧ aeval P.x (C.s t) ≠ 0 := by
  by_contra h
  push Not at h
  have hp := C.partition 0
  rw [Finset.sum_eq_zero] at hp
  · exact (Nat.cast_ne_zero.2 C.den_pos.ne') hp.symm
  · intro t ht
    rw [Finset.mem_filter] at ht
    rw [zero_level_eval_is_aeval, map_mul, h t ht.2, mul_zero]

theorem coefficient_formula_at_valid_index {P : Pair} {m k N : ℕ} {f : Fin N → P.K} (C : height_bound_specialization.auxiliary_decomposition_data_height_bound_specialization P m k f) {t : Fin C.finsupp_from_box}
    (ht : C.adjoin_subalgebra t = 0) (hs : aeval P.x (C.s t) ≠ 0) (i : Fin N) :
    f i = (aeval P.x (C.s t))⁻¹ * ∑ a, aeval P.x (C.c t i a) * ∏ l, P.determinant_ratio (C.u t a l) := by
  have he := C.expand t i
  simp only [ht, zero_level_eval_is_aeval, P.x_zero, one_pow, div_one] at he
  rw [← he, inv_mul_cancel_left₀ hs]

theorem sum_via_matrix_det {ι K : Type} [Fintype ι] [DecidableEq ι] [Field K] (v : ι → K) :
    ∑ a, v a = (1 + Matrix.replicateCol Unit v * Matrix.replicateRow Unit fun _ => (1 : K)).det + -1 := by
  rw [Matrix.det_one_add_replicateCol_mul_replicateRow]
  simp [dotProduct]

theorem partition_function_as_sum {ι K : Type} [Fintype ι] [DecidableEq ι] [Field K] (v : ι → K) (a b : ι) :
    (1 + Matrix.replicateCol Unit v * Matrix.replicateRow Unit fun _ => (1 : K) : Matrix ι ι K) a b =
      ((if a = b then 1 else 0 : ℤ) : K) + v a := by
  simp only [Matrix.add_apply, Matrix.one_apply, Matrix.mul_apply, Matrix.replicateCol_apply,
    Matrix.replicateRow_apply, Finset.univ_unique, Finset.sum_singleton, mul_one]
  split_ifs <;> simp

theorem product_via_diagonal_det {μ K : Type} [Fintype μ] [DecidableEq μ] [Field K] (c : K) (J : μ → K) :
    c * ∏ l, J l = (Matrix.diagonal fun o : Option μ => o.elim c J).det := by
  rw [Matrix.det_diagonal, Fintype.prod_option]
  rfl


theorem plus_two_bounded_by_l {M N p t m n g B : ℕ} (hM : M ≤ g) (hN : N ≤ g) (hp : p ≤ g) (ht : t ≤ g) (hm : m ≤ g)
    (hn : n ≤ g + 1) (hB : g + 2 ≤ B) (integrality_adjoint_kernel_2 : 4 ≤ B) :
    M + 1 + (M + 1) + (N + 2 + (p * (t * m) + p * (t * m) + (p * (t * (m * n)) + p * (t * (m * n))))) ≤
      B ^ 6 := by
  have h1 : p * (t * m) ≤ B * B * B := by
    rw [← Nat.mul_assoc]; exact Nat.mul_le_mul (Nat.mul_le_mul (by omega) (by omega)) (by omega)
  have h2 : p * (t * (m * n)) ≤ B * B * B * B := by
    rw [show p * (t * (m * n)) = p * (t * m) * n by ring]; exact Nat.mul_le_mul h1 (by omega)
  have h3 : B * B * B ≤ B * B * B * B := Nat.le_mul_of_pos_right _ (by omega)
  have h4 : B ≤ B * B * B * B := by nlinarith
  have h5 : 8 * (B * B * B * B) ≤ B ^ 6 := by
    have : 8 ≤ B * B := by nlinarith
    calc 8 * (B * B * B * B) ≤ B * B * (B * B * B * B) := Nat.mul_le_mul_right _ this
      _ = B ^ 6 := by ring
  omega

theorem count_scaled {x d p t g B : ℕ} (hx : x ≤ B * B * B) (hd : d ≤ B) (hp : p ≤ B) (ht : t ≤ B) (hg : 2 ^ g ≤ B)
    (integrality_adjoint_kernel_2 : 4 ≤ B) : x + d * (p * t * 2 ^ g * 2 ^ g + 1) ≤ B ^ 6 := by
  have h1 : p * t * 2 ^ g * 2 ^ g ≤ B * B * B * B :=
    Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul hp ht) hg) hg
  have h2 : d * (p * t * 2 ^ g * 2 ^ g + 1) ≤ B * (B * B * B * B + 1) := Nat.mul_le_mul hd (by omega)
  have e : B ^ 6 = B * (B * B * B * B * B) := by ring
  have h3 : B * B * B ≤ B * B * B * B * B :=
    calc B * B * B = B * B * B * 1 := (mul_one _).symm
      _ ≤ B * B * B * (B * B) := Nat.mul_le_mul_left _ (by nlinarith)
      _ = B * B * B * B * B := by ring
  have h4 : B ≤ B * B * B * B * B := by nlinarith
  have h5 : 4 * (B * B * B * B * B) ≤ B * (B * B * B * B * B) := Nat.mul_le_mul_right _ integrality_adjoint_kernel_2
  have reduction_coordinate_height_dichotomy : B * (B * B * B * B + 1) = B * B * B * B * B + B := by ring
  rw [e]
  omega

theorem poly_pow_le_exp_bound {G : ℕ → ℕ} (hG : good_function_structure_probabilistic_independence_bounds G) {B : ℕ} (integrality_adjoint_kernel_2 : 4 ≤ B) : B ^ 6 ≤ G B :=
  calc B ^ 6 ≤ B ^ (B + 2) := Nat.pow_le_pow_right (by omega) (by omega)
    _ ≤ (B + 2) ^ (B + 2) := Nat.pow_le_pow_left (by omega) _
    _ ≤ G B := hG.2 B

end auxiliary_nonvanishing_statement

open auxiliary_nonvanishing_statement in
theorem restated_growth_bound : implication_chain_step_13_height_bound_implication_chain_2 := by
  classical
  intro G G' hL hS g P T m k N f C hf hP hD hC
  obtain ⟨h_extra_21, h_intro_var_42, -, -, -, -, -, h_theta_transform, -⟩ := hS
  obtain ⟨h_bounded_2, hGG'⟩ := hL
  have hle : ∀ b, b ≤ G b := fun b =>
    ((Nat.le_add_right b 2).trans (Nat.le_self_pow (by omega) _)).trans (h_bounded_2.2 b)
  have hmono : ∀ {i j : ℕ}, i ≤ j → G^[i] g ≤ G^[j] g := fun hij =>
    Monotone.monotone_iterate_of_le_map h_bounded_2.1 (hle g) hij
  have hs : ∀ i, G (G^[i] g) = G^[i + 1] g := fun i => (Function.iterate_succ_apply' G i g).symm
  have hB : (g + 2) ^ (g + 2) ≤ G g := h_bounded_2.2 g
  have etale_lifting_3 : g + 2 ≤ G g := (Nat.le_self_pow (by omega) _).trans hB
  have integrality_adjoint_kernel_2 : 4 ≤ G g := by
    have h1 : (g + 2) ^ 2 ≤ (g + 2) ^ (g + 2) := Nat.pow_le_pow_right (by omega) (by omega)
    nlinarith
  have hBg : 2 ^ g ≤ G g :=
    ((Nat.pow_le_pow_left (by omega : 2 ≤ g + 2) g).trans (Nat.pow_le_pow_right (by omega) (by omega))).trans hB
  have hg2 : ∀ {i}, 1 ≤ i → g + 2 ≤ G^[i] g := fun hi => etale_lifting_3.trans (hmono hi)
  have htop : G (G g) ≤ G' g := (hmono (by norm_num : 2 ≤ 99)).trans (hGG' g)
  have hind : AlgebraicIndependent ℚ (P.x ∘ T) := hP.2.1
  let E := mk_indep_data P T hind
  have hx : ∀ b, bounded_dependence_with_constant g (P.x ∘ T) (P.x b) := hP.2.2.1
  have up : ∀ {i j : ℕ} {a : P.K}, bounded_dependence_with_constant (G^[i] g) (P.x ∘ T) a → i ≤ j → bounded_dependence_with_constant (G^[j] g) (P.x ∘ T) a :=
    fun h hij => approximation_monotone_in_degree_approximation_ring_operations h (hmono hij)
  have hx0 : ∀ i, bounded_dependence_with_constant (G^[i] g) (P.x ∘ T) (P.x 0) := fun i => up (i := 0) (hx 0) (Nat.zero_le i)
  have add : ∀ {i} {a b : P.K}, bounded_dependence_with_constant (G^[i] g) (P.x ∘ T) a → bounded_dependence_with_constant (G^[i] g) (P.x ∘ T) b →
      bounded_dependence_with_constant (G^[i + 1] g) (P.x ∘ T) (a + b) := fun ha hb => by rw [← hs]; exact (h_extra_21 E _ _ _ ha hb).1
  have mul : ∀ {i} {a b : P.K}, bounded_dependence_with_constant (G^[i] g) (P.x ∘ T) a → bounded_dependence_with_constant (G^[i] g) (P.x ∘ T) b →
      bounded_dependence_with_constant (G^[i + 1] g) (P.x ∘ T) (a * b) := fun ha hb => by rw [← hs]; exact (h_extra_21 E _ _ _ ha hb).2.1
  have inv : ∀ {i} {a : P.K}, bounded_dependence_with_constant (G^[i] g) (P.x ∘ T) a → bounded_dependence_with_constant (G^[i + 1] g) (P.x ∘ T) a⁻¹ :=
    fun ha => by rw [← hs]; exact (h_extra_21 E _ _ _ ha ha).2.2.2.1
  have card_le_pow_self : ∀ i (c : ℤ), c.natAbs ≤ 1 → bounded_dependence_with_constant (G^[i + 1] g) (P.x ∘ T) (c : P.K) := fun i c hc => by
    rw [← hs]; exact (h_extra_21 E _ _ _ (hx0 i) (hx0 i)).2.2.2.2.2 c (hc.trans Nat.one_le_two_pow)
  have det : ∀ {i} {ι : Type} [Fintype ι] [DecidableEq ι] (A : Matrix ι ι P.K), Fintype.card ι ≤ G^[i] g →
      (∀ a b, bounded_dependence_with_constant (G^[i] g) (P.x ∘ T) (A a b)) → bounded_dependence_with_constant (G^[i + 1] g) (P.x ∘ T) A.det := fun A hc hA => by
    rw [← hs]; exact (h_intro_var_42 E _ _).2 A hc hA
  have poly : ∀ p : MvPolynomial (Fin (P.M + 1)) ℤ, main_estimates_and_descent g p → bounded_dependence_with_constant (G^[1] g) (P.x ∘ T) (aeval P.x p) :=
    fun p hp => by
      rw [Function.iterate_one]
      exact (h_intro_var_42 E g _).1 P.x _ hx ⟨p, 1, hp, pred_holds_for_one g, by simp, by simp⟩
  have hn : P.n ≤ g + 1 := by
    have h1 := Fintype.card_le_of_injective T fun a b h => hind.injective (congrArg P.x h)
    simp only [Fintype.card_fin] at h1
    have h2 := hP.1
    omega
  obtain ⟨i₀, hi₀⟩ : ∃ i, f i ≠ 0 := by
    by_contra h
    push Not at h
    exact hf (funext h)
  have strong_kernel_prop := hC.1
  have hu : ∀ t a l i, bounded_dependence_with_constant (G^[1] g) (P.x ∘ T) (C.u t a l i) := fun t a l i => by
    rw [Function.iterate_one]; exact (h_intro_var_42 E g _).1 P.x _ hx (hC.2.2.2 t a l i)
  have hdy : ∀ j i, bounded_dependence_with_constant (G^[1] g) (P.x ∘ T) (P.shift_deriv j (P.x (T i))) := fun j i => by
    rw [hD i j]
    split_ifs
    · simpa using card_le_pow_self 0 1 (by norm_num)
    · simpa using card_le_pow_self 0 0 (by norm_num)
  have homogeneous_poly_deriv_at_zero : ∀ j {a : P.K}, bounded_dependence_with_constant (G^[1] g) (P.x ∘ T) a → bounded_dependence_with_constant (G^[2] g) (P.x ∘ T) (P.shift_deriv j a) := fun j a ha => by
    rw [← hs]
    have h1 := hg2 (i := 1) le_rfl
    exact h_theta_transform E _ (P.shift_deriv j) a ⟨(Fintype.card_fin P.n).le.trans (by omega : P.n ≤ G^[1] g),
      (Fintype.card_fin P.n).le.trans (by omega : P.n ≤ G^[1] g), hdy j⟩ ha
  have left_kernel_of_one_minus_eps : ∀ t a l, bounded_dependence_with_constant (G^[4] g) (P.x ∘ T) (P.determinant_ratio (C.u t a l)) := fun t a l => by
    unfold Pair.determinant_ratio
    have h1 := hg2 (i := 3) (by norm_num)
    refine det _ (by rw [Fintype.card_fin]; omega) fun i j => ?_
    rw [Matrix.of_apply, div_eq_mul_inv]
    exact mul (homogeneous_poly_deriv_at_zero j (hu t a l i)) (inv (hu t a l i))
  obtain ⟨t₀, ht₀, hs₀⟩ := nonzero_denominator_exists C
  have log_height_bound : ∀ i a, bounded_dependence_with_constant (G^[5] g) (P.x ∘ T) (aeval P.x (C.c t₀ i a) * ∏ l, P.determinant_ratio (C.u t₀ a l)) :=
    fun i a => by
      rw [product_via_diagonal_det]
      have h1 := hg2 (i := 4) (by norm_num)
      refine det _ (by rw [Fintype.card_option, Fintype.card_fin]; omega) fun o o' => ?_
      rw [Matrix.diagonal_apply]
      split_ifs
      · rcases o with _ | l
        · exact up (poly _ (hC.2.2.1 t₀ i a)) (by norm_num)
        · exact left_kernel_of_one_minus_eps t₀ a l
      · simpa using card_le_pow_self 3 0 (by norm_num)
  have hsum : ∀ i, bounded_dependence_with_constant (G^[8] g) (P.x ∘ T)
      (∑ a, aeval P.x (C.c t₀ i a) * ∏ l, P.determinant_ratio (C.u t₀ a l)) := fun i => by
    rw [sum_via_matrix_det]
    have h1 := hg2 (i := 6) (by norm_num)
    refine add (det _ (by rw [Fintype.card_fin]; omega) fun a b => ?_) (by simpa using card_le_pow_self 6 (-1) (by norm_num))
    rw [partition_function_as_sum]
    exact add (card_le_pow_self 4 _ (by split_ifs <;> norm_num)) (log_height_bound i a)
  have bilinear_form_sub_left : ∀ i, bounded_dependence_with_constant (G^[9] g) (P.x ∘ T) (f i) := fun i => by
    rw [coefficient_formula_at_valid_index C ht₀ hs₀ i]
    exact mul (up (inv (poly _ (hC.2.1 t₀).1)) (by norm_num)) (hsum i)
  obtain ⟨j₀, sieve_bound⟩ := P.proper
  let e := (Fintype.equivFin
    {q : Fin C.finsupp_from_box × Fin C.pseudo_rank_sum × Fin m // P.determinant_ratio (C.u q.1 q.2.1 q.2.2) ≠ 0}).symm
  let gen : (Fin (P.M + 1) ⊕ Fin (P.M + 1)) ⊕ (Fin N ⊕ Bool) ⊕
      ((Fin C.finsupp_from_box × Fin C.pseudo_rank_sum × Fin m) ⊕ (Fin C.finsupp_from_box × Fin C.pseudo_rank_sum × Fin m)) ⊕
      ((Fin C.finsupp_from_box × Fin C.pseudo_rank_sum × Fin m × Fin P.n) ⊕ (Fin C.finsupp_from_box × Fin C.pseudo_rank_sum × Fin m × Fin P.n)) → P.K :=
    Sum.elim (Sum.elim P.x fun b => (P.x b)⁻¹) <|
      Sum.elim (Sum.elim f fun c => bif c then (f i₀)⁻¹ else (aeval P.x (P.g j₀))⁻¹) <|
        Sum.elim
          (Sum.elim (fun q => P.determinant_ratio (C.u q.1 q.2.1 q.2.2))
            fun q => (P.determinant_ratio (C.u q.1 q.2.1 q.2.2))⁻¹)
          (Sum.elim (fun q => C.u q.1 q.2.1 q.2.2.1 q.2.2.2) fun q => (C.u q.1 q.2.1 q.2.2.1 q.2.2.2)⁻¹)
  have hgen : ∀ q, bounded_dependence_with_constant (G^[10] g) (P.x ∘ T) (gen q) := by
    rintro ((b | b) | (i | c) | (q | q) | (q | q))
    · exact up (i := 0) (hx b) (by norm_num)
    · exact up (inv (i := 0) (hx b)) (by norm_num)
    · exact up (bilinear_form_sub_left i) (by norm_num)
    · cases c
      · exact up (inv (poly _ (hP.2.2.2 j₀))) (by norm_num)
      · exact inv (bilinear_form_sub_left i₀)
    · exact up (left_kernel_of_one_minus_eps _ _ _) (by norm_num)
    · exact up (inv (left_kernel_of_one_minus_eps _ _ _)) (by norm_num)
    · exact up (hu _ _ _ _) (by norm_num)
    · exact up (inv (hu _ _ _ _)) (by norm_num)
  refine ⟨_, C.den * (C.finsupp_from_box * C.pseudo_rank_sum * 2 ^ g * 2 ^ g + 1), fun a => C.u (e a).1.1 (e a).1.2.1 (e a).1.2.2,
    Finset.univ.image gen, ?_, ⟨?_, ?_⟩, fun i => Finset.mem_image.2 ⟨.inr (.inl (.inl i)), Finset.mem_univ _, rfl⟩,
    Nat.mul_pos C.den_pos (Nat.succ_pos _), fun a i => hC.2.2.2 _ _ _ i, fun a => (e a).2, ?_⟩
  · refine le_trans ?_ ((poly_pow_le_exp_bound h_bounded_2 integrality_adjoint_kernel_2).trans htop)
    refine count_scaled ?_ (by omega : C.den ≤ G g) (by omega : C.finsupp_from_box ≤ G g) (by omega : C.pseudo_rank_sum ≤ G g) hBg integrality_adjoint_kernel_2
    refine (Fintype.card_subtype_le _).trans ?_
    simp only [Fintype.card_prod, Fintype.card_fin]
    rw [← Nat.mul_assoc]
    exact Nat.mul_le_mul (Nat.mul_le_mul (by omega : C.finsupp_from_box ≤ G g) (by omega : C.pseudo_rank_sum ≤ G g))
      (by omega : m ≤ G g)
  · refine (Finset.card_image_le.trans ?_).trans ((poly_pow_le_exp_bound h_bounded_2 integrality_adjoint_kernel_2).trans htop)
    simp only [Finset.card_univ, Fintype.card_sum, Fintype.card_prod, Fintype.card_fin, Fintype.card_bool]
    have hM := hP.1
    exact plus_two_bounded_by_l (by omega : P.M ≤ g) (by omega : N ≤ g) (by omega : C.finsupp_from_box ≤ g) (by omega : C.pseudo_rank_sum ≤ g)
      (by omega : m ≤ g) hn etale_lifting_3 integrality_adjoint_kernel_2
  · rintro _ hq
    obtain ⟨q, -, rfl⟩ := Finset.mem_image.1 hq
    exact approximation_monotone_in_degree_approximation_ring_operations (hgen q) ((hmono (by norm_num : 10 ≤ 99)).trans (hGG' g))
  intro F _ _ z hG
  have mem : ∀ q, gen q ∈ z.A := fun q => hG _ (Finset.mem_image_of_mem gen (Finset.mem_univ q))
  have hx : ∀ b, P.x b ∈ z.A := fun b => mem (.inl (.inl b))
  have hxi : ∀ b, (P.x b)⁻¹ ∈ z.A := fun b => mem (.inl (.inr b))
  have hf : ∀ i, f i ∈ z.A := fun i => mem (.inr (.inl (.inl i)))
  have hfi : (f i₀)⁻¹ ∈ z.A := mem (.inr (.inl (.inr true)))
  have hgi : (aeval P.x (P.g j₀))⁻¹ ∈ z.A := mem (.inr (.inl (.inr false)))
  have left_kernel_of_one_minus_eps : ∀ t a l, P.determinant_ratio (C.u t a l) ∈ z.A := fun t a l => mem (.inr (.inr (.inl (.inl (t, a, l)))))
  have hJi : ∀ t a l, (P.determinant_ratio (C.u t a l))⁻¹ ∈ z.A :=
    fun t a l => mem (.inr (.inr (.inl (.inr (t, a, l)))))
  have hu : ∀ t a l i, C.u t a l i ∈ z.A := fun t a l i => mem (.inr (.inr (.inr (.inl (t, a, l, i)))))
  have hui : ∀ t a l i, (C.u t a l i)⁻¹ ∈ z.A := fun t a l i => mem (.inr (.inr (.inr (.inr (t, a, l, i)))))
  have hy : z.val (f i₀) ≠ 0 := (rel_inv_eq_inv_val z (hf i₀) hfi hi₀).2
  choose q_parameter bound_A_by_F squared_polynomial_bound hbF huF using fun w : FinitePlace F =>
    finite_place_bound_existence P C z hx hxi hf left_kernel_of_one_minus_eps hu hui hy (R := C.den * (C.finsupp_from_box * C.pseudo_rank_sum * 2 ^ g * 2 ^ g + 1))
      (Dvd.intro _ rfl) w
  choose binary_op_e_definable aI h_sum_bound_4 h_b_in_ideal using fun w : InfinitePlace F =>
    infinite_place_bound_existence P C z hx hxi hf left_kernel_of_one_minus_eps hy (R := C.den * (C.finsupp_from_box * C.pseudo_rank_sum * 2 ^ g * 2 ^ g + 1)) w
      (fun t ξ hξ => eval_degree_bound_at_infinite_place (hC.2.1 t).2 w ξ hξ)
      (fun t i a ξ hξ => eval_degree_bound_at_infinite_place (hC.2.2.1 t i a) w ξ hξ)
      (le_trans (Nat.le_succ _) (Nat.le_mul_of_pos_left _ C.den_pos))
  refine ⟨fun h => hy (congrFun h i₀), fun a => (rel_inv_eq_inv_val z (left_kernel_of_one_minus_eps _ _ _) (hJi _ _ _) (e a).2).2,
    fun a i => (rel_inv_eq_inv_val z (hu _ _ _ _) (hui _ _ _ _) (C.unit _ _ _ i).1).2, ⟨j₀, ?_⟩,
    fun l w => e.symm ⟨(binary_op_e_definable w, aI w, l), h_sum_bound_4 w l⟩, fun l w => e.symm ⟨(q_parameter w, bound_A_by_F w, l), squared_polynomial_bound w l⟩, ?_, ?_, ?_⟩
  · rw [← (val_aeval_on_A z P.x hx (P.g j₀)).2]
    exact (rel_inv_eq_inv_val z (val_aeval_on_A z P.x hx (P.g j₀)).1 hgi sieve_bound).2
  · intro w i
    simpa only [Equiv.apply_symm_apply] using h_b_in_ideal w i
  · intro w i
    simpa only [Equiv.apply_symm_apply] using hbF w i
  · intro w hR hM l i
    simpa only [Equiv.apply_symm_apply] using huF w hR hM l i

end bounded_height_framework.V.algebraic_independence_bounding.constructible_set_conclusion_bundle
