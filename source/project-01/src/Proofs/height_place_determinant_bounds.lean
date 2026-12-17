import Proofs.parametrization_bound_framework
import Proofs.perm_sum_determinant_bounds
import Proofs.log_derivative_polynomial_pairs
set_option autoImplicit false

namespace parametrization_bound_main_framework.aux_construction
open Matrix NumberField MvPolynomial reduction_valuation_roth E291425 hilbert_function_degree_bounds Height Sum bounded_height_framework_2 bounded_height_framework_2.V bounded_height_framework_2.V.primcodable_structure bounded_height_framework_2.algebraic_number_theory_minkowski bounded_height_framework_2.algebraic_number_theory_minkowski.approximation_teichmuller
open Fintype (card)
open Module (finrank)
open height_chain_conjectures (log_house normalized_log_height_scalar_invariant height_pow_ineq number_field_degree_positive)
noncomputable section
variable {F : Type} [Field F] [NumberField F]

theorem swap_sum_components {ι κ : Type} [Fintype ι] [Fintype κ] {a : ι → F} {b : κ → F} (ha : a ≠ 0) (hb : b ≠ 0) {N : ℕ} (hN : 0 < N)
    (hi : ∀ (v : InfinitePlace F) i, ∃ k, v (a i) ≤ N * v (b k)) (hf : ∀ (w : FinitePlace F) i, ∃ k, w (a i) ≤ w (b k)) :
    log_house a ≤ log_house b + 2 * Real.log N := by
  have f : ∀ w : FinitePlace F, ⨆ i, w (a i) ≤ w ((1 : F) ^ 0) * ⨆ i, w (b i) := fun w => by
    rw [pow_zero, map_one, one_mul]
    exact Real.iSup_le (fun i => (hf w i).elim fun k h => h.trans (le_ciSup (f := fun k => w (b k)) (Finite.bddAbove_range _) k))
      (Real.iSup_nonneg fun _ => apply_nonneg _ _)
  have := height_inequality_with_finite_sets (B := Unit) (κ := Empty) ha hb (fun _ => 1) (fun _ => Empty.elim) (fun _ => ⟨one_ne_zero, (·.elim)⟩) 0
    (fun _ _ => by simp [height_correction_sum]) 0 0 N hN (fun v => ⟨(), by
      rw [pow_zero, map_one, one_mul]
      exact Real.iSup_le (fun i => (hi v i).elim fun k h => h.trans (mul_le_mul_of_nonneg_left
        (le_ciSup (f := fun k => v (b k)) (Finite.bddAbove_range _) k) N.cast_nonneg))
        (mul_nonneg N.cast_nonneg (Real.iSup_nonneg fun _ => apply_nonneg _ _))⟩)
    (fun w => ⟨(), (mul_le_of_le_one_left (Real.iSup_nonneg fun _ => apply_nonneg _ _) (finite_place_bounded_by_one_reduction_valuation_roth w N)).trans (f w)⟩) ∅ ∅
    (fun _ h => absurd h (Finset.notMem_empty _)) fun w _ => ⟨(), (·.elim), f w⟩
  rw [log_house, log_house, div_add' _ _ _ (number_field_degree_positive F).ne']
  refine div_le_div_of_nonneg_right ?_ (number_field_degree_positive F).le
  simp only [Nat.cast_zero, zero_mul, add_zero] at this
  linarith
theorem height_of_product_is_sum {α ι : Type} [Fintype α] [DecidableEq α] [Fintype ι] {x : α → ι → F} (h : ∀ a, x a ≠ 0) :
    log_house (fun I : α → ι => ∏ a, x a (I a)) = ∑ a, log_house (x a) := by
  simp only [log_house]
  rw [← Finset.sum_div, logHeight_fun_prod_eq (ι := fun _ => ι) h]
theorem identity_thru_open_convex_set {R : Type} [CommRing R] {r m : ℕ} (C : Matrix (Fin m → Fin r) (Fin m → Fin r) R) (w : Fin m → Fin 2 × Fin r → Fin r → R) :
    (C.det ^ 2 ^ m) ^ (2 * r) * (∏ l, ∏ h : Fin 2, (of fun i => w l (h, i)).det) ^ (2 * r) ^ m =
      (∏ H : Fin m → Fin 2, (of fun I : Fin m → Fin r => C *ᵥ fun J => ∏ l, w l (H l, I l) (J l)).det) ^ (2 * r) := by
  have e : (∏ l, ∏ h : Fin 2, (of fun i => w l (h, i)).det) ^ (2 * r) ^ m =
      (∏ H : Fin m → Fin 2, (of fun I J : Fin m → Fin r => ∏ l, w l (H l, I l) (J l)).det) ^ (2 * r) := by
    rw [mul_pow, pow_mul, ← transcendence_bounded_freeness.delta_function_structure.binary_product_squared_identity, pow_right_comm, pow_mul', ← Finset.prod_pow, ← Finset.prod_pow _ r]
    exact congrArg (· ^ 2) (Finset.prod_congr rfl fun H _ => (transcendence_bounded_freeness.delta_function_structure.kronecker_matrix_det_power m fun l => of fun i => w l (H l, i)).symm)
  rw [e, ← mul_pow, show C.det ^ 2 ^ m = ∏ _H : Fin m → Fin 2, C.det by simp, ← Finset.prod_mul_distrib]
  refine congrArg (· ^ _) (Finset.prod_congr rfl fun H _ => ?_)
  rw [mul_comm, ← det_transpose C, ← det_mul]
  exact congrArg det (Matrix.ext fun I K => by simp [mul_apply, mulVec, dotProduct, mul_comm])
theorem sum_of_determinant_heights_bound {r m : ℕ} (hr : 0 < r) (C : Matrix (Fin m → Fin r) (Fin m → Fin r) F) (w : Fin m → Fin 2 × Fin r → Fin r → F)
    (π : Fin m → Equiv.Perm (Fin 2 × Fin r)) (Θ : ℝ) (hC : C.det ≠ 0) (hw : ∀ l h, (of fun i => w l (h, i)).det ≠ 0)
    (hΘ : ∀ i : Fin m → Fin 2 × Fin r, log_house (C *ᵥ fun J => ∏ l, w l (i l) (J l)) ≤ Θ) :
    ∑ l, log_house ![∏ h : Fin 2, (of fun i => w l (h, i)).det, ∏ h : Fin 2, (of fun i => w l (π l (h, i))).det] ≤ 2 * r * (Θ + m * r) := by
  have : Nonempty (Fin r) := ⟨⟨0, hr⟩⟩
  have h0 : ∀ l p, ∃ j, w l p j ≠ 0 := fun l p => not_forall.1 fun e => hw l p.1 (det_eq_zero_of_row_eq_zero p.2 e)
  choose j hj using h0
  obtain ⟨ρ, poly_f, r1⟩ : ∃ ρ : Fin m → Fin 2 → Equiv.Perm (Fin 2 × Fin r), (∀ l, ρ l 0 = 1) ∧ ∀ l, ρ l 1 = π l :=
    ⟨fun l => ![1, π l], fun _ => rfl, fun _ => rfl⟩
  let d : Fin m → Fin 2 → F := fun l a => ∏ h : Fin 2, (of fun i => w l (ρ l a (h, i))).det
  have d0 : ∀ l, d l 0 ≠ 0 := fun l => Finset.prod_ne_zero_iff.2 fun h _ => by rw [poly_f]; exact hw l h
  let b : (Fin m → Fin 2 × Fin r) → (Fin m → Fin r) → F := fun i => C *ᵥ fun J => ∏ l, w l (i l) (J l)
  have index_three : ∀ i, b i ≠ 0 := fun i e => Finset.prod_ne_zero_iff.2 (fun l _ => hj l (i l))
    (congrFun (eq_zero_of_mulVec_eq_zero hC e) fun l => j l (i l))
  choose k hk using fun i => Function.ne_iff.1 (index_three i)
  let e : (Fin m → Fin 2) → (Fin m → Fin 2) × (Fin m → Fin r) ≃ (Fin m → Fin 2 × Fin r) := fun A =>
    (Equiv.arrowProdEquivProdArrow (Fin m) (fun _ => Fin 2) fun _ => Fin r).symm.trans (Equiv.piCongrRight fun l => ρ l (A l))
  let z : (Fin m → Fin 2) → F := fun A => ∏ H, (of fun I => b (e A (H, I))).det
  have g_at_base := pow_ne_zero (2 * r) (pow_ne_zero (2 ^ m) hC)
  have h3 : (C.det ^ 2 ^ m) ^ (2 * r) • (fun A : Fin m → Fin 2 => ∏ l, d l (A l)) ^ (2 * r) ^ m = z ^ (2 * r) :=
    _root_.funext fun A => identity_thru_open_convex_set C fun l p => w l (ρ l (A l) p)
  have h4 := congrArg log_house h3
  rw [normalized_log_height_scalar_invariant _ g_at_base, height_pow_ineq, height_pow_ineq, height_of_product_is_sum fun l e => d0 l (congrFun e 0)] at h4
  have h5 := swap_sum_components (a := z) (b := fun J : _ → _ => ∏ i, b i (J i)) (N := (card (Fin m → Fin r) ^ card (Fin m → Fin r)) ^ card (Fin m → Fin 2))
    (fun q => mul_ne_zero g_at_base (pow_ne_zero _ (Finset.prod_ne_zero_iff.2 fun l _ => d0 l))
      ((congrFun h3 0).trans (by rw [q]; exact zero_pow (by omega))))
    (fun q => Finset.prod_ne_zero_iff.2 (fun i _ => hk i) (congrFun q k)) (pow_pos (pow_pos Fintype.card_pos _) _)
    (fun v A => by rw [Nat.cast_pow]; exact implies_loc v.1 (perm_sum_abs_value_bound v.1) b (e A))
    fun v A => (implies_loc v.1 (finite_place_perm_sum_bound v) b (e A)).imp fun J h => h.trans_eq (by rw [one_pow, one_mul]; rfl)
  have reduction_coordinate_height_dichotomy := Finset.sum_le_card_nsmul .univ (fun i => log_house (b i)) Θ fun i _ => hΘ i
  rw [height_of_product_is_sum index_three] at h5
  simp only [Finset.card_univ, Fintype.card_fun, Fintype.card_prod, Fintype.card_fin, nsmul_eq_mul, Nat.cast_pow, Nat.cast_mul,
    Nat.cast_ofNat, Real.log_pow, mul_pow] at h4 h5 reduction_coordinate_height_dichotomy
  have r' : (0 : ℝ) < r := Nat.cast_pos.2 hr
  have h7 := mul_le_mul_of_nonneg_left (r_log_bound r') (by positivity : (0 : ℝ) ≤ 2 ^ m * r ^ m * m)
  refine le_of_eq_of_le (Finset.sum_congr rfl fun l _ => congrArg log_house (_root_.funext (Fin.forall_fin_two.2 ⟨?_, ?_⟩)))
    (le_of_mul_le_mul_left (h4.trans_le ?_) (by positivity))
  · simp only [d, poly_f]; rfl
  · simp only [d, r1]; rfl
  rw [mul_left_comm]
  exact mul_le_mul_of_nonneg_left (by linarith) (by positivity)
theorem det : hypothesis_a := fun r m C w π Θ hC hw _ hΘ => by
  rcases r.eq_zero_or_pos with rfl | hr
  · refine (Finset.sum_eq_zero fun l _ => ?_).trans_le (by simp)
    rw [← height_const_zero (ι := Fin 2) 1]
    exact congrArg weighted_sum_sieve_parameters_and_approximation (_root_.funext fun h => by fin_cases h <;> simp)
  obtain ⟨K, C, w, rfl, rfl⟩ : ∃ (K : number_field_data) (C' : Matrix _ _ K.F) (w' : Fin m → Fin 2 × Fin r → Fin r → K.F),
      C = C'.map (algebraMap K.F dual_algebraic_closure_Q) ∧ w = fun l p i => algebraMap K.F dual_algebraic_closure_Q (w' l p i) :=
    let x := Sum.elim (fun p : (Fin m → Fin r) × (Fin m → Fin r) => C p.1 p.2) fun p : Fin m × (Fin 2 × Fin r) × Fin r => w p.1 p.2.1 p.2.2
    ⟨.gen x, of fun I J => ⟨_, number_field_data.mem_3 x (inl (I, J))⟩, fun l p i => ⟨_, number_field_data.mem_3 x (inr (l, p, i))⟩, rfl, rfl⟩
  have e : ∀ {ι : Type} [Fintype ι] (x : ι → K.F) y, (∀ i, y i = algebraMap K.F dual_algebraic_closure_Q (x i)) → weighted_sum_sieve_parameters_and_approximation y = log_house x := fun x y h =>
    (congrArg weighted_sum_sieve_parameters_and_approximation (_root_.funext h)).trans (norm_compatible_with_embedding K x)
  have d : ∀ l (f : Fin r → Fin 2 × Fin r), (of fun i j => algebraMap K.F dual_algebraic_closure_Q (w l (f i) j)).det =
      algebraMap K.F dual_algebraic_closure_Q (of fun i => w l (f i)).det := fun l f => ((algebraMap K.F dual_algebraic_closure_Q).map_det (of fun i => w l (f i))).symm
  refine (Finset.sum_congr rfl fun l _ => e _ _ (Fin.forall_fin_two.2 ⟨?_, ?_⟩)).trans_le (sum_of_determinant_heights_bound hr C w π Θ
    (fun z => hC (((algebraMap K.F dual_algebraic_closure_Q).map_det C).symm.trans ((congrArg _ z).trans (map_zero _))))
    (fun l h z => (hw l h).1 ((d l _).trans ((congrArg _ z).trans (map_zero _)))) fun i => (e _ _ fun I => ?_).ge.trans (hΘ i))
  · exact (Finset.prod_congr rfl fun (h : Fin 2) _ => d l fun i => (h, i)).trans (map_prod _ _ .univ).symm
  · exact (Finset.prod_congr rfl fun (h : Fin 2) _ => d l fun i => π l (h, i)).trans (map_prod _ _ .univ).symm
  rw [RingHom.map_mulVec]
  exact congrArg (fun v => (_ *ᵥ v) I) (_root_.funext fun J => (map_prod _ _ _).symm)

section
variable {σ : Type} {g k : ℕ} {P Q : MvPolynomial σ ℤ}
theorem monotone_in_exponent_height_place_bounds_3 (h : bounded_height_number_field_conditions g P) (l : g ≤ k) : bounded_height_number_field_conditions k P := (trace_ball σ σ g k P P).1 l h
theorem base_parameter_b {m : ℤ} (h : m.natAbs ≤ 2 ^ g) : bounded_height_number_field_conditions g (C m : MvPolynomial σ ℤ) := (trace_ball σ σ g g 0 0).2.2.2.1 m h
theorem bounded_function_finset (h : bounded_height_number_field_conditions g P) (h' : bounded_height_number_field_conditions k Q) : bounded_height_number_field_conditions (g + k) (P * Q) := (trace_ball σ σ g k P Q).2.2.2.2.2.2.1 h h'
theorem perm_on_tagged_product (h : bounded_height_number_field_conditions g P) : ∀ i, bounded_height_number_field_conditions (g * i) (P ^ i)
  | 0 => (pow_zero P).symm ▸ base_parameter_b (m := 1) le_rfl
  | i + 1 => (pow_succ P i).symm ▸ bounded_function_finset (perm_on_tagged_product h i) h
theorem prod_basis_fun_def {f : ℕ → MvPolynomial σ ℤ} : ∀ n, (∀ i < n, bounded_height_number_field_conditions g (f i)) → bounded_height_number_field_conditions (g + n) (∑ i ∈ .range n, f i)
  | 0, _ => (trace_ball σ σ g 0 0 0).2.1
  | n + 1, h => (Finset.sum_range_succ f n).symm ▸ (trace_ball σ σ (g + n) 0 _ _).2.2.2.2.2.1 (prod_basis_fun_def n fun i l => h i (by omega))
    (monotone_in_exponent_height_place_bounds_3 (h n (by omega)) (by omega))
theorem b_prime_anticommutes_with_a {p : Polynomial ℤ} {n : ℕ} (h : bounded_height_number_field_conditions g P) (d : p.natDegree ≤ n) (c : ∀ i, (p.coeff i).natAbs ≤ 2 ^ k) :
    bounded_height_number_field_conditions (k + g * n + (n + 1)) (Polynomial.aeval P p) := by
  rw [Polynomial.aeval_eq_sum_range' (Nat.lt_succ_of_le d)]
  exact prod_basis_fun_def _ fun i l => (smul_eq_C_mul (P ^ i) (p.coeff i)).symm ▸ bounded_function_finset (base_parameter_b (c i)) (monotone_in_exponent_height_place_bounds_3 (perm_on_tagged_product h i) (Nat.mul_le_mul_left _ (by omega)))
end
theorem b_prime_decomposition (g : ℕ) : ∃ E : ℕ → ℕ, E (T 4 g) ≤ T 18 g ∧ additive_point_functor.polynomial_height_and_nat_abs_sum E := by
  refine ⟨_, ?_, scaled_difference⟩
  refine T_inequality_via_sum_indices 14 4 ?_
  generalize T 4 g = R
  have a : Le 6 R (((R + 1) ^ 3 + 1) ^ 5) := ((((Le.le_of_le_R (j := 0) le_rfl).add Le.le_of_le_default).pow Le.le_of_le_default).add Le.le_of_le_default).pow Le.le_of_le_default
  have b : Le 6 R (10 ^ 15) := Le.pow (j := 4) Le.le_of_le_default Le.le_of_le_default
  have c := b.mul a
  generalize 10 ^ 15 * ((R + 1) ^ 3 + 1) ^ 5 = Z at c ⊢
  exact (Le.pow Le.le_of_le_default (Le.pow Le.le_of_le_default (Le.pow Le.le_of_le_default c))).add Le.le_of_le_default
attribute [local irreducible] T in
theorem modified_evaluation_map : auxiliary_log_derivative_bound := fun E Λ B _ _ _ _ n g mu y u H c ⟨d, dl, N, theta_nonvanishing_bound, C_valuation_submodule_constructions_5, hm⟩ bu H0 hy ne v j ratio_le_sum_cross hj α β => by
  classical
  have n0 : (N : E) ≠ 0 := Nat.cast_ne_zero.2 theta_nonvanishing_bound.ne'
  have n1 : (1 : ℝ) ≤ N := Nat.one_le_cast.2 theta_nonvanishing_bound
  have infinite_place_nat_eq_id : ∀ p : InfinitePlace E, p N = N := fun p => by rw [← p.norm_embedding_eq]; simp
  have value_group_invariant_under_reindexing : ∀ l (p : InfinitePlace E), p (N * mu l) ≤ (N * N : ℕ) := fun l p => by
    rw [map_mul, infinite_place_nat_eq_id, Nat.cast_mul]; exact mul_le_mul_of_nonneg_left ((hm l).2 p) N.cast_nonneg
  choose P p1 p2 main_composite_result_height_bounds primrec2_pair_fst using fun l => dual_annihilator_of_submodule d (mul_pos theta_nonvanishing_bound theta_nonvanishing_bound) (hm l).1 (value_group_invariant_under_reindexing l)
  obtain ⟨𝓔, hE, neg_j_times_tau⟩ := b_prime_decomposition g
  obtain ⟨x, hx⟩ : ∃ x, x = Sum.elim y mu := ⟨_, rfl⟩
  have G : ∀ {a} j, a ≤ g → Le j (T 0 g) a := fun _ h => .le_of_le_R (T_lower_bound_via_x 0 h)
  obtain ⟨ρ, poly_f, r1, t, r2, real_inequality_convexity⟩ : ∃ ρ : Λ → MvPolynomial (Fin n ⊕ Λ) ℤ, (∀ l, bounded_height_number_field_conditions (T 4 g) (ρ l)) ∧ (∀ l, aeval x (ρ l) = 0) ∧
      ∃ t : Λ → E, (∀ l, t l ≠ 0) ∧ ∀ l o, aeval x (pderiv o (ρ l)) = if inr l = o then t l else 0 := by
    have q : ∀ l, aeval x (C (N : ℤ) * X (inr l) : MvPolynomial (Fin n ⊕ Λ) ℤ) = N * mu l := fun l => by simp [hx]
    refine ⟨fun l => Polynomial.aeval (C (N : ℤ) * X (inr l)) (P l), fun l => monotone_in_exponent_height_place_bounds_3 (b_prime_anticommutes_with_a (bounded_function_finset (base_parameter_b (g := g) (C_valuation_submodule_constructions_5.trans Nat.lt_two_pow_self.le))
      ((trace_ball _ Λ 0 0 0 0).2.2.1 _)) (p1 l) fun i => (p2 l i).trans (Nat.pow_le_pow_right two_pos (?_ : _ ≤ (N * N + 1) * g))) (le_trans ?_
        (T_inequality_via_sum_indices 4 0 ((((G 0 C_valuation_submodule_constructions_5).mul (G 0 C_valuation_submodule_constructions_5)).add ((G 0 le_rfl).add (.le_of_le_default (a := 4)))).mul (.mono ((G 0 le_rfl).add (.le_of_le_default (a := 1))))).mono)),
      fun l => (Polynomial.aeval_algHom_apply _ _ _).symm.trans ((q l).symm ▸ main_composite_result_height_bounds l), _, fun l => mul_ne_zero (primrec2_pair_fst l) n0, fun l o => ?_⟩
    · exact (add_one_mul _ _).ge
    · nlinarith [Nat.zero_le (N * N)]
    rw [shift_deriv, q, pderiv_C_mul, pderiv_X, Pi.single_apply]
    split_ifs <;> simp
  rw [← hx] at ratio_le_sum_cross hj
  obtain rfl : (fun b => cauchy_determinant (fun k : B × Fin n => v k.1 k.2) (fun s k => aeval x (pderiv (inl s) (u k.1 k.2))) fun i => (b, i)) = j :=
    _root_.funext fun b => (hj b).2.symm
  have cs : card (Fin n ⊕ Λ) ≤ g := by rw [Fintype.card_sum, Fintype.card_fin]; omega
  refine ((neg_j_times_tau (T 4 g) _ Λ (B × Fin n) ρ (fun k => u k.1 k.2) (fun _ => 1) (by
      rw [Fintype.card_prod, Fintype.card_fin]
      exact T_inequality_via_sum_indices 2 0 ((G 1 cs).add ((G 0 (by omega)).mul (G 0 (by omega)))))
    (fun i => monotone_in_exponent_height_place_bounds_3 (poly_f i) (Nat.lt_two_pow_self.le.trans Nat.lt_two_pow_self.le))
    (fun k => ⟨monotone_in_exponent_height_place_bounds_3 (bu _ _) (shifted_iterate_le_self 4 g), base_parameter_b (m := 1) Nat.one_le_two_pow⟩) E x
    (fun s => Sum.elim (fun t => if s = t then 1 else 0) 0) (fun k => v k.1 k.2) (fun s k => aeval x (pderiv (inl s) (u k.1 k.2))) ⟨r1, by
      rw [show (Matrix.of fun i j => aeval x (pderiv (inr j) (ρ i))) = .diagonal t from
        Matrix.ext fun i j => by simp [real_inequality_convexity, diagonal_apply], det_diagonal]
      exact Finset.prod_ne_zero_iff.2 fun i _ => r2 i, fun _ _ => rfl, fun s i => by simp [Fintype.sum_sum_type, real_inequality_convexity]⟩
    (fun k => by simp [ratio_le_sum_cross]) fun s k => by simp [Fintype.sum_sum_type]).resolve_left
      (fun ⟨Q, q0, field_extension_valuation_closure, existence_of_t_and_pi⟩ => ne ⟨Q, q0, monotone_in_exponent_height_place_bounds_3 field_extension_valuation_closure (T_monotone_in_both_args hE), by rwa [hx] at existence_of_t_and_pi⟩) (fun w i => (α w, i)) (fun w i => (β w, i))
      (fun _ => (hj _).1) fun _ => (hj _).1).trans ?_
  have d0 := number_field_degree_positive E
  have h1 := Finset.sum_le_card_nsmul .univ (fun l => logHeight₁ (x l)) (finrank ℚ E * (H + (N * N : ℕ))) fun l _ => by
    rw [logHeight₁_eq_logHeight, logHeight_swap, hx]
    refine (div_le_iff₀' d0).1 ?_
    rcases l with i | l
    · exact (hy i).trans (le_add_of_nonneg_right (Nat.cast_nonneg _))
    have := swap_sum_components (a := (N : E) • ![1, mu l]) (b := (1 : Unit → E)) (fun z => n0 ((mul_one _).symm.trans (congrFun z 0))) one_ne_zero
      (mul_pos theta_nonvanishing_bound theta_nonvanishing_bound) (fun p => Fin.forall_fin_two.2 ⟨⟨(), by simp [infinite_place_nat_eq_id, theta_nonvanishing_bound, n1]⟩, (), by simpa using value_group_invariant_under_reindexing l p⟩)
      fun p => Fin.forall_fin_two.2 ⟨⟨(), by simpa using finite_place_bounded_by_one_reduction_valuation_roth p N⟩, (), by simpa using norm_embedding_le_one p (hm l).1⟩
    rw [normalized_log_height_scalar_invariant _ n0, log_house.eq_1 1, logHeight_one, zero_div] at this
    exact this.trans (add_le_add H0 (r_log_bound (Nat.cast_pos.2 (mul_pos theta_nonvanishing_bound theta_nonvanishing_bound))))
  have h2 : N * N + 𝓔 (T 4 g) * (𝓔 (T 4 g)).factorial * 3 * (g + g) ≤ T 30 g :=
    have a : ∀ {a} j, a ≤ g → Le j (T 18 g) a := fun _ h => .le_of_le_R (T_lower_bound_via_x 18 h)
    T_inequality_via_sum_indices 6 18 (((a 4 C_valuation_submodule_constructions_5).mul (a 4 C_valuation_submodule_constructions_5)).add ((((Le.le_of_le_R hE).mul (Le.le_of_le_R hE).le_factorial).mul .le_of_le_default).mul ((a 3 le_rfl).add (a 3 le_rfl))))
  refine le_trans (add_le_add ?_ (mul_le_mul_of_nonneg_left ((hilbert_function_degree_bounds.B.automorphic_torus_weight.geometric_bound_sequence _).trans (mul_le_mul_of_nonneg_left
    (add_le_add (Nat.cast_le.2 d) dl) (Nat.cast_nonneg _))) d0.le)) ((mul_add _ (H + (N * N : ℕ)) _).ge.trans
      (mul_le_mul_of_nonneg_left ((add_assoc _ _ _).trans_le (add_le_add le_rfl (by exact_mod_cast h2))) d0.le))
  rw [one_div_mul_eq_div, div_le_iff₀' (by positivity), ← Nat.cast_succ, ← nsmul_eq_mul]
  exact h1.trans (nsmul_le_nsmul_left (by positivity) ((T_lower_bound_via_x 4 cs).trans (Nat.le_succ _)))

end
end parametrization_bound_main_framework.aux_construction
