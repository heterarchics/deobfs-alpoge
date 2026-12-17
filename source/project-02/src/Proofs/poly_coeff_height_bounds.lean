module
public import Proofs.minpoly_height_transfer

@[expose] public section

noncomputable section
namespace bounded_height_framework.V.height_bound_framework_2.weighted_family
open diophantine_approximation_height_bounds NumberField Height MvPolynomial Module bounded_height_framework.V.algebraic_independence_bounding
open Fintype (card)

private def sum_nat_abs_coeffs_height_bounds_transfer {σ : Type} (P : MvPolynomial σ ℤ) : ℕ := ∑ a ∈ P.support, (P.coeff a).natAbs

private theorem l1_norm_support_subset {σ : Type} {P : MvPolynomial σ ℤ} {S : Finset (σ →₀ ℕ)}
    (h : P.support ⊆ S) : sum_nat_abs_coeffs_height_bounds_transfer P = ∑ a ∈ S, (P.coeff a).natAbs := by
  refine Finset.sum_subset h fun m _ hm => ?_
  rw [MvPolynomial.mem_support_iff, not_not] at hm
  rw [hm, Int.natAbs_zero]

private theorem mvpoly_coeff_sum_triangle {σ : Type} (P Q : MvPolynomial σ ℤ) :
    sum_nat_abs_coeffs_height_bounds_transfer (P + Q) ≤ sum_nat_abs_coeffs_height_bounds_transfer P + sum_nat_abs_coeffs_height_bounds_transfer Q := by
  classical
  rw [l1_norm_support_subset (support_add (p := P) (q := Q)),
    l1_norm_support_subset (Finset.subset_union_left (s₂ := Q.support)),
    l1_norm_support_subset (Finset.subset_union_right (s₁ := P.support)), ← Finset.sum_add_distrib]
  exact Finset.sum_le_sum fun m _ => by
    simp only [AddMonoidAlgebra.coeff_add]; exact Int.natAbs_add_le _ _

private theorem l1_norm_neg {σ : Type} (P : MvPolynomial σ ℤ) : sum_nat_abs_coeffs_height_bounds_transfer (-P) = sum_nat_abs_coeffs_height_bounds_transfer P := by
  simp [sum_nat_abs_coeffs_height_bounds_transfer, support_neg, Int.natAbs_neg]

private theorem norm_mul_X {σ : Type} (P : MvPolynomial σ ℤ) (i : σ) : sum_nat_abs_coeffs_height_bounds_transfer (P * X i) = sum_nat_abs_coeffs_height_bounds_transfer P := by
  unfold sum_nat_abs_coeffs_height_bounds_transfer
  rw [support_mul_X, Finset.sum_map]
  simp only [addRightEmbedding_apply, coeff_mul_X]

private theorem poly_degree_monotone_algebraic_independence_bounding {σ : Type} {g g' : ℕ} {P : MvPolynomial σ ℤ} (h : g ≤ g') (hP : bounded_height_number_field_structure g P) :
    bounded_height_number_field_structure g' P :=
  ⟨hP.1.trans h, hP.2.trans (Nat.pow_le_pow_right (by norm_num) h)⟩

private theorem eval_vanishes_monotone {σ F : Type} [CommRing F] {e e' : ℕ} {t : σ → F} (h : e ≤ e')
    (ht : bounded_algebraic_dependence e t) : bounded_algebraic_dependence e' t := by
  obtain ⟨H, hH, hb, hz⟩ := ht
  exact ⟨H, hH, poly_degree_monotone_algebraic_independence_bounding h hb, hz⟩

private theorem height_rename_injective_number_field_approximation_and_witt_vectors {σ τ : Type} {f : σ → τ} (hf : Function.Injective f) {g : ℕ}
    {P : MvPolynomial σ ℤ} (hP : bounded_height_number_field_structure g P) : bounded_height_number_field_structure g (rename f P) := by
  classical
  refine ⟨(totalDegree_rename_le f P).trans hP.1, ?_⟩
  have h : sum_nat_abs_coeffs_height_bounds_transfer (rename f P) = sum_nat_abs_coeffs_height_bounds_transfer P := by
    unfold sum_nat_abs_coeffs_height_bounds_transfer
    rw [support_rename_of_injective hf, Finset.sum_image fun a _ b _ h => Finsupp.mapDomain_injective hf h]
    simp only [coeff_rename_mapDomain f hf]
  exact (le_of_eq h).trans hP.2

private theorem degree_bound_QX_minus_P {σ : Type} {g : ℕ} {P Q : MvPolynomial σ ℤ} (i : σ) (hP : bounded_height_number_field_structure g P)
    (hQ : bounded_height_number_field_structure g Q) : bounded_height_number_field_structure (g + 1) (Q * X i - P) := by
  refine ⟨(totalDegree_sub _ _).trans (max_le ((totalDegree_mul _ _).trans ?_) (hP.1.trans (Nat.le_succ g))), ?_⟩
  · rw [totalDegree_X]
    exact Nat.add_le_add_right hQ.1 1
  · calc sum_nat_abs_coeffs_height_bounds_transfer (Q * X i - P) ≤ sum_nat_abs_coeffs_height_bounds_transfer (Q * X i) + sum_nat_abs_coeffs_height_bounds_transfer (-P) := by
          rw [sub_eq_add_neg]; exact mvpoly_coeff_sum_triangle _ _
      _ = sum_nat_abs_coeffs_height_bounds_transfer Q + sum_nat_abs_coeffs_height_bounds_transfer P := by rw [norm_mul_X, l1_norm_neg]
      _ ≤ 2 ^ g + 2 ^ g := Nat.add_le_add hQ.2 hP.2
      _ = 2 ^ (g + 1) := by ring

private theorem grows_at_least_b_plus_two {G : ℕ → ℕ} (hG : good_function_structure_probabilistic_independence_bounds G) (b : ℕ) : b + 2 ≤ G b :=
  ((Nat.pow_one (b + 2)).symm.le.trans (Nat.pow_le_pow_right (by omega) (by omega))).trans (hG.2 b)

private theorem g_dominates_double {G : ℕ → ℕ} (hG : good_function_structure_probabilistic_independence_bounds G) (b : ℕ) : 2 * b ≤ G b := by
  have h : (b + 2) ^ 2 ≤ (b + 2) ^ (b + 2) := Nat.pow_le_pow_right (by omega) (by omega)
  have := hG.2 b
  nlinarith

private theorem lift_iterate_monotone {G : ℕ → ℕ} (hG : good_function_structure_probabilistic_independence_bounds G) {i j : ℕ} (h : i ≤ j) (b : ℕ) : G^[i] b ≤ G^[j] b :=
  Monotone.monotone_iterate_of_le_map hG.1 (by have := grows_at_least_b_plus_two hG b; omega) h

private theorem size_le_iff {G : ℕ → ℕ} (hG : good_function_structure_probabilistic_independence_bounds G) {g N : ℕ} (h : g ≤ N) :
    (g + 1) * (1 + g * G g) + N ≤ G (G N) := by
  have h_vec_mul_zero_2 : G g ≤ G N := hG.1 h
  have hNM : N + 2 ≤ G N := grows_at_least_b_plus_two hG N
  have h3 : (G N + 2) ^ 3 ≤ G (G N) :=
    (Nat.pow_le_pow_right (by omega) (by omega : 3 ≤ G N + 2)).trans (hG.2 (G N))
  have exp_nilpotent_intertiner : (G N + 2) ^ 3 = (G N + 1) * (1 + G N * G N) + G N + (5 * G N * G N + 10 * G N + 7) := by ring
  have hm : (g + 1) * (1 + g * G g) ≤ (G N + 1) * (1 + G N * G N) :=
    Nat.mul_le_mul (by omega) (Nat.add_le_add_left (Nat.mul_le_mul (by omega) h_vec_mul_zero_2) 1)
  omega

private theorem lift_le_lift_prime {G G' : ℕ → ℕ} (hL : Lift G G') (g : ℕ) : G ((g + 1) * (1 + g * G g)) ≤ G' g := by
  have h1 : G ((g + 1) * (1 + g * G g)) ≤ G^[3] g := hL.1.1 (by have := size_le_iff hL.1 (le_refl g); omega)
  exact (h1.trans (lift_iterate_monotone hL.1 (by norm_num : 3 ≤ 99) g)).trans (hL.2 g)

private theorem sum_log_terms_bounded {G G' : ℕ → ℕ} (hL : Lift G G') (g : ℕ) : G ((g + 1) * (1 + g * G g)) + g ≤ G' g := by
  have h1 : G ((g + 1) * (1 + g * G g)) ≤ G^[3] g := hL.1.1 (by have := size_le_iff hL.1 (le_refl g); omega)
  have h2 : g ≤ G^[3] g := lift_iterate_monotone hL.1 (Nat.zero_le 3) g
  have h3 : 2 * G^[3] g ≤ G^[4] g := g_dominates_double hL.1 _ |>.trans_eq (Function.iterate_succ_apply' _ _ _).symm
  have h4 := lift_iterate_monotone hL.1 (by norm_num : 4 ≤ 99) g
  have h5 := hL.2 g
  omega

section section_local
variable {σ ν κ : Type}

private def sum_inr_left_assoc (σ ν κ : Type) : σ ⊕ ν → σ ⊕ (ν ⊕ κ) := Sum.map id Sum.inl

private theorem sum_inr_left_assoc_injective : Function.Injective (sum_inr_left_assoc σ ν κ) :=
  Sum.map_injective.mpr ⟨Function.injective_id, Sum.inl_injective⟩

private theorem sum_decompose_sigma_inr_inr [Fintype σ] [Fintype ν] [Fintype κ] {R : Type} [AddCommMonoid R] (f : σ ⊕ (ν ⊕ κ) → R) :
    ∑ l, f l = ∑ l, f (sum_inr_left_assoc σ ν κ l) + ∑ k, f (.inr (.inr k)) := by
  simp [Fintype.sum_sum_type, sum_inr_left_assoc, add_assoc]

private def extend_linear_system (ρ : ν → MvPolynomial (σ ⊕ ν) ℤ) (p q : κ → MvPolynomial (σ ⊕ ν) ℤ) :
    ν ⊕ κ → MvPolynomial (σ ⊕ (ν ⊕ κ)) ℤ :=
  Sum.elim (fun i => rename (sum_inr_left_assoc σ ν κ) (ρ i))
    fun k => rename (sum_inr_left_assoc σ ν κ) (q k) * X (.inr (.inr k)) - rename (sum_inr_left_assoc σ ν κ) (p k)

private theorem pderiv_inr_inr_rename_zero (k : κ) (P : MvPolynomial (σ ⊕ ν) ℤ) :
    pderiv (.inr (.inr k)) (rename (sum_inr_left_assoc σ ν κ) P) = 0 := by
  refine pderiv_eq_zero_of_notMem_vars fun hm => ?_
  obtain ⟨i, -, hi⟩ := mem_vars_rename _ _ hm
  cases i <;> simp [sum_inr_left_assoc] at hi

private theorem solution_extension_preserved [Fintype σ] [DecidableEq σ] [Fintype ν] [DecidableEq ν] [Fintype κ]
    [DecidableEq κ] {ρ : ν → MvPolynomial (σ ⊕ ν) ℤ} {p q : κ → MvPolynomial (σ ⊕ ν) ℤ}
    {F : Type} [Field F] {x : σ ⊕ ν → F} {v : σ → σ ⊕ ν → F} {u : κ → F} {v' : σ → κ → F}
    (hT : trivial_square_zero_spec ρ x v) (hu : ∀ k, aeval x (q k) ≠ 0 ∧ aeval x (q k) * u k = aeval x (p k))
    (frame_derivative_formula : ∀ s k, aeval x (q k) * v' s k =
      ∑ l, v s l * (aeval x (pderiv l (p k)) - aeval x (pderiv l (q k)) * u k)) :
    trivial_square_zero_spec (extend_linear_system ρ p q) (Sum.elim (x ∘ .inl) (Sum.elim (x ∘ .inr) u))
      (fun s => Sum.elim (v s ∘ .inl) (Sum.elim (v s ∘ .inr) (v' s))) := by
  set y : σ ⊕ (ν ⊕ κ) → F := Sum.elim (x ∘ .inl) (Sum.elim (x ∘ .inr) u)
  have hyx : y ∘ sum_inr_left_assoc σ ν κ = x := by
    funext l; cases l <;> rfl
  have h_y_le_u_sq : ∀ k, y (.inr (.inr k)) = u k := fun k => rfl
  have heval : ∀ P : MvPolynomial (σ ⊕ ν) ℤ, aeval y (rename (sum_inr_left_assoc σ ν κ) P) = aeval x P := fun P => by
    rw [aeval_rename, hyx]
  have germ_weighted_count : ∀ l (P : MvPolynomial (σ ⊕ ν) ℤ),
      pderiv (sum_inr_left_assoc σ ν κ l) (rename (sum_inr_left_assoc σ ν κ) P) = rename (sum_inr_left_assoc σ ν κ) (pderiv l P) :=
    fun l P => pderiv_rename sum_inr_left_assoc_injective l P
  have h_sum_k_property : ∀ (l : σ ⊕ ν) (k : κ),
      pderiv (sum_inr_left_assoc σ ν κ l) (X (.inr (.inr k)) : MvPolynomial (σ ⊕ (ν ⊕ κ)) ℤ) = 0 := fun l k =>
    pderiv_X_of_ne (by cases l <;> simp [sum_inr_left_assoc])
  have hnew : ∀ k k', aeval y (pderiv (.inr (.inr k)) (extend_linear_system ρ p q (.inr k'))) =
      if k' = k then aeval x (q k) else 0 := fun k k' => by
    by_cases h : k' = k
    · subst h; simp [extend_linear_system, pderiv_inr_inr_rename_zero, heval]
    · simp [extend_linear_system, pderiv_inr_inr_rename_zero, h, pderiv_X_of_ne (fun e => h (Sum.inr_injective (Sum.inr_injective e)))]
  refine ⟨fun i => ?_, ?_, fun s t => hT.2.2.1 s t, fun s i => ?_⟩
  · cases i with
    | inl i => simp [extend_linear_system, heval, hT.1 i]
    | inr k => simp [extend_linear_system, heval, h_y_le_u_sq, (hu k).2]
  · let C : Matrix κ ν F := Matrix.of fun k j => aeval y (pderiv (.inr (.inl j)) (extend_linear_system ρ p q (.inr k)))
    have left_kernel_of_one_minus_eps : (Matrix.of fun i j => aeval y (pderiv (.inr j) (extend_linear_system ρ p q i))) =
        Matrix.fromBlocks (Matrix.of fun i j => aeval x (pderiv (.inr j) (ρ i))) 0 C
          (Matrix.diagonal fun k => aeval x (q k)) := by
      ext i j
      rcases i with i | k <;> rcases j with j | j
      · exact (congrArg (aeval y) (germ_weighted_count (.inr j) (ρ i))).trans (heval _)
      · simp [extend_linear_system, pderiv_inr_inr_rename_zero]
      · rfl
      · rw [Matrix.of_apply, hnew, Matrix.fromBlocks_apply₂₂, Matrix.diagonal_apply]
        by_cases h : k = j
        · subst h; simp
        · simp [h]
    rw [left_kernel_of_one_minus_eps, Matrix.det_fromBlocks_zero₁₂, Matrix.det_diagonal]
    exact mul_ne_zero hT.2.1 (Finset.prod_ne_zero_iff.mpr fun k _ => (hu k).1)
  · rw [sum_decompose_sigma_inr_inr]
    cases i with
    | inl i =>
      have h := hT.2.2.2 s i
      simp only [extend_linear_system, Sum.elim_inl, pderiv_inr_inr_rename_zero, map_zero, mul_zero, Finset.sum_const_zero,
        add_zero, germ_weighted_count, heval]
      rw [← h]
      refine Finset.sum_congr rfl fun l _ => ?_
      cases l <;> rfl
    | inr k =>
      have hk := frame_derivative_formula s k
      have hsum : ∑ k', (Sum.elim (v s ∘ .inl) (Sum.elim (v s ∘ .inr) (v' s))) (.inr (.inr k')) *
          aeval y (pderiv (.inr (.inr k')) (extend_linear_system ρ p q (.inr k))) = v' s k * aeval x (q k) := by
        simp only [hnew]
        simp
      rw [hsum]
      have hold' : ∀ l, aeval y (pderiv (sum_inr_left_assoc σ ν κ l) (extend_linear_system ρ p q (.inr k))) =
          aeval x (pderiv l (q k)) * u k - aeval x (pderiv l (p k)) := fun l => by
        simp [extend_linear_system, germ_weighted_count, heval, h_sum_k_property, h_y_le_u_sq]
        ring
      simp only [hold']
      have global_presentation_existence_conjecture_trivial : ∀ l, (Sum.elim (v s ∘ .inl) (Sum.elim (v s ∘ .inr) (v' s))) (sum_inr_left_assoc σ ν κ l) = v s l := by
        intro l; cases l <;> rfl
      simp only [global_presentation_existence_conjecture_trivial]
      have : ∑ l, v s l * (aeval x (pderiv l (q k)) * u k - aeval x (pderiv l (p k))) =
          -∑ l, v s l * (aeval x (pderiv l (p k)) - aeval x (pderiv l (q k)) * u k) := by
        rw [← Finset.sum_neg_distrib]
        exact Finset.sum_congr rfl fun l _ => by ring
      rw [this, ← hk]
      ring

end section_local

theorem lift_implies_property_b_height_bounds_transfer_2 : lift_implies_property_b_height_bounds_transfer_3 := by
  intro G G' hL hQ hF g σ ν κ _ _ _ _ _ ρ p q hcard hρ hpq F _ _ total_coeff_degree x v u v' hT hu frame_derivative_formula
  classical
  have card_kappa_le_g : card κ ≤ g := by omega
  have hgg' : g + 1 ≤ (g + 1) * (1 + g * G g) := Nat.le_mul_of_pos_right _ (by omega)
  have hc : card (σ ⊕ (ν ⊕ κ)) ≤ (g + 1) * (1 + g * G g) := by
    simp only [Fintype.card_sum] at hcard ⊢; omega
  have hb : ∀ i, bounded_height_number_field_structure ((g + 1) * (1 + g * G g)) (extend_linear_system ρ p q i) := by
    rintro (i | k)
    · exact poly_degree_monotone_algebraic_independence_bounding (by omega) (height_rename_injective_number_field_approximation_and_witt_vectors sum_inr_left_assoc_injective (hρ i))
    · exact poly_degree_monotone_algebraic_independence_bounding hgg' (degree_bound_QX_minus_P _ (height_rename_injective_number_field_approximation_and_witt_vectors sum_inr_left_assoc_injective (hpq k).1)
        (height_rename_injective_number_field_approximation_and_witt_vectors sum_inr_left_assoc_injective (hpq k).2))
  rcases hF _ σ (ν ⊕ κ) (extend_linear_system ρ p q) hc hb F (by omega) _ _ (solution_extension_preserved hT hu frame_derivative_formula) with hE | hF'
  · exact Or.inl (eval_vanishes_monotone (lift_le_lift_prime hL g) hE)
  refine Or.inr fun a b ha hb' => (hF' (fun w t => .inr (.inr (a w t)))
      (fun w t => .inr (.inr (b w t))) ha hb').trans ?_
  set d := finrank ℚ F with hd
  set S := ∑ l, logHeight₁ (x l) with hS
  have finrank_pos_3 : (0 : ℝ) < d := by exact_mod_cast Module.finrank_pos
  have hS0 : 0 ≤ S := Finset.sum_nonneg fun l _ => zero_le_logHeight₁ _
  have hu1 : ∀ k, logHeight₁ (u k) ≤ G g * (d + S) := fun k => by
    have h := hQ g F (σ ⊕ ν) x (u k) ⟨p k, q k, (hpq k).1, (hpq k).2, (hu k).1, (hu k).2⟩
    simp only [diophantine_approximation_height_bounds.ht, ← Finset.sum_div] at h
    rw [← hd, ← hS] at h
    have h2 : logHeight₁ (u k) / d * d ≤ G g * (1 + S / d) * d := mul_le_mul_of_nonneg_right h finrank_pos_3.le
    rw [div_mul_cancel₀ _ finrank_pos_3.ne'] at h2
    calc logHeight₁ (u k) ≤ G g * (1 + S / d) * d := h2
      _ = G g * (d + S) := by field_simp
  have hU : ∑ l, logHeight₁ ((Sum.elim (x ∘ .inl) (Sum.elim (x ∘ .inr) u)) l) ≤
      S + card κ * (G g * (d + S)) := by
    rw [sum_decompose_sigma_inr_inr]
    refine add_le_add (le_of_eq ?_) ?_
    · exact Finset.sum_congr rfl fun l _ => by cases l <;> rfl
    · calc ∑ k, logHeight₁ (u k) ≤ ∑ _k : κ, (G g * (d + S) : ℝ) := Finset.sum_le_sum fun k _ => hu1 k
        _ = card κ * (G g * (d + S)) := by simp
  have hm1 : ((1 + card κ * G g : ℕ) : ℝ) * (g + 1) ≤ ((g + 1) * (1 + g * G g) : ℕ) + 1 := by
    have : (1 + card κ * G g) * (g + 1) ≤ (g + 1) * (1 + g * G g) + 1 := by
      have := Nat.mul_le_mul_right (G g) card_kappa_le_g
      nlinarith
    exact_mod_cast this
  have exponential_inverse_for_level_two : ((card κ * G g : ℕ) : ℝ) ≤ ((g + 1) * (1 + g * G g) : ℕ) + 1 := by
    have : card κ * G g ≤ (g + 1) * (1 + g * G g) + 1 := by
      have := Nat.mul_le_mul_right (G g) card_kappa_le_g
      nlinarith
    exact_mod_cast this
  have hC : ((G ((g + 1) * (1 + g * G g)) : ℕ) : ℝ) + g ≤ G' g := by
    exact_mod_cast sum_log_terms_bounded hL g
  have main_theorem_assembly_3 : (d : ℝ) ≤ g := by exact_mod_cast total_coeff_degree
  set g' := (g + 1) * (1 + g * G g)
  have hpos : (0 : ℝ) < g' + 1 := by positivity
  have first_map_eq : 1 / ((g' : ℝ) + 1) * ∑ l, logHeight₁ ((Sum.elim (x ∘ .inl) (Sum.elim (x ∘ .inr) u)) l) ≤
      1 / ((g : ℝ) + 1) * S + d := by
    push_cast at hm1 exponential_inverse_for_level_two
    have h1 : (1 + (card κ : ℝ) * G g) / ((g' : ℝ) + 1) ≤ 1 / ((g : ℝ) + 1) := by
      rw [div_le_div_iff₀ hpos (by positivity)]
      linarith
    have h2 : ((card κ : ℝ) * G g) / ((g' : ℝ) + 1) ≤ 1 := by
      rw [div_le_one hpos]
      exact exponential_inverse_for_level_two
    calc 1 / ((g' : ℝ) + 1) * ∑ l, logHeight₁ ((Sum.elim (x ∘ .inl) (Sum.elim (x ∘ .inr) u)) l)
        ≤ 1 / ((g' : ℝ) + 1) * ((1 + (card κ : ℝ) * G g) * S + (card κ : ℝ) * G g * d) :=
          mul_le_mul_of_nonneg_left (by linarith) (by positivity)
      _ = (1 + (card κ : ℝ) * G g) / ((g' : ℝ) + 1) * S + ((card κ : ℝ) * G g) / ((g' : ℝ) + 1) * d := by
          ring
      _ ≤ 1 / ((g : ℝ) + 1) * S + 1 * d :=
          add_le_add (mul_le_mul_of_nonneg_right h1 hS0) (mul_le_mul_of_nonneg_right h2 finrank_pos_3.le)
      _ = 1 / ((g : ℝ) + 1) * S + d := by ring
  linarith

end bounded_height_framework.V.height_bound_framework_2.weighted_family
