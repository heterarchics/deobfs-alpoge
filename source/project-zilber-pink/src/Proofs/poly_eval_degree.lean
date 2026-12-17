import Mathlib
import Proofs.weighted_zero_count

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace zero_count_main

open Filter Topology Finset MvPolynomial

namespace nat_le_mul_bound

theorem trans_polynomial_eval_degree {A : Type} {K K' : ℝ} {P P' P'' : Finset A} (hK : 0 ≤ K) (h : dense_subset K P P')
    (h' : dense_subset K' P' P'') : dense_subset (K * K') P P'' :=
  ⟨h'.1.trans h.1, h.2.trans (by rw [mul_assoc]; exact mul_le_mul_of_nonneg_left h'.2 hK)⟩

theorem antitone_bc {A : Type} {K K' : ℝ} {P P' : Finset A} (h : dense_subset K P P') (hK : K ≤ K') :
    dense_subset K' P P' := ⟨h.1, h.2.trans (mul_le_mul_of_nonneg_right hK (Nat.cast_nonneg _))⟩

theorem subset_lemma {A B : Type} [DecidableEq B] {K : ℝ} (hK : 0 ≤ K) (f : B → ℕ) (G : Finset B)
    (P : Finset A) (r : B → Finset A → Prop) (hr : ∀ b P' P'', P'' ⊆ P' → r b P' → r b P'')
    (h : ∀ b ∈ G, ∀ P' ⊆ P, (∀ b' ∈ G, f b < f b' → r b' P') → ∃ P'', dense_subset K P' P'' ∧ r b P'')
    (s : Finset B) : s ⊆ G → ∀ P' ⊆ P, (∀ b ∈ G, b ∉ s → r b P') →
      ∃ P'', dense_subset (K ^ s.card) P' P'' ∧ ∀ b ∈ G, r b P'' := by
  induction s using Finset.induction_on_max_value f with
  | empty => exact fun _ P' _ h1 => ⟨P', ⟨Subset.rfl, by simp⟩, fun b hb => h1 b hb (by simp)⟩
  | insert a s ha hs ih =>
    intro h0 P' h1 h2
    obtain ⟨P₁, a1, a2⟩ := h a (h0 (mem_insert_self _ _)) P' h1 fun b hb hlt => h2 b hb fun h3 => by
      rcases mem_insert.1 h3 with rfl | h3
      exacts [lt_irrefl _ hlt, (hs b h3).not_gt hlt]
    obtain ⟨P₂, bound_iterated, k_leq_R_bound⟩ := ih ((subset_insert _ _).trans h0) P₁ (a1.1.trans h1) fun b hb h3 => by
      by_cases h4 : b = a
      · exact h4 ▸ a2
      · exact hr _ _ _ a1.1 (h2 b hb (by simp [h3, h4]))
    exact ⟨P₂, by rw [card_insert_of_notMem ha, pow_succ']; exact trans_polynomial_eval_degree hK a1 bound_iterated, k_leq_R_bound⟩

variable {ι : Type}

theorem eval_vars_eq {G : MvPolynomial ι ℝ} {x y : ι → ℝ} (h : ∀ i ∈ G.vars, x i = y i) :
    eval x G = eval y G := eval₂Hom_congr' rfl (fun i hi _ => h i hi) rfl

theorem eval_bind_eval {κ : Type} (x : κ → ℝ) (f : ι → MvPolynomial κ ℝ) (G : MvPolynomial ι ℝ) :
    eval x (bind₁ f G) = eval (fun i => eval x (f i)) G := eval₂Hom_bind₁ _ _ _ _

theorem nonzero_poly_eval {G : MvPolynomial ι ℝ} (h : G ≠ 0) : ∃ y, eval y G ≠ 0 :=
  not_forall.1 fun h' => h (MvPolynomial.funext fun y => (h' y).trans (map_zero _).symm)

theorem nonzero_of_eval_nonzero {G : MvPolynomial ι ℝ} (y : ι → ℝ) (h : eval y G ≠ 0) : G ≠ 0 :=
  fun h' => h (by rw [h', map_zero])

theorem bind1_total_degree_bound_polynomial_eval_degree {f : ι → MvPolynomial ι ℝ} (hf : ∀ i, (f i).totalDegree ≤ 1)
    (G : MvPolynomial ι ℝ) : (bind₁ f G).totalDegree ≤ G.totalDegree := by
  conv_lhs => rw [G.as_sum, map_sum]
  refine totalDegree_finsetSum_le fun d hd => le_trans ?_ (le_totalDegree hd)
  rw [bind₁_monomial]
  refine (totalDegree_mul _ _).trans ?_
  rw [totalDegree_C, zero_add]
  exact (totalDegree_finsetProd _ _).trans (sum_le_sum fun i _ => (totalDegree_pow _ _).trans
    ((Nat.mul_le_mul_left _ (hf i)).trans_eq (mul_one _)))

theorem sum_squares_total_degree_bound {B : Type} (s : Finset B) {R : B → MvPolynomial ι ℝ} {D : ℕ}
    (h : ∀ b, (R b).totalDegree ≤ D) : (∑ b ∈ s, R b ^ 2).totalDegree ≤ 2 * D :=
  totalDegree_finsetSum_le fun b _ => (totalDegree_pow _ _).trans (Nat.mul_le_mul_left _ (h b))

theorem sum_squares_eval_nonneg_char_zero {B : Type} (s : Finset B) (R : B → MvPolynomial ι ℝ) (g : bracket_structure ι) (x : ι → ℝ) :
    0 ≤ (g * g + fun x => eval x (∑ b ∈ s, R b ^ 2) : bracket_structure ι) x ∧
    ((g * g + fun x => eval x (∑ b ∈ s, R b ^ 2) : bracket_structure ι) x = 0 ↔
      g x = 0 ∧ ∀ b ∈ s, eval x (R b) = 0) := by
  have h : 0 ≤ ∑ b ∈ s, eval x (R b) ^ 2 := sum_nonneg fun _ _ => sq_nonneg _
  simp only [Pi.add_apply, Pi.mul_apply, map_sum, map_pow]
  refine ⟨add_nonneg (mul_self_nonneg _) h, ?_⟩
  rw [add_eq_zero_iff_of_nonneg (mul_self_nonneg _) h, mul_self_eq_zero,
    sum_eq_zero_iff_of_nonneg fun _ _ => sq_nonneg _]
  simp

variable [DecidableEq ι]

theorem pair_height_add {D : ℕ} {Λ J : Finset ι} {P : Finset (ι → ℝ)}
    (h : ∀ l ∈ Λ, ∀ l' ∈ Λ, l ∉ J → l' ∉ J → l ≠ l' → vanishing_sum_condition D (insert l (insert l' J)) P)
    (b : ι × ι) : ∃ R c : MvPolynomial ι ℝ, R.totalDegree ≤ D ∧ (∀ p ∈ P, eval p R = 0) ∧ c ≠ 0 ∧
      c.totalDegree ≤ D ∧ (∀ i ∈ c.vars, i ∈ J) ∧ ∀ p, eval p c ≠ 0 →
        ∃ H : MvPolynomial (Fin 2) ℝ, H ≠ 0 ∧ ∀ x : ι → ℝ, (∀ i ∈ J, x i = p i) → eval x R = 0 →
          b.1 ∈ Λ → b.2 ∈ Λ → eval ![x b.1, x b.2] H = 0 := by
  obtain ⟨l, l'⟩ := b
  by_cases h0 : l ∈ Λ ∧ l' ∈ Λ ∧ l ∉ J ∧ l' ∉ J ∧ l ≠ l'
  · obtain ⟨a1, a2, a3, a_le_t_minus_invR_times_J_with_Q, ackermann_bound_by_A⟩ := h0
    obtain ⟨R, bound_iterated, k_leq_R_bound, card_le_two_pow_T, block_matrix_assembly⟩ := h l a1 l' a2 a3 a_le_t_minus_invR_times_J_with_Q ackermann_bound_by_A
    obtain ⟨y, hy⟩ := nonzero_poly_eval bound_iterated
    refine ⟨R, bind₁ (fun i => if i ∈ J then X i else C (y i)) R, k_leq_R_bound, block_matrix_assembly,
      nonzero_of_eval_nonzero y (by simpa [eval_bind_eval, apply_ite (eval y)] using hy),
      (bind1_total_degree_bound_polynomial_eval_degree (fun i => by split_ifs <;> simp) R).trans k_leq_R_bound, fun i hi => ?_,
      fun p hp => ?_⟩
    · obtain ⟨j, -, hj⟩ := mem_vars_bind₁ _ _ hi
      split_ifs at hj with h1
      · rwa [show i = j by simpa using hj]
      · simp at hj
    · have key : ∀ x : ι → ℝ, (∀ i ∈ J, x i = p i) → eval ![x l, x l'] (bind₁
          (fun i => if i = l then X 0 else if i = l' then X 1 else C (p i)) R) = eval x R :=
        fun x hx => by
          rw [eval_bind_eval]
          refine eval_vars_eq fun i hi => ?_
          split_ifs with h1 h2
          · simp [h1]
          · simp [h2]
          · rw [eval_C, hx i (by simpa [h1, h2] using card_le_two_pow_T i hi)]
      rw [eval_bind_eval] at hp
      exact ⟨_, nonzero_of_eval_nonzero _ ((key _ fun i hi => by simp [hi]).trans_ne hp),
        fun x hx h1 _ _ => (key x hx).trans h1⟩
  refine ⟨0, 1, by simp, by simp, one_ne_zero, by simp, by simp, fun p _ => ?_⟩
  refine ⟨(X 0 - C (p l)) * (X 1 - C (p l')) * (X 0 - X 1), mul_ne_zero (mul_ne_zero
    (nonzero_of_eval_nonzero ![p l + 1, 0] (by simp)) (nonzero_of_eval_nonzero ![0, p l' + 1] (by simp)))
    (nonzero_of_eval_nonzero ![1, 0] (by simp)), fun x hx _ h1 h2 => ?_⟩
  by_cases a3 : l ∈ J
  · simp [hx l a3]
  by_cases a_le_t_minus_invR_times_J_with_Q : l' ∈ J
  · simp [hx l' a_le_t_minus_invR_times_J_with_Q]
  simp [show l = l' from by_contra fun ackermann_bound_by_A => h0 ⟨h1, h2, a3, a_le_t_minus_invR_times_J_with_Q, ackermann_bound_by_A⟩]

theorem single_var_value_set_bound {D : ℕ} {l : ι} {P : Finset (ι → ℝ)} (h : vanishing_sum_condition D {l} P) :
    ∃ V : Finset ℝ, V.card ≤ D ∧ ∀ p ∈ P, p l ∈ V := by
  obtain ⟨G, h1, h2, h3, h4⟩ := h
  have key : ∀ x : ι → ℝ, (aeval (fun _ => Polynomial.X) G : Polynomial ℝ).eval (x l) = eval x G :=
    fun x => by
      rw [← Polynomial.coe_evalRingHom, map_aeval]
      exact eval₂Hom_congr' (RingHom.ext fun _ => by simp)
        (fun i hi _ => by simp [mem_singleton.1 (h3 i hi)]) rfl
  obtain ⟨y, hy⟩ := nonzero_poly_eval h1
  refine ⟨(aeval (fun _ => Polynomial.X) G : Polynomial ℝ).roots.toFinset,
    ((Multiset.toFinset_card_le _).trans (Polynomial.card_roots' _)).trans
      ((aeval_natDegree_le G h2 _ fun _ => Polynomial.natDegree_X_le).trans_eq (mul_one _)),
    fun p hp => Multiset.mem_toFinset.2 ((Polynomial.mem_roots fun h => hy ?_).2
      ((key p).trans (h4 p hp)))⟩
  rw [← key, h, Polynomial.eval_zero]

variable [Fintype ι] (alg : master_axioms) {L : List (bracket_structure ι)} {g : bracket_structure ι} {S c : ℕ}
include alg

theorem sos_in_witt_class (hg : g ∈ W L ^ S) {B : Type} (s : Finset B) {R : B → MvPolynomial ι ℝ} {D S' : ℕ}
    (h : ∀ b, (R b).totalDegree ≤ D) (h1 : S + S ≤ S') (h2 : 2 * D ≤ S') :
    (g * g + fun x => eval x (∑ b ∈ s, R b ^ 2)) ∈ W L ^ S' :=
  add_mem ((alg.1 ι L 0 _).1 _ h1 (pow_add (W L) S S ▸ Submodule.mul_mem_mul hg hg))
    ((alg.1 ι L 0 _).2.2.2.2.1 _ ((sum_squares_total_degree_bound s h).trans h2))

theorem lead_from_matrix (reg : ring_closure_property) (K : local_data_structure_local_embedding_approximation_2 c) (hK : K.ok S L) (hg : g ∈ W L ^ S) {Λ : Finset ι} (k : ι → ℝ)
    {P : Finset (ι → ℝ)} (h : ∀ p ∈ P, g p = 0 ∧ matroid_isomorphism g Λ p ∧ ∀ l ∈ Λ, p l = k l) :
    P.card ≤ iterated_power_tower_bounded_height_finiteness c (S + S + S) := by
  classical
  obtain ⟨a1, -, a2, a3, -⟩ := K.out hK
  obtain ⟨bound_iterated, k_leq_R_bound⟩ := ((alg.1 ι L S _).2.2.2.2.2.2.2 a2).1 _ (sos_in_witt_class alg hg Λ
    (R := fun l => X l - C (k l)) (D := 1) (fun l => (totalDegree_sub _ _).trans (by simp)) le_rfl
    (by omega))
  obtain ⟨δ, δ0, hδ⟩ : ∃ δ : ℝ, 0 < δ ∧ ∀ x ∈ P.offDiag, δ < dist x.1 x.2 / 2 :=
    ((eventually_mem_nhdsWithin (a := (0 : ℝ)) (s := Set.Ioi 0)).and
      (((eventually_all_finset _).2 fun x hx => eventually_lt_nhds (half_pos (dist_pos.2
        (mem_offDiag.1 hx).2.2))).filter_mono nhdsWithin_le_nhds)).exists
  obtain ⟨v, pt, existence_special_eigenvector⟩ := reg ι _ ∅ P δ bound_iterated (fun x => (sum_squares_eval_nonneg_char_zero _ _ _ x).1) δ0 fun p hp =>
    ⟨(sum_squares_eval_nonneg_char_zero _ _ _ p).2.2 ⟨(h p hp).1, fun l hl => by simp [(h p hp).2.2 l hl]⟩,
      ((h p hp).2.1 (fun l _ => X 0 - C (k l)) fun l _ =>
        nonzero_of_eval_nonzero ![k l + 1, 0] (by simp)).mono fun x hx h1 _ => by
          obtain ⟨h2, h3⟩ := (sum_squares_eval_nonneg_char_zero _ _ _ x).2.1 h1
          exact hx h2 fun l hl _ _ => by simpa using h3 l hl⟩
  rw [← card_image_of_injOn (f := pt) fun p hp q hq e => by_contra fun kernel_nonzero => by
    have h1 := hδ (p, q) (mem_offDiag.2 ⟨hp, hq, kernel_nonzero⟩)
    have h2 := (existence_special_eigenvector q hq).1
    rw [← e] at h2
    linarith [dist_triangle_left p q (pt p), (existence_special_eigenvector p hp).1]]
  simp only [notMem_empty, if_false, not_false_eq_true, forall_const] at existence_special_eigenvector
  refine (K.out (a3 _ (by omega))).2.2.2.2.2 _ _ (fun i => ?_) (forall_mem_image.2 fun p hp =>
    ⟨fun i => sub_eq_zero.2 ((existence_special_eigenvector p hp).2.1 i), (existence_special_eigenvector p hp).2.2⟩)
  have := (alg.1 ι L 0 (S + S + S)).2.2.2.2.1 (C (v i)) (by simp)
  simp only [eval_C] at this
  exact sub_mem (k_leq_R_bound i) this

theorem integer_point_elimination (hyp : polynomial_construction_step) (K : local_data_structure_local_embedding_approximation_2 c) {S' e D : ℕ} (hK : K.ok S' L) (hg : g ∈ W L ^ S)
    {Λ J : Finset ι} {l : ι} (hl : l ∉ J) (left_kernel_of_one_minus_eps : insert l J ⊆ Λ) {T : ℝ} (hT : 1 ≤ T) (he : 1 ≤ e)
    (h1 : S + S ≤ S') (h2 : 2 * D ≤ S') (h3 : (2 * e) ^ (J.card + 1) ^ 2 ≤ S')
    (h4 : (2 * e) ^ (J.card + 1) ≤ D) {M : ℝ} (good_point_struct : 1 ≤ M)
    (hM : iterated_power_tower_bounded_height_finiteness (J.card + c + 3) S' * T ^ (8 * (J.card + 1 : ℝ) ^ 2 / e) ≤ M) {P : Finset (ι → ℝ)}
    (hP : ∀ p ∈ P, g p = 0 ∧ matroid_isomorphism g Λ p ∧ ∀ l ∈ Λ, |p l| ≤ T ∧ ∃ k : ℤ, p l = k)
    (h : ∀ l ∈ Λ, ∀ l' ∈ Λ, l ∉ J → l' ∉ J → l ≠ l' → vanishing_sum_condition D (insert l (insert l' J)) P) :
    ∃ P', dense_subset (Fintype.card (Option (ι × ι)) * M) P P' ∧ vanishing_sum_condition D (insert l J) P' := by
  rcases P.eq_empty_or_nonempty with rfl | kernel_nonzero
  · exact ⟨∅, ⟨Subset.rfl, by simp⟩, 1, one_ne_zero, by simp⟩
  choose R q a1 a2 a3 a_le_t_minus_invR_times_J_with_Q ackermann_bound_by_A iterate_ack_four_le_ack_six using pair_height_add h
  obtain ⟨_ | b, -, P', bound_iterated, k_leq_R_bound⟩ := alg.2.1 _ _ P (univ : Finset (Option (ι × ι)))
    (fun p o => o.elim (∀ b, eval p (q b) ≠ 0) fun b => eval p (q b) = 0) (fun p _ => by
      by_cases h5 : ∀ b, eval p (q b) ≠ 0
      · exact ⟨none, mem_univ _, h5⟩
      · exact (not_forall.1 h5).elim fun b hb => ⟨some b, mem_univ _, not_not.1 hb⟩) kernel_nonzero
  · obtain ⟨P'', c1, G, c2, abs_le_one_cases, main_result_step_three⟩ := hyp c K ι S' e L _ J l T P' hK (sos_in_witt_class alg hg univ a1 h1 h2)
      (fun x => (sum_squares_eval_nonneg_char_zero _ _ _ x).1) hT hl he h3 fun p hp => by
        obtain ⟨d1, d2, d3⟩ := hP p (bound_iterated.1 hp)
        choose H H0 H1 using fun b => iterate_ack_four_le_ack_six b p (k_leq_R_bound p hp b)
        refine ⟨(sum_squares_eval_nonneg_char_zero _ _ _ p).2.2 ⟨d1, fun b _ => a2 b p (bound_iterated.1 hp)⟩,
          (d2 (fun l l' => H (l, l')) fun _ _ => H0 _).mono fun x hx h5 reduction_coordinate_height_dichotomy => ?_,
          fun i hi => d3 i (left_kernel_of_one_minus_eps hi)⟩
        obtain ⟨h7, z_sub_x_ne_zero⟩ := (sum_squares_eval_nonneg_char_zero _ _ _ x).2.1 h5
        exact hx h7 fun l hl l' hl' => H1 (l, l') x reduction_coordinate_height_dichotomy (z_sub_x_ne_zero _ (mem_univ _)) hl hl'
    exact ⟨P'', trans_polynomial_eval_degree (Nat.cast_nonneg _) bound_iterated (antitone_bc c1 hM), G, c2, abs_le_one_cases.trans h4, main_result_step_three⟩
  · exact ⟨P', antitone_bc bound_iterated (le_mul_of_one_le_right (Nat.cast_nonneg _) good_point_struct), q b, a3 b, a_le_t_minus_invR_times_J_with_Q b,
      fun i hi => mem_insert_of_mem (ackermann_bound_by_A b i hi), k_leq_R_bound⟩

end nat_le_mul_bound

open nat_le_mul_bound in
theorem main_implication_chain_cardinality_bound : master_axioms → ring_closure_property → polynomial_construction_step → false_elimination_base := by
  intro alg reg hyp c K ι _ _ S L g Λ T P hK hg hT hP
  obtain ⟨h_k_witness_2, hι, -, a3, -⟩ := K.out hK
  have hn : Λ.card ≤ S := (card_le_univ Λ).trans hι
  have opaque_implication_3 : ∀ x, 16 ≤ x → x ^ 4 ≤ 2 ^ x := fun x => (alg.2.2 0 0 x 0).2.2
  have tm : ∀ a b x, a ≤ b → iterated_power_tower_bounded_height_finiteness a x ≤ iterated_power_tower_bounded_height_finiteness b x := fun a b x h => (alg.2.2 a b x x).2.1 h le_rfl
  have ta : ∀ a b x, iterated_power_tower_bounded_height_finiteness a (iterated_power_tower_bounded_height_finiteness b x) = iterated_power_tower_bounded_height_finiteness (a + b) x := fun a b x => (alg.2.2 a b x x).1
  have s1 : 16 * S ^ 3 ≤ 2 ^ S := le_trans (by rw [pow_succ' S 3]; gcongr) (opaque_implication_3 S h_k_witness_2)
  have s2 : S ≤ S ^ 2 ∧ S ^ 2 ≤ S ^ 3 :=
    ⟨Nat.le_self_pow two_ne_zero S, Nat.pow_le_pow_right (by omega) (by omega)⟩
  have cancellation_mod_three : 2 ^ S ≤ iterated_power_tower_bounded_height_finiteness 2 S := tm 1 2 S one_le_two
  obtain ⟨e, he⟩ : ∃ e, e = 2 ^ S * 2 ^ S := ⟨_, rfl⟩
  have e1 : 1 ≤ e := he ▸ Nat.succ_le_of_lt (by positivity)
  have e2 : 2 * (2 * e) ^ S ^ 2 ≤ iterated_power_tower_bounded_height_finiteness 2 S := by
    rw [he, ← pow_add, ← pow_succ', ← pow_mul, ← pow_succ']
    exact Nat.pow_le_pow_right two_pos (le_trans (by nlinarith [s2.1, s2.2]) s1)
  have g_inverse_lipschitz : (2 * e) ^ S ≤ (2 * e) ^ S ^ 2 := Nat.pow_le_pow_right (by omega) s2.1
  obtain ⟨y, hy⟩ : ∃ y, y = iterated_power_tower_bounded_height_finiteness (Λ.card + c + 4) S := ⟨_, rfl⟩
  have one_le_y_x : iterated_power_tower_bounded_height_finiteness 2 S ≤ y := hy ▸ tm _ _ _ (by omega)
  have spec_condition_a : (0 : ℝ) ≤ T := by linarith
  have S0 : (0 : ℝ) < S := by exact_mod_cast (by omega : 0 < S)
  have y2 : (1 : ℝ) ≤ y := by exact_mod_cast (by omega : 1 ≤ y)
  obtain ⟨t, t1, t2, sum_bounded_by_next_growth⟩ : ∃ t : ℝ, 1 ≤ t ∧ t ^ 2 ^ S = T ^ (1 / (S : ℝ)) ∧
      ∀ m : ℕ, m + 1 ≤ S → T ^ (8 * (m + 1 : ℝ) ^ 2 / e) ≤ t := by
    refine ⟨T ^ (1 / (S : ℝ) / (2 ^ S : ℕ)), Real.one_le_rpow hT (by positivity), ?_, fun m hm =>
      Real.rpow_le_rpow_of_exponent_le hT ?_⟩
    · rw [← Real.rpow_natCast, ← Real.rpow_mul spec_condition_a, div_mul_cancel₀ _ (by positivity)]
    · rw [div_div, div_le_div_iff₀ (by exact_mod_cast e1) (by positivity), he, one_mul, ← mul_assoc]
      have := Nat.mul_le_mul_right S (Nat.pow_le_pow_left hm 2)
      exact_mod_cast Nat.mul_le_mul_right _ (show 8 * (m + 1) ^ 2 * S ≤ 2 ^ S by linarith)
  have good_point_struct : 1 ≤ y * t := one_le_mul_of_one_le_of_one_le y2 t1
  obtain ⟨P₁, bound_iterated, k_leq_R_bound⟩ := subset_lemma (K := y * (y * t)) (by positivity) card (Λ.powerset.erase ∅) P
    (vanishing_sum_condition ((2 * e) ^ S)) (fun _ _ _ h ⟨G, h1, h2, h3, h4⟩ => ⟨G, h1, h2, h3, fun p hp => h4 p (h hp)⟩)
    (fun J left_kernel_of_one_minus_eps P' h1 h2 => by
      obtain ⟨l, h0⟩ := nonempty_iff_ne_empty.2 (mem_erase.1 left_kernel_of_one_minus_eps).1
      obtain ⟨J, hl, rfl⟩ : ∃ J', l ∉ J' ∧ insert l J' = J := ⟨_, notMem_erase l J, insert_erase h0⟩
      have c1 := mem_powerset.1 (mem_erase.1 left_kernel_of_one_minus_eps).2
      have c2 := card_insert_of_notMem hl ▸ card_le_card c1
      obtain ⟨P'', abs_le_one_cases, main_result_step_three⟩ := integer_point_elimination alg hyp K (a3 (iterated_power_tower_bounded_height_finiteness 2 S) (by omega)) hg hl c1 hT e1 (by omega)
        (D := (2 * e) ^ S) (by omega) ((Nat.pow_le_pow_right (by omega)
          (Nat.pow_le_pow_left (c2.trans hn) 2)).trans (by omega))
        (Nat.pow_le_pow_right (by omega) (c2.trans hn)) good_point_struct (mul_le_mul
          (by rw [ta, hy]; exact_mod_cast tm _ _ _ (by omega)) (sum_bounded_by_next_growth _ (c2.trans hn)) (by positivity)
          (by positivity)) (fun p hp => hP p (h1 hp)) fun l₁ d1 l₂ d2 d3 D4_vec_mul_injective complex_sum_bounded_by => h2 _
            (mem_erase.2 ⟨insert_ne_empty _ _, mem_powerset.2 (insert_subset d1 (insert_subset d2
              ((subset_insert _ _).trans c1)))⟩) (by
            rw [card_insert_of_notMem hl, card_insert_of_notMem (by simp [d3, complex_sum_bounded_by]),
              card_insert_of_notMem D4_vec_mul_injective]; omega)
      refine ⟨P'', antitone_bc abs_le_one_cases (mul_le_mul_of_nonneg_right (Nat.cast_le.2 ?_) (by positivity)), main_result_step_three⟩
      have := Nat.mul_le_mul hι hι
      rw [Fintype.card_option, Fintype.card_prod]
      rw [← sq S] at this
      omega) _ Subset.rfl P Subset.rfl fun _ h h' => absurd h h'
  rcases P₁.eq_empty_or_nonempty with rfl | kernel_nonzero
  · exact bound_iterated.2.trans (by simp only [card_empty, Nat.cast_zero, mul_zero]; positivity)
  choose V eval_subst_valuation gl_lift_valuation_cover using fun l : Λ => single_var_value_set_bound (k_leq_R_bound {l.1} (mem_erase.2 ⟨singleton_ne_empty _,
    mem_powerset.2 (singleton_subset_iff.2 l.2)⟩))
  obtain ⟨k, -, P₂, c1, c2⟩ := alg.2.1 _ _ P₁ (Fintype.piFinset V) (fun p k => ∀ l : Λ, p l = k l)
    (fun p hp => ⟨fun l => p l, Fintype.mem_piFinset.2 fun l => gl_lift_valuation_cover l p hp, fun _ => rfl⟩) kernel_nonzero
  have abs_le_one_cases : P₂.card ≤ y := (lead_from_matrix alg reg K hK hg (fun l => if h : l ∈ Λ then k ⟨l, h⟩ else 0)
    fun p hp => ⟨(hP p (bound_iterated.1 (c1.1 hp))).1, (hP p (bound_iterated.1 (c1.1 hp))).2.1, fun l hl =>
      (c2 p hp ⟨l, hl⟩).trans (by simp [hl])⟩).trans (((alg.2.2 c c _ (iterated_power_tower_bounded_height_finiteness 2 S)).2.1 le_rfl
        (by omega)).trans (by rw [ta, hy]; exact tm _ _ _ (by omega)))
  have main_result_step_three : (Fintype.piFinset V).card ≤ y ^ y := by
    rw [Fintype.card_piFinset]
    refine (prod_le_pow_card _ _ y fun l _ => (eval_subst_valuation l).trans (by omega)).trans
      (Nat.pow_le_pow_right (by omega) ?_)
    rw [card_univ, Fintype.card_coe]; omega
  have linear_bound_coefficient : (Λ.powerset.erase ∅).card ≤ 2 ^ S := card_erase_le.trans
    ((card_powerset Λ).trans_le (Nat.pow_le_pow_right two_pos hn))
  have main_result_final : y ^ y * y ^ y * (y ^ y * y) ≤ iterated_power_tower_bounded_height_finiteness (Λ.card + c + 9) S := by
    refine le_trans ?_ ((hy ▸ ta 2 (Λ.card + c + 4) S).trans_le (tm _ _ _ (by omega)))
    rw [← pow_succ, ← pow_add, ← pow_add]
    refine (Nat.pow_le_pow_left Nat.lt_two_pow_self.le _).trans ?_
    rw [← pow_mul]
    have h_zero_set_cover : 16 ≤ y := by omega
    refine Nat.pow_le_pow_right two_pos (le_trans ?_ (opaque_implication_3 y h_zero_set_cover))
    have := Nat.mul_le_mul_left (y * y) (Nat.mul_le_mul h_zero_set_cover h_zero_set_cover)
    nlinarith
  have main_classification_result : (y : ℝ) ^ (Λ.powerset.erase ∅).card ≤ y ^ y := pow_le_pow_right₀ y2 (by omega)
  refine bound_iterated.2.trans (le_trans ?_ (mul_le_mul_of_nonneg_right (Nat.cast_le.2 main_result_final) (by positivity)))
  rw [← t2, mul_pow, mul_pow, ← mul_assoc, mul_right_comm]
  push_cast
  exact mul_le_mul (mul_le_mul (mul_le_mul main_classification_result main_classification_result (by positivity) (by positivity)) (c1.2.trans
    (by exact_mod_cast Nat.mul_le_mul main_result_step_three abs_le_one_cases)) (by positivity) (by positivity))
    (pow_le_pow_right₀ t1 linear_bound_coefficient) (by positivity) (by positivity)

theorem existence_of_bound_via_main_result : master_axioms → uniform_zero_bound → false_elimination_base → property_with_bound := by
  intro alg uniform_zero_bound_2 h ι _ _ S L g Λ T P
  refine h 3 ⟨size_and_smoothness_hypothesis, by omega, fun {ι} _ _ {S} {L} hL => ?_⟩ ι S L g Λ T P
  obtain ⟨a1, a2, a3⟩ := hL
  obtain ⟨bound_iterated, k_leq_R_bound, -, card_le_two_pow_T⟩ := (alg.1 ι L S 0).2.2.2.2.2.2.1 a3
  refine ⟨a1, by omega, bound_iterated, fun S' h => ⟨by omega, by omega, k_leq_R_bound _ h⟩, ⟨by omega, ?_,
    ((alg.1 _ _ S 0).2.2.2.2.2.2.1 (((alg.1 _ _ S 0).2.2.2.2.2.2.1 (card_le_two_pow_T _ _)).2.2.1 _
      (card_le_two_pow_T _ _))).2.1 _ (by omega)⟩, fun H P => uniform_zero_bound_2 ι S L H P ⟨a1, a2, a3⟩⟩
  simp only [Fintype.card_option, Fintype.card_sum, List.length_append, List.length_map]
  omega

end zero_count_main
