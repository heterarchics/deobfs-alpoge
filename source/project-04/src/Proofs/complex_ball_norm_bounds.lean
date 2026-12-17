import Proofs.bounded_complex_properties
import Proofs.bounded_degree_linear_map

set_option autoImplicit false
set_option linter.deprecated false
noncomputable section
namespace fast_growing_bounds_algebraic.K.mv_poly_degree_noether_normalization
open MvPolynomial Matrix Set Function
open scoped Classical
variable {α β σ ι : Type} [FiniteDimAlgebraicClosure ℂ α] [FiniteDimAlgebraicClosure ℂ β] {R R' d : ℕ} {S S' : α → Prop}

theorem complex_ball_monotone {z : ℂ} (l : R ≤ R') (h : vanishing_ideal_cone_geometry R z) : vanishing_ideal_cone_geometry R' z :=
  h.imp fun _ a => ⟨a.1, a.2.1.trans l, fun i => (a.2.2.1 i).trans (Int.ofNat_le.2 l), a.2.2.2⟩
theorem nat_cast_bounded {n : ℕ} (l : n ≤ R) (p : 1 ≤ R) : vanishing_ideal_cone_geometry R (n : ℂ) := by
  refine ⟨Polynomial.X - Polynomial.C (n : ℤ), Polynomial.X_sub_C_ne_zero (n : ℤ), by rwa [Polynomial.natDegree_X_sub_C], fun i => ?_, by simp⟩
  rw [Polynomial.coeff_sub, Polynomial.coeff_X, Polynomial.coeff_C, abs_le]
  split_ifs <;> omega
theorem valuation_finsum {κ : Type} [Fintype κ] (m : κ → ι →₀ ℕ) (c : Fintype.card κ ≤ R) (p : 1 ≤ R) (t : ∀ μ, (m μ).sum (fun _ e => e) ≤ R) :
    monomial_product_eval_multilinear_expansion_and_weighted_bounds R (∑ μ, monomial (m μ) (1 : ℂ)) := ⟨totalDegree_finsetSum_le fun μ _ => (totalDegree_monomial_le _ _).trans (t μ), fun n => by
  simp only [coeff_sum, coeff_monomial, Finset.sum_boole]
  exact nat_cast_bounded ((Finset.card_filter_le _ _).trans c) p⟩
theorem mvpoly_variable_in_norm_set (p : 1 ≤ R) (i : ι) : monomial_product_eval_multilinear_expansion_and_weighted_bounds R (X i : MvPolynomial ι ℂ) := by
  simpa [X] using valuation_finsum (fun _ : Unit => Finsupp.single i 1) p p fun _ => by simpa
theorem mvpoly_zero_in_norm_set (p : 1 ≤ R) : monomial_product_eval_multilinear_expansion_and_weighted_bounds R (0 : MvPolynomial ι ℂ) := by simpa using valuation_finsum (ι := ι) Empty.elim (Nat.zero_le R) p nofun
theorem one_bounded (p : 1 ≤ R) : monomial_product_eval_multilinear_expansion_and_weighted_bounds R (1 : MvPolynomial ι ℂ) := by simpa using valuation_finsum (fun _ : Unit => (0 : ι →₀ ℕ)) p p fun _ => by simp
theorem pred_forall_bounded_mono_pred (l : R ≤ R') (h : complex_invariance R S) : complex_invariance R' S := fun w a w' a' e => h w a w' a' fun P Q p q =>
  e P Q ⟨p.1.trans l, fun m => complex_ball_monotone l (p.2 m)⟩ ⟨q.1.trans l, fun m => complex_ball_monotone l (q.2 m)⟩
theorem predicate_imp_closed (h : complex_invariance R S) (h' : complex_invariance R S') : complex_invariance R fun a => S a → S' a := fun w a w' a' e u v =>
  h' w a w' a' e (u (h w' a' w a (fun P Q p q => (e P Q p q).symm) v))
theorem predicate_and_closed (h : complex_invariance R S) (h' : complex_invariance R S') : complex_invariance R fun a => S a ∧ S' a := fun w a w' a' e => .imp (h w a w' a' e) (h' w a w' a' e)
theorem predicate_or_closed (h : complex_invariance R S) (h' : complex_invariance R S') : complex_invariance R fun a => S a ∨ S' a := fun w a w' a' e => .imp (h w a w' a' e) (h' w a w' a' e)
theorem predicate_forall_closed {ι : Sort _} {S : ι → α → Prop} (h : ∀ i, complex_invariance R (S i)) : complex_invariance R fun a => ∀ i, S i a := fun w a w' a' e u i => h i w a w' a' e (u i)
theorem predicate_eq_of_eval_eq {P Q} (p : monomial_product_eval_multilinear_expansion_and_weighted_bounds R P) (q : monomial_product_eval_multilinear_expansion_and_weighted_bounds R Q) {f g : α → ℂ} (a : ∀ x, ev x P = f x) (b : ∀ x, ev x Q = g x) : complex_invariance R fun x => f x = g x :=
  fun _ x _ x' e u => (a x').symm.trans (((e P Q p q).1 ((a x).trans (u.trans (b x).symm))).trans (b x'))
theorem bounded_relation_map (p : 1 ≤ R) (h : complex_invariance R S) (f : β → α) {j : FiniteDimAlgebraicClosure.ι ℂ α → FiniteDimAlgebraicClosure.ι ℂ β} (i : Injective j) (c : ∀ b, FiniteDimAlgebraicClosure.e b ∘ j = FiniteDimAlgebraicClosure.e (f b)) :
    complex_invariance R fun b => S (f b) := fun w b w' b' e => h w _ w' _ fun P Q u v => by
  have r : ∀ P, monomial_product_eval_multilinear_expansion_and_weighted_bounds R P → monomial_product_eval_multilinear_expansion_and_weighted_bounds R (rename j P : MvPolynomial _ ℂ) := fun P u => ⟨(totalDegree_rename_le _ _).trans u.1, fun m => by
    by_cases z : (rename j P).coeff m = 0
    · exact z ▸ (mvpoly_zero_in_norm_set p).2 m
    obtain ⟨n, rfl, -⟩ := coeff_rename_ne_zero j P m z
    exact (coeff_rename_mapDomain j i P n).symm ▸ u.2 n⟩
  simpa only [ev, eval_rename, c] using e _ _ (r P u) (r Q v)
theorem predicate_exists_snd (arbitrary_element_extension : bounded_equivalence_instance_one) (b : growth_param_conditions R) (p : to_lex_ordering ℂ α ≤ R) (q : to_lex_ordering ℂ β ≤ R) {S : α × β → Prop} (h : complex_invariance R S) :
    complex_invariance (A 1 R) fun a => ∃ b, S (a, b) := fun w a w' a' e ⟨x, u⟩ => (arbitrary_element_extension α β R b p q w a w' a' e x).imp fun _ v => h _ _ _ _ v u
theorem predicate_forall_snd (arbitrary_element_extension : bounded_equivalence_instance_one) (b : growth_param_conditions R) (p : to_lex_ordering ℂ α ≤ R) (q : to_lex_ordering ℂ β ≤ R) {S : α × β → Prop} (h : complex_invariance R S) :
    complex_invariance (A 1 R) fun a => ∀ b, S (a, b) := fun w a w' a' e u x => (arbitrary_element_extension α β R b p q w' a' w a (fun P Q p q => (e P Q p q).symm) x).elim
  fun y v => h _ _ _ _ (fun P Q p q => (v P Q p q).symm) (u y)
theorem card_product_eq_add : to_lex_ordering ℂ (α × β) = to_lex_ordering ℂ α + to_lex_ordering ℂ β := Fintype.card_sum
theorem complex_dim_function_space [Fintype σ] : to_lex_ordering ℂ (σ → ℂ) = Fintype.card σ := (Fintype.card_prod σ Unit).trans (mul_one _)
theorem A_increasing (j R : ℕ) : R ≤ A j R := id_le_iterate_of_id_le (fun x => (lt_ack_right 6 x).le) j R
theorem ackermann_iterated (i j R : ℕ) : A i (A j R) = A (i + j) R := (iterate_add_apply _ i j R).symm
theorem sum_elim_reassoc_injective {a b c : Type} : Injective (Sum.elim (Sum.map .inl id) (.inl ∘ .inr) : (a ⊕ b) ⊕ c → (a ⊕ c) ⊕ b) := by
  rintro ((_ | _) | _) ((_ | _) | _) <;> simp
variable [Fintype σ]
theorem bounded_evaluation_component (p : 1 ≤ R) (j : σ) {Q} (q : monomial_product_eval_multilinear_expansion_and_weighted_bounds R Q) {g : α × (σ → ℂ) → ℂ} (b : ∀ x, ev x Q = g x) : complex_invariance R fun t => t.2 j = g t :=
  predicate_eq_of_eval_eq (α := α × (σ → ℂ)) (P := (X (Sum.inr (j, ())) : MvPolynomial (FiniteDimAlgebraicClosure.ι ℂ α ⊕ σ × Unit) ℂ)) (mvpoly_variable_in_norm_set p _) q (fun _ => by exact eval_X _) b
theorem bounded_diag_component (p : 1 ≤ R) (j : σ) : complex_invariance R fun t : (α × (σ → ℂ)) × (σ → ℂ) => t.2 j = t.1.2 j :=
  bounded_evaluation_component (α := α × (σ → ℂ)) p j (Q := (X (Sum.inl (Sum.inr (j, ()))) : MvPolynomial ((FiniteDimAlgebraicClosure.ι ℂ α ⊕ σ × Unit) ⊕ σ × Unit) ℂ)) (mvpoly_variable_in_norm_set p _)
    fun _ => by exact eval_X _
theorem bounded_aeval_vanishing (c : Fintype.card (σ → Fin (d + 1)) ≤ R) (t : 1 + Fintype.card σ * d ≤ R) :
    complex_invariance R fun u : ((σ → Fin (d + 1)) → ℂ) × (σ → ℂ) => aeval u.2 (binomial_poly_def d u.1) = 0 :=
  predicate_eq_of_eval_eq (valuation_finsum (ι := ((σ → Fin (d + 1)) × Unit) ⊕ σ × Unit) (fun μ => .single (.inl (μ, ())) 1 + (ex μ).mapDomain fun i => .inr (i, ())) c
    (le_of_add_le_left t) fun μ => by
      rw [Finsupp.sum_add_index' (fun _ => rfl) fun _ _ _ => rfl, Finsupp.sum_single_index rfl,
        Finsupp.sum_mapDomain_index (fun _ => rfl) fun _ _ _ => rfl]
      exact (add_le_add le_rfl (ex_upper_bound_probabilistic_independence_bounds_2 μ)).trans t) (mvpoly_zero_in_norm_set (le_of_add_le_left t)) (fun x => (map_sum _ _ _).trans ((Finset.sum_congr rfl
        fun μ _ => by
          rw [eval_monomial, map_smul, aeval_monomial, Finsupp.prod_add_index' (fun _ => pow_zero _) fun _ _ _ => pow_add _ _ _,
            map_one, one_mul, one_mul]
          exact congrArg₂ (· * ·) ((Finsupp.prod_single_index (by exact pow_zero _)).trans (pow_one _))
            (Finsupp.prod_mapDomain_index (fun _ => pow_zero _) fun _ _ _ => pow_add _ _ _)).trans (map_sum (aeval x.2) _ _).symm)) fun _ => map_zero _
theorem small (arbitrary_element_extension : bounded_equivalence_instance_one) (wt : tensor_ranking_instance_1) (relative_trdeg_of_embeddings : bounded_field_operations) (b : growth_param_conditions R) {S : α × (σ → ℂ) → Prop} (h : complex_invariance R S) (s : Fintype.card σ ≤ R)
    (c : to_lex_ordering ℂ α + Fintype.card (σ → Fin (d + 1)) + Fintype.card (σ → Fin (d + 1)) ≤ R) (t : 1 + Fintype.card σ * d ≤ R) {a : α}
    (al : coordinate_integrality ℂ R a) (g : (σ → Fin (d + 1)) → ℂ) {i Z v} {U : Set ((σ → Fin (d + 1)) → ℂ)}
    (e : ∀ v, binomial_poly_def d g * binomial_poly_def d v ∈ vanishingIdeal ℂ {x | S (a, x)} ↔ v ∈ U) (u : sort_to_type U i Z v ∧ ∀ c', sort_to_type U i Z c' → c' = v) (μ) :
    vanishing_ideal_cone_geometry (A 6 R) (v μ) := by
  have p := le_of_add_le_left t
  have z := bounded_aeval_vanishing (le_of_add_le_right c) t
  have c1 : to_lex_ordering ℂ ((σ → Fin (d + 1)) → ℂ) ≤ R := complex_dim_function_space.trans_le (le_of_add_le_right c)
  have c2 : to_lex_ordering ℂ (α × ((σ → Fin (d + 1)) → ℂ)) ≤ R := by rw [card_product_eq_add, complex_dim_function_space]; exact le_of_add_le_left c
  have matrix_divisibility_implies_subspace_preservation : to_lex_ordering ℂ ((α × ((σ → Fin (d + 1)) → ℂ)) × ((σ → Fin (d + 1)) → ℂ)) ≤ R := by rwa [card_product_eq_add, card_product_eq_add, complex_dim_function_space]
  have l := fun j {x} (h : x ≤ R) => h.trans (A_increasing j R)
  have h1 : complex_invariance (A 1 R) fun t : (α × _) × _ => sort_to_type {v | binomial_poly_def d t.1.2 * binomial_poly_def d v ∈ vanishingIdeal ℂ {x | S (t.1.1, x)}} i Z t.2 := by
    simp only [sort_to_type, mem_setOf, mem_vanishingIdeal_iff, map_mul, mul_eq_zero]
    exact predicate_and_closed (predicate_forall_snd arbitrary_element_extension b matrix_divisibility_implies_subspace_preservation (complex_dim_function_space.trans_le s) (predicate_imp_closed (bounded_relation_map p h (fun t => (t.1.1.1, t.2)) ((Sum.inl_injective.comp
      Sum.inl_injective).sumMap injective_id) fun _ => funext (by rintro (_ | _) <;> rfl)) (predicate_or_closed (bounded_relation_map p z (fun t => (t.1.1.2, t.2))
        ((Sum.inl_injective.comp Sum.inr_injective).sumMap injective_id) fun _ => funext (by rintro (_ | _) <;> rfl)) (bounded_relation_map p z
          (fun t => (t.1.2, t.2)) (Sum.inr_injective.sumMap injective_id) fun _ => funext (by rintro (_ | _) <;> rfl)))))
      (predicate_and_closed (bounded_evaluation_component (l 1 p) i (one_bounded (l 1 p)) fun _ => map_one _) (predicate_forall_closed fun j => predicate_forall_closed fun _ =>
        bounded_evaluation_component (l 1 p) j (mvpoly_zero_in_norm_set (l 1 p)) fun _ => map_zero _))
  have h2 := predicate_and_closed (pred_forall_bounded_mono_pred (A_increasing 1 _) h1) (predicate_forall_snd arbitrary_element_extension (l 1 b) (l 1 matrix_divisibility_implies_subspace_preservation) (l 1 c1) (predicate_imp_closed (bounded_relation_map (l 1 p) h1 (fun t : (_ × _) × _ => (t.1.1, t.2))
    (Sum.inl_injective.sumMap injective_id) fun _ => funext (by rintro (_ | _) <;> rfl)) (predicate_forall_closed (bounded_diag_component (l 1 p)))))
  rw [ackermann_iterated] at h2
  have h3 := predicate_exists_snd arbitrary_element_extension (l 2 b) (l 2 c2) (l 2 c1) (bounded_relation_map (l 2 p) h2 (fun t : (_ × _) × _ => ((t.1.1, t.2), t.1.2)) sum_elim_reassoc_injective fun _ =>
    funext (by rintro ((_ | _) | _) <;> rfl))
  rw [ackermann_iterated] at h3
  have c0 : to_lex_ordering ℂ α ≤ R := le_of_add_le_left (le_of_add_le_left c)
  obtain rfl : {v | binomial_poly_def d g * binomial_poly_def d v ∈ vanishingIdeal ℂ {x | S (a, x)}} = U := Set.ext e
  have r := ((wt _ _ _ (l 3 b) (l 3 c0) (l 3 c1) _ h3 () a v ⟨g, u.1, fun c' w => congrFun (u.2 c' w)⟩).2
    (((Ideal.finite_minimalPrimes_of_isNoetherianRing _ (vanishingIdeal ℂ {x | S (a, x)})).finite_subsets.countable.biUnion
      (t := fun 𝒮 _ => {v | sort_to_type {v | binomial_poly_def d v ∈ sInf 𝒮} i Z v ∧ ∀ c', sort_to_type {v | binomial_poly_def d v ∈ sInf 𝒮} i Z c' → ∀ j, c' j = v j}) fun _ _ =>
        Set.Subsingleton.countable fun x p y q => funext (q.2 x p.1)).mono fun v ⟨g, w⟩ => mem_biUnion (sep_subset _ (binomial_poly_def d g ∉ ·)) (by
          simp only [mod_index] at w; exact w))).1
  rw [ackermann_iterated] at r
  exact ackermann_iterated 1 5 R ▸ relative_trdeg_of_embeddings.1 _ _ _ (l 5 b) (l 5 c0) (l 5 c1) a v (fun j => complex_ball_monotone (A_increasing 5 R) (al j)) r (μ, ())
theorem witt_ideal (he : matrix_kernel_degree_bound_bounded_complex_field_properties) (fl : bounded_set_finiteness) (relative_trdeg_of_embeddings : bounded_field_operations) (arbitrary_element_extension : bounded_equivalence_instance_one) (wt : tensor_ranking_instance_1) : vanishing_ideal_minimal_prime_bound := fun α σ _ _ R S a b c s h => by
  have K : ∀ x, R ≤ x → mollifier_properties ℂ x (ack 6 x) := fun x l σ μ ν _ _ M p q r => (he ℂ σ μ ν x M (b.trans l) p q r).1
  obtain ⟨f1, f2, -⟩ := fl R {z | vanishing_ideal_cone_geometry R z} b fun _ => id
  obtain ⟨𝒯, p1, p2, two_pow_le_ack_three⟩ : ∃ 𝒯 : Finset (MvPolynomial (FiniteDimAlgebraicClosure.ι ℂ (α × (σ → ℂ))) ℂ), (∀ P, monomial_product_eval_multilinear_expansion_and_weighted_bounds R P → P ∈ 𝒯) ∧ (∀ P ∈ 𝒯, P.totalDegree ≤ R) ∧
      𝒯.card ≤ ack 6 R ^ (R + 1) ^ (to_lex_ordering ℂ α + Fintype.card σ) := ⟨((Fintype.piFinset fun _ => f1.toFinset).image
      (binomial_poly_def (σ := FiniteDimAlgebraicClosure.ι ℂ (α × (σ → ℂ))) R)).filter (·.totalDegree ≤ R),
    fun P u => Finset.mem_filter.2 ⟨Finset.mem_image.2 ⟨_, Fintype.mem_piFinset.2 fun _ => f1.mem_toFinset.2 (u.2 _), bounded_degree_linear_map_inverse u.1⟩, u.1⟩,
      fun P u => (Finset.mem_filter.1 u).2, (Finset.card_filter_le _ _).trans (Finset.card_image_le.trans (by
        rw [Fintype.card_piFinset, Finset.prod_const, Finset.card_univ, Fintype.card_fun, Fintype.card_fin, ← ncard_eq_toFinset_card _ f1,
          ← complex_dim_function_space (σ := σ), ← card_product_eq_add]
        exact Nat.pow_le_pow_left f2 _))⟩
  obtain ⟨φ, q_bracket_bound, pm_identity⟩ : ∃ φ : MvPolynomial (FiniteDimAlgebraicClosure.ι ℂ (α × (σ → ℂ))) ℂ → MvPolynomial σ ℂ, (∀ P, (φ P).totalDegree ≤ P.totalDegree) ∧
      ∀ x P, aeval x (φ P) = ev (a, x) P := ⟨aeval (Sum.elim (fun i => C (FiniteDimAlgebraicClosure.e a i)) fun t : σ × Unit => X t.1), aeval_total_degree_bound_mv_poly_degree_noether_normalization (by
    rintro (_ | _)
    exacts [(totalDegree_C _).trans_le zero_le_one, (totalDegree_X _).le]), fun x P => (comp_aeval_apply _ (aeval x) P).trans
      (congrArg (eval · P) (funext (by
        rintro (_ | _)
        exacts [aeval_C _ _, aeval_X _ _])))⟩
  unfold growth_param_conditions at b
  obtain ⟨Y, hY⟩ : ∃ Y, Y = ack 6 (E 5 R) := ⟨_, rfl⟩
  obtain ⟨B, hB⟩ : ∃ B, B = ack 6 (E 8 Y) := ⟨_, rfl⟩
  have y_is_nonzero : E 5 R ≤ Y := hY ▸ (lt_ack_right 6 _).le
  have parameter_y_at_least_one : R ≤ Y := (le_E_j le_rfl).trans y_is_nonzero
  have index_three : E 8 Y ≤ B := hB ▸ (lt_ack_right 6 _).le
  have box_power : R ≤ B := parameter_y_at_least_one.trans ((le_E_j le_rfl).trans index_three)
  have e1 : E 2 R ≤ Y := (E_monotone_index le_rfl 3).trans y_is_nonzero
  have d1 : Y + E 2 R ≤ E 1 Y := E_succ_add_bound (j := 0) le_rfl e1
  replace two_pow_le_ack_three : 𝒯.card ≤ E 3 Y := two_pow_le_ack_three.trans (power_bounded_by_iterated_tower (le_E_j (hY ▸ ack_mono_right 6 (le_E_j le_rfl))) (power_bounded_by_iterated_tower (E_succ_add_bound (j := 0) parameter_y_at_least_one (le_E_j (by omega)))
    (E_succ_add_bound (j := 0) (c.trans parameter_y_at_least_one) (s.trans parameter_y_at_least_one))))
  obtain ⟨n, q⟩ := algebraic_identity_TEPQ (S := {x | S (a, x)}) (𝓕 := (𝒯 ×ˢ 𝒯).image fun t => φ t.1 - φ t.2) (d := R) (e := E 2 R) (N := E 6 Y) (fun x u x' v =>
    h () _ () _ (fun P Q p q => by simpa only [map_sub, pm_identity, sub_eq_zero, base_scale_factor] using v _ (Finset.mem_image_of_mem _ (Finset.mk_mem_product
      (p1 P p) (p1 Q q)))) u) (Finset.forall_mem_image.2 fun t u => mv_poly_sub_total_degree_bound ((q_bracket_bound _).trans (p2 _ (Finset.mem_product.1 u).1))
        ((q_bracket_bound _).trans (p2 _ (Finset.mem_product.1 u).2))) (by omega) (hY ▸ K (E 5 R) (le_E_j le_rfl)) (hB ▸ K (E 8 Y) (le_E_j parameter_y_at_least_one))
    (power_bounded_by_iterated_tower (le_E_j le_rfl) (power_bounded_by_iterated_tower (j := 0) (le_E_j (by omega)) s)) (E_succ_mul_bound (power_bounded_by_iterated_tower (le_E_j (by omega)) (Finset.card_image_le.trans
      ((Finset.card_product _ _).trans_le (E_succ_mul_bound two_pow_le_ack_three two_pow_le_ack_three)))) (le_E_j e1)) (le_E_j s) (E_succ_mul_bound (E_monotone_index le_rfl 2) (E_succ_add_bound (E_succ_add_bound le_rfl le_rfl) (E_monotone_index le_rfl 1)))
    (le_E_j (s.trans parameter_y_at_least_one)) (E_monotone_index (E_succ_mul_bound (le_E_j (s.trans parameter_y_at_least_one)) d1) 6) (E_succ_add_bound (E_succ_mul_bound le_rfl (E_monotone_index (power_bounded_by_iterated_tower (E_succ_add_bound d1 (le_E_j (by omega))) (le_E_j (s.trans parameter_y_at_least_one))) 3))
      (le_E_j (by omega))) ((E_monotone_index d1 7).trans index_three) ((E_monotone_index (E_succ_mul_bound le_rfl (E_monotone_index d1 5)) 1).trans index_three)
  have t : E 4 B ≤ A 3 R := hB ▸ (E_ack6_shift 4 _).trans (ack_mono_right 6 ((E_succ_add_bound le_rfl (le_E_j (by omega))).trans (hY ▸ (E_ack6_shift 9 _).trans
    (ack_mono_right 6 ((E_succ_add_bound le_rfl (le_E_j (by omega))).trans (E_le_ack6 (by omega)))))))
  have symplectic_action_implies_matrix_en : B ≤ A 4 R := ((le_E_j le_rfl).trans t).trans (ackermann_iterated 1 3 R ▸ A_increasing 1 _)
  refine ⟨n.trans (((E_monotone_index le_rfl 2).trans index_three).trans symplectic_action_implies_matrix_en), fun p u => ⟨((q p u).1.trans_le (truncation_ideal_monotone le_rfl symplectic_action_implies_matrix_en)).antisymm lo_le_p_mul_lo, fun al =>
    ((ideal_span_lift (q p u).1 (submodule_covered_by_unique_unit_vectors _)).trans (Ideal.span_mono ?_)).antisymm (Ideal.span_le.2 fun _ => And.left)⟩⟩
  rintro _ ⟨v, ⟨i, Z, w⟩, rfl⟩
  obtain ⟨g, g1, g2⟩ := (q p u).2
  have k : Fintype.card (σ → Fin (B + 1)) ≤ E 2 B := by
    rw [Fintype.card_fun, Fintype.card_fin]; exact power_bounded_by_iterated_tower (E_succ_add_bound (j := 0) le_rfl (le_E_j (by omega))) (le_E_j (s.trans box_power))
  have m := (E_monotone_index (E_succ_add_bound (le_E_j (show 1 ≤ B by omega)) (E_succ_mul_bound (j := 0) (s.trans box_power) le_rfl)) 2).trans t
  have := small arbitrary_element_extension wt relative_trdeg_of_embeddings (b.trans (A_increasing 3 R)) (pred_forall_bounded_mono_pred (A_increasing 3 R) h) (s.trans (A_increasing 3 R)) ((E_succ_add_bound (E_succ_add_bound (le_E_j (c.trans box_power)) k) (E_monotone_index k 1)).trans t) m
    (fun j => complex_ball_monotone (A_increasing 3 R) (al j)) _ (fun v => by rw [bounded_degree_linear_map_inverse g1]; exact g2 _) w
  rw [ackermann_iterated] at this
  replace m := m.trans (ackermann_iterated 6 3 R ▸ A_increasing 6 _)
  exact ⟨w.1.1, (totalDegree_bounded_by_card_times_d v).trans (le_of_add_le_right m), fun n => (bounded_degree_linear_map_coeff_cases v n).elim (fun ⟨μ, e⟩ => e ▸ (bounded_degree_linear_map_coeff_at_ex v μ).symm ▸ this μ)
    fun z => z.2.symm ▸ (mvpoly_zero_in_norm_set (le_of_add_le_left m)).2 n⟩

end fast_growing_bounds_algebraic.K.mv_poly_degree_noether_normalization
