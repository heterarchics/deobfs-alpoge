import Proofs.empty_module_15
import Proofs.effective_complexity_bounds
import Proofs.complex_ball_norm_bounds
import Proofs.matrix_kernel_degree_bound
set_option autoImplicit false
set_option linter.deprecated false
noncomputable section
namespace fast_growing_bounds_algebraic.K.mv_poly_degree_noether_normalization.bounded_degree_lifting
open MvPolynomial Matrix Set Function
open scoped Classical
abbrev complex_invariance (F : Type) [Field F] {α : Type} [FiniteDimAlgebraicClosure F α] (R : ℕ) (S : α → Prop) : Prop := invariant_under_equivalence (effective_complexity_bounds.trivial_spectrum_instance F) R fun _ => S
variable {F : Type} [Field F] {α β σ ι : Type} [FiniteDimAlgebraicClosure F α] [FiniteDimAlgebraicClosure F β] {R R' d : ℕ} {S S' : α → Prop}
theorem complex_ball_monotone {z : F} (l : R ≤ R') (h : vanishing_ideal_cone_geometry R z) : vanishing_ideal_cone_geometry R' z :=
  h.imp fun _ a => ⟨a.1, a.2.1.trans l, fun i => (a.2.2.1 i).trans (Int.ofNat_le.2 l), a.2.2.2⟩
theorem nat_cast_bounded {n : ℕ} (l : n ≤ R) (p : 1 ≤ R) : vanishing_ideal_cone_geometry R (n : F) := by
  refine ⟨Polynomial.X - Polynomial.C (n : ℤ), Polynomial.X_sub_C_ne_zero (n : ℤ), by rwa [Polynomial.natDegree_X_sub_C], fun i => ?_, by simp⟩
  rw [Polynomial.coeff_sub, Polynomial.coeff_X, Polynomial.coeff_C, abs_le]
  split_ifs <;> omega
theorem valuation_finsum {κ : Type} [Fintype κ] (m : κ → ι →₀ ℕ) (c : Fintype.card κ ≤ R) (p : 1 ≤ R) (t : ∀ μ, (m μ).sum (fun _ e => e) ≤ R) :
    monomial_product_eval_multilinear_expansion_and_weighted_bounds R (∑ μ, monomial (m μ) (1 : F)) := ⟨totalDegree_finsetSum_le fun μ _ => (totalDegree_monomial_le _ _).trans (t μ), fun n => by
  simp only [coeff_sum, coeff_monomial, Finset.sum_boole]
  exact nat_cast_bounded ((Finset.card_filter_le _ _).trans c) p⟩
theorem mvpoly_variable_in_norm_set (p : 1 ≤ R) (i : ι) : monomial_product_eval_multilinear_expansion_and_weighted_bounds R (X i : MvPolynomial ι F) := by
  simpa [X] using valuation_finsum (fun _ : Unit => Finsupp.single i 1) p p fun _ => by simpa
theorem mvpoly_zero_in_norm_set (p : 1 ≤ R) : monomial_product_eval_multilinear_expansion_and_weighted_bounds R (0 : MvPolynomial ι F) := by simpa using valuation_finsum (ι := ι) Empty.elim (Nat.zero_le R) p nofun
theorem one_bounded (p : 1 ≤ R) : monomial_product_eval_multilinear_expansion_and_weighted_bounds R (1 : MvPolynomial ι F) := by simpa using valuation_finsum (fun _ : Unit => (0 : ι →₀ ℕ)) p p fun _ => by simp
theorem pred_forall_bounded_mono_pred (l : R ≤ R') (h : complex_invariance F R S) : complex_invariance F R' S := fun w a w' a' e => h w a w' a' fun P Q p q =>
  e P Q ⟨p.1.trans l, fun m => complex_ball_monotone l (p.2 m)⟩ ⟨q.1.trans l, fun m => complex_ball_monotone l (q.2 m)⟩
theorem predicate_imp_closed (h : complex_invariance F R S) (h' : complex_invariance F R S') : complex_invariance F R fun a => S a → S' a := fun w a w' a' e u v =>
  h' w a w' a' e (u (h w' a' w a (fun P Q p q => (e P Q p q).symm) v))
theorem predicate_and_closed (h : complex_invariance F R S) (h' : complex_invariance F R S') : complex_invariance F R fun a => S a ∧ S' a := fun w a w' a' e => .imp (h w a w' a' e) (h' w a w' a' e)
theorem predicate_or_closed (h : complex_invariance F R S) (h' : complex_invariance F R S') : complex_invariance F R fun a => S a ∨ S' a := fun w a w' a' e => .imp (h w a w' a' e) (h' w a w' a' e)
theorem predicate_forall_closed {ι : Sort _} {S : ι → α → Prop} (h : ∀ i, complex_invariance F R (S i)) : complex_invariance F R fun a => ∀ i, S i a := fun w a w' a' e u i => h i w a w' a' e (u i)
theorem predicate_eq_of_eval_eq {P Q} (p : monomial_product_eval_multilinear_expansion_and_weighted_bounds R P) (q : monomial_product_eval_multilinear_expansion_and_weighted_bounds R Q) {f g : α → F} (a : ∀ x, ev x P = f x) (b : ∀ x, ev x Q = g x) : complex_invariance F R fun x => f x = g x :=
  fun _ x _ x' e u => (a x').symm.trans (((e P Q p q).1 ((a x).trans (u.trans (b x).symm))).trans (b x'))
theorem bounded_relation_map (p : 1 ≤ R) (h : complex_invariance F R S) (f : β → α) {j : FiniteDimAlgebraicClosure.ι F α → FiniteDimAlgebraicClosure.ι F β} (i : Injective j) (c : ∀ b, FiniteDimAlgebraicClosure.e b ∘ j = FiniteDimAlgebraicClosure.e (f b)) :
    complex_invariance F R fun b => S (f b) := fun w b w' b' e => h w _ w' _ fun P Q u v => by
  have r : ∀ P, monomial_product_eval_multilinear_expansion_and_weighted_bounds R P → monomial_product_eval_multilinear_expansion_and_weighted_bounds R (rename j P : MvPolynomial _ F) := fun P u => ⟨(totalDegree_rename_le _ _).trans u.1, fun m => by
    by_cases z : (rename j P).coeff m = 0
    · exact z ▸ (mvpoly_zero_in_norm_set p).2 m
    obtain ⟨n, rfl, -⟩ := coeff_rename_ne_zero j P m z
    exact (coeff_rename_mapDomain j i P n).symm ▸ u.2 n⟩
  simpa only [ev, eval_rename, c] using e _ _ (r P u) (r Q v)
theorem predicate_exists_snd (arbitrary_element_extension : effective_transfer_property (effective_complexity_bounds.trivial_spectrum_instance F)) (b : growth_param_conditions R) (p : to_lex_ordering F α ≤ R) (q : to_lex_ordering F β ≤ R) {S : α × β → Prop} (h : complex_invariance F R S) :
    complex_invariance F (A 1 R) fun a => ∃ b, S (a, b) := fun w a w' a' e ⟨x, u⟩ => (arbitrary_element_extension α β R b p q w a w' a' e x).imp fun _ v => h _ _ _ _ v u
theorem predicate_forall_snd (arbitrary_element_extension : effective_transfer_property (effective_complexity_bounds.trivial_spectrum_instance F)) (b : growth_param_conditions R) (p : to_lex_ordering F α ≤ R) (q : to_lex_ordering F β ≤ R) {S : α × β → Prop} (h : complex_invariance F R S) :
    complex_invariance F (A 1 R) fun a => ∀ b, S (a, b) := fun w a w' a' e u x => (arbitrary_element_extension α β R b p q w' a' w a (fun P Q p q => (e P Q p q).symm) x).elim
  fun y v => h _ _ _ _ (fun P Q p q => (v P Q p q).symm) (u y)
theorem card_product_eq_add : to_lex_ordering F (α × β) = to_lex_ordering F α + to_lex_ordering F β := Fintype.card_sum
theorem complex_dim_function_space [Fintype σ] : to_lex_ordering F (σ → F) = Fintype.card σ := (Fintype.card_prod σ Unit).trans (mul_one _)
variable [Fintype σ]
theorem bounded_evaluation_component (p : 1 ≤ R) (j : σ) {Q} (q : monomial_product_eval_multilinear_expansion_and_weighted_bounds R Q) {g : α × (σ → F) → F} (b : ∀ x, ev x Q = g x) : complex_invariance F R fun t => t.2 j = g t :=
  predicate_eq_of_eval_eq (α := α × (σ → F)) (P := (X (Sum.inr (j, ())) : MvPolynomial (FiniteDimAlgebraicClosure.ι F α ⊕ σ × Unit) F)) (mvpoly_variable_in_norm_set p _) q (fun _ => by exact eval_X _) b
theorem bounded_diag_component (p : 1 ≤ R) (j : σ) : complex_invariance F R fun t : (α × (σ → F)) × (σ → F) => t.2 j = t.1.2 j :=
  bounded_evaluation_component (α := α × (σ → F)) p j (Q := (X (Sum.inl (Sum.inr (j, ()))) : MvPolynomial ((FiniteDimAlgebraicClosure.ι F α ⊕ σ × Unit) ⊕ σ × Unit) F)) (mvpoly_variable_in_norm_set p _)
    fun _ => by exact eval_X _
theorem bounded_aeval_vanishing (c : Fintype.card (σ → Fin (d + 1)) ≤ R) (t : 1 + Fintype.card σ * d ≤ R) :
    complex_invariance F R fun u : ((σ → Fin (d + 1)) → F) × (σ → F) => aeval u.2 (binomial_poly_def d u.1) = 0 :=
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
theorem small [IsAlgClosed F] (arbitrary_element_extension : effective_transfer_property (effective_complexity_bounds.trivial_spectrum_instance F)) (wt : tensor_ranking_property (effective_complexity_bounds.trivial_spectrum_instance F)) (b : growth_param_conditions R) {S : α × (σ → F) → Prop} (h : complex_invariance F R S) (s : Fintype.card σ ≤ R)
    (c : to_lex_ordering F α + Fintype.card (σ → Fin (d + 1)) + Fintype.card (σ → Fin (d + 1)) ≤ R) (t : 1 + Fintype.card σ * d ≤ R) {a : α}
    (g : (σ → Fin (d + 1)) → F) {i Z v} {U : Set ((σ → Fin (d + 1)) → F)}
    (e : ∀ v, binomial_poly_def d g * binomial_poly_def d v ∈ vanishingIdeal F {x | S (a, x)} ↔ v ∈ U) (u : sort_to_type U i Z v ∧ ∀ c', sort_to_type U i Z c' → c' = v) :
    option_eval_logheight F (A 5 R) a v := by
  have p := le_of_add_le_left t
  have z := bounded_aeval_vanishing (F := F) (le_of_add_le_right c) t
  have c1 : to_lex_ordering F ((σ → Fin (d + 1)) → F) ≤ R := complex_dim_function_space.trans_le (le_of_add_le_right c)
  have c2 : to_lex_ordering F (α × ((σ → Fin (d + 1)) → F)) ≤ R := by rw [card_product_eq_add, complex_dim_function_space]; exact le_of_add_le_left c
  have matrix_divisibility_implies_subspace_preservation : to_lex_ordering F ((α × ((σ → Fin (d + 1)) → F)) × ((σ → Fin (d + 1)) → F)) ≤ R := by rwa [card_product_eq_add, card_product_eq_add, complex_dim_function_space]
  have l := fun j {x} (h : x ≤ R) => h.trans (A_increasing j R)
  have h1 : complex_invariance F (A 1 R) fun t : (α × _) × _ => sort_to_type {v | binomial_poly_def d t.1.2 * binomial_poly_def d v ∈ vanishingIdeal F {x | S (t.1.1, x)}} i Z t.2 := by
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
  have c0 : to_lex_ordering F α ≤ R := le_of_add_le_left (le_of_add_le_left c)
  obtain rfl : {v | binomial_poly_def d g * binomial_poly_def d v ∈ vanishingIdeal F {x | S (a, x)}} = U := Set.ext e
  have r := ((wt _ _ _ (l 3 b) (l 3 c0) (l 3 c1) _ h3 () a v ⟨g, u.1, fun c' w => congrFun (u.2 c' w)⟩).2
    (((Ideal.finite_minimalPrimes_of_isNoetherianRing _ (vanishingIdeal F {x | S (a, x)})).finite_subsets.countable.biUnion
      (t := fun 𝒮 _ => {v | sort_to_type {v | binomial_poly_def d v ∈ sInf 𝒮} i Z v ∧ ∀ c', sort_to_type {v | binomial_poly_def d v ∈ sInf 𝒮} i Z c' → ∀ j, c' j = v j}) fun _ _ =>
        Set.Subsingleton.countable fun x p y q => funext (q.2 x p.1)).mono fun v ⟨g, w⟩ => mem_biUnion (sep_subset _ (binomial_poly_def d g ∉ ·)) (by
          simp only [mod_index] at w; exact w))).1
  rw [ackermann_iterated] at r
  exact r
def monic_poly_invertibility_envelope (R : ℕ) (x : F) : Prop := ∃ P : MvPolynomial (FiniteDimAlgebraicClosure.ι F (Unit × F)) F, monomial_product_eval_multilinear_expansion_and_weighted_bounds R P ∧ ev ((), x) P = 0 ∧ ∃ t : F, ev ((), t) P ≠ 0
theorem combined_construction [IsAlgClosed F] [CharZero F] (b : growth_param_conditions R) (s : Fintype.card σ ≤ R) {S : Set (σ → F)} {𝓕 : Finset (MvPolynomial σ F)}
    (p1 : ∀ x ∈ S, ∀ x', (∀ f ∈ 𝓕, aeval x f = 0 ↔ aeval x' f = 0) → x' ∈ S) (p2 : ∀ f ∈ 𝓕, f.totalDegree ≤ R) (two_pow_le_ack_three : 𝓕.card ≤ R) :
    (vanishingIdeal F S).minimalPrimes.ncard ≤ A 4 R ∧ ∀ q ∈ insert (vanishingIdeal F S) (vanishingIdeal F S).minimalPrimes, q = ge_pow_two q (A 4 R) ∧
      (effective_transfer_property (effective_complexity_bounds.trivial_spectrum_instance F) → tensor_ranking_property (effective_complexity_bounds.trivial_spectrum_instance F) → complex_invariance F R (fun t : Unit × (σ → F) => t.2 ∈ S) →
        q ≤ Ideal.span {f ∈ q | f.totalDegree ≤ A 8 R ∧ ∀ m, f.coeff m = 0 ∨ monic_poly_invertibility_envelope (A 8 R) (f.coeff m)}) := by
  have K : ∀ x, R ≤ x → mollifier_properties F x (ack 6 x) := fun x l σ μ ν _ _ M p q r => (fast_growing_bounds_algebraic.matrix_degree_bounds_and_growth.is_K F σ μ ν x M (b.trans l) p q r).1
  have c : to_lex_ordering F Unit ≤ R := (Fintype.card_eq_zero_iff.2 (inferInstanceAs (IsEmpty Empty))).trans_le (Nat.zero_le R)
  unfold growth_param_conditions at b
  obtain ⟨Y, hY⟩ : ∃ Y, Y = ack 6 (E 5 R) := ⟨_, rfl⟩
  obtain ⟨B, hB⟩ : ∃ B, B = ack 6 (E 8 Y) := ⟨_, rfl⟩
  have y_is_nonzero : E 5 R ≤ Y := hY ▸ (lt_ack_right 6 _).le
  have parameter_y_at_least_one : R ≤ Y := (le_E_j le_rfl).trans y_is_nonzero
  have index_three : E 8 Y ≤ B := hB ▸ (lt_ack_right 6 _).le
  have box_power : R ≤ B := parameter_y_at_least_one.trans ((le_E_j le_rfl).trans index_three)
  have e1 : E 2 R ≤ Y := (E_monotone_index le_rfl 3).trans y_is_nonzero
  have d1 : Y + E 2 R ≤ E 1 Y := E_succ_add_bound (j := 0) le_rfl e1
  obtain ⟨n, q⟩ := algebraic_identity_TEPQ (S := S) (𝓕 := 𝓕) (d := R) (e := E 2 R) (N := E 6 Y) p1 p2 (by omega) (hY ▸ K (E 5 R) (le_E_j le_rfl)) (hB ▸ K (E 8 Y) (le_E_j parameter_y_at_least_one))
    (power_bounded_by_iterated_tower (le_E_j le_rfl) (power_bounded_by_iterated_tower (j := 0) (le_E_j (by omega)) s)) (E_succ_mul_bound (power_bounded_by_iterated_tower (le_E_j (by omega)) (le_E_j (two_pow_le_ack_three.trans parameter_y_at_least_one))) (le_E_j e1)) (le_E_j s) (E_succ_mul_bound (E_monotone_index le_rfl 2) (E_succ_add_bound (E_succ_add_bound le_rfl le_rfl) (E_monotone_index le_rfl 1)))
    (le_E_j (s.trans parameter_y_at_least_one)) (E_monotone_index (E_succ_mul_bound (le_E_j (s.trans parameter_y_at_least_one)) d1) 6) (E_succ_add_bound (E_succ_mul_bound le_rfl (E_monotone_index (power_bounded_by_iterated_tower (E_succ_add_bound d1 (le_E_j (by omega))) (le_E_j (s.trans parameter_y_at_least_one))) 3))
      (le_E_j (by omega))) ((E_monotone_index d1 7).trans index_three) ((E_monotone_index (E_succ_mul_bound le_rfl (E_monotone_index d1 5)) 1).trans index_three)
  have t : E 4 B ≤ A 3 R := hB ▸ (E_ack6_shift 4 _).trans (ack_mono_right 6 ((E_succ_add_bound le_rfl (le_E_j (by omega))).trans (hY ▸ (E_ack6_shift 9 _).trans
    (ack_mono_right 6 ((E_succ_add_bound le_rfl (le_E_j (by omega))).trans (E_le_ack6 (by omega)))))))
  have symplectic_action_implies_matrix_en : B ≤ A 4 R := ((le_E_j le_rfl).trans t).trans (ackermann_iterated 1 3 R ▸ A_increasing 1 _)
  refine ⟨n.trans (((E_monotone_index le_rfl 2).trans index_three).trans symplectic_action_implies_matrix_en), fun p u => ⟨((q p u).1.trans_le (truncation_ideal_monotone le_rfl symplectic_action_implies_matrix_en)).antisymm lo_le_p_mul_lo, fun arbitrary_element_extension wt h =>
    (ideal_span_lift (q p u).1 (submodule_covered_by_unique_unit_vectors _)).trans (Ideal.span_mono ?_)⟩⟩
  rintro _ ⟨v, ⟨i, Z, w⟩, rfl⟩
  obtain ⟨g, g1, g2⟩ := (q p u).2
  have k : Fintype.card (σ → Fin (B + 1)) ≤ E 2 B := by
    rw [Fintype.card_fun, Fintype.card_fin]; exact power_bounded_by_iterated_tower (E_succ_add_bound (j := 0) le_rfl (le_E_j (by omega))) (le_E_j (s.trans box_power))
  have m := (E_monotone_index (E_succ_add_bound (le_E_j (show 1 ≤ B by omega)) (E_succ_mul_bound (j := 0) (s.trans box_power) le_rfl)) 2).trans t
  have := small arbitrary_element_extension wt (b.trans (A_increasing 3 R)) (pred_forall_bounded_mono_pred (A_increasing 3 R) h) (s.trans (A_increasing 3 R)) ((E_succ_add_bound (E_succ_add_bound (le_E_j (c.trans box_power)) k) (E_monotone_index k 1)).trans t) m
    (a := ()) _ (fun v => by rw [bounded_degree_linear_map_inverse g1]; exact g2 _) w
  rw [ackermann_iterated] at this
  replace m := m.trans (ackermann_iterated 5 3 R ▸ A_increasing 5 _)
  exact ⟨w.1.1, (totalDegree_bounded_by_card_times_d v).trans (le_of_add_le_right m), fun n => (bounded_degree_linear_map_coeff_cases v n).elim (fun ⟨μ, e⟩ => .inr (e ▸ (bounded_degree_linear_map_coeff_at_ex v μ).symm ▸ this (μ, ())))
    fun z => .inl z.2⟩

end fast_growing_bounds_algebraic.K.mv_poly_degree_noether_normalization.bounded_degree_lifting
