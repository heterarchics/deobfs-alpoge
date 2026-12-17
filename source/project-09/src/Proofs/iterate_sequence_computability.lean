import Proofs.schanuel_height_framework

noncomputable section

namespace bounded_height_framework.computable_polynomial_axioms_and_schanuel

open MvPolynomial NumberField V.extended_scheme_height_properties V.algebraic_independence_bounding Computable

namespace prop_implication

def borel_step (G : ℕ → ℕ) (a t : ℕ) : ℕ := a * a + a + 1 + (G t + t)

def tag_of (G : ℕ → ℕ) (L : List ℕ) : ℕ → ℕ
  | 0 => 2
  | k + 1 => borel_step G (tag_of G L k) (L.getD k 0)

lemma step_right_continuous (G : ℕ → ℕ) (a t : ℕ) : a ≤ borel_step G a t ∧ a * a + a + 1 ≤ borel_step G a t ∧ G t + t ≤ borel_step G a t := by
  unfold borel_step; generalize a * a = p; generalize G t = q; omega

lemma support_set_monotone_in_j (G : ℕ → ℕ) (L : List ℕ) : Monotone (tag_of G L) :=
  monotone_nat_of_le_succ fun _ => (step_right_continuous G _ _).1

lemma list_element_le_iterate (G : ℕ → ℕ) (L : List ℕ) (k : ℕ) : L.getD k 0 ≤ tag_of G L (k + 1) := by
  have := (step_right_continuous G (tag_of G L k) (L.getD k 0)).2.2
  simp only [tag_of]; omega

lemma iterate_append_prefix (G : ℕ → ℕ) (L M : List ℕ) : ∀ k ≤ L.length, tag_of G (L ++ M) k = tag_of G L k
  | 0, _ => rfl
  | k + 1, h => by
    simp only [tag_of]
    rw [iterate_append_prefix G L M k (by omega), List.getD_eq_getElem?_getD, List.getElem?_append_left (by omega),
      ← List.getD_eq_getElem?_getD]

lemma computable_list_getD_iterate_sequence_computability {α : Type} [Primcodable α] {f : α → List ℕ} {g : α → ℕ} (hf : Computable f)
    (hg : Computable g) : Computable fun a => (f a).getD (g a) 0 :=
  (option_getD (list_getElem?.comp hf hg) (const 0)).of_eq fun a => by simp [List.getD_eq_getElem?_getD]

lemma computable_nat_add_iterate_sequence_computability : Computable₂ (· + · : ℕ → ℕ → ℕ) := Primrec.nat_add.to_comp

lemma computable_nat_mul_iterate_sequence_computability : Computable₂ (· * · : ℕ → ℕ → ℕ) := Primrec.nat_mul.to_comp

lemma computable_binary_from_computable_unary {G : ℕ → ℕ} (hG : Computable G) : Computable₂ (borel_step G) :=
  computable_nat_add_iterate_sequence_computability.comp (computable_nat_add_iterate_sequence_computability.comp (computable_nat_add_iterate_sequence_computability.comp (computable_nat_mul_iterate_sequence_computability.comp fst fst) fst) (const 1))
    (computable_nat_add_iterate_sequence_computability.comp (hG.comp snd) snd)

lemma computable_binary_orthogonal_family_swap {G : ℕ → ℕ} (hG : Computable G) : Computable₂ (tag_of G) := by
  refine (nat_rec snd (const 2) (h := fun p q => borel_step G q.2 (p.1.getD q.1 0))
    ((computable_binary_from_computable_unary hG).comp (snd.comp snd) (computable_list_getD_iterate_sequence_computability (fst.comp fst) (fst.comp snd)))).of_eq fun p => ?_
  obtain ⟨L, k⟩ := p
  induction k with
  | zero => rfl
  | succ k ih => exact congrArg (fun a => borel_step G a (L.getD k 0)) ih

lemma monotone_in_s_iterate_sequence_computability (hB : polynomial_l1_norm_height) {s s' : ℕ} {T : List ℕ} {x : ℕ → ℂ} (h : s ≤ s') (hr : indexed_height_bound s T x) :
    indexed_height_bound s' T x := by
  obtain ⟨H, h0, hb, hz⟩ := hr
  exact ⟨H, h0, (hB _ Unit s s' H 0).1 h hb, hz⟩

lemma monotone_in_bound_iterate_sequence_computability {c c' : ℕ → ℕ} (h : ∀ d, c d ≤ c' d) {N : ℕ} {x : ℕ → ℂ} (hl : main_arithmetic_geometry_results c N x) : main_arithmetic_geometry_results c' N x := by
  intro F _ _ i y hy
  refine (hl F i y hy).trans (mul_le_mul_of_nonneg_right (by exact_mod_cast h _) ?_)
  have h1 : (1 : ℝ) ≤ |(discr F : ℝ)| := by
    rw [← Int.cast_abs]; exact_mod_cast Int.one_le_abs (discr_ne_zero F)
  have := Real.log_nonneg h1
  linarith

lemma non_indep_bounded_is_small_base_case (hB : polynomial_l1_norm_height) (N : ℕ) (x : ℕ → ℂ) : non_indep_bounded_is_small 2 N (N + 1) x := by
  intro T hT hlt
  obtain ⟨i, j, hij, he⟩ := Fintype.exists_ne_map_eq_of_card_lt
    (fun l : Fin T.length => (⟨T.get l, hlt _ (List.get_mem _ _)⟩ : Fin N)) (by simp [hT])
  have coroot_commutes_with_other_e : T.get i = T.get j := congrArg Fin.val he
  have hX := (hB (Fin T.length) Unit 1 1 0 0).2.2.1
  refine ⟨X i - X j, sub_ne_zero.mpr ((X_injective (R := ℤ)).ne hij), ?_, ?_⟩
  · rw [sub_eq_add_neg]
    exact (hB (Fin T.length) Unit 1 1 (X i) (-X j)).2.2.2.2.2.1 (hX i) ((hB _ Unit 1 1 (X j) 0).2.2.2.2.1 (hX j))
  · simp only [map_sub, aeval_X, coroot_commutes_with_other_e, sub_self]

lemma finite_list_uniform_threshold {γ : Type} (S : List γ) (R : γ → ℕ → Prop) (h : ∀ g ∈ S, ∃ s₀, ∀ s, s₀ ≤ s → R g s) :
    ∃ s₀, ∀ s, s₀ ≤ s → ∀ g ∈ S, R g s := by
  induction S with
  | nil => exact ⟨0, fun _ _ g hg => by simp at hg⟩
  | cons a S ih =>
    obtain ⟨s₁, h₁⟩ := h a (List.mem_cons_self ..)
    obtain ⟨s₂, h₂⟩ := ih fun g hg => h g (List.mem_cons_of_mem _ hg)
    refine ⟨max s₁ s₂, fun s hs g hg => ?_⟩
    rcases List.mem_cons.1 hg with rfl | hg
    · exact h₁ s (le_of_max_le_left hs)
    · exact h₂ s (le_of_max_le_right hs) g hg

end prop_implication

open prop_implication in
theorem main_result_module : prop_implication := by
  rintro ⟨G, h_continuous_on_5, measurable_g, hG⟩ hB hE ⟨l, hl, hsep⟩ a_jl_decomposition ⟨eigenvector_equation, hPp, h_finite_set_2⟩
  obtain ⟨finite_rank_generator_reduction, h_list_prefixes, linear_indep_image⟩ := hE.list_prefixes_n (β := ℕ)
  have hsub : Computable₂ (· - · : ℕ → ℕ → ℕ) := Primrec.nat_sub.to_comp
  have h_pos_zero_two := computable_binary_orthogonal_family_swap h_continuous_on_5
  refine ⟨fun s d => d * G (s + d) + d * (s * (s + 1)), ?_, fun z => ∃ L : List ℕ,
    z.1.1 + tag_of G L z.1.1 ≤ z.2 ∧ ∀ k < z.1.1, ∀ T ∈ finite_rank_generator_reduction (List.range z.1.1, z.1.1 - k),
      ∀ Q ∈ l ((z.1.1, z.1.1 - k), tag_of G L k), eigenvector_equation (((z.1.1, z.1.2), T, Q), L.getD k 0), ?_, ?_⟩
  · exact computable_nat_add_iterate_sequence_computability.comp (computable_nat_mul_iterate_sequence_computability.comp snd (h_continuous_on_5.comp (computable_nat_add_iterate_sequence_computability.comp fst snd)))
      (computable_nat_mul_iterate_sequence_computability.comp snd (computable_nat_mul_iterate_sequence_computability.comp fst (computable_nat_add_iterate_sequence_computability.comp fst (const 1))))
  · have h5 := hE.comp hPp (f := fun y : ((((((ℕ × List signed_nat_list) × ℕ) × List ℕ) × ℕ) × List ℕ) × List signed_nat_list) =>
        (((y.1.1.1.1.1.1, y.1.1.1.1.1.2), y.1.2, y.2), y.1.1.1.2.getD y.1.1.2 0))
      (pair (pair (pair (fst.comp (fst.comp (fst.comp (fst.comp (fst.comp fst)))))
        (snd.comp (fst.comp (fst.comp (fst.comp (fst.comp fst))))))
        (pair (snd.comp fst) snd)) (computable_list_getD_iterate_sequence_computability (snd.comp (fst.comp (fst.comp fst))) (snd.comp (fst.comp fst))))
    have h4 := hE.all h5 (l := fun u : ((((ℕ × List signed_nat_list) × ℕ) × List ℕ) × ℕ) × List ℕ =>
        l ((u.1.1.1.1.1, u.1.1.1.1.1 - u.1.2), tag_of G u.1.1.2 u.1.2))
      (hl.comp (pair (pair (fst.comp (fst.comp (fst.comp (fst.comp fst))))
        (hsub.comp (fst.comp (fst.comp (fst.comp (fst.comp fst)))) (snd.comp fst)))
        (h_pos_zero_two.comp (snd.comp (fst.comp fst)) (snd.comp fst))))
    have h3 := hE.all h4 (l := fun v : (((ℕ × List signed_nat_list) × ℕ) × List ℕ) × ℕ =>
        finite_rank_generator_reduction (List.range v.1.1.1.1, v.1.1.1.1 - v.2))
      (h_list_prefixes.comp (pair (Primrec.list_range.to_comp.comp (fst.comp (fst.comp (fst.comp fst))))
        (hsub.comp (fst.comp (fst.comp (fst.comp fst))) snd)))
    have h2 := hE.h_repred_bounded h3 (n := fun w : ((ℕ × List signed_nat_list) × ℕ) × List ℕ => w.1.1.1) (fst.comp (fst.comp fst))
    obtain ⟨_, hle⟩ := Primrec.nat_le
    have hA : Computable fun w : ((ℕ × List signed_nat_list) × ℕ) × List ℕ => w.1.1.1 + tag_of G w.2 w.1.1.1 :=
      computable_nat_add_iterate_sequence_computability.comp (fst.comp (fst.comp fst)) (h_pos_zero_two.comp snd (fst.comp (fst.comp fst)))
    have h_frobenius_defect_eq : Computable fun w : ((ℕ × List signed_nat_list) × ℕ) × List ℕ => decide (w.1.1.1 + tag_of G w.2 w.1.1.1 ≤ w.1.2) :=
      (hle.to_comp.comp (hA.pair (snd.comp fst))).of_eq fun _ => decide_eq_decide.2 Iff.rfl
    have h1 := hE.and (ComputablePred.to_re (p := fun w : ((ℕ × List signed_nat_list) × ℕ) × List ℕ =>
        w.1.1.1 + tag_of G w.2 w.1.1.1 ≤ w.1.2) ⟨inferInstance, h_frobenius_defect_eq⟩) h2
    exact hE.ex h1
  intro N E
  constructor
  · rintro s ⟨L, homogeneous_poly_eval_bound_galois_valuation_analytic_structure, cone_satisfaction⟩ x hx
    dsimp only at homogeneous_poly_eval_bound_galois_valuation_analytic_structure cone_satisfaction
    by_contra ideal_restriction_norm_bound
    have tag_bound_by_s : ∀ k ≤ N, tag_of G L k ≤ s := fun k hk => (support_set_monotone_in_j G L hk).trans (by omega)
    have key : ∀ k ≤ N, non_indep_bounded_is_small (tag_of G L k) N (N - k + 1) x := by
      intro k
      induction k with
      | zero => intro _; simpa [tag_of] using non_indep_bounded_is_small_base_case hB N x
      | succ k ih =>
        intro hk T hT h_degree_le_n
        have factorial_degree_bound : T.length = N - k := by omega
        have not_indep_x := ih (by omega)
        rw [show N - k + 1 = T.length + 1 by omega] at not_indep_x
        have reduce_polynomial_identity_to_S := step_right_continuous G (tag_of G L k) (L.getD k 0)
        rcases hsep _ N T x h_degree_le_n not_indep_x with hr | ⟨hnd, Q, hQ, hroots⟩
        · exact monotone_in_s_iterate_sequence_computability hB reduce_polynomial_identity_to_S.2.1 hr
        · rw [factorial_degree_bound] at hQ
          have hp := cone_satisfaction k (by omega) T ((linear_indep_image _ _ _).2 ⟨factorial_degree_bound, fun i hi => List.mem_range.2 (h_degree_le_n i hi)⟩) Q hQ
          rcases (h_finite_set_2 N E T Q h_degree_le_n).1 _ hp G hG hnd x hx hroots with hr | hl'
          · exact monotone_in_s_iterate_sequence_computability hB reduce_polynomial_identity_to_S.2.2 hr
          · refine absurd (monotone_in_bound_iterate_sequence_computability (fun d => ?_) hl') ideal_restriction_norm_bound
            have ht : L.getD k 0 ≤ s := (list_element_le_iterate G L k).trans (tag_bound_by_s _ hk)
            exact Nat.le_add_right_of_le (Nat.mul_le_mul_left d (measurable_g (by omega)))
    have implies_hecke_eigenvec_and_sl2_triple_3 := a_jl_decomposition _ N x (by simpa using key N le_rfl)
    refine ideal_restriction_norm_bound (monotone_in_bound_iterate_sequence_computability (fun d => ?_) implies_hecke_eigenvec_and_sl2_triple_3)
    have h1 := tag_bound_by_s N le_rfl
    exact Nat.le_add_left_of_le (Nat.mul_le_mul_left d (Nat.mul_le_mul (by omega) (by omega)))
  · intro hgen
    have build : ∀ m ≤ N, ∃ L : List ℕ, L.length = m ∧ ∀ k < m, ∀ T ∈ finite_rank_generator_reduction (List.range N, N - k),
        ∀ Q ∈ l ((N, N - k), tag_of G L k), eigenvector_equation (((N, E), T, Q), L.getD k 0) := by
      intro m
      induction m with
      | zero => exact fun _ => ⟨[], rfl, fun k hk => absurd hk (Nat.not_lt_zero _)⟩
      | succ m ih =>
        intro hm
        obtain ⟨L, h_lower_endpoint_bound, hL⟩ := ih (by omega)
        obtain ⟨t, ht⟩ := finite_list_uniform_threshold (finite_rank_generator_reduction (List.range N, N - m))
          (fun T s => ∀ Q ∈ l ((N, N - m), tag_of G L m), eigenvector_equation (((N, E), T, Q), s)) fun T hT =>
            finite_list_uniform_threshold _ (fun Q s => eigenvector_equation (((N, E), T, Q), s)) fun Q _ =>
              (h_finite_set_2 N E T Q fun i hi => List.mem_range.1 (((linear_indep_image _ _ _).1 hT).2 i hi)).2
                (List.ne_nil_of_length_pos (by rw [((linear_indep_image _ _ _).1 hT).1]; omega)) hgen
        refine ⟨L ++ [t], by simp [h_lower_endpoint_bound], fun k hk => ?_⟩
        rw [iterate_append_prefix G L [t] k (by omega)]
        rcases Nat.lt_succ_iff_lt_or_eq.1 hk with hk | hk
        · rw [List.getD_eq_getElem?_getD, List.getElem?_append_left (by omega), ← List.getD_eq_getElem?_getD]
          exact hL k hk
        · subst hk
          have : (L ++ [t]).getD k 0 = t := by rw [← h_lower_endpoint_bound]; simp
          rw [this]; exact ht t le_rfl
    obtain ⟨L, -, hL⟩ := build N le_rfl
    exact ⟨N + tag_of G L N, L, le_rfl, hL⟩

end bounded_height_framework.computable_polynomial_axioms_and_schanuel
