module
public import Proofs.schanuel_generated_subalgebra
public import Proofs.transcendence_basis_derivations_4

@[expose] public section

noncomputable section
namespace valuation_height_bounds_3.derivation_height_main.schanuel_main_existence_2
open NumberField Height Module MvPolynomial diophantine_approximation_height_bounds bounded_height_framework.V bounded_height_framework.V.algebraic_independence_bounding

namespace bounded_degree_iterate_growth

private theorem growth_fn_self_le {G : ℕ → ℕ} (hG : good_function_structure_probabilistic_independence_bounds G) (b : ℕ) : b ≤ G b :=
  (Nat.le_add_right b 2).trans ((Nat.le_self_pow (by omega) _).trans (hG.2 b))

private theorem iterate_monotone_in_argument {G : ℕ → ℕ} (hG : good_function_structure_probabilistic_independence_bounds G) (b : ℕ) {i j : ℕ} (hij : i ≤ j) : G^[i] b ≤ G^[j] b :=
  (monotone_nat_of_le_succ (f := fun k => G^[k] b) fun k => by
    show G^[k] b ≤ G^[k + 1] b
    rw [Function.iterate_succ_apply']
    exact growth_fn_self_le hG _) hij

private theorem g_dominates_linear {G : ℕ → ℕ} (hG : good_function_structure_probabilistic_independence_bounds G) (b : ℕ) : 2 * b + 1 ≤ G b := by
  have h1 : (b + 2) ^ 2 ≤ (b + 2) ^ (b + 2) := Nat.pow_le_pow_right (by omega) (by omega)
  nlinarith [hG.2 b]

private theorem poly_degree_monotone_algebraic_independence_bounding {σ : Type} {g g' : ℕ} {P : MvPolynomial σ ℤ} (h : g ≤ g') (hP : bounded_height_number_field_structure g P) :
    bounded_height_number_field_structure g' P :=
  (bounded_poly_closure_properties_holds σ σ g g' P 0).1 h hP

private theorem degree_of_variable {σ : Type} (i : σ) : bounded_height_number_field_structure 1 (X i : MvPolynomial σ ℤ) :=
  (bounded_poly_closure_properties_holds σ σ 1 1 0 0).2.2.1 i

private theorem height_constant_number_field_approximation_and_witt_vectors {σ : Type} {g : ℕ} (a : ℤ) (ha : a.natAbs ≤ 2 ^ g) : bounded_height_number_field_structure g (C a : MvPolynomial σ ℤ) :=
  (bounded_poly_closure_properties_holds σ σ g g 0 0).2.2.2.1 a ha

private theorem valuation_mul_ball_containment_transcendence {σ : Type} {g g' : ℕ} {P Q : MvPolynomial σ ℤ} (hP : bounded_height_number_field_structure g P) (hQ : bounded_height_number_field_structure g' Q) :
    bounded_height_number_field_structure (g + g') (P * Q) :=
  (bounded_poly_closure_properties_holds σ σ g g' P Q).2.2.2.2.2.2.1 hP hQ

private theorem height_rename_injective_number_field_approximation_and_witt_vectors {σ τ : Type} {g : ℕ} {P : MvPolynomial σ ℤ} (f : σ → τ) (hP : bounded_height_number_field_structure g P) :
    bounded_height_number_field_structure g (rename f P) :=
  (bounded_poly_closure_properties_holds σ τ g g P 0).2.2.2.2.2.2.2.2.2.1 hP f

private theorem height_finset_sum_number_field_approximation_and_witt_vectors {σ ι : Type} {g : ℕ} (s : Finset ι) (f : ι → MvPolynomial σ ℤ)
    (hf : ∀ i ∈ s, bounded_height_number_field_structure g (f i)) : bounded_height_number_field_structure (g + s.card) (∑ i ∈ s, f i) :=
  ((bounded_poly_closure_properties_holds σ ι g g 0 0).2.2.2.2.2.2.2.2.2.2.2.2.1 s f hf).1

private theorem evaluation_divisibility_monotone {τ K : Type} [CommRing K] {y : τ → K} {x : K} {g g' : ℕ} (h : g ≤ g')
    (hx : bounded_dependence_with_constant g y x) : bounded_dependence_with_constant g' y x := by
  obtain ⟨H, h0, hb, he⟩ := hx
  exact ⟨H, h0, poly_degree_monotone_algebraic_independence_bounding h hb, he⟩

private theorem approx_monotone_in_bound_v2 {τ K : Type} [CommRing K] {w : τ → K} {x : K} {g g' : ℕ} (h : g ≤ g')
    (hx : bounded_rational_expression g w x) : bounded_rational_expression g' w x := by
  obtain ⟨a, b, ha, hb, h0, he⟩ := hx
  exact ⟨a, b, poly_degree_monotone_algebraic_independence_bounding h ha, poly_degree_monotone_algebraic_independence_bounding h hb, h0, he⟩

private theorem divisibility_at_zero_divisibility_degree_wronskian_bound {τ K : Type} [CommRing K] (y : τ → K) {g : ℕ} (hg : 1 ≤ g) : bounded_dependence_with_constant g y 0 :=
  ⟨X none, X_ne_zero _, poly_degree_monotone_algebraic_independence_bounding hg (degree_of_variable none), by simp⟩

private theorem base_case_schanuel_main_existence {τ K : Type} [CommRing K] (y : τ → K) {g : ℕ} (hg : 2 ≤ g) : bounded_dependence_with_constant g y 1 := by
  have hL := bounded_poly_closure_properties_holds (Option τ) (Option τ) 1 g (X none) (C (-1))
  have h2 : bounded_height_number_field_structure 2 (X none + C (-1) : MvPolynomial (Option τ) ℤ) :=
    hL.2.2.2.2.2.1 (hL.2.2.1 none) (hL.2.2.2.1 (-1) (by norm_num))
  have e : (X none - 1 : MvPolynomial (Option τ) ℤ) = X none + C (-1) := by simp [sub_eq_add_neg]
  refine ⟨X none - 1, fun h => ?_, ?_, by simp⟩
  · have := congrArg (eval fun _ => (0 : ℤ)) h
    simp at this
  · rw [e]
    exact (bounded_poly_closure_properties_holds (Option τ) (Option τ) 2 g (X none + C (-1)) 0).1 hg h2

private theorem aeval_option_elimination {k : Type} [Field k] {r : ℕ} (θ : k)
    (q : MvPolynomial (Option (Fin (r + 1))) ℤ) {L : Type} [CommRing L] [Algebra k L]
    (y : Option (Fin (r + 1)) → L) (hy : y none = algebraMap k L θ) :
    aeval y q = aeval (y ∘ some) (derivations_and_power_series_independence.eval_poly_ring_hom θ q) := by
  unfold derivations_and_power_series_independence.eval_poly_ring_hom
  induction q using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq => simp only [map_add, hp, hq]
  | mul_X p n hp =>
    simp only [map_mul, hp, aeval_X]
    congr 1
    cases n with
    | none => simp [hy]
    | some l => simp

variable {C : Type} [Field C] [CharZero C]

private def gen_element_of_index_schanuel_main_existence {ι : Type} (W : ι → C) (i : ι) : gen W := ⟨W i, IntermediateField.subset_adjoin _ _ ⟨i, rfl⟩⟩

private theorem valuation_commutes_with_aeval_algebraic_independence_derivations_2 {ι : Type} (W : ι → C) {σ : Type} (f : σ → gen W) (p : MvPolynomial σ ℤ) :
    ((aeval f p : gen W) : C) = aeval (fun o => (f o : C)) p := by
  induction p using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq => simp [hp, hq]
  | mul_X p o hp => simp [hp]

private theorem coeff_approximation_bound (S : number_field_setup) [Algebra S.k C] [Algebra S.E C] [IsScalarTower S.k S.E C] {N p : ℕ}
    {g : ℕ} (θ : S.k) (hθ : IntermediateField.adjoin ℚ {θ} = ⊤) (lam : Fin p × Fin S.ω.g → S.E)
    (y : Fin N × Fin (S.r + 1) → C) (n : Fin N → ℕ) (o : Fin N → Fin (S.r + 1)) (h_remainder_21 : S.ω.g ≤ g)
    (hc : ∀ a b l, field_extension_data g θ (S.ω.c a b l)) (j : Fin N) (hn : 0 < n j ∧ n j ≤ g) (i : Fin p)
    (l : Fin (S.r + 1)) : bounded_rational_expression (2 * g + 1) (gen_element_of_index_schanuel_main_existence (combined_field_map θ lam y)) (coeff S θ lam y hθ n o j i l) := by
  choose q hq hqc using fun a => hc a (o j) l
  let f : Option (Fin (S.r + 1)) → Option ((Fin p × Fin S.ω.g) ⊕ (Fin N × Fin (S.r + 1))) :=
    fun o' => o'.elim none fun l' => some (Sum.inr (j, l'))
  have quadratic_form_real_part_nonnegativity : (n j : C) ≠ 0 := Nat.cast_ne_zero.2 hn.1.ne'
  refine ⟨∑ a, X (some (Sum.inl (i, a))) * rename f (q a), MvPolynomial.C (n j : ℤ), ?_, ?_, ?_, ?_⟩
  · refine poly_degree_monotone_algebraic_independence_bounding ?_ (height_finset_sum_number_field_approximation_and_witt_vectors Finset.univ _ fun a _ => valuation_mul_ball_containment_transcendence (degree_of_variable _) (height_rename_injective_number_field_approximation_and_witt_vectors f (hq a)))
    rw [Finset.card_univ, Fintype.card_fin]
    omega
  · exact height_constant_number_field_approximation_and_witt_vectors _ (by rw [Int.natAbs_natCast]; exact (hn.2.trans (by omega : g ≤ 2 * g + 1)).trans Nat.lt_two_pow_self.le)
  · intro h
    have h' := congrArg Subtype.val h
    rw [valuation_commutes_with_aeval_algebraic_independence_derivations_2] at h'
    simp at h'
    omega
  · apply Subtype.ext
    have log_height_bound : ∀ a, aeval (fun o' => (gen_element_of_index_schanuel_main_existence (combined_field_map θ lam y) (f o') : C)) (q a) =
        aeval (fun m => y (j, m)) (S.ω.c a (o j) l) := by
      intro a
      rw [aeval_option_elimination θ (q a) _ rfl, hqc a]
      rfl
    rw [MulMemClass.coe_mul, valuation_commutes_with_aeval_algebraic_independence_derivations_2, valuation_commutes_with_aeval_algebraic_independence_derivations_2]
    show _ * auxiliary_element S lam y n o j i l = _
    simp only [auxiliary_element, aeval_C, map_sum, map_mul, aeval_X, aeval_rename, Function.comp_def, log_height_bound]
    rw [eq_intCast, Int.cast_natCast, mul_inv_cancel_left₀ quadratic_form_real_part_nonnegativity]
    rfl

end bounded_degree_iterate_growth

open bounded_degree_iterate_growth in
theorem main_approximation_theorem_schanuel_main_existence {G : ℕ → ℕ} (hL : has_nat_size.entropy_admissibility G) (hG : good_function_structure_probabilistic_independence_bounds G) (S : number_field_setup) (g : ℕ) (θ : S.k)
    (hS : S.setup_satisfies_conditions g θ) (hθ : IntermediateField.adjoin ℚ {θ} = ⊤) (C : Type) [Field C] [CharZero C]
    [Algebra S.k C] [Algebra S.E C] [IsScalarTower S.k S.E C] (N p : ℕ) (n : Fin N → ℕ)
    (o : Fin N → Fin (S.r + 1)) (y : Fin N × Fin (S.r + 1) → C) (lam : Fin p × Fin S.ω.g → S.E)
    (is_homogeneous_2 : ∀ i, bounded_algebraic_dependence g fun _ : Unit => lam i)
    (hy : ∀ j, 0 < n j ∧ n j ≤ g ∧ S.ω.base_point_condition (o j) (fun l => y (j, l))) (m : ℕ) (hgm : g ≤ m)
    (hcard : Fintype.card (Option ((Fin p × Fin S.ω.g) ⊕ (Fin N × Fin (S.r + 1)))) + 2 ≤ m)
    (T₀ : Finset (Option ((Fin p × Fin S.ω.g) ⊕ (Fin N × Fin (S.r + 1)))))
    (hind : AlgebraicIndependent ℚ fun t : T₀ => combined_field_map θ lam y t)
    (log_height_upper_bound_height_bounds_and_monotonicity : ∀ i, bounded_dependence_with_constant m (fun t : T₀ => combined_field_map θ lam y t) (combined_field_map θ lam y i))
    (shift_deriv : Basis (Fin T₀.card) (gen (combined_field_map θ lam y)) (Derivation ℚ (gen (combined_field_map θ lam y)) (gen (combined_field_map θ lam y))))
    (h_matrix_identity_2 : constructible_set_conclusion_bundle.pair_orthogonality_condition (pair_instance_from_basis (combined_field_map θ lam y) shift_deriv) (index_map_x T₀)) (j₀ : Fin N) (J₀ : Fin T₀.card → Fin p)
    (h0 : reindexed_matrix_det S θ lam y hθ n o j₀ shift_deriv J₀ ≠ 0) :
    (∀ J, bounded_rational_expression (G^[20] m) (pair_instance_from_basis (combined_field_map θ lam y) shift_deriv).x
      (reindexed_matrix_det S θ lam y hθ n o j₀ shift_deriv J / reindexed_matrix_det S θ lam y hθ n o j₀ shift_deriv J₀)) ∧
    ∀ J, bounded_dependence_with_constant (G^[20] m) ((pair_instance_from_basis (combined_field_map θ lam y) shift_deriv).x ∘ index_map_x T₀) (reindexed_matrix_det S θ lam y hθ n o j₀ shift_deriv J) := by
  have theta_in_nonunits := height_bound_for_independent_family hL hG (combined_field_map θ lam y) T₀ shift_deriv m hcard hind log_height_upper_bound_height_bounds_and_monotonicity
  obtain ⟨h_extra_48, h_intro_var_49, -, -, h_extra_param_2, -, -, h_theta_transform, -⟩ := hL
  obtain ⟨_, hD, -⟩ := hS
  let E : alg_indep_data_algebraic_independence_bounding :=
    { K := gen (combined_field_map θ lam y)
      τ := Fin T₀.card
      y := (pair_instance_from_basis (combined_field_map θ lam y) shift_deriv).x ∘ index_map_x T₀
      indep := theta_in_nonunits.2.1 }
  have exponential_inverse_for_level_two : 2 ≤ m := by omega
  have measurable_g : m ≤ G m := growth_fn_self_le hG m
  have hTm : T₀.card ≤ m := (Finset.card_le_univ T₀).trans (by omega)
  have term_rlfrrq : G m ≤ G (G m) := growth_fn_self_le hG _
  have field_descent_to_valuation : G (G m) ≤ G (G (G m)) := growth_fn_self_le hG _
  have module_hom := g_dominates_linear hG m
  have hτ : ∀ b, T₀.card ≤ b → Fintype.card E.τ ≤ b := fun b h => (Fintype.card_fin _).trans_le h
  have hx : ∀ b, bounded_dependence_with_constant (G m) E.y ((pair_instance_from_basis (combined_field_map θ lam y) shift_deriv).x b) := theta_in_nonunits.2.2.1
  have complex_sign_to_zmod2 : ∀ i, bounded_dependence_with_constant (G m) E.y (gen_element_of_index_schanuel_main_existence (combined_field_map θ lam y) i) := by
    intro i
    by_cases hi : combined_field_map θ lam y i = 0
    · have k_nonneg : gen_element_of_index_schanuel_main_existence (combined_field_map θ lam y) i = 0 := Subtype.ext hi
      rw [k_nonneg]
      exact divisibility_at_zero_divisibility_degree_wronskian_bound _ (by omega)
    · have h1 : gen_element_of_index_schanuel_main_existence (combined_field_map θ lam y) i = (pair_instance_from_basis (combined_field_map θ lam y) shift_deriv).x (Fintype.equivFin _ i).succ :=
        Subtype.ext (by simp [gen_element_of_index_schanuel_main_existence, pair_instance_from_basis, pad_with_one, cons_one_nonzero_or_one, nonzero_or_one_schanuel_main_existence, hi])
      rw [h1]
      exact hx _
  have hcoeff : ∀ i l, bounded_dependence_with_constant (G (G m)) E.y (coeff S θ lam y hθ n o j₀ i l) := fun i l =>
    (h_intro_var_49 E (G m) _).1 (gen_element_of_index_schanuel_main_existence (combined_field_map θ lam y)) _ complex_sign_to_zmod2
      (approx_monotone_in_bound_v2 (by omega)
        (coeff_approximation_bound S θ hθ lam y n o hD.2.2.2.2.2.1 hD.2.2.2.2.2.2.2 j₀ ⟨(hy j₀).1, (hy j₀).2.1⟩ i l))
  have hderiv : ∀ t l, bounded_dependence_with_constant (G (G m)) E.y (shift_deriv t (evaluation_2 S θ lam y j₀ l)) := by
    intro t l
    refine h_theta_transform E (G m) (shift_deriv t) (evaluation_2 S θ lam y j₀ l)
      ⟨hτ _ (hTm.trans measurable_g), hτ _ (hTm.trans measurable_g), fun s => ?_⟩ (complex_sign_to_zmod2 (some (Sum.inr (j₀, l))))
    show bounded_dependence_with_constant (G m) E.y (shift_deriv t ((pair_instance_from_basis (combined_field_map θ lam y) shift_deriv).x (index_map_x T₀ s)))
    rw [show shift_deriv t ((pair_instance_from_basis (combined_field_map θ lam y) shift_deriv).x (index_map_x T₀ s)) = if s = t then 1 else 0 from h_matrix_identity_2 s t]
    split_ifs
    · exact base_case_schanuel_main_existence _ (by omega)
    · exact divisibility_at_zero_divisibility_degree_wronskian_bound _ (by omega)
  have hentry : ∀ (J : Fin T₀.card → Fin p) i t, bounded_dependence_with_constant (G (G (G m))) E.y
      (∑ l, coeff S θ lam y hθ n o j₀ (J i) l * shift_deriv t (evaluation_2 S θ lam y j₀ l)) := by
    intro J i t
    refine (h_intro_var_49 E (G (G m)) _).1 (Sum.elim (fun interleave_sequences_arithmetical_definability : Fin p × Fin (S.r + 1) => coeff S θ lam y hθ n o j₀ interleave_sequences_arithmetical_definability.1 interleave_sequences_arithmetical_definability.2)
      (fun drop_prefix_x : Fin T₀.card × Fin (S.r + 1) => shift_deriv drop_prefix_x.1 (evaluation_2 S θ lam y j₀ drop_prefix_x.2))) _
      (fun interleave_sequences_arithmetical_definability => ?_) ⟨∑ l, X (Sum.inl (J i, l)) * X (Sum.inr (t, l)), MvPolynomial.C 1, ?_, ?_, ?_, ?_⟩
    · rcases interleave_sequences_arithmetical_definability with interleave_sequences_arithmetical_definability | drop_prefix_x
      · exact hcoeff _ _
      · exact hderiv _ _
    · refine poly_degree_monotone_algebraic_independence_bounding ?_ (height_finset_sum_number_field_approximation_and_witt_vectors Finset.univ _ fun l _ => valuation_mul_ball_containment_transcendence (degree_of_variable _) (degree_of_variable _))
      rw [Finset.card_univ, Fintype.card_fin]
      have := hD.2.2.2.1
      omega
    · exact height_constant_number_field_approximation_and_witt_vectors 1 (by simpa using Nat.one_le_two_pow)
    · simp
    · simp [map_sum]
  have h_det_formula : ∀ J, bounded_dependence_with_constant (G (G (G (G m)))) E.y (reindexed_matrix_det S θ lam y hθ n o j₀ shift_deriv J) := fun J =>
    (h_intro_var_49 E (G (G (G m))) (Fin T₀.card)).2
      (Matrix.of fun i t => ∑ l, coeff S θ lam y hθ n o j₀ (J i) l * shift_deriv t (evaluation_2 S θ lam y j₀ l))
      (by rw [Fintype.card_fin]; omega) fun i t => hentry J i t
  have pow_k_eq_16 : G m ≤ G^[6] m := iterate_monotone_in_argument hG m (i := 1) (by norm_num)
  refine ⟨fun J => ?_, fun J => evaluation_divisibility_monotone (iterate_monotone_in_argument hG m (i := 4) (by norm_num)) (h_det_formula J)⟩
  have hinv := (h_extra_48 E _ _ _ (h_det_formula J₀) (h_det_formula J)).2.2.2.1
  have h_ratio_in_oval := (h_extra_48 E (G (G (G (G (G m))))) _ _ (evaluation_divisibility_monotone (growth_fn_self_le hG _) (h_det_formula J)) hinv).2.1
  rw [div_eq_mul_inv]
  refine approx_monotone_in_bound_v2 (iterate_monotone_in_argument hG m (i := 7) (by norm_num))
    (h_extra_param_2 E _ _ (pair_instance_from_basis (combined_field_map θ lam y) shift_deriv).x _ ⟨hτ _ (hTm.trans (measurable_g.trans pow_k_eq_16)),
      (Fintype.card_fin _).trans_le (theta_in_nonunits.1.trans pow_k_eq_16), fun b => evaluation_divisibility_monotone pow_k_eq_16 (hx b)⟩ h_ratio_in_oval ?_)
  exact (pair_instance_from_basis (combined_field_map θ lam y) shift_deriv).adjoin_eq_top_4.ge IntermediateField.mem_top

end valuation_height_bounds_3.derivation_height_main.schanuel_main_existence_2
