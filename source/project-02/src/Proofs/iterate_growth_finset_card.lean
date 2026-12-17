module
public import Proofs.perturbed_ratio_frames
public import Proofs.poly_coefficient_norms

@[expose] public section

noncomputable section
namespace valuation_height_bounds_3.derivation_height_main.schanuel_main_existence_2
open MvPolynomial Module diophantine_approximation_height_bounds bounded_height_framework.V bounded_height_framework.V.algebraic_independence_bounding

namespace approximation_iteration_bounds

private theorem monotone_growth_bound {G : ℕ → ℕ} (hG : good_function_structure_probabilistic_independence_bounds G) (b : ℕ) : b ≤ G b :=
  (Nat.le_add_right b 2).trans ((Nat.le_self_pow (by omega) _).trans (hG.2 b))

private theorem le_iterate_self {G : ℕ → ℕ} (hG : good_function_structure_probabilistic_independence_bounds G) (k b : ℕ) : b ≤ G^[k] b := by
  induction k with
  | zero => exact le_rfl
  | succ k ih => rw [Function.iterate_succ_apply']; exact ih.trans (monotone_growth_bound hG _)

private theorem lift_iterate_monotone {G : ℕ → ℕ} (hG : good_function_structure_probabilistic_independence_bounds G) {i j : ℕ} (hij : i ≤ j) (b : ℕ) : G^[i] b ≤ G^[j] b := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hij
  rw [Function.iterate_add_apply]
  exact hG.1.iterate i (le_iterate_self hG k b)

private theorem count_scaled {G : ℕ → ℕ} (hG : good_function_structure_probabilistic_independence_bounds G) {m a : ℕ} (hm : 2 ≤ m)
    (ha : a ≤ 5 * m ^ 3 + (m ^ 3) ^ m) : a ≤ G^[2] m := by
  show a ≤ G (G m)
  have hX : (m + 2) ^ (m + 2) ≤ G m := hG.2 m
  have h3 : m ^ 3 ≤ G m := (Nat.pow_le_pow_left (by omega) 3).trans
    ((Nat.pow_le_pow_right (by omega) (by omega)).trans hX)
  have h_dvd_count : m ≤ G m := monotone_growth_bound hG m
  have hX1 : 1 ≤ G m := by omega
  have h_idempotent_eq : G m ≤ G m ^ G m := Nat.le_self_pow (by omega) _
  have house_pow_le_pow_house : (m ^ 3) ^ m ≤ G m ^ G m :=
    (Nat.pow_le_pow_left h3 m).trans (Nat.pow_le_pow_right hX1 h_dvd_count)
  have reduction_coordinate_height_dichotomy : 6 ≤ (G m + 2) ^ 2 := by nlinarith
  calc a ≤ 6 * G m ^ G m := by linarith
    _ ≤ (G m + 2) ^ 2 * (G m + 2) ^ G m := Nat.mul_le_mul reduction_coordinate_height_dichotomy (Nat.pow_le_pow_left (by omega) _)
    _ = (G m + 2) ^ (G m + 2) := by rw [← pow_add, Nat.add_comm 2 (G m)]
    _ ≤ G (G m) := hG.2 _

private theorem union_card_bound {α : Type} {_ : DecidableEq α} (A B D E F : Finset α) (c : α) :
    (A ∪ B ∪ D ∪ {c} ∪ E ∪ F).card ≤ A.card + B.card + D.card + 1 + E.card + F.card := by
  refine (Finset.card_union_le _ _).trans (Nat.add_le_add_right ?_ _)
  refine (Finset.card_union_le _ _).trans (Nat.add_le_add_right ?_ _)
  refine (Finset.card_union_le _ _).trans ?_
  rw [Finset.card_singleton]
  refine Nat.add_le_add_right ((Finset.card_union_le _ _).trans (Nat.add_le_add_right ?_ _)) _
  exact Finset.card_union_le _ _

private theorem finset_image_card_le_card {α β : Type} {_ : DecidableEq β} (s : Finset α) (f : α → β) :
    (s.image f).card ≤ s.card :=
  Finset.card_image_le

private theorem finset_mem_image_iff {α β : Type} {_ : DecidableEq β} {s : Finset α} {f : α → β} {b : β} :
    b ∈ s.image f ↔ ∃ a ∈ s, f a = b :=
  Finset.mem_image

private theorem finset_mem_union_iff {α : Type} {_ : DecidableEq α} {s t : Finset α} {a : α} : a ∈ s ∪ t ↔ a ∈ s ∨ a ∈ t :=
  Finset.mem_union

private theorem g_dominates_linear {G : ℕ → ℕ} (hG : good_function_structure_probabilistic_independence_bounds G) (m : ℕ) : 2 * m + 1 ≤ G m := by
  have h : (m + 2) ^ 2 ≤ (m + 2) ^ (m + 2) := Nat.pow_le_pow_right (by omega) (by omega)
  nlinarith [hG.2 m]

private theorem evaluation_divisibility_monotone {τ K : Type} [CommRing K] {y : τ → K} {x : K} {g g' : ℕ} (h : bounded_dependence_with_constant g y x)
    (hg : g ≤ g') : bounded_dependence_with_constant g' y x := by
  obtain ⟨H, h0, hb, he⟩ := h
  exact ⟨H, h0, (bounded_poly_closure_properties_holds (Option τ) (Option τ) g g' H 0).1 hg hb, he⟩

private theorem iterate_G_succ_from_G_G_iterate {G : ℕ → ℕ} {k m : ℕ} {τ K : Type} [CommRing K] {y : τ → K} {x : K}
    (h : bounded_dependence_with_constant (G (G^[k] m)) y x) : bounded_dependence_with_constant (G^[k + 1] m) y x := by
  rwa [Function.iterate_succ_apply']

private theorem divisibility_at_zero_divisibility_degree_wronskian_bound {τ K : Type} [CommRing K] (y : τ → K) {g : ℕ} (hg : 1 ≤ g) : bounded_dependence_with_constant g y 0 :=
  ⟨X none, X_ne_zero _, (bounded_poly_closure_properties_holds (Option τ) (Option τ) 1 g (X none) 0).1 hg
    ((bounded_poly_closure_properties_holds (Option τ) (Option τ) 1 g (X none) 0).2.2.1 none), by simp⟩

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

variable {C : Type} [Field C] [CharZero C] {ι : Type} [Fintype ι]

private def gen_element_of_index_schanuel_main_existence (W : ι → C) (i : ι) : gen W := ⟨W i, IntermediateField.subset_adjoin _ _ ⟨i, rfl⟩⟩

private def gen_element_of_fin (W : ι → C) (T₀ : Finset ι) (s : Fin T₀.card) : gen W := gen_element_of_index_schanuel_main_existence W (T₀.equivFin.symm s)

private theorem gen_element_of_fin_eq (W : ι → C) (T₀ : Finset ι) (h0 : ∀ t : T₀, W t ≠ 0) (s : Fin T₀.card) :
    pad_with_one W (index_map_x T₀ s) = gen_element_of_fin W T₀ s :=
  Subtype.ext (by simp [pad_with_one, cons_one_nonzero_or_one, index_map_x, gen_element_of_fin, gen_element_of_index_schanuel_main_existence, nonzero_or_one_schanuel_main_existence, h0 (T₀.equivFin.symm s)])

private theorem evaluation_vector_succ_eq (W : ι → C) (i : ι) (h : W i ≠ 0) :
    pad_with_one W (Fintype.equivFin ι i).succ = gen_element_of_index_schanuel_main_existence W i :=
  Subtype.ext (by simp [pad_with_one, cons_one_nonzero_or_one, nonzero_or_one_schanuel_main_existence, h, gen_element_of_index_schanuel_main_existence])

private theorem algebraic_independent_gen_subset (W : ι → C) (T₀ : Finset ι) (hind : AlgebraicIndependent ℚ fun t : T₀ => W t) :
    AlgebraicIndependent ℚ (gen_element_of_fin W T₀) :=
  AlgebraicIndependent.of_comp (gen W).val (hind.comp _ T₀.equivFin.symm.injective)

private theorem valuation_commutes_with_aeval_algebraic_independence_derivations_2 (W : ι → C) {σ : Type} (f : σ → gen W) (p : MvPolynomial σ ℤ) :
    ((aeval f p : gen W) : C) = aeval (fun o => (f o : C)) p := by
  induction p using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq => simp [hp, hq]
  | mul_X p o hp => simp [hp]

private theorem monotone_in_degree_schanuel_main_existence (W : ι → C) (T₀ : Finset ι) {m g : ℕ} (filter_eval_clear_denominator : m ≤ g) (i : ι)
    (h : bounded_dependence_with_constant m (fun t : T₀ => W t) (W i)) : bounded_dependence_with_constant g (gen_element_of_fin W T₀) (gen_element_of_index_schanuel_main_existence W i) := by
  obtain ⟨H, h_alg_indep_apply, h_second_component_24, hH⟩ := h
  refine ⟨rename (Option.map T₀.equivFin) H, fun h0 => h_alg_indep_apply ?_, ?_, ?_⟩
  · exact rename_injective _ (Option.map_injective T₀.equivFin.injective) (by rw [h0, map_zero])
  · exact (bounded_poly_closure_properties_holds (Option (Fin T₀.card)) (Option (Fin T₀.card)) m g _ 0).1 filter_eval_clear_denominator
      ((bounded_poly_closure_properties_holds (Option T₀) (Option (Fin T₀.card)) m m H 0).2.2.2.2.2.2.2.2.2.1 h_second_component_24 _)
  · apply Subtype.val_injective
    rw [aeval_rename, valuation_commutes_with_aeval_algebraic_independence_derivations_2]
    refine (congrArg (fun f => aeval f H) (funext fun o => ?_)).trans (hH.trans rfl)
    cases o <;> simp [gen_element_of_fin, gen_element_of_index_schanuel_main_existence]

private def cone_mk (W : ι → C) (T₀ : Finset ι) (hind : AlgebraicIndependent ℚ fun t : T₀ => W t) : alg_indep_data_algebraic_independence_bounding where
  K := gen W
  τ := Fin T₀.card
  y := gen_element_of_fin W T₀
  indep := algebraic_independent_gen_subset W T₀ hind

private theorem pair_iterate_four_bound {G : ℕ → ℕ} (hL : has_nat_size.entropy_admissibility G) (hG : good_function_structure_probabilistic_independence_bounds G) (W : ι → C) (T₀ : Finset ι)
    (hind : AlgebraicIndependent ℚ fun t : T₀ => W t)
    (shift_deriv : Basis (Fin T₀.card) (gen W) (Derivation ℚ (gen W) (gen W)))
    (h_matrix_identity_2 : constructible_set_conclusion_bundle.pair_orthogonality_condition (pair_instance_from_basis W shift_deriv) (index_map_x T₀)) {m : ℕ} (hm : Fintype.card ι + 2 ≤ m)
    (β : Fin T₀.card → gen W) (hβ : ∀ i, bounded_dependence_with_constant (G^[4] m) (gen_element_of_fin W T₀) (β i)) :
    bounded_dependence_with_constant (G^[7] m) (gen_element_of_fin W T₀) ((pair_instance_from_basis W shift_deriv).determinant_ratio β) := by
  have hT : T₀.card ≤ m := (Finset.card_le_univ T₀).trans (by omega)
  have main_conjunction_third_group_holds : ∀ k, T₀.card ≤ G^[k] m := fun k => hT.trans (le_iterate_self hG k m)
  have h2 : 2 ≤ G^[4] m := (by omega : 2 ≤ m).trans (le_iterate_self hG 4 m)
  have weighted_monomial_function : ∀ s, (cone_mk W T₀ hind).good_tuple_structure_truncated_gauge_approximation (G^[4] m) fun l => shift_deriv s ((cone_mk W T₀ hind).y l) := by
    intro s
    refine ⟨(Eq.le (by convert Fintype.card_fin T₀.card <;> rfl)).trans (main_conjunction_third_group_holds 4),
      (Eq.le (by convert Fintype.card_fin T₀.card <;> rfl)).trans (main_conjunction_third_group_holds 4), fun l => ?_⟩
    have h := h_matrix_identity_2 l s
    change shift_deriv s (pad_with_one W (index_map_x T₀ l)) = _ at h
    change bounded_dependence_with_constant _ (gen_element_of_fin W T₀) (shift_deriv s (gen_element_of_fin W T₀ l))
    rw [← gen_element_of_fin_eq W T₀ (fun t => hind.ne_zero t) l, h]
    split_ifs
    · exact base_case_schanuel_main_existence _ h2
    · exact divisibility_at_zero_divisibility_degree_wronskian_bound _ (by omega)
  have hD : ∀ i s, bounded_dependence_with_constant (G^[5] m) (gen_element_of_fin W T₀) (shift_deriv s (β i)) := fun i s =>
    iterate_G_succ_from_G_G_iterate (hL.2.2.2.2.2.2.2.1 (cone_mk W T₀ hind) (G^[4] m) (shift_deriv s) (β i) (weighted_monomial_function s) (hβ i))
  have hI : ∀ i, bounded_dependence_with_constant (G^[5] m) (gen_element_of_fin W T₀) (β i)⁻¹ := fun i =>
    iterate_G_succ_from_G_G_iterate (hL.1 (cone_mk W T₀ hind) (G^[4] m) _ _ (hβ i) (hβ i)).2.2.2.1
  have hE : ∀ i s, bounded_dependence_with_constant (G^[6] m) (gen_element_of_fin W T₀) (shift_deriv s (β i) / β i) := fun i s => by
    rw [div_eq_mul_inv]
    exact iterate_G_succ_from_G_G_iterate (hL.1 (cone_mk W T₀ hind) (G^[5] m) _ _ (hD i s) (hI i)).2.1
  exact iterate_G_succ_from_G_G_iterate ((hL.2.1 (cone_mk W T₀ hind) (G^[6] m) (Fin T₀.card)).2
    (Matrix.of fun i j => shift_deriv j (β i) / β i) (by simpa using main_conjunction_third_group_holds 6) fun i j => hE i j)

end approximation_iteration_bounds

namespace approximation_iteration_bounds

variable (S : number_field_setup) {C : Type} [Field C] [CharZero C] [Algebra S.k C] [Algebra S.E C] [IsScalarTower S.k S.E C]
  {N p : ℕ} (θ : S.k) (lam : Fin p × Fin S.ω.g → S.E) (y : Fin N × Fin (S.r + 1) → C)

private theorem aeval_option_map {k K : Type} [Field k] [CommRing K] [Algebra k K] {r : ℕ} (t : k)
    (f : Fin (r + 1) → K) (q : MvPolynomial (Option (Fin (r + 1))) ℤ) :
    aeval f (derivations_and_power_series_independence.eval_poly_ring_hom t q) = aeval (fun o => o.elim (algebraMap k K t) f) q := by
  induction q using MvPolynomial.induction_on with
  | C a => simp [derivations_and_power_series_independence.eval_poly_ring_hom]
  | add p q hp hq => simp_all [derivations_and_power_series_independence.eval_poly_ring_hom]
  | mul_X p o hp => cases o <;> simp_all [derivations_and_power_series_independence.eval_poly_ring_hom]

private theorem is_approximable (j : Fin N) (b l : Fin (S.r + 1)) (ε : Fin 2) :
    bounded_rational_expression 2 (pad_with_one (combined_field_map θ lam y)) (var_inr S θ lam y j b l ε) := by
  classical
  let σ := Fin (Fintype.card (Option ((Fin p × Fin S.ω.g) ⊕ (Fin N × Fin (S.r + 1)))) + 1)
  let e : Fin N × Fin (S.r + 1) → σ := fun j_invariant_like => (Fintype.equivFin _ (some (Sum.inr j_invariant_like))).succ
  have hε : ((ε : ℕ) : ℤ).natAbs ≤ 2 ^ 0 := by
    have := ε.isLt
    simp only [Int.natAbs_natCast, pow_zero]
    omega
  have hC : bounded_height_number_field_structure 0 (MvPolynomial.C ((ε : ℕ) : ℤ) : MvPolynomial σ ℤ) := (bounded_poly_closure_properties_holds σ σ 0 0 0 0).2.2.2.1 _ hε
  have house_one_le_one_house_function_and_theta_polynomials : bounded_height_number_field_structure 2 (1 : MvPolynomial σ ℤ) := by
    simpa using (bounded_poly_closure_properties_holds σ σ 2 2 0 0).2.2.2.1 1 (by norm_num)
  by_cases h0 : y (j, l) = 0 ∨ y (j, b) = 0
  · have tuple_product_eq : var_inr S θ lam y j b l ε =
        aeval (pad_with_one (combined_field_map θ lam y)) (MvPolynomial.C ((ε : ℕ) : ℤ) : MvPolynomial σ ℤ) := by
      apply Subtype.ext
      rcases h0 with h0 | h0 <;> simp [var_inr, evaluation_2, h0]
    exact ⟨MvPolynomial.C ((ε : ℕ) : ℤ), 1, (bounded_poly_closure_properties_holds σ σ 0 2 _ 0).1 (by norm_num) hC, house_one_le_one_house_function_and_theta_polynomials, by simp,
      by rw [map_one, one_mul, tuple_product_eq]⟩
  · push_neg at h0
    obtain ⟨hl, hb⟩ := h0
    have hxl : pad_with_one (combined_field_map θ lam y) (e (j, l)) = evaluation_2 S θ lam y j l := evaluation_vector_succ_eq _ _ hl
    have hxb : pad_with_one (combined_field_map θ lam y) (e (j, b)) = evaluation_2 S θ lam y j b := evaluation_vector_succ_eq _ _ hb
    have hb' : evaluation_2 S θ lam y j b ≠ 0 := fun h => hb (congrArg Subtype.val h)
    have hX : ∀ v : σ, bounded_height_number_field_structure 1 (X v : MvPolynomial σ ℤ) := (bounded_poly_closure_properties_holds σ σ 1 1 0 0).2.2.1
    have hCX : bounded_height_number_field_structure 1 (MvPolynomial.C ((ε : ℕ) : ℤ) * X (e (j, b)) : MvPolynomial σ ℤ) := by
      simpa using (bounded_poly_closure_properties_holds σ σ 0 1 (MvPolynomial.C ((ε : ℕ) : ℤ)) (X (e (j, b)))).2.2.2.2.2.2.1 hC (hX _)
    refine ⟨X (e (j, l)) + MvPolynomial.C ((ε : ℕ) : ℤ) * X (e (j, b)), X (e (j, b)),
      (bounded_poly_closure_properties_holds σ σ 1 1 (X (e (j, l))) _).2.2.2.2.2.1 (hX _) hCX,
      (bounded_poly_closure_properties_holds σ σ 1 2 (X (e (j, b))) 0).1 (by norm_num) (hX _), ?_, ?_⟩
    · rw [aeval_X, hxb]
      exact hb'
    · rw [map_add, map_mul, aeval_X, aeval_X, aeval_C, hxl, hxb]
      simp only [var_inr, algebraMap_int_eq, eq_intCast, Int.cast_natCast]
      field_simp

private theorem ratio_approximation_two_iterates {G : ℕ → ℕ} (hL : has_nat_size.entropy_admissibility G) (hG : good_function_structure_probabilistic_independence_bounds G)
    (T₀ : Finset (Option ((Fin p × Fin S.ω.g) ⊕ (Fin N × Fin (S.r + 1)))))
    (hind : AlgebraicIndependent ℚ fun t : T₀ => combined_field_map θ lam y t) {m : ℕ}
    (log_height_upper_bound_height_bounds_and_monotonicity : ∀ i, bounded_dependence_with_constant m (fun t : T₀ => combined_field_map θ lam y t) (combined_field_map θ lam y i)) (j : Fin N) (b l : Fin (S.r + 1)) :
    bounded_dependence_with_constant (G^[2] m) (gen_element_of_fin (combined_field_map θ lam y) T₀) (evaluation_2 S θ lam y j l / evaluation_2 S θ lam y j b) := by
  have existence_special_eigenvector : ∀ l, bounded_dependence_with_constant m (gen_element_of_fin (combined_field_map θ lam y) T₀) (evaluation_2 S θ lam y j l) := fun l =>
    monotone_in_degree_schanuel_main_existence _ T₀ le_rfl (some (.inr (j, l))) (log_height_upper_bound_height_bounds_and_monotonicity _)
  have hinv : bounded_dependence_with_constant (G m) (gen_element_of_fin (combined_field_map θ lam y) T₀) (evaluation_2 S θ lam y j b)⁻¹ :=
    (hL.1 (cone_mk _ T₀ hind) m _ _ (existence_special_eigenvector b) (existence_special_eigenvector b)).2.2.2.1
  rw [div_eq_mul_inv]
  exact iterate_G_succ_from_G_G_iterate (k := 1) (hL.1 (cone_mk _ T₀ hind) (G m) _ _ (evaluation_divisibility_monotone (existence_special_eigenvector l) (monotone_growth_bound hG m)) hinv).2.1

private theorem approximation_four_iterates {G : ℕ → ℕ} (hL : has_nat_size.entropy_admissibility G) (hG : good_function_structure_probabilistic_independence_bounds G)
    (T₀ : Finset (Option ((Fin p × Fin S.ω.g) ⊕ (Fin N × Fin (S.r + 1)))))
    (hind : AlgebraicIndependent ℚ fun t : T₀ => combined_field_map θ lam y t) {m : ℕ}
    (log_height_upper_bound_height_bounds_and_monotonicity : ∀ i, bounded_dependence_with_constant m (fun t : T₀ => combined_field_map θ lam y t) (combined_field_map θ lam y i)) (j : Fin N) (b l : Fin (S.r + 1))
    (ε : Fin 2) : bounded_dependence_with_constant (G^[4] m) (gen_element_of_fin (combined_field_map θ lam y) T₀) (var_inr S θ lam y j b l ε) := by
  have hq := ratio_approximation_two_iterates S θ lam y hL hG T₀ hind log_height_upper_bound_height_bounds_and_monotonicity j b l
  have hε : bounded_dependence_with_constant (G^[3] m) (gen_element_of_fin (combined_field_map θ lam y) T₀) (((ε : ℕ) : ℤ) : gen (combined_field_map θ lam y)) :=
    iterate_G_succ_from_G_G_iterate ((hL.1 (cone_mk _ T₀ hind) (G^[2] m) _ _ hq hq).2.2.2.2.2 _
      (by rw [Int.natAbs_natCast]; exact (Nat.le_of_lt_succ ε.isLt).trans Nat.one_le_two_pow))
  have h : bounded_dependence_with_constant (G^[4] m) (gen_element_of_fin (combined_field_map θ lam y) T₀)
      (evaluation_2 S θ lam y j l / evaluation_2 S θ lam y j b + (((ε : ℕ) : ℤ) : gen (combined_field_map θ lam y))) :=
    iterate_G_succ_from_G_G_iterate (hL.1 (cone_mk _ T₀ hind) (G^[3] m) _ _ (evaluation_divisibility_monotone hq (monotone_growth_bound hG _)) hε).1
  rw [Int.cast_natCast] at h
  exact h

private theorem approximation_three_iterates {G : ℕ → ℕ} (hL : has_nat_size.entropy_admissibility G) (hG : good_function_structure_probabilistic_independence_bounds G) {g : ℕ} (hS : S.setup_satisfies_conditions g θ)
    (hθ : IntermediateField.adjoin ℚ {θ} = ⊤)
    (T₀ : Finset (Option ((Fin p × Fin S.ω.g) ⊕ (Fin N × Fin (S.r + 1)))))
    (hind : AlgebraicIndependent ℚ fun t : T₀ => combined_field_map θ lam y t) {m : ℕ} (hgm : g ≤ m)
    (log_height_upper_bound_height_bounds_and_monotonicity : ∀ i, bounded_dependence_with_constant m (fun t : T₀ => combined_field_map θ lam y t) (combined_field_map θ lam y i)) (j : Fin N) (b : Fin (S.r + 1))
    (i : Fin p) (l : Fin (S.r + 1)) :
    bounded_dependence_with_constant (G^[3] m) (gen_element_of_fin (combined_field_map θ lam y) T₀) (generated_ring_element_from_sum S θ lam y hθ j b i l) := by
  classical
  obtain ⟨_, hD, -⟩ := hS
  choose q hqb h_approx_4 using fun a => hD.2.2.2.2.2.2.2 a b l
  have h_remainder_21 : S.ω.g ≤ g := hD.2.2.2.2.2.1
  let κ := Fin S.ω.g ⊕ Option (Fin (S.r + 1))
  let w : κ → gen (combined_field_map θ lam y) := Sum.elim (fun a => lambda_element_in_generated_ring S θ lam y (i, a))
    fun o => o.elim (theta_as_generated_ring_element S θ lam y hθ) fun l' => evaluation_2 S θ lam y j l' / evaluation_2 S θ lam y j b
  let P : MvPolynomial κ ℤ := ∑ a, X (Sum.inl a) * rename Sum.inr (q a)
  have log_height_bound : ∀ a ∈ (Finset.univ : Finset (Fin S.ω.g)), bounded_height_number_field_structure (1 + g) (X (Sum.inl a) * rename Sum.inr (q a) :
      MvPolynomial κ ℤ) := fun a _ =>
    (bounded_poly_closure_properties_holds κ κ 1 g (X (Sum.inl a)) (rename Sum.inr (q a))).2.2.2.2.2.2.1
      ((bounded_poly_closure_properties_holds κ κ 1 1 0 0).2.2.1 _)
      ((bounded_poly_closure_properties_holds (Option (Fin (S.r + 1))) κ g g (q a) 0).2.2.2.2.2.2.2.2.2.1 (hqb a) _)
  have hP0 : bounded_height_number_field_structure (1 + g + S.ω.g) P := by
    simpa using ((bounded_poly_closure_properties_holds κ (Fin S.ω.g) (1 + g) 0 0 0).2.2.2.2.2.2.2.2.2.2.2.2.1 Finset.univ _ log_height_bound).1
  have module_hom : 1 + g + S.ω.g ≤ G^[2] m :=
    (by omega : 1 + g + S.ω.g ≤ 2 * m + 1).trans ((g_dominates_linear hG m).trans (monotone_growth_bound hG _))
  have hP : bounded_height_number_field_structure (G^[2] m) P := (bounded_poly_closure_properties_holds κ κ _ _ P 0).1 module_hom hP0
  have house_one_le_one_house_function_and_theta_polynomials : bounded_height_number_field_structure (G^[2] m) (1 : MvPolynomial κ ℤ) := by
    simpa using (bounded_poly_closure_properties_holds κ κ (G^[2] m) 0 0 0).2.2.2.1 1 (by simpa using Nat.one_le_two_pow)
  have exponential_inverse_for_level_two : m ≤ G^[2] m := le_iterate_self hG 2 m
  have hw : ∀ v, bounded_dependence_with_constant (G^[2] m) (gen_element_of_fin (combined_field_map θ lam y) T₀) (w v) := by
    rintro (a | _ | l')
    · exact monotone_in_degree_schanuel_main_existence _ T₀ exponential_inverse_for_level_two (some (.inl (i, a))) (log_height_upper_bound_height_bounds_and_monotonicity _)
    · exact monotone_in_degree_schanuel_main_existence _ T₀ exponential_inverse_for_level_two none (log_height_upper_bound_height_bounds_and_monotonicity _)
    · exact ratio_approximation_two_iterates S θ lam y hL hG T₀ hind log_height_upper_bound_height_bounds_and_monotonicity j b l'
  have sup_tangent_det_pos : aeval w P = generated_ring_element_from_sum S θ lam y hθ j b i l := by
    apply Subtype.ext
    rw [valuation_commutes_with_aeval_algebraic_independence_derivations_2]
    simp only [P, map_sum, map_mul, aeval_X, aeval_rename]
    change _ = ∑ a, algebraMap S.E C (lam (i, a)) * aeval (fun m => y (j, m) / y (j, b)) (S.ω.c a b l)
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [← h_approx_4 a, aeval_option_map]
    refine congrArg₂ (· * ·) rfl (congrArg (fun f => aeval f (q a)) (funext fun o => ?_))
    cases o <;> simp [w, theta_as_generated_ring_element, evaluation_2]
  exact iterate_G_succ_from_G_G_iterate ((hL.2.1 (cone_mk _ T₀ hind) (G^[2] m) κ).1 w _ hw ⟨P, 1, hP, house_one_le_one_house_function_and_theta_polynomials, by simp, by rw [map_one]; exact (one_mul _).trans sup_tangent_det_pos.symm⟩)

end approximation_iteration_bounds

open Classical approximation_iteration_bounds in
theorem main_frames_bound_and_approximation {G : ℕ → ℕ} (hL : has_nat_size.entropy_admissibility G) (hG : good_function_structure_probabilistic_independence_bounds G) (S : number_field_setup) (g : ℕ) (θ : S.k)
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
    (h_matrix_identity_2 : constructible_set_conclusion_bundle.pair_orthogonality_condition (pair_instance_from_basis (combined_field_map θ lam y) shift_deriv) (index_map_x T₀)) :
    (frames S θ lam y shift_deriv).card ≤ G^[20] m ∧
      (∀ β ∈ frames S θ lam y shift_deriv, ∀ i, bounded_rational_expression 2 (pair_instance_from_basis (combined_field_map θ lam y) shift_deriv).x (β i)) ∧
      Field.uniform_measure_bound (G^[20] m) ((pair_instance_from_basis (combined_field_map θ lam y) shift_deriv).x ∘ index_map_x T₀) (specialization_set S θ lam y hθ n shift_deriv) := by
  have hc := hcard
  simp only [Fintype.card_option, Fintype.card_sum, Fintype.card_prod, Fintype.card_fin] at hc
  have hm : 2 ≤ m := by omega
  have hr : S.r + 1 ≤ m := by
    obtain ⟨_, hD, -⟩ := hS
    exact hD.2.2.2.1.trans hgm
  have hT : T₀.card ≤ m := (Finset.card_le_univ T₀).trans (by omega)
  have term_yadlve : N * (S.r + 1) ≤ m := by omega
  have hpg : p * S.ω.g ≤ m := by omega
  have m_ge_three : m ≤ m ^ 3 := Nat.le_self_pow (by norm_num) m
  have mul_le_scaled_2 : m * m * 2 ≤ m ^ 3 := by nlinarith
  have bounded_dependence_5 : (ratio_map S θ lam y).card ≤ m ^ 3 := by
    unfold ratio_map
    refine Finset.card_image_le.trans ?_
    simp only [Finset.card_univ, Fintype.card_prod, Fintype.card_fin]
    calc N * ((S.r + 1) * ((S.r + 1) * 2)) = N * (S.r + 1) * (S.r + 1) * 2 := by ring
      _ ≤ m * m * 2 := Nat.mul_le_mul_right 2 (Nat.mul_le_mul term_yadlve hr)
      _ ≤ m ^ 3 := mul_le_scaled_2
  have hframes : (frames S θ lam y shift_deriv).card ≤ (m ^ 3) ^ m := by
    unfold frames
    refine (Finset.card_filter_le _ _).trans ?_
    rw [Fintype.card_piFinset, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    exact (Nat.pow_le_pow_left bounded_dependence_5 _).trans (Nat.pow_le_pow_right (by positivity) hT)
  have h_pow_le_pow_9 : ∀ k ≤ 20, G^[k] m ≤ G^[20] m := fun k hk => lift_iterate_monotone hG hk m
  have hx : (pair_instance_from_basis (combined_field_map θ lam y) shift_deriv).x ∘ index_map_x T₀ = gen_element_of_fin (combined_field_map θ lam y) T₀ :=
    funext (gen_element_of_fin_eq _ T₀ fun t => hind.ne_zero t)
  have hmem : ∀ β ∈ frames S θ lam y shift_deriv, ∀ i, ∃ j b l ε, var_inr S θ lam y j b l ε = β i := by
    intro β hβ i
    unfold frames at hβ
    have h := Fintype.mem_piFinset.1 (Finset.mem_filter.1 hβ).1 i
    unfold ratio_map at h
    obtain ⟨q, -, hq⟩ := finset_mem_image_iff.1 h
    exact ⟨_, _, _, _, hq⟩
  refine ⟨(count_scaled hG hm (by linarith [hframes])).trans (h_pow_le_pow_9 2 (by norm_num)), fun β hβ i => ?_, ?_, ?_⟩
  · obtain ⟨j, b, l, ε, h⟩ := hmem β hβ i
    rw [← h]
    exact is_approximable S θ lam y j b l ε
  · refine (count_scaled hG hm ?_).trans (h_pow_le_pow_9 2 (by norm_num))
    unfold specialization_set
    refine (union_card_bound _ _ _ _ _ _).trans (le_trans (b := m ^ 3 + m ^ 3 + m + 1 + m + (m ^ 3) ^ m) ?_ ?_)
    · refine Nat.add_le_add (Nat.add_le_add (Nat.add_le_add_right (Nat.add_le_add (Nat.add_le_add bounded_dependence_5 ?_)
        ((finset_image_card_le_card _ _).trans ?_)) 1) ((finset_image_card_le_card _ _).trans ?_)) ((finset_image_card_le_card _ _).trans hframes)
      · by_cases hg0 : S.ω.g = 0
        · haveI : IsEmpty (Fin S.ω.g) := ⟨fun a => by have := a.isLt; omega⟩
          refine (Finset.card_le_one.2 fun a ha b hb => ?_).trans (by omega)
          obtain ⟨q, -, rfl⟩ := finset_mem_image_iff.1 ha
          obtain ⟨q', -, rfl⟩ := finset_mem_image_iff.1 hb
          apply Subtype.ext
          simp [generated_ring_element_from_sum]
        · have hp : p ≤ m := (Nat.le_mul_of_pos_right p (Nat.pos_of_ne_zero hg0)).trans hpg
          refine (finset_image_card_le_card _ _).trans ?_
          simp only [Finset.card_univ, Fintype.card_prod, Fintype.card_fin]
          calc N * ((S.r + 1) * (p * (S.r + 1))) = N * (S.r + 1) * (S.r + 1) * p := by ring
            _ ≤ m * m * m := Nat.mul_le_mul (Nat.mul_le_mul term_yadlve hr) hp
            _ = m ^ 3 := by ring
      · rw [Finset.card_univ, Fintype.card_fin]
        exact (Nat.le_mul_of_pos_right N (Nat.succ_pos _)).trans term_yadlve
      · rw [Finset.card_univ, Fintype.card_prod, Fintype.card_fin, Fintype.card_fin]
        exact hpg
    · have h1 : 1 ≤ m ^ 3 := by omega
      linarith
  · rw [hx]
    intro v frame_derivative_formula
    unfold specialization_set at frame_derivative_formula
    rcases finset_mem_union_iff.1 frame_derivative_formula with frame_derivative_formula | frame_derivative_formula
    swap
    · obtain ⟨β, hβ, rfl⟩ := finset_mem_image_iff.1 frame_derivative_formula
      refine evaluation_divisibility_monotone (pair_iterate_four_bound hL hG _ T₀ hind shift_deriv h_matrix_identity_2 hcard β fun i => ?_) (h_pow_le_pow_9 7 (by norm_num))
      obtain ⟨j, b, l, ε, h⟩ := hmem β hβ i
      rw [← h]
      exact approximation_four_iterates S θ lam y hL hG T₀ hind log_height_upper_bound_height_bounds_and_monotonicity j b l ε
    rcases finset_mem_union_iff.1 frame_derivative_formula with frame_derivative_formula | frame_derivative_formula
    swap
    · obtain ⟨ia, -, rfl⟩ := finset_mem_image_iff.1 frame_derivative_formula
      exact monotone_in_degree_schanuel_main_existence _ T₀ (le_iterate_self hG 20 m) (some (.inl ia)) (log_height_upper_bound_height_bounds_and_monotonicity _)
    rcases finset_mem_union_iff.1 frame_derivative_formula with frame_derivative_formula | frame_derivative_formula
    swap
    · obtain rfl := Finset.mem_singleton.1 frame_derivative_formula
      exact monotone_in_degree_schanuel_main_existence _ T₀ (le_iterate_self hG 20 m) none (log_height_upper_bound_height_bounds_and_monotonicity none)
    rcases finset_mem_union_iff.1 frame_derivative_formula with frame_derivative_formula | frame_derivative_formula
    swap
    · obtain ⟨j, -, rfl⟩ := finset_mem_image_iff.1 frame_derivative_formula
      have h1 : bounded_dependence_with_constant m (gen_element_of_fin (combined_field_map θ lam y) T₀) 1 := base_case_schanuel_main_existence _ hm
      have hn : bounded_dependence_with_constant (G^[1] m) (gen_element_of_fin (combined_field_map θ lam y) T₀) (((n j : ℕ) : ℤ) : gen (combined_field_map θ lam y)) :=
        iterate_G_succ_from_G_G_iterate (k := 0) ((hL.1 (cone_mk _ T₀ hind) m _ _ h1 h1).2.2.2.2.2 _ (by
          rw [Int.natAbs_natCast]
          exact ((hy j).2.1.trans hgm).trans (Nat.lt_two_pow_self (n := m)).le))
      have h := iterate_G_succ_from_G_G_iterate (k := 1) (hL.1 (cone_mk _ T₀ hind) (G^[1] m) _ _ hn hn).2.2.2.1
      rw [Int.cast_natCast] at h
      exact evaluation_divisibility_monotone h (h_pow_le_pow_9 2 (by norm_num))
    rcases finset_mem_union_iff.1 frame_derivative_formula with frame_derivative_formula | frame_derivative_formula
    · unfold ratio_map at frame_derivative_formula
      obtain ⟨q, -, rfl⟩ := finset_mem_image_iff.1 frame_derivative_formula
      exact evaluation_divisibility_monotone (approximation_four_iterates S θ lam y hL hG T₀ hind log_height_upper_bound_height_bounds_and_monotonicity _ _ _ _) (h_pow_le_pow_9 4 (by norm_num))
    · obtain ⟨q, -, rfl⟩ := finset_mem_image_iff.1 frame_derivative_formula
      exact evaluation_divisibility_monotone (approximation_three_iterates S θ lam y hL hG hS hθ T₀ hind hgm log_height_upper_bound_height_bounds_and_monotonicity _ _ _ _) (h_pow_le_pow_9 3 (by norm_num))

end valuation_height_bounds_3.derivation_height_main.schanuel_main_existence_2
