import Proofs.seminorm_closure_implications
import Proofs.hahn_series_base_change_3

noncomputable section

open MvPolynomial bounded_height_framework.V.algebraic_independence_bounding
open scoped LaurentSeries

namespace bounded_height_framework.height_bound_conjectures_2.integral_covering_and_lifting.hahn_series_coefficient_bounds
open coefficient_bundle Cone

private theorem n_lt_ex_n (n : ℕ) : n < ex n := by
  have : n + 2 ≤ (n + 2) ^ (n + 2) := Nat.le_self_pow (by omega) _
  unfold ex; omega

private theorem exponentiation_is_monotone_hahn_series_coefficients_and_embeddings : Monotone ex := fun a b h => by
  unfold ex
  calc (a + 2) ^ (a + 2) ≤ (b + 2) ^ (a + 2) := Nat.pow_le_pow_left (by omega) _
    _ ≤ (b + 2) ^ (b + 2) := Nat.pow_le_pow_right (by omega) (by omega)

private theorem square_le_ex_succ_hahn_series_coefficients_and_embeddings (n : ℕ) : (n + 2) ^ 2 ≤ ex n := Nat.pow_le_pow_right (by omega) (by omega)

private theorem fourth_power_le_ex_n {n : ℕ} (hn : 2 ≤ n) : (n + 2) ^ 4 ≤ ex n :=
  Nat.pow_le_pow_right (by omega) (by omega)

private theorem iterate_ex_monotone_hahn_series_coefficients_and_embeddings_3 (g : ℕ) : Monotone fun k => ex^[k] g :=
  monotone_nat_of_le_succ fun k => by
    rw [Function.iterate_succ_apply']; exact (n_lt_ex_n _).le

private theorem le_iterated_ex_hahn_series_coefficients_and_embeddings_3 (g k : ℕ) : k ≤ ex^[k] g := by
  induction k with
  | zero => exact Nat.zero_le _
  | succ k ih => rw [Function.iterate_succ_apply']; exact Nat.succ_le_of_lt (ih.trans_lt (n_lt_ex_n _))

private theorem iterated_ex_monotone_pair_hahn_series_coefficients_and_embeddings_3 {G : ℕ → ℕ} (hG : good_function_structure_probabilistic_independence_bounds G) (k b : ℕ) : ex^[k] b ≤ G^[k] b := by
  induction k with
  | zero => exact le_rfl
  | succ k ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
    exact (exponentiation_is_monotone_hahn_series_coefficients_and_embeddings ih).trans (hG.2 _)

private theorem iterate_G_monotone_hahn_series_coefficients_and_embeddings {G : ℕ → ℕ} (hG : good_function_structure_probabilistic_independence_bounds G) (b : ℕ) : Monotone fun k => G^[k] b :=
  monotone_nat_of_le_succ fun k => by
    rw [Function.iterate_succ_apply']; exact (n_lt_ex_n _).le.trans (hG.2 _)

private theorem ex_bound_by_G_prime {G G' : ℕ → ℕ} (h : level_relation 1 G G') (g : ℕ) : ex (tower_exponential_bound_integral_covering_and_lifting g) ≤ G' g := by
  have eval_sum_result_2 : ex^[9] g + 1 ≤ ex^[10] g := by
    rw [Function.iterate_succ_apply']; exact n_lt_ex_n _
  have hT : ex^[9] g + 1 ≤ G^[99] g :=
    eval_sum_result_2.trans ((iterate_ex_monotone_hahn_series_coefficients_and_embeddings_3 g (by norm_num : 10 ≤ 99)).trans (iterated_ex_monotone_pair_hahn_series_coefficients_and_embeddings_3 h.1 99 g))
  calc ex (tower_exponential_bound_integral_covering_and_lifting g) = ex^[ex^[9] g + 1] g := (Function.iterate_succ_apply' ex _ g).symm
    _ ≤ G^[ex^[9] g + 1] g := iterated_ex_monotone_pair_hahn_series_coefficients_and_embeddings_3 h.1 _ _
    _ ≤ G^[G^[99] g] g := iterate_G_monotone_hahn_series_coefficients_and_embeddings h.1 g hT
    _ ≤ G' g := h.2 g

private theorem card_sum_le_ex_of (g r : ℕ) (S₀ : Finset ℕ) (h_regulator_bound : schwarz_condition g S₀) (hr : r ≤ 2 ^ (2 * g)) :
    2 * (full_index_range g).card + (2 * g + 3) + r + tower_exponential_bound_integral_covering_and_lifting g + small g + small g * (1 + ∑ i ∈ S₀, i) ≤ ex (tower_exponential_bound_integral_covering_and_lifting g) := by
  have house_pow_le_pow_house : ∀ n, n ^ n ≤ ex n := fun n =>
    (Nat.pow_le_pow_left (by omega) n).trans (Nat.pow_le_pow_right (by omega) (by omega))
  have ha : 4 * g + 4 ≤ ex g := by have := square_le_ex_succ_hahn_series_coefficients_and_embeddings g; nlinarith
  have h12 : ex g ≤ ex (ex g) := (n_lt_ex_n _).le
  have h23 : ex (ex g) ≤ ex (ex (ex g)) := (n_lt_ex_n _).le
  have im_lower_bound_relaxation : ex (ex (ex g)) ≤ ex (ex (ex (ex g))) := (n_lt_ex_n _).le
  have h4 : ex (ex (ex (ex g))) ≤ tower_exponential_bound_integral_covering_and_lifting g :=
    iterate_ex_monotone_hahn_series_coefficients_and_embeddings_3 g ((by norm_num : 4 ≤ 9).trans (le_iterated_ex_hahn_series_coefficients_and_embeddings_3 g 9))
  have hcard : (full_index_range g).card = (4 * g + 2) * ((4 * g + 2) ^ 2 + 2 * g + 1) := by
    have h1 : ((4 * (g : ℤ) + 2) ^ 2 + 1 - -(2 * (g : ℤ))).toNat = (4 * g + 2) ^ 2 + 2 * g + 1 := by
      have : (4 * (g : ℤ) + 2) ^ 2 + 1 - -(2 * (g : ℤ)) = (((4 * g + 2) ^ 2 + 2 * g + 1 : ℕ) : ℤ) := by
        push_cast; ring
      rw [this, Int.toNat_natCast]
    rw [full_index_range, Finset.card_product, Finset.card_range, Int.card_Icc, h1]
  have hN : 2 * (full_index_range g).card ≤ ex (ex g) := by
    rw [hcard]
    have h5 := fourth_power_le_ex_n (n := ex g) (by omega)
    have hb : 4 * g + 2 ≤ ex g := by omega
    have hc : 2 * g + 1 ≤ ex g := by omega
    have hb2 : (4 * g + 2) ^ 2 ≤ ex g ^ 2 := Nat.pow_le_pow_left hb 2
    calc 2 * ((4 * g + 2) * ((4 * g + 2) ^ 2 + 2 * g + 1)) ≤ 2 * (ex g * (ex g ^ 2 + ex g)) :=
          Nat.mul_le_mul_left 2 (Nat.mul_le_mul hb (by omega))
      _ ≤ (ex g + 2) ^ 4 := by nlinarith [Nat.zero_le (ex g ^ 4), Nat.zero_le (ex g ^ 3)]
      _ ≤ ex (ex g) := h5
  have hR : r ≤ ex (ex g) := by
    have e1 : 2 ^ (2 * g) ≤ (2 * g + 2) ^ (2 * g) := Nat.pow_le_pow_left (by omega) _
    have e2 : (2 * g + 2) ^ (2 * g) ≤ (2 * g + 2) ^ (2 * g + 2) := Nat.pow_le_pow_right (by omega) (by omega)
    have eval_one_neg_three_sum_twelve : ex (2 * g) ≤ ex (ex g) := exponentiation_is_monotone_hahn_series_coefficients_and_embeddings (by omega)
    have eval_one_plus_three_sum_twelve : ex (2 * g) = (2 * g + 2) ^ (2 * g + 2) := rfl
    omega
  have hW : small g ≤ ex (ex (ex g)) := by
    have h5 : (4 * g + 2) ^ 4 ≤ ex (ex g) :=
      (Nat.pow_le_pow_left (by omega) 4).trans (fourth_power_le_ex_n (n := ex g) (by omega))
    calc small g ≤ ((4 * g + 2) ^ 4) ^ ((4 * g + 2) ^ 4) := Nat.factorial_le_pow _
      _ ≤ ex ((4 * g + 2) ^ 4) := house_pow_le_pow_house _
      _ ≤ ex (ex (ex g)) := exponentiation_is_monotone_hahn_series_coefficients_and_embeddings h5
  have hE : small g * (1 + ∑ i ∈ S₀, i) ≤ ex (ex (ex (ex g))) := by
    have hs : ∑ i ∈ S₀, i ≤ S₀.card * (2 * g) := by
      simpa using Finset.sum_le_card_nsmul S₀ id (2 * g) fun i hi => (h_regulator_bound.2 i hi).2.le
    rw [h_regulator_bound.1] at hs
    have h1 : 1 + ∑ i ∈ S₀, i ≤ ex (ex (ex g)) := by
      have := square_le_ex_succ_hahn_series_coefficients_and_embeddings (ex g)
      have : (4 * g + 4 + 2) ^ 2 ≤ (ex g + 2) ^ 2 := Nat.pow_le_pow_left (by omega) 2
      nlinarith
    calc small g * (1 + ∑ i ∈ S₀, i) ≤ ex (ex (ex g)) * ex (ex (ex g)) := Nat.mul_le_mul hW h1
      _ ≤ (ex (ex (ex g)) + 2) ^ 2 := by nlinarith
      _ ≤ ex (ex (ex (ex g))) := square_le_ex_succ_hahn_series_coefficients_and_embeddings _
  have reduction_coordinate_height_dichotomy : 6 * tower_exponential_bound_integral_covering_and_lifting g ≤ ex (tower_exponential_bound_integral_covering_and_lifting g) := by have := square_le_ex_succ_hahn_series_coefficients_and_embeddings (tower_exponential_bound_integral_covering_and_lifting g); nlinarith
  omega

private theorem poly_degree_monotone_algebraic_independence_bounding {σ : Type} {s t : ℕ} {p : MvPolynomial σ ℤ} (h : bounded_height_number_field_structure s p) (hst : s ≤ t) :
    bounded_height_number_field_structure t p :=
  ⟨h.1.trans hst, h.2.trans (Nat.pow_le_pow_right (by norm_num) hst)⟩

private theorem map_id_is_identity {R : Type} [CommRing R] {g : ℕ} (C : step_function_structure_matrix_step_filtration_foundations R g) : C.map (RingHom.id R) = C := by
  cases C with
  | mk cardinality_delta_norm_bounds f =>
    simp only [step_function_structure_matrix_step_filtration_foundations.map, step_function_structure_matrix_step_filtration_foundations.mk.injEq, true_and]
    funext j
    ext n
    simp

private theorem aeval_dual_number_expansion_hahn_series_coefficients_and_embeddings {L σ : Type} [Field L] [Fintype σ] (x y : σ → L) (p : MvPolynomial σ ℤ) :
    aeval (fun k => algebraMap L (DualNumber L) (x k) + DualNumber.eps * algebraMap L (DualNumber L) (y k)) p =
      algebraMap L (DualNumber L) (aeval x p) +
        DualNumber.eps * algebraMap L (DualNumber L) (∑ k, y k * aeval x (pderiv k p)) := by
  classical
  induction p using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq =>
    simp only [map_add, hp, hq, mul_add, Finset.sum_add_distrib]
    ring
  | mul_X p i hp =>
    have hX : ∑ k, y k * aeval x (pderiv k (X i : MvPolynomial σ ℤ)) = y i := by
      rw [Finset.sum_eq_single i]
      · simp
      · intro k _ hk
        simp [pderiv_X_of_ne (Ne.symm hk)]
      · simp
    have hs : ∑ k, y k * aeval x (pderiv k (p * X i)) =
        aeval x p * y i + x i * ∑ k, y k * aeval x (pderiv k p) := by
      rw [← hX, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [Derivation.leibniz]
      simp only [smul_eq_mul, map_add, map_mul, aeval_X]
      ring
    rw [map_mul, map_mul, aeval_X, aeval_X, hp, hs]
    simp only [map_add, map_mul]
    linear_combination (algebraMap L (DualNumber L) (∑ k, y k * aeval x (pderiv k p)) *
      algebraMap L (DualNumber L) (y i)) * DualNumber.eps_mul_eps (R := L)

private theorem dual_number_eps_component_unique {L : Type} [Field L] {a a' c c' : L}
    (h : algebraMap L (DualNumber L) a + DualNumber.eps * algebraMap L (DualNumber L) c =
      algebraMap L (DualNumber L) a' + DualNumber.eps * algebraMap L (DualNumber L) c') : c = c' := by
  have := congrArg TrivSqZeroExt.snd h
  simpa [TrivSqZeroExt.algebraMap_eq_inl] using this

variable {g N q : ℕ} {S₀ S : Finset ℕ} {co : Fin N → ℕ × ℤ}
  {P : Fin q → MvPolynomial (Fin N ⊕ Fin N ⊕ Fin (2 * g + 3)) ℤ}

private def solution_set_equivalence_property (g : ℕ) (S₀ S : Finset ℕ) (co : Fin N → ℕ × ℤ)
    (P : Fin q → MvPolynomial (Fin N ⊕ Fin N ⊕ Fin (2 * g + 3)) ℤ) : Prop :=
  ∀ (L R : Type) [Field L] [CharZero L] [CommRing R] (ρ : L →+* R) (C : step_function_structure_matrix_step_filtration_foundations L g), C.period_matrix_structure S₀ →
    ∀ (z : Fin N → R) (b : Fin (2 * g) → R),
      ((∃ D, (C.map ρ).valid_transition S b D ∧ D.pad_with_one co = z) ↔
        ∃ u : Fin 3 → R, ∀ i, aeval (Sum.elim (ρ ∘ C.pad_with_one co) (Sum.elim z (Fin.append b u))) (P i) = 0) ∧
      {u : Fin 3 → R | ∀ i, aeval (Sum.elim (ρ ∘ C.pad_with_one co) (Sum.elim z (Fin.append b u))) (P i) = 0}.Subsingleton

private theorem hilbert_nullstellensatz_equivalence (hP : solution_set_equivalence_property g S₀ S co P) {L : Type} [Field L] [CharZero L] (C : step_function_structure_matrix_step_filtration_foundations L g)
    (hC : C.period_matrix_structure S₀) (z : Fin N → L) :
    (∃ w : Fin (2 * g + 3) → L, ∀ i, aeval (Sum.elim (C.pad_with_one co) (Sum.elim z w)) (P i) = 0) ↔
      ∃ b D, C.valid_transition S b D ∧ D.pad_with_one co = z := by
  have fiber_product_construction : ∀ b : Fin (2 * g) → L, (∃ D, C.valid_transition S b D ∧ D.pad_with_one co = z) ↔
      ∃ u : Fin 3 → L, ∀ i, aeval (Sum.elim (C.pad_with_one co) (Sum.elim z (Fin.append b u))) (P i) = 0 := fun b => by
    simpa only [map_id_is_identity, RingHom.coe_id, Function.id_comp] using (hP L L (RingHom.id L) C hC z b).1
  constructor
  · rintro ⟨w, hw⟩
    refine ⟨fun h => w (Fin.castAdd 3 h), (fiber_product_construction _).2 ⟨fun j => w (Fin.natAdd (2 * g) j), ?_⟩⟩
    rwa [Fin.append_castAdd_natAdd]
  · rintro ⟨b, hb⟩
    obtain ⟨u, hu⟩ := (fiber_product_construction b).1 hb
    exact ⟨Fin.append b u, hu⟩

private theorem vanishing_derivative_implies_zero (hg : 0 < g) (sl_condition : unique_lift_property) (h_transfer_14 : countability_condition) (hP : solution_set_equivalence_property g S₀ S co P)
    {L : Type} [Field L] [CharZero L] (C : step_function_structure_matrix_step_filtration_foundations L g) (hC : C.period_matrix_structure S₀) (w : Fin N ⊕ Fin (2 * g + 3) → L)
    (hw : ∀ i, aeval (Sum.elim (C.pad_with_one co) w) (P i) = 0) (v : Fin N ⊕ Fin (2 * g + 3) → L)
    (frame_derivative_formula : ∀ i, ∑ l, v l * aeval (Sum.elim (C.pad_with_one co) w) (pderiv (Sum.inr l) (P i)) = 0) : v = 0 := by
  classical
  set ρ : L →+* DualNumber L := algebraMap L (DualNumber L) with hρ
  let z : (Fin N ⊕ Fin (2 * g + 3) → L) → Fin N → DualNumber L :=
    fun t p => ρ (w (Sum.inl p)) + DualNumber.eps * ρ (t (Sum.inl p))
  let u : (Fin N ⊕ Fin (2 * g + 3) → L) → Fin (2 * g + 3) → DualNumber L :=
    fun t j => ρ (w (Sum.inr j)) + DualNumber.eps * ρ (t (Sum.inr j))
  have heq : ∀ t : Fin N ⊕ Fin (2 * g + 3) → L,
      (∀ i, ∑ l, t l * aeval (Sum.elim (C.pad_with_one co) w) (pderiv (Sum.inr l) (P i)) = 0) →
      ∀ i, aeval (Sum.elim (ρ ∘ C.pad_with_one co) (Sum.elim (z t) (u t))) (P i) = 0 := by
    intro t ht i
    have h := aeval_dual_number_expansion_hahn_series_coefficients_and_embeddings (Sum.elim (C.pad_with_one co) w) (Sum.elim 0 t) (P i)
    rw [Fintype.sum_sum_type] at h
    simp only [Sum.elim_inl, Sum.elim_inr, Pi.zero_apply, zero_mul, Finset.sum_const_zero, ht i, hw i,
      map_zero, mul_zero, add_zero] at h
    have existence_special_eigenvector : Sum.elim (ρ ∘ C.pad_with_one co) (Sum.elim (z t) (u t)) = fun k =>
        algebraMap L (DualNumber L) (Sum.elim (C.pad_with_one co) w k) +
          DualNumber.eps * algebraMap L (DualNumber L) (Sum.elim 0 t k) := by
      funext k
      rcases k with p | p | j <;> simp [z, u, ρ]
    rw [existence_special_eigenvector]
    exact h
  have h₀ := heq 0 fun i => by simp
  have h₁ := heq v frame_derivative_formula
  have h_j_bound_5 : IsUnit (small g : DualNumber L) := by
    have : (small g : L) ≠ 0 := Nat.cast_ne_zero.2 (Nat.factorial_ne_zero _)
    simpa using this.isUnit.map ρ
  have complex_sign_to_zmod2 : (C.map ρ).good_hypotheses := BaseChange.map_preserves_surjectivity ρ hC.1
  have h_solution_exists : ∀ t, (∀ i, aeval (Sum.elim (ρ ∘ C.pad_with_one co) (Sum.elim (z t) (u t))) (P i) = 0) →
      ∃ D, (C.map ρ).valid_transition S (fun h => u t (Fin.castAdd 3 h)) D ∧ D.pad_with_one co = z t := fun t ht =>
    (hP L _ ρ C hC (z t) _).1.2 ⟨fun j => u t (Fin.natAdd (2 * g) j), by rwa [Fin.append_castAdd_natAdd]⟩
  obtain ⟨D₀, h_eventually_2, hz₀⟩ := h_solution_exists 0 h₀
  obtain ⟨D₁, obtain_extra, hz₁⟩ := h_solution_exists v h₁
  have hI : (Ideal.span {DualNumber.eps} : Ideal (DualNumber L)) ^ 2 = ⊥ := by
    rw [Ideal.span_singleton_pow, pow_two, DualNumber.eps_mul_eps, Ideal.span_singleton_eq_bot]
  have hb : (fun h => u v (Fin.castAdd 3 h)) = fun h => u 0 (Fin.castAdd 3 h) :=
    h_transfer_14 (DualNumber L) g (C.map ρ) D₁ D₀ S _ _ _ hg h_j_bound_5 complex_sign_to_zmod2 hI (fun h => Ideal.mem_span_singleton.2
      (Dvd.intro (ρ (v (Sum.inr (Fin.castAdd 3 h)))) (by simp only [u, Pi.zero_apply, map_zero, mul_zero, add_zero]; ring)))
      obtain_extra h_eventually_2
  have hD : D₁ = D₀ := ((sl_condition (DualNumber L) g (C.map ρ) hg h_j_bound_5 complex_sign_to_zmod2).1 S _ D₀ h_eventually_2.1).2.1 D₁ (hb ▸ obtain_extra.1)
  have hz : z v = z 0 := by rw [← hz₁, ← hz₀, hD]
  have hw' : Fin.append (fun h => u 0 (Fin.castAdd 3 h)) (fun j => u v (Fin.natAdd (2 * g) j)) = u v := by
    rw [← hb, Fin.append_castAdd_natAdd]
  have hu : (fun j => u v (Fin.natAdd (2 * g) j)) = fun j => u 0 (Fin.natAdd (2 * g) j) :=
    (hP L _ ρ C hC (z 0) (fun h => u 0 (Fin.castAdd 3 h))).2
      (show ∀ i, _ by rw [hw', ← hz]; exact h₁) (show ∀ i, _ by rw [Fin.append_castAdd_natAdd]; exact h₀)
  funext k
  rcases k with p | j
  · exact dual_number_eps_component_unique (congrFun hz p)
  · induction j using Fin.addCases with
    | left h => exact dual_number_eps_component_unique (congrFun hb h)
    | right j => exact dual_number_eps_component_unique (congrFun hu j)

attribute [local irreducible] tower_exponential_bound_integral_covering_and_lifting small

theorem main_hypothesis_bundle_implies_integral_defining_polynomials : compound_implication_9 := by
  intro intro_var_4 h_bound_56 d_is_integral h_map_sum G G' left_kernel_of_one_minus_eps g S₀ hg h_regulator_bound
  classical
  let co : Fin (full_index_range g).card → ℕ × ℤ := fun p => ((full_index_range g).equivFin.symm p).1
  have hinj : Function.Injective co := fun p p' h => (full_index_range g).equivFin.symm.injective (Subtype.ext h)
  have hrange : Set.range co = full_index_range g := by
    ext x
    constructor
    · rintro ⟨p, rfl⟩; exact ((full_index_range g).equivFin.symm p).2
    · intro hx; exact ⟨(full_index_range g).equivFin ⟨x, hx⟩, by simp [co]⟩
  let cells : Finset (Finset ℕ) := (Finset.range (2 * g)).powerset.filter (schwarz_condition g)
  have hmem : ∀ S, S ∈ cells ↔ schwarz_condition g S := fun S => by
    simp only [cells, Finset.mem_filter, Finset.mem_powerset, and_iff_right_iff_imp]
    exact fun h i hi => Finset.mem_range.2 (h.2 i hi).2
  let cell : Fin cells.card → Finset ℕ := fun i => (cells.equivFin.symm i).1
  have hcell : ∀ i, schwarz_condition g (cell i) := fun i => (hmem _).1 (cells.equivFin.symm i).2
  let base : Fin cells.card := cells.equivFin ⟨S₀, (hmem S₀).2 h_regulator_bound⟩
  have hbase : cell base = S₀ := by simp [cell, base]
  have h_cell_injective : Function.Injective cell := fun i i' h => cells.equivFin.symm.injective (Subtype.ext h)
  have h_range_admissible : Set.range cell = {S | schwarz_condition g S} := by
    ext S
    constructor
    · rintro ⟨i, rfl⟩; exact hcell i
    · intro hS; exact ⟨cells.equivFin ⟨S, (hmem S).2 hS⟩, by simp [cell]⟩
  have hr : cells.card ≤ 2 ^ (2 * g) := by
    simpa using Finset.card_filter_le (Finset.range (2 * g)).powerset (schwarz_condition g)
  obtain ⟨E, h_sum_elim_comp, hE⟩ := h_bound_56 g _ S₀ co hg h_regulator_bound hinj hrange
  choose δ term_fmvvyk hδ using fun i => d_is_integral g _ (cell i) co hg (hcell i) hinj hrange
  choose P hPb hP using fun i => h_map_sum g _ S₀ co hg h_regulator_bound hinj hrange (cell i) (hcell i)
  let Q : System := ⟨(full_index_range g).card, 2 * g + 3, cells.card, tower_exponential_bound_integral_covering_and_lifting g, fun p => (co p).2, small g,
    small g * (1 + ∑ i ∈ S₀, i), Finset.univ.filter fun p => co p ∈ tail_index_range g, base, E, P, δ⟩
  have hsize : tower_exponential_bound_integral_covering_and_lifting g ≤ G' g := (n_lt_ex_n _).le.trans (ex_bound_by_G_prime left_kernel_of_one_minus_eps g)
  refine ⟨Q, co, cell, ⟨⟨hrange, fun p => rfl, fun p => by simp [Q]⟩, ⟨rfl, rfl⟩, ⟨hbase, h_cell_injective, h_range_admissible⟩,
    hE, fun L _ _ C hC z => hilbert_nullstellensatz_equivalence (hP z.1) C hC z.2,
    fun L _ _ C S b hC hb v frame_derivative_formula => vanishing_derivative_implies_zero hg intro_var_4.unique_lift_x intro_var_4.pullback_uniqueness (hP S) C hC b hb v frame_derivative_formula,
    fun R _ D S => hδ S R D⟩, ?_, fun i => ⟨poly_degree_monotone_algebraic_independence_bounding (h_sum_elim_comp i) hsize, fun S =>
      ⟨poly_degree_monotone_algebraic_independence_bounding (hPb S i) hsize, poly_degree_monotone_algebraic_independence_bounding (term_fmvvyk S i) hsize⟩⟩⟩
  have h₁ := card_sum_le_ex_of g cells.card S₀ h_regulator_bound hr
  have h₂ := ex_bound_by_G_prime left_kernel_of_one_minus_eps g
  show 2 * (full_index_range g).card + (2 * g + 3) + cells.card + tower_exponential_bound_integral_covering_and_lifting g + small g + small g * (1 + ∑ i ∈ S₀, i) ≤ G' g
  omega

end bounded_height_framework.height_bound_conjectures_2.integral_covering_and_lifting.hahn_series_coefficient_bounds
