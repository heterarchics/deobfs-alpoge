import Proofs.cross_ratio_valuation
import Proofs.derivation_valuation

noncomputable section
namespace bounded_height_framework.valuation_derivation_core
open Classical bounded_height_framework.derivation_valuation_complex bounded_height_framework.valuation_derivation_framework

theorem main_field_result : h_permutation_agree.permutation_agreement_data := by
  intro K F _ _ _ D B T C Θ A P R hR h1 h2 h3
  choose θ a b using h2
  refine ⟨θ C.root, fun x => h1 x _ _ (a x) ?_⟩
  induction C.conn x with
  | refl => exact hR.refl _
  | @tail y z _ s ih =>
    obtain ⟨d, d', s⟩ := s
    exact hR.trans (hR.symm (h3 _ _ _ _ s (b y d) (b z d'))) ih

variable {K F : Type} [NormedField K] [Field F] [Algebra K F] {D : Derivation K F F}
local notation "ι" => algebraMap K F
theorem valuation_le_one_of_norm_le_one_valuation_derivation_core (S : complex_structure_derivation_valuation_complex 2 K F D) (hN : valuation_respects_norm K S.base_valuation) (d : S.Dir) {c : K} (h : ‖c‖ ≤ 1) : S.w d (ι c) ≤ 1 := by
  rw [derivation_valuation_eq_base S d (S.const d c)]; simpa using (hN c 1).2 (by simpa using h)
theorem valuation_lt_implies_dir_lt (S : complex_structure_derivation_valuation_complex 2 K F D) (hN : valuation_respects_norm K S.base_valuation) (d : S.Dir) {c : K} (h : S.w d (ι c) < 1) : ‖c‖ < 1 := by
  rw [derivation_valuation_eq_base S d (S.const d c)] at h
  exact lt_of_not_ge fun z => h.not_ge (by simpa using (hN 1 c).2 (by simpa using z))
variable {B : Set F} {T : (F → F) → Set F} (C : Complex 2 K F D B T) {e e' : Σ x, (C.S x).Dir}
theorem edge_valuation_ratio_equivalence (he : C.Edge e e') {x y : F} (hy : y ≠ 0) (h : ∀ δ, x / y ∈ T δ) :
    (C.S e.1).w e.2 x ≤ (C.S e.1).w e.2 y ↔ (C.S e'.1).w e'.2 x ≤ (C.S e'.1).w e'.2 y := by
  obtain ⟨_, -, b⟩ := (C.edge _ _ he).2
  have := (b _ (h _)).2.2
  rwa [map_div₀, map_div₀, div_le_one₀ (zero_lt_iff.2 ((Valuation.ne_zero_iff _).2 hy)),
    div_le_one₀ (zero_lt_iff.2 ((Valuation.ne_zero_iff _).2 hy))] at this
theorem edge_valuation_difference_bound (hl : complex_edge_consistency C) (he : C.Edge e e') {g : F} (h : ∀ δ, g ∈ T δ) {c c' : K}
    (hc : (C.S e.1).w e.2 (ι c) ≤ 1) (h1 : (C.S e.1).w e.2 (g - ι c) < 1) (h2 : (C.S e'.1).w e'.2 (g - ι c') < 1) :
    (C.S e'.1).w e'.2 (ι c - ι c') < 1 := by
  have b := Valuation.map_add_le _ h1.le hc
  rw [sub_add_cancel] at b
  have := Valuation.map_sub_lt _ h2 (hl e e' he g (h _) c b h1)
  rwa [sub_sub_sub_cancel_left] at this

theorem valuation_edge_constant_difference : h_permutation_agree.edge_constant_difference_prop := by
  intro K F _ _ _ D B T C b drop_first_var_aeval c c' e e' ne hl hN hg hq hc _ he s s'
  have pick : ∀ p q, ∃ i, (i = p ∨ i = q) ∧ (C.S e.1).w e.2 (b i) = max ((C.S e.1).w e.2 (b p)) ((C.S e.1).w e.2 (b q)) ∧
      (C.S e'.1).w e'.2 (b i) = max ((C.S e'.1).w e'.2 (b p)) ((C.S e'.1).w e'.2 (b q)) := fun p q => by
    rcases le_total ((C.S e.1).w e.2 (b p)) ((C.S e.1).w e.2 (b q)) with h | h
    · exact ⟨q, Or.inr rfl, (max_eq_right h).symm, (max_eq_right ((edge_valuation_ratio_equivalence C he (ne q) fun δ => hq δ p q).1 h)).symm⟩
    · exact ⟨p, Or.inl rfl, (max_eq_left h).symm, (max_eq_left ((edge_valuation_ratio_equivalence C he (ne p) fun δ => hq δ q p).1 h)).symm⟩
  obtain ⟨i, i0, choice_I2_lower_bound, choice_alpha_exponential_bound⟩ := pick 0 1
  obtain ⟨j, ring_int_embedding, aeval_ring_hom_transcendence_composite_result, j_cusp_form_discriminant_decay⟩ := pick 2 3
  refine valuation_lt_implies_dir_lt _ (hN _) e'.2 ?_
  rw [map_sub]
  exact edge_valuation_difference_bound C hl he (fun δ => hg δ i j) (valuation_le_one_of_norm_le_one_valuation_derivation_core _ (hN _) _ hc) (s i j i0 ring_int_embedding choice_I2_lower_bound aeval_ring_hom_transcendence_composite_result) (s' i j i0 ring_int_embedding choice_alpha_exponential_bound j_cusp_form_discriminant_decay)

theorem valuation_weight_vector_difference : h_permutation_agree.weight_vector_difference_prop := by
  intro K F _ _ _ D B T C a drop_first_var_aeval sc_nnreal l_prime e e' ne hl hN hg hq candidate_list _ bound_on_bind_one_pow_lie_lattice_entry_bounds h_bound_45 t0 h_t_nonneg implies_E he s s'
  obtain ⟨u, hu⟩ : ∃ u : Fin 4 → F, ∀ i, u i = algebraMap K F (sc_nnreal i - l_prime i) := ⟨_, fun _ => rfl⟩
  have witt_vector_generator_root_height_bounds_3_2 : u 3 = 0 := by rw [hu, bound_on_bind_one_pow_lie_lattice_entry_bounds, h_bound_45, sub_zero, map_zero]
  have u0 : u 0 = u 1 + u 2 := by rw [hu, hu, hu, t0, h_t_nonneg, ← map_add]; congr 1; ring
  have up : ∀ i, (C.S e'.1).w e'.2 (a i) = norm_sup ((C.S e'.1).w e'.2) a →
      (C.S e.1).w e.2 (a i) = norm_sup ((C.S e.1).w e.2) a := fun i h => by
    obtain ⟨k, hk⟩ := max_valuation_attained_valuation_derivation_core_3 ((C.S e.1).w e.2) a
    exact le_antisymm (each_entry_le_max_valuation _ _ _)
      (hk.ge.trans ((edge_valuation_ratio_equivalence C he (ne i) fun δ => hq δ k i).2 ((each_entry_le_max_valuation _ _ _).trans h.ge)))
  obtain ⟨m, hm⟩ : ∃ m, ∀ i, i ≠ m → (C.S e'.1).w e'.2 (a i) = norm_sup ((C.S e'.1).w e'.2) a := by
    by_cases h : ∃ m, (C.S e'.1).w e'.2 (a m) ≠ norm_sup ((C.S e'.1).w e'.2) a
    · obtain ⟨m, h⟩ := h
      refine ⟨m, fun i hi => ?_⟩
      have := implies_E (i, m) hi
      rcases max_choice ((C.S e'.1).w e'.2 (a i)) ((C.S e'.1).w e'.2 (a m)) with b | b
      · exact b.symm.trans this
      · exact (h (b.symm.trans this)).elim
    · exact ⟨0, fun i _ => by_contra fun z => h ⟨i, z⟩⟩
  have key : ∀ i j, i ≠ m → j ≠ m → ∀ x, x = u j - u i → (C.S e'.1).w e'.2 x < 1 := fun i j hi hj x hx => by
    have := edge_valuation_difference_bound C hl he (fun δ => hg δ i j) (by
      rw [map_sub]; exact Valuation.map_sub_le _ (valuation_le_one_of_norm_le_one_valuation_derivation_core _ (hN _) _ (candidate_list j)) (valuation_le_one_of_norm_le_one_valuation_derivation_core _ (hN _) _ (candidate_list i)))
      (s i j (up i (hm i hi)) (up j (hm j hj))) (s' i j (hm i hi) (hm j hj))
    rw [hx, hu, hu]
    convert this using 2
    simp only [map_sub]; ring
  obtain ⟨g23_has_valuation_one, product_le_exponential⟩ : (C.S e'.1).w e'.2 (u 1) < 1 ∧ (C.S e'.1).w e'.2 (u 2) < 1 := by
    fin_cases m
    · exact ⟨key 3 1 (by decide) (by decide) _ (by rw [witt_vector_generator_root_height_bounds_3_2, sub_zero]), key 3 2 (by decide) (by decide) _ (by rw [witt_vector_generator_root_height_bounds_3_2, sub_zero])⟩
    · exact ⟨key 2 0 (by decide) (by decide) _ (by rw [u0]; ring), key 3 2 (by decide) (by decide) _ (by rw [witt_vector_generator_root_height_bounds_3_2, sub_zero])⟩
    · exact ⟨key 3 1 (by decide) (by decide) _ (by rw [witt_vector_generator_root_height_bounds_3_2, sub_zero]), key 1 0 (by decide) (by decide) _ (by rw [u0]; ring)⟩
    · exact ⟨key 2 0 (by decide) (by decide) _ (by rw [u0]; ring), key 1 0 (by decide) (by decide) _ (by rw [u0]; ring)⟩
  intro i
  refine valuation_lt_implies_dir_lt _ (hN _) e'.2 ?_
  rw [← hu]
  fin_cases i
  · exact (congrArg _ u0).trans_lt (Valuation.map_add_lt _ g23_has_valuation_one product_le_exponential)
  · exact g23_has_valuation_one
  · exact product_le_exponential
  · exact (congrArg _ witt_vector_generator_root_height_bounds_3_2).trans_lt (by simp)

end bounded_height_framework.valuation_derivation_core
