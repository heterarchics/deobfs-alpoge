import Proofs.nonarch_valuation_classes

noncomputable section

namespace bounded_height_framework.scheme_height_bounds.binary_tree

open Module NumberField special_subvariety_dynamical_conjectures Filter
open scoped Classical Pointwise

namespace number_field_extension_height_bounds

theorem ext_sum_additivity {E : Type} [Field E] [NumberField E] [Algebra E dual_algebraic_closure_Q] (T : Ext E)
    {f g : AbsoluteValue dual_algebraic_closure_Q ℝ → ℝ} (hf : (Function.support fun v => f (T.fin v)).Finite)
    (hg : (Function.support fun v => g (T.fin v)).Finite) :
    T.sum_phi (fun v => f v + g v) = T.sum_phi f + T.sum_phi g := by
  unfold Ext.sum_phi
  rw [finsum_add_distrib hf hg]
  simp only [mul_add, Finset.sum_add_distrib]
  ring

theorem existence_of_standard_extension (hP : main_approximation_theorem.main_hypotheses_bundle_main_approximation_theorem) (Z : Finset dual_algebraic_closure_Q) :
    ∃ (E : Type) (_ : Field E) (_ : NumberField E) (_ : Algebra E dual_algebraic_closure_Q) (T : Ext E),
      main_approximation_theorem.Std T ∧ ∀ a ∈ Z, is_rational_over E a := by
  obtain ⟨-, h2, -⟩ := hP.plain ℚ
  obtain ⟨E, _, _, _, -, hE⟩ := h2 Z
  obtain ⟨T, hT⟩ := hP.ext E
  exact ⟨E, _, _, _, T, hT, hE⟩

theorem finrank_positive_block_matrix_lattice_determinant (E : Type) [Field E] [NumberField E] : (0 : ℝ) < finrank ℚ E :=
  Nat.cast_pos.mpr Module.finrank_pos

theorem log_support_sum_formula (hP : main_approximation_theorem.main_hypotheses_bundle_main_approximation_theorem) {K E : Type} [Field K] [Field E] [NumberField E] [Algebra E dual_algebraic_closure_Q]
    (T : Ext E) (φ : K → dual_algebraic_closure_Q) (S : Finset K) (hE : ∀ s ∈ S, is_rational_over E (φ s)) (hS : ∃ s ∈ S, φ s ≠ 0) :
    (Function.support fun v => Real.log (valuation_data_valuation_norm_height_bounds.sup_2 ⟨dual_algebraic_closure_Q, φ, T.fin v⟩ S)).Finite ∧
      T.sum_phi (fun v => Real.log (valuation_data_valuation_norm_height_bounds.sup_2 ⟨dual_algebraic_closure_Q, φ, v⟩ S)) = finrank ℚ E * has_transition φ S := by
  obtain ⟨s, hs, h0⟩ := hS
  have kernel_nonzero : (fun a : S => φ a) ≠ 0 := fun h => h0 (congrFun h ⟨s, hs⟩)
  exact (hP.sum E T S (fun a : S => φ a) (fun a => hE a a.2)).1 kernel_nonzero

theorem nonneg_number_field_extension_height_bounds {K : Type} (φ : K → dual_algebraic_closure_Q) (S : Finset K) : 0 ≤ has_transition φ S := by
  unfold has_transition log_height_with_one
  exact div_nonneg (Height.logHeight_nonneg _) (Nat.cast_nonneg _)

theorem sup_image_eq_sup_indexed {K ι : Type} [Fintype ι] [DecidableEq K] (g : K → ℝ) (c : ι → K) :
    (⨆ a : (Finset.univ.image c : Finset K), g a) = ⨆ j, g (c j) := by
  rcases isEmpty_or_nonempty ι with hι | hι
  · have : IsEmpty (Finset.univ.image c : Finset K) :=
      ⟨fun ⟨a, ha⟩ => by obtain ⟨j, -, -⟩ := Finset.mem_image.mp ha; exact hι.false j⟩
    simp
  · have : Nonempty (Finset.univ.image c : Finset K) :=
      ⟨⟨c hι.some, Finset.mem_image_of_mem _ (Finset.mem_univ _)⟩⟩
    apply le_antisymm
    · refine ciSup_le fun ⟨a, ha⟩ => ?_
      obtain ⟨j, -, rfl⟩ := Finset.mem_image.mp ha
      exact le_ciSup (Finite.bddAbove_range fun j => g (c j)) j
    · exact ciSup_le fun j => le_ciSup (f := fun a : (Finset.univ.image c : Finset K) => g a)
        (Finite.bddAbove_range _) ⟨c j, Finset.mem_image_of_mem _ (Finset.mem_univ j)⟩

theorem ext_comparison_bound (hP : main_approximation_theorem.main_hypotheses_bundle_main_approximation_theorem) {E : Type} [Field E] [NumberField E] [Algebra E dual_algebraic_closure_Q] (T : Ext E)
    (hT : main_approximation_theorem.Std T) {A B : AbsoluteValue dual_algebraic_closure_Q ℝ → ℝ} {M L : ℕ} (hM : M ≠ 0)
    (hA : (Function.support fun v => A (T.fin v)).Finite) (hB : (Function.support fun v => B (T.fin v)).Finite)
    (h : ∀ v : AbsoluteValue dual_algebraic_closure_Q ℝ, Real.log (v (M : dual_algebraic_closure_Q)) + A v ≤ Real.log L + B v ∧
      (IsNonarchimedean v → Real.log (v (M : dual_algebraic_closure_Q)) + A v ≤ B v)) :
    T.sum_phi A ≤ T.sum_phi B + finrank ℚ E * Real.log L := by
  obtain ⟨-, -, -, -, hn⟩ := hP.plain E
  obtain ⟨bounded_integer_matrix_span, hns⟩ := hn M hM
  have hMq : (M : dual_algebraic_closure_Q) = up (M : E) := (map_natCast (algebraMap E dual_algebraic_closure_Q) M).symm
  have hinf : ∀ u, A (T.inf u) ≤ B (T.inf u) + (Real.log L - Real.log M) := fun u => by
    obtain ⟨σ, hσ⟩ := hT.inf u
    have h1 := (h (T.inf u)).1
    rw [hσ, map_natCast, Complex.norm_natCast] at h1
    linarith
  have hfin : ∀ u : FinitePlace E, A (T.fin u) ≤ B (T.fin u) - Real.log (u (M : E)) := fun u => by
    have h1 := (h (T.fin u)).2 (hT.fin u)
    rw [hMq, T.finite_homogeneous_polynomial_vanishing] at h1
    linarith
  have hm : (∑ u : InfinitePlace E, (u.mult : ℝ)) = finrank ℚ E := by
    exact_mod_cast InfinitePlace.sum_mult_eq
  have sInf : ∑ u : InfinitePlace E, (u.mult : ℝ) * A (T.inf u) ≤
      ∑ u : InfinitePlace E, (u.mult : ℝ) * B (T.inf u) + finrank ℚ E * (Real.log L - Real.log M) := by
    calc _ ≤ ∑ u : InfinitePlace E, (u.mult : ℝ) * (B (T.inf u) + (Real.log L - Real.log M)) :=
          Finset.sum_le_sum fun u _ => mul_le_mul_of_nonneg_left (hinf u) (Nat.cast_nonneg _)
      _ = _ := by rw [← hm, Finset.sum_mul, ← Finset.sum_add_distrib]; simp only [mul_add]
  have h_sum_bound_9 : ∑ᶠ u, A (T.fin u) ≤ ∑ᶠ u, B (T.fin u) + finrank ℚ E * Real.log M := by
    have hg : (Function.support fun u : FinitePlace E => B (T.fin u) - Real.log (u (M : E))).Finite :=
      (hB.union bounded_integer_matrix_span).subset (Function.support_sub _ _)
    calc _ ≤ ∑ᶠ u : FinitePlace E, (B (T.fin u) - Real.log (u (M : E))) := finsum_le_finsum hA hg hfin
      _ = _ := by rw [finsum_sub_distrib hB bounded_integer_matrix_span, hns]; ring
  unfold Ext.sum_phi
  linarith

end number_field_extension_height_bounds

open number_field_extension_height_bounds in
theorem opaque_implication_chain_a_valuation_norm_height_bounds : implication_chain_a_valuation_norm_height_bounds := by
  unfold implication_chain_a_valuation_norm_height_bounds measure_minkowski_constructions generic_limit_property_scheme
  intro hP hSup h_intro_assumption_6 I U K _ _ _ φ κ _ a hφ _
  refine ⟨fun S T hS hT => ⟨?_, ?_⟩, ?_, ?_⟩
  · obtain ⟨s, hsS, hs0⟩ := hS
    obtain ⟨t, htT, height_of_finite_family_nonneg⟩ := hT
    filter_upwards [generic_property_lifts_to_family hφ (hSup K S T).2, generic_property_lifts_to_family hφ (hSup K T S).2, hφ.map_ne_zero_2 hs0, hφ.map_ne_zero_2 height_of_finite_family_nonneg,
      hφ.mul s t] with i h1 h2 h3 h4 h5
    refine ⟨nonneg_number_field_extension_height_bounds _ _, ?_⟩
    obtain ⟨E, _, _, _, summed_defect_commutator_unprimed, -, hE⟩ := existence_of_standard_extension hP ((S ∪ T ∪ S * T).image (φ i))
    have opaque_X_property_from_group_data : ∀ x ∈ S ∪ T ∪ S * T, is_rational_over E (φ i x) := fun x hx => hE _ (Finset.mem_image_of_mem _ hx)
    obtain ⟨element_of_S_j, C_times_plus_T_pow⟩ := log_support_sum_formula hP summed_defect_commutator_unprimed (φ i) S (fun x hx => opaque_X_property_from_group_data x (by simp [hx])) ⟨s, hsS, h3⟩
    obtain ⟨param_power, eT⟩ := log_support_sum_formula hP summed_defect_commutator_unprimed (φ i) T (fun x hx => opaque_X_property_from_group_data x (by simp [hx])) ⟨t, htT, h4⟩
    obtain ⟨-, h_sum_formula⟩ := log_support_sum_formula hP summed_defect_commutator_unprimed (φ i) (S * T) (fun x hx => opaque_X_property_from_group_data x (by simp [hx]))
      ⟨s * t, Finset.mul_mem_mul hsS htT, by rw [h5]; exact mul_ne_zero h3 h4⟩
    have h_sum_elim_eq_2 : (fun v => Real.log (valuation_data_valuation_norm_height_bounds.sup_2 ⟨dual_algebraic_closure_Q, φ i, v⟩ (S * T))) =
        fun v => Real.log (valuation_data_valuation_norm_height_bounds.sup_2 ⟨dual_algebraic_closure_Q, φ i, v⟩ S) + Real.log (valuation_data_valuation_norm_height_bounds.sup_2 ⟨dual_algebraic_closure_Q, φ i, v⟩ T) := by
      funext v
      have pS : 0 < valuation_data_valuation_norm_height_bounds.sup_2 ⟨dual_algebraic_closure_Q, φ i, v⟩ S := (h1 v).2.mpr ⟨s, hsS, hs0⟩
      have prime_ideal_2 : 0 < valuation_data_valuation_norm_height_bounds.sup_2 ⟨dual_algebraic_closure_Q, φ i, v⟩ T := (h2 v).2.mpr ⟨t, htT, height_of_finite_family_nonneg⟩
      rw [← Real.log_mul pS.ne' prime_ideal_2.ne']
      exact congrArg Real.log (h1 v).1
    exact mul_left_cancel₀ (finrank_positive_block_matrix_lattice_determinant E).ne' (by rw [← h_sum_formula, h_sum_elim_eq_2, ext_sum_additivity summed_defect_commutator_unprimed element_of_S_j param_power, C_times_plus_T_pow, eT, mul_add])
  · intro hD
    obtain ⟨s, hsS, hs0⟩ := hS
    obtain ⟨t, htT, height_of_finite_family_nonneg⟩ := hT
    obtain ⟨M, L, hM, hL, hC⟩ := h_intro_assumption_6 K S T hD
    refine ⟨Real.log L, ?_⟩
    filter_upwards [generic_property_lifts_to_family hφ hC, generic_property_lifts_to_family hφ (hSup K S T).2, generic_property_lifts_to_family hφ (hSup K T S).2, hφ.map_ne_zero_2 hs0,
      hφ.map_ne_zero_2 height_of_finite_family_nonneg] with i h1 h2 h3 h4 h5
    obtain ⟨E, _, _, _, summed_defect_commutator_unprimed, h_log_height_5, hE⟩ := existence_of_standard_extension hP ((S ∪ T).image (φ i))
    have opaque_X_property_from_group_data : ∀ x ∈ S ∪ T, is_rational_over E (φ i x) := fun x hx => hE _ (Finset.mem_image_of_mem _ hx)
    obtain ⟨element_of_S_j, C_times_plus_T_pow⟩ := log_support_sum_formula hP summed_defect_commutator_unprimed (φ i) S (fun x hx => opaque_X_property_from_group_data x (by simp [hx])) ⟨s, hsS, h4⟩
    obtain ⟨param_power, eT⟩ := log_support_sum_formula hP summed_defect_commutator_unprimed (φ i) T (fun x hx => opaque_X_property_from_group_data x (by simp [hx])) ⟨t, htT, h5⟩
    have hMq : (M : dual_algebraic_closure_Q) ≠ 0 := Nat.cast_ne_zero.mpr hM
    have hL' : (0 : ℝ) < L := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hL)
    have hle : ∀ v : AbsoluteValue dual_algebraic_closure_Q ℝ,
        Real.log (v (M : dual_algebraic_closure_Q)) + Real.log (valuation_data_valuation_norm_height_bounds.sup_2 ⟨dual_algebraic_closure_Q, φ i, v⟩ S) ≤
          Real.log L + Real.log (valuation_data_valuation_norm_height_bounds.sup_2 ⟨dual_algebraic_closure_Q, φ i, v⟩ T) ∧
        (IsNonarchimedean v → Real.log (v (M : dual_algebraic_closure_Q)) + Real.log (valuation_data_valuation_norm_height_bounds.sup_2 ⟨dual_algebraic_closure_Q, φ i, v⟩ S) ≤
          Real.log (valuation_data_valuation_norm_height_bounds.sup_2 ⟨dual_algebraic_closure_Q, φ i, v⟩ T)) := by
      intro v
      have frame_derivative_formula : 0 < v (M : dual_algebraic_closure_Q) := v.pos hMq
      have pS : 0 < valuation_data_valuation_norm_height_bounds.sup_2 ⟨dual_algebraic_closure_Q, φ i, v⟩ S := (h2 v).2.mpr ⟨s, hsS, hs0⟩
      have prime_ideal_2 : 0 < valuation_data_valuation_norm_height_bounds.sup_2 ⟨dual_algebraic_closure_Q, φ i, v⟩ T := (h3 v).2.mpr ⟨t, htT, height_of_finite_family_nonneg⟩
      refine ⟨?_, fun hna => ?_⟩
      · rw [← Real.log_mul frame_derivative_formula.ne' pS.ne', ← Real.log_mul hL'.ne' prime_ideal_2.ne']
        exact Real.log_le_log (mul_pos frame_derivative_formula pS) (h1 v).1
      · rw [← Real.log_mul frame_derivative_formula.ne' pS.ne']
        exact Real.log_le_log (mul_pos frame_derivative_formula pS) ((h1 v).2 hna)
    have key := ext_comparison_bound hP summed_defect_commutator_unprimed h_log_height_5 hM element_of_S_j param_power hle
    rw [C_times_plus_T_pow, eT] at key
    have hd := finrank_positive_block_matrix_lattice_determinant E
    nlinarith
  · intro f i
    have : Subsingleton (({f} : Finset K) : Type) :=
      ⟨fun x y => Subtype.ext ((Finset.mem_singleton.mp x.2).trans (Finset.mem_singleton.mp y.2).symm)⟩
    unfold has_transition log_height_with_one
    rw [Height.logHeight_eq_zero_of_subsingleton, zero_div]
  · intro ι _ c
    filter_upwards [hφ.one] with i h1
    obtain ⟨E, _, _, _, summed_defect_commutator_unprimed, -, hE⟩ := existence_of_standard_extension hP ((insert 1 (Finset.univ.image c)).image (φ i))
    have opaque_X_property_from_group_data : ∀ x ∈ insert 1 (Finset.univ.image c), is_rational_over E (φ i x) :=
      fun x hx => hE _ (Finset.mem_image_of_mem _ hx)
    obtain ⟨-, e1⟩ := log_support_sum_formula hP summed_defect_commutator_unprimed (φ i) _ opaque_X_property_from_group_data ⟨1, Finset.mem_insert_self _ _, by rw [h1]; exact one_ne_zero⟩
    have e2 := (hP.sum E summed_defect_commutator_unprimed ι (fun j => φ i (c j))
      (fun j => opaque_X_property_from_group_data _ (Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ (Finset.mem_univ j))))).2.2
    have hsup : ∀ v : AbsoluteValue dual_algebraic_closure_Q ℝ, valuation_data_valuation_norm_height_bounds.sup_2 ⟨dual_algebraic_closure_Q, φ i, v⟩ (insert 1 (Finset.univ.image c)) =
        max 1 (⨆ j, v (φ i (c j))) := by
      intro v
      obtain ⟨-, hU, -, h_extra_43, -⟩ := (hSup K {1} (Finset.univ.image c)).1 ⟨dual_algebraic_closure_Q, φ i, v⟩
      rw [Finset.insert_eq, hU, h_extra_43]
      show max (v (φ i 1)) (⨆ a : (Finset.univ.image c : Finset K), v (φ i a)) = _
      rw [h1, map_one, sup_image_eq_sup_indexed (fun x => v (φ i x)) c]
    have h_sum_elim_eq_2 : (fun v => Real.log (valuation_data_valuation_norm_height_bounds.sup_2 ⟨dual_algebraic_closure_Q, φ i, v⟩ (insert 1 (Finset.univ.image c)))) =
        fun v => Real.log (max 1 (⨆ j, v (φ i (c j)))) := by
      funext v
      rw [hsup v]
    exact mul_left_cancel₀ (finrank_positive_block_matrix_lattice_determinant E).ne' (by rw [← e1, h_sum_elim_eq_2]; exact e2)

end bounded_height_framework.scheme_height_bounds.binary_tree
