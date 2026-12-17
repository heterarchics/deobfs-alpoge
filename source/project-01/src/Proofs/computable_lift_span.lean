import Proofs.digit_lift_fin_equiv

namespace matrix_quadratic_forms_2.computable_fin_encoding

open ring_automorphism_lifting.K Matrix galois_stabilizer_spec number_field_discriminant_height_bounds.prime_ideal_containment_set IntermediateField

noncomputable def computable_structure_def (g k m : ℕ) (C : List ℕ) (W : List (List algebraic_closure_Q_galois_stabilizer_arithmetic)) (ν : List algebraic_closure_Q_galois_stabilizer_arithmetic) (V : List (List algebraic_closure_Q_galois_stabilizer_arithmetic))
    (O : List algebraic_closure_Q_galois_stabilizer_arithmetic) (F : List (List algebraic_closure_Q_galois_stabilizer_arithmetic)) : auxiliary_data_structure_matrix_quadratic_forms g k m where
  classes := {a | (fin_function_fin_equiv_sq g k a : ℕ) ∈ C}
  table l := mv_to_adjoin (fin_function_fin_equiv_sq _ _) (W.getD (fin_function_fin_equiv_sq _ _ l) [])
  evaluate_quadratic_form := mv_to_adjoin (fin_function_fin_equiv_sq g 8) ν
  value i := mv_to_adjoin (fin_function_fin_equiv_sq _ _) (V.getD i [])
  origin i := O.getD i 0
  triple_from_pair := F.map (mv_to_adjoin finFunctionFinEquiv)

variable {α : Type} [Primcodable α] {g k m n r s d : α → ℕ}

theorem computable_scaled_function (hg : Computable g) (hk : Computable k) :
    Computable fun a => tower_exponent_bound_matrix_quadratic_forms (g a) (16 * k a) :=
  (mul (add hg (const 1)) (pow (mul (add hg (const 1)) (pow (mul (const 16) hk) (const 2))) hg)).of_eq fun _ =>
    (tower_exponent_bound_matrix_quadratic_forms.eq_1 ..).symm

theorem computable_pair_function_computable_fin_encoding (hg : Computable g) (hk : Computable k) : Computable fun a => scaled_tower_exponent_bound (g a) (k a) :=
  (mul (mul (const 16) hk) (computable_scaled_function hg hk)).of_eq fun _ => (scaled_tower_exponent_bound.eq_1 ..).symm

theorem computable_lift_equality {x y c : α → ℕ} (hg : Computable g) (hr : Computable r) (hs : Computable s)
    (hx : Computable x) (hy : Computable y) (hc : Computable c) :
    ComputablePred fun a => lift (g a) (r a) (x a) = c a • lift (g a) (s a) (y a) :=
  (computable_pred_exists_lift_eq_smul hg hr hs hx hy hc (const 0)).of_eq fun _ => by simp only [zero_smul, add_zero, exists_const]

theorem computable_lift_zero_check {x : α → ℕ} (hg : Computable g) (hr : Computable r) (hx : Computable x) :
    ComputablePred fun a => lift (g a) (r a) (x a) = 0 :=
  (computable_lift_equality hg hr hr hx hx (const 0)).of_eq fun _ => by rw [zero_smul]

variable [Primcodable algebraic_closure_Q_galois_stabilizer_arithmetic] [computable_ring] (D : computability_structure) {C : α → List ℕ} {W V F : α → List (List algebraic_closure_Q_galois_stabilizer_arithmetic)} {ν O : α → List algebraic_closure_Q_galois_stabilizer_arithmetic}
  (hg : Computable g) (hk : Computable k) (hm : Computable m) (hn : Computable n) (hr : Computable r)
  (hs : Computable s) (hd : Computable d) (hC : Computable C) (hW : Computable W) (hV : Computable V)
  (hF : Computable F) (hν : Computable ν) (hO : Computable O)

omit [computable_ring] in
include D hs hW hV in
theorem computable_span_equality {ι : α → Type} (e : ∀ a, ι a ≃ Fin (s a)) : ComputablePred fun a =>
    Submodule.span algebraic_closure_Q_galois_stabilizer_arithmetic (mv_to_adjoin (e a) '' {u | u ∈ V a}) = Submodule.span algebraic_closure_Q_galois_stabilizer_arithmetic (mv_to_adjoin (e a) '' {u | u ∈ W a}) := by
  have k {V W : α → List (List algebraic_closure_Q_galois_stabilizer_arithmetic)} (hV : Computable V) (hW : Computable W) := computable_pred_forall_mem_list_computable_function_closure_5
    (r := fun a u => mv_to_adjoin (e a) u ∈ Submodule.span algebraic_closure_Q_galois_stabilizer_arithmetic (mv_to_adjoin (e a) '' {u | u ∈ W a}))
    ((computable_pred_comp_computable_function_closure_5 D.span (computable_pair_computable_function_closure_5_2 (hs.comp .fst) (computable_pair_computable_function_closure_5_2 .snd (hW.comp .fst)))).of_eq fun x => (comp_mul_decomposition (e x.1)).symm) hV
  exact (computable_pred_and_computable_function_closure_5 (k hV hW) (k hW hV)).of_eq fun a => by
    simp only [le_antisymm_iff, Submodule.span_le, Set.image_subset_iff]
    rfl

omit [computable_ring] in
include D hg hk hm hr hs hC hW hV in
theorem computable_span_characterization : ComputablePred fun a =>
    Submodule.span algebraic_closure_Q_galois_stabilizer_arithmetic (Set.range fun i : Fin (m a) => mv_to_adjoin (fin_function_fin_equiv_sq (g a) (s a)) ((V a).getD i [])) =
      Submodule.span algebraic_closure_Q_galois_stabilizer_arithmetic ((fun b l => mv_to_adjoin (fin_function_fin_equiv_sq (g a) (r a)) ((W a).getD (fin_function_fin_equiv_sq _ _ l) []) b) ''
        {b | ∀ z, (fin_function_fin_equiv_sq (g a) (k a) z : ℕ) ∈ C a →
          (k a : ℤ) ∣ (approximation_hypotheses_valuation_definitions.up b).1 ⬝ᵥ (approximation_hypotheses_valuation_definitions.up z).2 - (approximation_hypotheses_valuation_definitions.up b).2 ⬝ᵥ (approximation_hypotheses_valuation_definitions.up z).1}) := by
  classical
  have π : Computable fun x : (α × ℕ) × ℕ => x.1.1 := computable_fst_computable_function_closure_5 .fst
  have p := computablePred_forall_mem (computable_pred_imp_computable_function_closure_5 (computable_pred_mem_list .snd (hC.comp π)) (computable_pred_int_dvd (natCast (hk.comp π))
    (computable_cross_product_dot (hg.comp π) (hr.comp π) (hk.comp π) (snd .fst) .snd))) ((computable_range_of_pow_expr hg hk).comp .fst)
  have c := map ((computable_range_of_pow_expr hg hs).comp .fst) (h := fun (x : α × ℕ) l => ((W x.1).getD l []).getD x.2 0)
    (by fun_prop)
  refine (computable_span_equality D (mul (pow hs hg) (pow hs hg)) (computable_map_of_computable_list (computable_filter_of_computable_list (computable_range_of_pow_expr hg hr) p) c)
    (computable_map_of_computable_list (computable_list_range_computable_function_closure_5 hm) (computable_list_getD_computable_function_closure_5 (hV.comp .fst) .snd (const [])))
      fun a => fin_function_fin_equiv_sq (g a) (s a)).of_eq fun a => Eq.congr (congrArg _ ?_) (congrArg _ ?_)
  · simp [Set.ext_iff, Fin.exists_iff]
  · ext u
    simp only [Set.mem_image, Set.mem_ofPred_eq, List.mem_map, List.mem_filter, exists_exists_and_eq_and, and_assoc,
      decide_eq_true_eq, ← exists_iff_range (fin_function_fin_equiv_sq _ _), ← forall_iff_range (fin_function_fin_equiv_sq _ _), ← main_implication_chain_1_placeholder,
      funext_iff, mv_to_adjoin, map_range_getD_eq]

include D hg hm hs hd hV hF in
theorem computable_span_membership_iff : ComputablePred fun a => ∀ v : (Fin (d a) → Fin (m a)) → algebraic_closure_Q_galois_stabilizer_arithmetic,
    (∀ l, ∑ μ, v μ * ∏ j, mv_to_adjoin (fin_function_fin_equiv_sq (g a) (s a)) ((V a).getD (μ j) []) l = 0) ↔
      v ∈ Submodule.span algebraic_closure_Q_galois_stabilizer_arithmetic {Q | Q ∈ (F a).map (mv_to_adjoin finFunctionFinEquiv)} := by
  have c : Computable fun x : (α × ℕ) × ℕ =>
    ((List.range (d x.1.1)).map fun j => ((V x.1.1).getD (slice_function (m x.1.1) x.2 j) []).getD x.1.2 0).prod := by fun_prop
  have L := computable_map_of_computable_list (computable_range_of_pow_expr hg hs) (computable_map_of_computable_list (computable_list_range_computable_function_closure_5 ((pow hm hd).comp .fst)) c)
  refine (computable_pred_comp_computable_function_closure_5 D.kernel (computable_pair_computable_function_closure_5_2 (pow hm hd) (computable_pair_computable_function_closure_5_2 L hF))).of_eq fun a => (orthogonality_span_equiv finFunctionFinEquiv).symm.trans
    (forall_congr' fun v => iff_congr ?_ (by simp only [List.mem_map]; rfl))
  have p : ∀ f : ℕ → algebraic_closure_Q_galois_stabilizer_arithmetic, ((List.range (d a)).map f).prod = ∏ j : Fin (d a), f j := fun f => Finset.prod_range f
  simp only [List.forall_mem_map, ← forall_iff_range (fin_function_fin_equiv_sq _ _), dotProduct, mv_to_adjoin, map_range_getD_eq, p,
    digit_at_index_recovers_fin]

omit [computable_ring] in
include hg hk hm hr hs hW hV hν hO in
theorem computable_origin_and_scaling : ComputablePred fun a => ∀ l, approximation_hypotheses_valuation_definitions.up l = 0 →
    (∀ i : Fin (m a), mv_to_adjoin (fin_function_fin_equiv_sq (g a) (s a)) ((V a).getD i []) l = (O a).getD i 0) ∧
      ∀ b b', approximation_hypotheses_valuation_definitions.up b' = k a • approximation_hypotheses_valuation_definitions.up b → mv_to_adjoin (fin_function_fin_equiv_sq (g a) (r a)) ((W a).getD (fin_function_fin_equiv_sq _ _ l) []) b' =
        mv_to_adjoin (fin_function_fin_equiv_sq (g a) 8) (ν a) b := by
  have π : Computable fun x : ((α × ℕ) × ℕ) × ℕ => x.1.1.1 := computable_fst_computable_function_closure_5 (computable_fst_computable_function_closure_5 .fst)
  have p := computable_pred_imp_computable_function_closure_5 (computable_lift_equality (hg.comp π) (hr.comp π) (const 8) .snd (snd .fst) (hk.comp π))
    (computable_pred_eq_computable_function_closure_5 (computable_list_getD_computable_function_closure_5 (computable_list_getD_computable_function_closure_5 (hW.comp π) (snd (computable_fst_computable_function_closure_5 .fst)) (const [])) .snd (const 0)) (computable_list_getD_computable_function_closure_5 (hν.comp π) (snd .fst) (const 0)))
  have q := computable_pred_forall_mem_list_computable_function_closure_5 (r := fun (x : α × ℕ) i => ((V x.1).getD i []).getD x.2 0 = (O x.1).getD i 0)
    (computable_pred_eq_computable_function_closure_5 (by fun_prop) (by fun_prop)) (computable_list_range_computable_function_closure_5 (hm.comp .fst))
  refine (computablePred_forall_mem (computable_pred_imp_computable_function_closure_5 (computable_lift_zero_check (hg.comp .fst) (hs.comp .fst) .snd) (computable_pred_and_computable_function_closure_5 q
    (computablePred_forall_mem (computablePred_forall_mem p ((computable_range_of_pow_expr hg hr).comp (computable_fst_computable_function_closure_5 .fst)))
      ((computable_range_of_pow_expr hg (const 8)).comp .fst)))) (computable_range_of_pow_expr hg hs)).of_eq fun a => ?_
  simp only [← forall_iff_range (fin_function_fin_equiv_sq _ _), ← forall_iff_range (Equiv.refl (Fin (m a))), ← main_implication_chain_1_placeholder,
    mv_to_adjoin, Equiv.refl_apply]

omit [computable_ring] in
include D hg hn hν in
theorem computable_check_computable_fin_encoding : ComputablePred fun a => period_lattice_shift_condition (n a) (mv_to_adjoin (fin_function_fin_equiv_sq (g a) 8) (ν a)) := by
  classical
  have c := computable_range_of_pow_expr hg (const 8)
  have p := computable_pred_exists_lift_eq_smul (hg.comp (computable_fst_computable_function_closure_5 (Computable.fst (α := α × ℕ)))) (const 8) (const 8) .snd (snd .fst)
    (const 1) (const 2)
  have L := computable_map_of_computable_list (computable_filter_of_computable_list (c.comp .fst) p) (computable_list_getD_computable_function_closure_5 (hν.comp (computable_fst_computable_function_closure_5 .fst)) .snd (const 0))
  have q := computable_pred_comp_computable_function_closure_5 D.valuation_subring_contains_local_ring
    (computable_pair_computable_function_closure_5_2 (hn.comp (computable_fst_computable_function_closure_5 .fst)) (computable_pair_computable_function_closure_5_2 (computable_list_getD_computable_function_closure_5 (hν.comp (computable_fst_computable_function_closure_5 .fst)) .snd (const 0)) (L.comp .fst)))
  refine (computablePred_forall_mem (computablePred_forall_mem q (c.comp .fst)) c).of_eq fun a => ?_
  simp only [← forall_iff_range (fin_function_fin_equiv_sq _ _), ← exists_iff_range (fin_function_fin_equiv_sq _ _), ← main_implication_chain_1_placeholder, one_smul,
    List.mem_map, List.mem_filter, and_assoc, decide_eq_true_eq]
  exact forall_comm

include D hg hk hm hn hr hs hC hV in
theorem computable_ratio_condition : ComputablePred fun a => ∀ l z, (fin_function_fin_equiv_sq (g a) (k a) z : ℕ) ∈ C a →
    ∀ t : (Fin (g a) → ℤ) × (Fin (g a) → ℤ), approximation_hypotheses_valuation_definitions.up l = r a • (approximation_hypotheses_valuation_definitions.up z + k a • t) →
      ∀ i j : Fin (m a), p_adic_galois_invariance (n a)
      (mv_to_adjoin (fin_function_fin_equiv_sq (g a) (s a)) ((V a).getD i []) l / mv_to_adjoin (fin_function_fin_equiv_sq (g a) (s a)) ((V a).getD j []) l) := by
  have π : Computable fun x : (α × ℕ) × ℕ => x.1.1 := computable_fst_computable_function_closure_5 .fst
  have u := computable_pred_comp_computable_function_closure_5 D.exists_prime_set_bounding_discriminant (g := fun x : ((α × ℕ) × ℕ) × ℕ => (n x.1.1.1,
    ((V x.1.1.1).getD x.1.2 []).getD x.1.1.2 0 / ((V x.1.1.1).getD x.2 []).getD x.1.1.2 0)) (by fun_prop)
  have q := computablePred_forall_mem (computablePred_forall_mem u (computable_list_range_computable_function_closure_5 (hm.comp π))) (computable_list_range_computable_function_closure_5 (hm.comp .fst))
  refine (computablePred_forall_mem (computablePred_forall_mem (computable_pred_imp_computable_function_closure_5 (computable_pred_mem_list .snd (hC.comp π)) (computable_pred_imp_computable_function_closure_5
    (computable_pred_exists_lift_eq_smul (hg.comp π) (hs.comp π) (hk.comp π) (snd .fst) .snd (hr.comp π) (hk.comp π))
      (computable_pred_comp_computable_function_closure_5 q .fst))) ((computable_range_of_pow_expr hg hk).comp .fst)) (computable_range_of_pow_expr hg hs)).of_eq fun a => ?_
  simp only [← forall_iff_range (fin_function_fin_equiv_sq _ _), ← forall_iff_range (Equiv.refl (Fin (m a))), ← main_implication_chain_1_placeholder,
    mv_to_adjoin, Equiv.refl_apply, forall_exists_index]

include D hg hk hm hn hC hW hV hF hν hO in
theorem computable_pred_eval_computable_fin_encoding_2 {β : α → algebraic_closure_Q_galois_stabilizer_arithmetic} (hβ : Computable β) : ComputablePred fun a =>
    (computable_structure_def (g a) (k a) (m a) (C a) (W a) (ν a) (V a) (O a) (F a)).good_hypotheses ℚ⟮β a⟯ (n a) := by
  have N := mul (const 16) hk
  have T := mul N (computable_pair_function_computable_fin_encoding hg hk)
  have μ {l : α × ℕ → algebraic_closure_Q_galois_stabilizer_arithmetic} (hl : Computable l) := computable_pred_comp_computable_function_closure_5 D.good_pair_to_element (computable_pair_computable_function_closure_5_2 (hβ.comp .fst) hl)
  have z := computable_pred_exists_mem_list_computable_function_closure_5 (r := fun a z => z ∈ C a ∧ lift (g a) (k a) z = 0) (computable_pred_and_computable_function_closure_5 (computable_pred_mem_list .snd (hC.comp .fst))
    (computable_lift_zero_check (hg.comp .fst) (hk.comp .fst) .snd)) (computable_range_of_pow_expr hg hk)
  have o := computablePred_forall_mem (μ (computable_list_getD_computable_function_closure_5 (hO.comp .fst) .snd (const 0))) (computable_list_range_computable_function_closure_5 hm)
  have f := computablePred_forall_mem (computablePred_forall_mem (computable_pred_comp_computable_function_closure_5 D.good_pair_to_element (computable_pair_computable_function_closure_5_2 (hβ.comp (computable_fst_computable_function_closure_5 .fst))
    (computable_list_getD_computable_function_closure_5 (snd .fst) .snd (const 0)))) (computable_list_range_computable_function_closure_5 ((pow hm (computable_scaled_function hg hk)).comp .fst))) hF
  refine (computable_pred_and_computable_function_closure_5 (computable_pred_and_computable_function_closure_5 z (computable_pred_comp_computable_function_closure_5 D.table (computable_pair_computable_function_closure_5_2 (computable_pair_computable_function_closure_5_2 hg (computable_pair_computable_function_closure_5_2 N (computable_pair_function_computable_fin_encoding hg hk))) hW))) (computable_pred_and_computable_function_closure_5 (computable_pred_and_computable_function_closure_5
    (computable_span_characterization D hg hk hm N T hC hW hV) (computable_span_membership_iff D hg hm T (computable_scaled_function hg hk) hV hF))
      (computable_pred_and_computable_function_closure_5 (computable_pred_and_computable_function_closure_5 o f) (computable_pred_and_computable_function_closure_5 (computable_origin_and_scaling hg (mul (const 2) hk) hm N T hW hV hν hO) (computable_pred_and_computable_function_closure_5
        (computable_check_computable_fin_encoding D hg hn hν) (computable_ratio_condition D hg hk hm hn
          (mul (const 4) (computable_pair_function_computable_fin_encoding hg hk)) T hC hV)))))).of_eq fun a => ?_
  simp only [← exists_iff_range (fin_function_fin_equiv_sq _ _), ← forall_iff_range finFunctionFinEquiv,
    ← forall_iff_range (Equiv.refl (Fin (m a))), ← main_implication_chain_1_placeholder]
  exact ⟨fun ⟨⟨p₁, p₂, _, _, p₃⟩, ⟨p₄, p₅⟩, ⟨p₆, h_exponent_bound⟩, h_tower_map, p⟩ => ⟨fun e => p₂ (by simp [scaled_tower_exponent_bound, e]), p₁, p₃, p₄, p₅,
    ⟨p₆, List.forall_mem_map.2 h_exponent_bound⟩, h_tower_map, p.1, p.2⟩, fun h => ⟨⟨h.zero_mem,
      by simp [scaled_tower_exponent_bound, tower_exponent_bound_matrix_quadratic_forms, h.ne_zero], by omega, dvd_mul_right _ _, h.gauss_sum_injective_transfer⟩,
        ⟨h.finite_rank_spanning_set, h.kernel⟩, ⟨h.bounded_degree_polynomial_representation_height_integrality_etal.1, List.forall_mem_map.1 h.bounded_degree_polynomial_representation_height_integrality_etal.2⟩,
        h.zero, h.distance_is_little_o, h.exists_prime_set_bounding_discriminant⟩⟩

end matrix_quadratic_forms_2.computable_fin_encoding
