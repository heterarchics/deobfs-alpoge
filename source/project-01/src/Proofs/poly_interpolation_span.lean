import Proofs.computable_pred_composition

namespace matrix_quadratic_forms_2

open ring_automorphism_lifting.K Matrix galois_stabilizer_spec number_field_discriminant_height_bounds.prime_ideal_containment_set IntermediateField computable_fin_encoding

theorem polynomial_interpolation_span_criterion {X : Type} {m m' d : ℕ} (P : List X) (o : Fin m → algebraic_closure_Q_galois_stabilizer_arithmetic) (v : Fin m → X → algebraic_closure_Q_galois_stabilizer_arithmetic)
    (v' : Fin m' → X → algebraic_closure_Q_galois_stabilizer_arithmetic) : (∃ G : Fin m' → (Fin d → Fin m) → algebraic_closure_Q_galois_stabilizer_arithmetic, (∃ i, ∑ μ, G i μ * ∏ t, o (μ t) ≠ 0) ∧
      ∀ p ∈ P, ∀ i j, (∑ μ, G i μ * ∏ t, v (μ t) p) * v' j p = (∑ μ, G j μ * ∏ t, v (μ t) p) * v' i p) ↔
    ∃ i, (fun b : Fin m' × (Fin d → Fin m) => (if b.1 = i then 1 else 0) * ∏ t, o (b.2 t)) ∉ Submodule.span algebraic_closure_Q_galois_stabilizer_arithmetic
      {r | ∃ p ∈ P, ∃ i j, (fun b : Fin m' × (Fin d → Fin m) =>
        ((if b.1 = i then v' j p else 0) - if b.1 = j then v' i p else 0) * ∏ t, v (b.2 t) p) = r} := by
  have e (G : Fin m' × (Fin d → Fin m) → algebraic_closure_Q_galois_stabilizer_arithmetic) (i) (c : algebraic_closure_Q_galois_stabilizer_arithmetic) (f : (Fin d → Fin m) → algebraic_closure_Q_galois_stabilizer_arithmetic) :
      (G ⬝ᵥ fun b => (if b.1 = i then c else 0) * f b.2) = (∑ μ, G (i, μ) * f μ) * c := by
    simp [dotProduct, Fintype.sum_prod_type, Finset.sum_mul, mul_assoc, mul_comm c]
  have e' (G : Fin m' × (Fin d → Fin m) → algebraic_closure_Q_galois_stabilizer_arithmetic) (i j) (c c' : algebraic_closure_Q_galois_stabilizer_arithmetic) (f : (Fin d → Fin m) → algebraic_closure_Q_galois_stabilizer_arithmetic) :
      (G ⬝ᵥ fun b => ((if b.1 = i then c else 0) - if b.1 = j then c' else 0) * f b.2) =
        (∑ μ, G (i, μ) * f μ) * c - (∑ μ, G (j, μ) * f μ) * c' := by
    rw [← e, ← e, ← dotProduct_sub]
    exact congrArg _ (funext fun b => sub_mul _ _ _)
  simp only [span_orthogonal_complement_characterization, not_forall, Set.mem_ofPred_eq, forall_exists_index, and_imp]
  refine ⟨fun ⟨G, ⟨i, z⟩, h⟩ => ⟨i, fun b => G b.1 b.2, ?_, by rwa [e _ _ _ fun μ => ∏ t, o (μ t), mul_one]⟩,
    fun ⟨i, G, h, z⟩ => ⟨fun i μ => G (i, μ), ⟨i, by rwa [e _ _ _ fun μ => ∏ t, o (μ t), mul_one] at z⟩,
      fun p m i j => ?_⟩⟩
  · rintro _ p m i j rfl
    rw [e' _ _ _ _ _ fun μ => ∏ t, v (μ t) p, h p m, sub_self]
  · exact sub_eq_zero.1 ((e' G i j _ _ fun μ => ∏ t, v (μ t) p).symm.trans (h _ p m i j rfl))

noncomputable def indicator_map (V : List (List algebraic_closure_Q_galois_stabilizer_arithmetic)) (i l : ℕ) : algebraic_closure_Q_galois_stabilizer_arithmetic := (V.getD i []).getD l 0

theorem scaled_function_in_space (V : List (List algebraic_closure_Q_galois_stabilizer_arithmetic)) (i l : ℕ) : indicator_map V i l ∈ 0 :: V.flatten := by
  unfold indicator_map
  rcases lt_or_ge l (V.getD i []).length with h | h
  · rcases lt_or_ge i V.length with k | k
    · refine .tail _ (List.mem_flatten.2 ⟨V.getD i [], ?_, List.getD_eq_getElem _ _ h ▸ List.getElem_mem h⟩)
      exact List.getD_eq_getElem _ _ k ▸ List.getElem_mem k
    · rw [List.getD_eq_default _ _ k] at h
      exact absurd h (Nat.not_lt_zero _)
  · exact List.getD_eq_default _ _ h ▸ .head _

section
variable {g s : ℕ} {P : List (ℕ × ℕ)} (h : P ⊆ List.range (s ^ g * s ^ g) ×ˢ List.range (s ^ g * s ^ g))
  {φ : ℕ × ℕ → Prop}

def rule_pair_list (g s : ℕ) (P : List (ℕ × ℕ)) : Set (extended_index_type_sieve_bilinear_intersection_axioms (Fin g) s × extended_index_type_sieve_bilinear_intersection_axioms (Fin g) s) :=
  {p | ((fin_function_fin_equiv_sq g s p.1 : ℕ), (fin_function_fin_equiv_sq g s p.2 : ℕ)) ∈ P}

include h

theorem forall_pair_set_iff : (∀ p ∈ rule_pair_list g s P, φ (fin_function_fin_equiv_sq g s p.1, fin_function_fin_equiv_sq g s p.2)) ↔ ∀ p ∈ P, φ p := by
  refine ⟨fun k p m => ?_, fun k p m => k _ m⟩
  obtain ⟨a, b⟩ := List.mem_product.1 (h m)
  simpa using k ((fin_function_fin_equiv_sq g s).symm ⟨_, List.mem_range.1 a⟩, (fin_function_fin_equiv_sq g s).symm ⟨_, List.mem_range.1 b⟩)
    (by simpa [rule_pair_list] using m)

theorem exists_pair_set_iff : (∃ p ∈ rule_pair_list g s P, φ (fin_function_fin_equiv_sq g s p.1, fin_function_fin_equiv_sq g s p.2)) ↔ ∃ p ∈ P, φ p := by
  simpa using (forall_pair_set_iff h (φ := fun p => ¬ φ p)).not

end

theorem coefficient_relation_transfer {g k m m' q d : ℕ} (C C' W W' V V' F F' ν ν' O O') {P : List (ℕ × ℕ)}
    (h : P ⊆ List.range ((16 * k * scaled_tower_exponent_bound g k) ^ g * (16 * k * scaled_tower_exponent_bound g k) ^ g) ×ˢ
      List.range ((16 * k * scaled_tower_exponent_bound g k) ^ g * (16 * k * scaled_tower_exponent_bound g k) ^ g)) :
    (computable_structure_def g k m C W ν V O F).proportional_to_val (computable_structure_def g k m' C' W' ν' V' O' F') q d (rule_pair_list _ _ P) ↔
      (∀ x ∈ List.range ((16 * k * scaled_tower_exponent_bound g k) ^ g * (16 * k * scaled_tower_exponent_bound g k) ^ g),
        (∃ t, lift g (16 * k * scaled_tower_exponent_bound g k) x = q • t) → ∃ p ∈ P, p.1 = x) ∧
      ∃ G : Fin m' → (Fin d → Fin m) → algebraic_closure_Q_galois_stabilizer_arithmetic, (∃ i, ∑ μ, G i μ * ∏ t, O.getD (μ t) 0 ≠ 0) ∧ ∀ p ∈ P, ∀ i j : Fin m',
        (∑ μ, G i μ * ∏ t, indicator_map V (μ t) p.1) * indicator_map V' j p.2 = (∑ μ, G j μ * ∏ t, indicator_map V (μ t) p.1) * indicator_map V' i p.2 := by
  refine and_congr ?_ (exists_congr fun G => and_congr_right' (forall_pair_set_iff h (φ := fun p => ∀ i j : Fin m',
    (∑ μ, G i μ * ∏ t, indicator_map V (μ t) p.1) * indicator_map V' j p.2 = (∑ μ, G j μ * ∏ t, indicator_map V (μ t) p.1) * indicator_map V' i p.2)))
  simp only [← forall_iff_range (fin_function_fin_equiv_sq _ _), ← main_implication_chain_1_placeholder, ← exists_pair_set_iff h]
  exact forall₂_congr fun l _ => ⟨fun ⟨_, m⟩ => ⟨_, m, rfl⟩,
    fun ⟨p, m, e⟩ => ⟨p.2, (fin_function_fin_equiv_sq _ _).injective (Fin.ext e) ▸ m⟩⟩

variable [Primcodable algebraic_closure_Q_galois_stabilizer_arithmetic] [computable_ring] {α : Type} [Primcodable α] {g k m m' q d s : α → ℕ} {β : α → algebraic_closure_Q_galois_stabilizer_arithmetic}
  {C C' : α → List ℕ} {W W' V V' F F' : α → List (List algebraic_closure_Q_galois_stabilizer_arithmetic)} {ν ν' O O' : α → List algebraic_closure_Q_galois_stabilizer_arithmetic} {P : α → List (ℕ × ℕ)}

omit [Primcodable algebraic_closure_Q_galois_stabilizer_arithmetic] [computable_ring] in
theorem geodesic_point_bound {σ : Type} [Primcodable σ] {l : α → List σ} {p : α × σ → Prop} (hp : ComputablePred p)
    (hl : Computable l) : ComputablePred fun a => ∃ b ∈ l a, p (a, b) := computable_pred_exists_mem_list_computable_function_closure_5 (r := fun a b => p (a, b)) hp hl

omit [computable_ring] in
theorem computable_matrix_access {i l : α → ℕ} (hV : Computable V) (hi : Computable i) (hl : Computable l) :
    Computable fun a => indicator_map (V a) (i a) (l a) := computable_list_getD_computable_function_closure_5 (computable_list_getD_computable_function_closure_5 hV hi (const [])) hl (const 0)

theorem computable_gadget_existence (hm : Computable m) (hm' : Computable m') (hd : Computable d) (hV : Computable V)
    (hV' : Computable V') (hO : Computable O) (hP : Computable P) : ComputablePred fun a =>
      ∃ G : Fin (m' a) → (Fin (d a) → Fin (m a)) → algebraic_closure_Q_galois_stabilizer_arithmetic, (∃ i, ∑ μ, G i μ * ∏ t, (O a).getD (μ t) 0 ≠ 0) ∧
        ∀ p ∈ P a, ∀ i j : Fin (m' a), (∑ μ, G i μ * ∏ t, indicator_map (V a) (μ t) p.1) * indicator_map (V' a) j p.2 =
          (∑ μ, G j μ * ∏ t, indicator_map (V a) (μ t) p.1) * indicator_map (V' a) i p.2 := by
  classical
  have n := pow hm hd
  have t := mul hm' n
  have one {σ : Type} [Primcodable σ] {π : σ → α} {i : σ → ℕ} {x : σ → algebraic_closure_Q_galois_stabilizer_arithmetic} (hπ : Computable π) (hi : Computable i)
      (hx : Computable x) : Computable fun y : σ × ℕ => if y.2 / m (π y.1) ^ d (π y.1) = i y.1 then x y.1 else 0 :=
    number_field_discriminant_height_bounds.prime_ideal_containment_set.computable_if_computable_function_closure_5 (computable_pred_eq_computable_function_closure_5 (map_div_2 .snd (n.comp (hπ.comp .fst))) (hi.comp .fst)) (hx.comp .fst) (const 0)
  have zmod_digit_extraction {σ : Type} [Primcodable σ] {π : σ → α} (hπ : Computable π) : Computable fun y : (σ × ℕ) × ℕ =>
      slice_function (m (π y.1.1)) (y.1.2 % m (π y.1.1) ^ d (π y.1.1)) y.2 :=
    computable_binary_op_of_computable_args (hm.comp (hπ.comp (computable_fst_computable_function_closure_5 .fst))) (computable_int_mod (snd .fst) (n.comp (hπ.comp (computable_fst_computable_function_closure_5 .fst)))) .snd
  have w := computable_map_of_computable_list (computable_list_range_computable_function_closure_5 (t.comp (Computable.fst (β := ℕ)))) (computable_mul_computable_function_closure_2_3 (one .fst .snd (const 1)) (computable_list_prod_computable_function_closure_5 (computable_map_of_computable_list
    (computable_list_range_computable_function_closure_5 (hd.comp (computable_fst_computable_function_closure_5 .fst))) (computable_list_getD_computable_function_closure_5 (hO.comp (computable_fst_computable_function_closure_5 (computable_fst_computable_function_closure_5 .fst))) (zmod_digit_extraction .fst) (const 0)))))
  have x : Computable fun y : α × (ℕ × ℕ) × ℕ × ℕ => y.2.2 := snd .snd
  have R := computable_map_of_computable_list (computable_cartesian_product_of_lists hP (computable_cartesian_product_of_lists (computable_list_range_computable_function_closure_5 hm') (computable_list_range_computable_function_closure_5 hm')))
    (computable_map_of_computable_list (computable_list_range_computable_function_closure_5 (t.comp .fst)) (computable_mul_computable_function_closure_2_3 (computable_sub_computable_function_closure_5_4
      (one .fst (computable_fst_computable_function_closure_5 x) (computable_matrix_access (hV'.comp .fst) (snd x) (snd (computable_fst_computable_function_closure_5 .snd))))
      (one .fst (snd x) (computable_matrix_access (hV'.comp .fst) (computable_fst_computable_function_closure_5 x) (snd (computable_fst_computable_function_closure_5 .snd))))) (computable_list_prod_computable_function_closure_5 (computable_map_of_computable_list
        (computable_list_range_computable_function_closure_5 (hd.comp (computable_fst_computable_function_closure_5 .fst))) (computable_matrix_access (hV.comp (computable_fst_computable_function_closure_5 (computable_fst_computable_function_closure_5 .fst))) (zmod_digit_extraction .fst) (computable_fst_computable_function_closure_5 (computable_fst_computable_function_closure_5 (snd (computable_fst_computable_function_closure_5 .fst)))))))))
  refine (geodesic_point_bound (computable_pred_span_membership_parametric (t.comp .fst) w (R.comp .fst)).not (computable_list_range_computable_function_closure_5 hm')).of_eq fun a => ?_
  let e : Fin (m' a) × (Fin (d a) → Fin (m a)) ≃ Fin (m' a * m a ^ d a) :=
    (Equiv.prodCongr (.refl _) finFunctionFinEquiv).trans finProdFinEquiv
  have e₁ (b) : (e b : ℕ) / m a ^ d a = b.1 :=
    congrArg (fun x : Fin _ × Fin _ => (x.1 : ℕ)) (finProdFinEquiv.symm_apply_apply (b.1, finFunctionFinEquiv b.2))
  have e₂ (b) : (e b : ℕ) % m a ^ d a = finFunctionFinEquiv b.2 :=
    congrArg (fun x : Fin _ × Fin _ => (x.2 : ℕ)) (finProdFinEquiv.symm_apply_apply (b.1, finFunctionFinEquiv b.2))
  have p : ∀ f : ℕ → algebraic_closure_Q_galois_stabilizer_arithmetic, ((List.range (d a)).map f).prod = ∏ j : Fin (d a), f j := fun f => Finset.prod_range f
  refine .trans ?_ (polynomial_interpolation_span_criterion (P a) (fun i => (O a).getD i 0) (fun i p => indicator_map (V a) i p.1)
    fun i p => indicator_map (V' a) i p.2).symm
  rw [← exists_iff_range (Equiv.refl _)]
  refine exists_congr fun i => not_congr ((comp_mul_decomposition e).symm.trans (iff_of_eq (congrArg₂ (fun S v => v ∈ Submodule.span algebraic_closure_Q_galois_stabilizer_arithmetic S) ?_ ?_)))
  · ext r
    simp only [Set.mem_image, Set.mem_ofPred_eq, List.mem_map, exists_exists_and_eq_and]
    simp only [Prod.exists, List.mem_product, and_assoc, exists_and_left,
      ← exists_iff_range (Equiv.refl (Fin (m' a))), Equiv.refl_apply]
    refine exists₂_congr fun x y => and_congr_right' (exists₂_congr fun i j => Eq.congr_left (funext fun b => ?_))
    simp only [computable_fin_encoding.mv_to_adjoin, map_range_getD_eq, e₁, e₂, p, digit_at_index_recovers_fin, Fin.val_inj]
  · funext b
    simp only [Function.comp, list_get_default, map_range_getD_eq, e₁, e₂, p, digit_at_index_recovers_fin, Fin.val_inj, Equiv.refl_apply]

omit [Primcodable algebraic_closure_Q_galois_stabilizer_arithmetic] [computable_ring] in
theorem computable_spanning_condition (hg : Computable g) (hs : Computable s) (hq : Computable q) (hP : Computable P) :
    ComputablePred fun a => ∀ x ∈ List.range (s a ^ g a * s a ^ g a),
      (∃ t, lift (g a) (s a) x = q a • t) → ∃ p ∈ P a, p.1 = x :=
  computablePred_forall_mem (computable_pred_imp_computable_function_closure_5 (computable_exists_lift_scalar (hg.comp .fst) (hs.comp .fst) .snd (hq.comp .fst))
    (geodesic_point_bound (computable_pred_eq_computable_function_closure_5 (computable_fst_computable_function_closure_5 .snd) (snd .fst)) (hP.comp .fst))) (computable_range_of_pow_expr hg hs)

theorem computable_galois_compatibility (hm : Computable m) (hm' : Computable m') (hβ : Computable β) (hV : Computable V)
    (hV' : Computable V') (hP : Computable P) : ComputablePred fun a => ∀ σ : stabilizer_of_intermediate_field ℚ⟮β a⟯, ∀ p ∈ P a, ∃ p' ∈ P a,
      (∀ i j : Fin (m a), σ.1 (indicator_map (V a) i p.1) * indicator_map (V a) j p'.1 = σ.1 (indicator_map (V a) j p.1) * indicator_map (V a) i p'.1) ∧
      ∀ i j : Fin (m' a),
        σ.1 (indicator_map (V' a) i p.2) * indicator_map (V' a) j p'.2 = σ.1 (indicator_map (V' a) j p.2) * indicator_map (V' a) i p'.2 := by
  obtain ⟨I, hI, image⟩ := number_field_discriminant_height_bounds.galois_stable_sets_ring_automorphisms.computable_fixed_point_aut_image number_field_discriminant_height_bounds.list_aut_equiv_computable_pred_main
  have f {V : α → List (List algebraic_closure_Q_galois_stabilizer_arithmetic)} (h : Computable V) : Computable fun a => (0 : algebraic_closure_Q_galois_stabilizer_arithmetic) :: (V a).flatten :=
    primrec_fin_cons ((computable_flat_map_of_computable_list h .snd).of_eq fun _ => List.flatMap_id') (const 0)
  have Z := computable_append_computable_function_closure_5 (f hV) (f hV')
  have π : Computable fun y : ((((α × List algebraic_closure_Q_galois_stabilizer_arithmetic) × ℕ × ℕ) × ℕ × ℕ) × ℕ) × ℕ => y.1.1.1.1.1 := computable_fst_computable_function_closure_5 (computable_fst_computable_function_closure_5 (computable_fst_computable_function_closure_5 (computable_fst_computable_function_closure_5 .fst)))
  have one {m : α → ℕ} {V : α → List (List algebraic_closure_Q_galois_stabilizer_arithmetic)} (hm : Computable m) (hV : Computable V) {c : ℕ × ℕ → ℕ}
      (hc : Computable c) := computablePred_forall_mem (computablePred_forall_mem (computable_pred_eq_computable_function_closure_5
        (computable_mul_computable_function_closure_2_3 (lookup_computable (Z.comp π) (snd (computable_fst_computable_function_closure_5 (computable_fst_computable_function_closure_5 (computable_fst_computable_function_closure_5 .fst))))
          (computable_matrix_access (hV.comp π) (snd .fst) (hc.comp (snd (computable_fst_computable_function_closure_5 (computable_fst_computable_function_closure_5 .fst))))))
          (computable_matrix_access (hV.comp π) .snd (hc.comp (snd (computable_fst_computable_function_closure_5 .fst)))))
        (computable_mul_computable_function_closure_2_3 (lookup_computable (Z.comp π) (snd (computable_fst_computable_function_closure_5 (computable_fst_computable_function_closure_5 (computable_fst_computable_function_closure_5 .fst))))
          (computable_matrix_access (hV.comp π) .snd (hc.comp (snd (computable_fst_computable_function_closure_5 (computable_fst_computable_function_closure_5 .fst))))))
          (computable_matrix_access (hV.comp π) (snd .fst) (hc.comp (snd (computable_fst_computable_function_closure_5 .fst))))))
      (computable_list_range_computable_function_closure_5 (hm.comp (computable_fst_computable_function_closure_5 (computable_fst_computable_function_closure_5 (computable_fst_computable_function_closure_5 .fst)))))) (computable_list_range_computable_function_closure_5 (hm.comp (computable_fst_computable_function_closure_5 (computable_fst_computable_function_closure_5 .fst))))
  refine (computablePred_forall_mem (computablePred_forall_mem (geodesic_point_bound (computable_pred_and_computable_function_closure_5 (one hm hV .fst) (one hm' hV' .snd)) (hP.comp (computable_fst_computable_function_closure_5 .fst)))
    (hP.comp .fst)) (hI.comp (computable_pair_computable_function_closure_5_2 (primrec_fin_cons (const []) hβ) Z))).of_eq fun a => ?_
  have fix (γ : RingAut algebraic_closure_Q_galois_stabilizer_arithmetic) (h : γ (β a) = β a) : ∀ x ∈ ℚ⟮β a⟯, γ x = x := fun x hx => by
    induction hx using adjoin_induction <;> simp_all
  have l (γ : RingAut algebraic_closure_Q_galois_stabilizer_arithmetic) (i x) := lookup_map_eq_apply γ (List.mem_append_left (0 :: (V' a).flatten) (scaled_function_in_space (V a) i x))
  have l' (γ : RingAut algebraic_closure_Q_galois_stabilizer_arithmetic) (i x) := lookup_map_eq_apply γ (List.mem_append_right (0 :: (V a).flatten) (scaled_function_in_space (V' a) i x))
  simp only [image, forall_exists_index, and_imp, List.forall_mem_singleton, ← forall_iff_range (Equiv.refl (Fin _)),
    Equiv.refl_apply]
  refine ⟨fun h σ => ?_, ?_⟩
  · simpa only [l, l'] using h _ σ.1 (σ.2 _ (mem_adjoin_simple_self ℚ _)) rfl
  · rintro h _ γ o rfl
    simpa only [l, l'] using h ⟨γ, fix γ o⟩

theorem computable_pairing_relation (hg : Computable g) (hk : Computable k) (hm : Computable m) (hm' : Computable m')
    (hq : Computable q) (hd : Computable d) (hβ : Computable β) (hV : Computable V) (hV' : Computable V')
    (hO : Computable O) (h_comap_bound : Computable O') : ComputablePred fun a =>
      (computable_structure_def (g a) (k a) (m a) (C a) (W a) (ν a) (V a) (O a) (F a)).auxiliary_prop_structure
        (computable_structure_def (g a) (k a) (m' a) (C' a) (W' a) (ν' a) (V' a) (O' a) (F' a)) ℚ⟮β a⟯ (q a) (d a) := by
  classical
  have M := computable_pair_function_computable_fin_encoding hg hk
  have T := mul (mul (const 16) hk) M
  have n := computable_range_of_pow_expr hg T
  have π : Computable fun x : α × List (ℕ × ℕ) => x.1 := .fst
  have τ : Computable fun x : ((α × List (ℕ × ℕ)) × ℕ × ℕ) × ℕ × ℕ => x.1.1.1 := computable_fst_computable_function_closure_5 (computable_fst_computable_function_closure_5 .fst)
  have Q : Computable fun x : α × List (ℕ × ℕ) => x.2.map Prod.swap := computable_map_of_computable_list .snd (computable_pair_computable_function_closure_5_2 (snd .snd) (computable_fst_computable_function_closure_5 .snd))
  have zero := geodesic_point_bound (computable_pred_and_computable_function_closure_5 (computable_lift_zero_check (hg.comp (computable_fst_computable_function_closure_5 .fst)) (T.comp (computable_fst_computable_function_closure_5 .fst)) (computable_fst_computable_function_closure_5 .snd))
    (computable_lift_zero_check (hg.comp (computable_fst_computable_function_closure_5 .fst)) (T.comp (computable_fst_computable_function_closure_5 .fst)) (snd .snd)))
    (Computable.snd (α := α) (β := List (ℕ × ℕ)))
  have c := (mul (mul (const 8) hk) M).comp τ
  have double := computablePred_forall_mem (geodesic_point_bound (computable_pred_and_computable_function_closure_5
    (computable_pred_exists_lift_eq_smul (hg.comp τ) (T.comp τ) (T.comp τ) (computable_fst_computable_function_closure_5 .snd) (computable_fst_computable_function_closure_5 (snd .fst)) (const 2) c)
    (computable_pred_exists_lift_eq_smul (hg.comp τ) (T.comp τ) (T.comp τ) (snd .snd) (snd (snd .fst)) (const 2) c)) (snd .fst)) .snd
  refine (geodesic_point_bound (computable_pred_and_computable_function_closure_5 (computable_pred_and_computable_function_closure_5 zero double) (computable_pred_and_computable_function_closure_5
    (computable_galois_compatibility (hm.comp π) (hm'.comp π) (hβ.comp π) (hV.comp π) (hV'.comp π) .snd) (computable_pred_and_computable_function_closure_5
      (computable_pred_and_computable_function_closure_5 (computable_spanning_condition (hg.comp π) (T.comp π) (hq.comp π) .snd) (computable_gadget_existence (hm.comp π)
        (hm'.comp π) (hd.comp π) (hV.comp π) (hV'.comp π) (hO.comp π) .snd))
      (computable_pred_and_computable_function_closure_5 (computable_spanning_condition (hg.comp π) (T.comp π) (hq.comp π) Q) (computable_gadget_existence (hm'.comp π)
        (hm.comp π) (hd.comp π) (hV'.comp π) (hV.comp π) (h_comap_bound.comp π) Q)))))
    (computable_list_sublists (computable_cartesian_product_of_lists n n))).of_eq fun a => ?_
  dsimp only
  generalize hs : 16 * k a * scaled_tower_exponent_bound (g a) (k a) = s
  generalize hL : List.range (s ^ g a * s ^ g a) ×ˢ List.range (s ^ g a * s ^ g a) = L
  subst hs
  have h_inj_cond {m m' : ℕ} (C C' W W' V V' F F' ν ν' O O') {P : List (ℕ × ℕ)} (h : P ⊆ L) :=
    coefficient_relation_transfer (m := m) (m' := m') (q := q a) (d := d a) C C' W W' V V' F F' ν ν' O O' (hL ▸ h)
  have swap (P : List (ℕ × ℕ)) : Prod.swap ⁻¹' rule_pair_list (g a) (16 * k a * scaled_tower_exponent_bound (g a) (k a)) P =
      rule_pair_list _ _ (P.map Prod.swap) := Set.ext fun p => by simp [rule_pair_list]
  have swap_flag {P : List (ℕ × ℕ)} (h : P ⊆ L) : P.map Prod.swap ⊆ L := fun _ m => by
    obtain ⟨p, o, rfl⟩ := List.mem_map.1 m
    have := h o
    rw [← hL, List.mem_product] at this ⊢
    exact this.symm
  refine .trans (exists_congr fun P => and_congr List.mem_sublists' Iff.rfl) ⟨fun ⟨P, h, ⟨z, t⟩, u, v, w⟩ => ?_, fun ⟨S, l⟩ => ?_⟩
  · have h := h.subset
    refine ⟨rule_pair_list _ _ P, ?_, ?_, fun σ => ?_, (h_inj_cond _ _ _ _ _ _ _ _ _ _ _ _ h).2 v,
      swap P ▸ (h_inj_cond _ _ _ _ _ _ _ _ _ _ _ _ (swap_flag h)).2 w⟩
    · simpa only [← exists_pair_set_iff (hL ▸ h), ← main_implication_chain_1_placeholder] using z
    · simpa only [← forall_pair_set_iff (hL ▸ h), ← exists_pair_set_iff (hL ▸ h), ← main_implication_chain_1_placeholder] using t
    · have := u σ
      simp only [← forall_pair_set_iff (hL ▸ h), ← exists_pair_set_iff (hL ▸ h)] at this
      exact this
  · obtain ⟨P, h, rfl⟩ : ∃ P : List (ℕ × ℕ), P.Sublist L ∧ rule_pair_list _ _ P = S :=
      ⟨L.filter fun x => ∃ p ∈ S, ((fin_function_fin_equiv_sq _ _ p.1 : ℕ), (fin_function_fin_equiv_sq _ _ p.2 : ℕ)) = x, List.filter_sublist,
        Set.ext fun p => by
          simp only [rule_pair_list, Set.mem_ofPred_eq, List.mem_filter, decide_eq_true_eq, ← hL, List.mem_product, List.mem_range,
            Fin.is_lt, true_and, Prod.mk.injEq, Fin.val_inj, EmbeddingLike.apply_eq_iff_eq, ← Prod.ext_iff, exists_eq_right]⟩
    refine ⟨P, h, ⟨?_, ?_⟩, fun σ => ?_, (h_inj_cond _ _ _ _ _ _ _ _ _ _ _ _ h.subset).1 l.forward,
      (h_inj_cond _ _ _ _ _ _ _ _ _ _ _ _ (swap_flag h.subset)).1 (swap P ▸ l.backward)⟩
    · simpa only [← exists_pair_set_iff (hL ▸ h.subset), ← main_implication_chain_1_placeholder] using l.zero
    · simpa only [← forall_pair_set_iff (hL ▸ h.subset), ← exists_pair_set_iff (hL ▸ h.subset), ← main_implication_chain_1_placeholder] using l.double
    · simp only [← forall_pair_set_iff (hL ▸ h.subset), ← exists_pair_set_iff (hL ▸ h.subset)]
      exact l.E_element_sum_zero σ

end matrix_quadratic_forms_2
