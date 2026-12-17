import Proofs.computable_lift_span

namespace matrix_quadratic_forms_2.computable_fin_encoding

open ring_automorphism_lifting.K galois_stabilizer_spec number_field_discriminant_height_bounds.prime_ideal_containment_set number_field_discriminant_height_bounds.recursively_enumerable_predicates_2 IntermediateField

abbrev witness_data_type_abelian_variety_classification : Type := (ℕ × ℕ) × (List ℕ × List (List algebraic_closure_Q_galois_stabilizer_arithmetic) × List algebraic_closure_Q_galois_stabilizer_arithmetic) × List (List algebraic_closure_Q_galois_stabilizer_arithmetic) × List algebraic_closure_Q_galois_stabilizer_arithmetic × List (List algebraic_closure_Q_galois_stabilizer_arithmetic)

noncomputable def build_table_from_config (g : ℕ) (x : witness_data_type_abelian_variety_classification) : auxiliary_data_structure_matrix_quadratic_forms g x.1.1 x.1.2 :=
  computable_structure_def g x.1.1 x.1.2 x.2.1.1 x.2.1.2.1 x.2.1.2.2 x.2.2.1 x.2.2.2.1 x.2.2.2.2

def generate_candidate_configs (g k m j T d : ℕ) (S : List algebraic_closure_Q_galois_stabilizer_arithmetic) : List witness_data_type_abelian_variety_classification := [(k, m)] ×ˢ ((List.range (k ^ g * k ^ g)).sublists' ×ˢ
  list_prefixes_n (list_prefixes_n S ((16 * k) ^ g * (16 * k) ^ g)) T ×ˢ list_prefixes_n S (8 ^ g * 8 ^ g)) ×ˢ
    list_prefixes_n (list_prefixes_n S T) m ×ˢ list_prefixes_n S m ×ˢ list_prefixes_n (list_prefixes_n S (m ^ d)) j

noncomputable def pseudo_rank_sum (d m : ℕ) (Q : List algebraic_closure_Q_galois_stabilizer_arithmetic) : List (algebraic_closure_Q_galois_stabilizer_arithmetic × List ℕ) :=
  (List.range (m ^ d)).map fun c => (Q.getD c 0, (List.range d).map (slice_function m c))

theorem trivial_cone_ring_equiv_extension {g n : ℕ} {x : witness_data_type_abelian_variety_classification} {K : field_structure_def} (l : x.2.2.2.1.length = x.1.2) (v : (build_table_from_config g x).good_hypotheses K n)
    (A : proper_integral_group_object_galois_stabilizer_arithmetic K) (h : (build_table_from_config g x).chamber_condition A) :
    cone_lift_structure (x.2.2.2.1, x.2.2.2.2.map (pseudo_rank_sum (tower_exponent_bound_matrix_quadratic_forms g (16 * x.1.1)) x.1.2)) A := by
  obtain ⟨⟨k, m⟩, c, V, O, F⟩ := x
  obtain rfl : O.length = m := l
  have o : O.get = fun i => O.getD i.1 0 := funext fun i => by simp
  obtain ⟨ch, p, q⟩ := h
  refine ⟨List.forall_mem_iff_get.2 (o ▸ v.bounded_degree_polynomial_representation_height_integrality_etal.1), List.forall_mem_map.2 fun Q m => List.forall_mem_map.2
    ((forall_iff_range finFunctionFinEquiv).1 (List.forall_mem_map.1 v.bounded_degree_polynomial_representation_height_integrality_etal.2 Q m)), ch, o ▸ p, fun y =>
      (q y).trans (and_congr_right' (List.forall_mem_map.trans (Iff.symm (List.forall_mem_map.trans
        (forall₂_congr fun Q _ => Eq.congr_left (.symm ?_))))))⟩
  have s : ∀ t (f : ℕ → algebraic_closure_Q_galois_stabilizer_arithmetic), ((List.range t).map f).sum = ∑ i : Fin t, f i := fun _ => Finset.sum_range
  have s' : ∀ t (f : ℕ → algebraic_closure_Q_galois_stabilizer_arithmetic), ((List.range t).map f).prod = ∏ i : Fin t, f i := fun _ => Finset.prod_range
  simp only [pseudo_rank_sum, List.map_map, s, s', Function.comp_apply]
  exact Fintype.sum_equiv finFunctionFinEquiv _ _ fun μ => by
    simp only [digit_at_index_recovers_fin]
    simp [mv_to_adjoin]

theorem config_surjectivity_onto_table {g k m n : ℕ} {K : field_structure_def} {c : auxiliary_data_structure_matrix_quadratic_forms g k m} (v : c.good_hypotheses K n) {S : List algebraic_closure_Q_galois_stabilizer_arithmetic}
    (h : ∀ z, (∃ l b, c.table l b = z) ∨ (∃ i l, c.value i l = z) ∨ (∃ Q ∈ c.triple_from_pair, ∃ μ, Q μ = z) → z ∈ S) :
    ∃ y, ((k, m), y) ∈ generate_candidate_configs g k m c.triple_from_pair.length ((16 * k * scaled_tower_exponent_bound g k) ^ g * (16 * k * scaled_tower_exponent_bound g k) ^ g)
      (tower_exponent_bound_matrix_quadratic_forms g (16 * k)) S ∧ build_table_from_config g ((k, m), y) = c := by
  classical
  have r {ι : Type} {t : ℕ} (e : ι ≃ Fin t) {w : ι → algebraic_closure_Q_galois_stabilizer_arithmetic} (o : ∀ b, w b ∈ S) : ∃ u ∈ list_prefixes_n S t, mv_to_adjoin e u = w :=
    exists_sublist_covering e (ρ := id) 0 fun b => ⟨_, o b, rfl⟩
  have : NeZero (16 * k * scaled_tower_exponent_bound g k) := ⟨by simp [scaled_tower_exponent_bound, tower_exponent_bound_matrix_quadratic_forms, v.ne_zero]⟩
  obtain ⟨z₁, z₂⟩ := v.zero 0 rfl
  have b {i : Fin 8} : 2 * k * i < 16 * k := by nlinarith [i.2, Nat.pos_of_ne_zero v.ne_zero]
  obtain ⟨W, w₁, w₂⟩ := exists_sublist_covering (fin_function_fin_equiv_sq _ _) [] fun l => r (fin_function_fin_equiv_sq _ _) fun b => h _ (.inl ⟨l, b, rfl⟩)
  obtain ⟨ν, n₁, n₂⟩ := r (fin_function_fin_equiv_sq g 8) fun a => h _ (.inl ⟨_, _, z₂ a (fun i => ⟨_, b (i := a.1 i)⟩,
    fun i => ⟨_, b (i := a.2 i)⟩) (by simp [approximation_hypotheses_valuation_definitions.up, funext_iff])⟩)
  obtain ⟨V, v₁, v₂⟩ := exists_sublist_covering (.refl _) [] fun i => r (fin_function_fin_equiv_sq _ _) fun l => h _ (.inr (.inl ⟨i, l, rfl⟩))
  obtain ⟨O, o₁, o₂⟩ := r (.refl _) fun i => h _ (.inr (.inl ⟨i, _, z₁ i⟩))
  choose! f f₁ f₂ using fun Q (o : Q ∈ c.triple_from_pair) => r finFunctionFinEquiv fun μ => h _ (.inr (.inr ⟨Q, o, μ, rfl⟩))
  refine ⟨(((List.range (k ^ g * k ^ g)).filter fun x => ∃ a ∈ c.classes, (fin_function_fin_equiv_sq g k a : ℕ) = x, W, ν), V, O,
    c.triple_from_pair.map f), ?_, ?_⟩
  · simp only [generate_candidate_configs, List.mem_product, List.mem_singleton, List.mem_sublists', List.filter_sublist, w₁, n₁, v₁, o₁,
      true_and]
    exact list_prefixes_n_mem_iff.2 ⟨List.length_map _, List.forall_mem_map.2 f₁⟩
  · cases c
    rw [build_table_from_config, computable_structure_def, auxiliary_data_structure_matrix_quadratic_forms.mk.injEq]
    exact ⟨by simp [Fin.val_inj, -Prod.exists], w₂, n₂, v₂, o₂,
      List.map_map.trans ((List.map_congr_left f₂).trans (List.map_id' _))⟩

variable {α : Type} [Primcodable α]

theorem computable_cartesian_product_of_lists {β γ : Type} [Primcodable β] [Primcodable γ] {l : α → List β} {l' : α → List γ}
    (h : Computable l) (h' : Computable l') : Computable fun a => l a ×ˢ l' a :=
  computable_list_flatMap h (h := fun a b => (l' a).map (Prod.mk b)) (by fun_prop)

variable [Primcodable algebraic_closure_Q_galois_stabilizer_arithmetic] {g k m j T d : α → ℕ}

theorem computable_generate_candidate_configs {S : α → List algebraic_closure_Q_galois_stabilizer_arithmetic} (hg : Computable g) (hk : Computable k) (hm : Computable m)
    (hj : Computable j) (hT : Computable T) (hd : Computable d) (hS : Computable S) :
    Computable fun a => generate_candidate_configs (g a) (k a) (m a) (j a) (T a) (d a) (S a) :=
  have N := pow (mul (const 16) hk) hg
  (computable_cartesian_product_of_lists (primrec_fin_cons (const []) (computable_pair_computable_function_closure_5_2 hk hm)) (computable_cartesian_product_of_lists (computable_cartesian_product_of_lists
    (computable_list_sublists (computable_range_of_pow_expr hg hk)) (computable_cartesian_product_of_lists (list_prefixes_n_computable (list_prefixes_n_computable hS (mul N N)) hT)
      (list_prefixes_n_computable hS (mul (pow (const 8) hg) (pow (const 8) hg))))) (computable_cartesian_product_of_lists
        (list_prefixes_n_computable (list_prefixes_n_computable hS hT) hm) (computable_cartesian_product_of_lists (list_prefixes_n_computable hS hm)
          (list_prefixes_n_computable (list_prefixes_n_computable hS (pow hm hd)) hj))))).of_eq fun _ => (generate_candidate_configs.eq_1 ..).symm

theorem computable_map_range_to_pairs {F : α → List (List algebraic_closure_Q_galois_stabilizer_arithmetic)} (hd : Computable d) (hm : Computable m) (hF : Computable F) :
    Computable fun a => (F a).map (pseudo_rank_sum (d a) (m a)) := by
  have := pow hm hd
  unfold pseudo_rank_sum
  refine map hF (map (computable_list_range_computable_function_closure_5 (this.comp .fst)) ?_)
  fun_prop

end computable_fin_encoding

open computable_fin_encoding galois_stabilizer_spec number_field_discriminant_height_bounds.prime_ideal_containment_set IntermediateField

theorem implies_main_result_matrix_quadratic_forms (h : ∀ [Primcodable algebraic_closure_Q_galois_stabilizer_arithmetic], computable_add_mul_on_algebraic_closure → computability_structure) : computable_classification := by
  intro _ c
  classical
  have : computable_ring := ⟨c.1, c.2⟩
  obtain ⟨S, hS, s⟩ := number_field_discriminant_height_bounds.galois_stable_sets_ring_automorphisms.computable_enumeration_of_set_galois_stable_sets_ring_automorphisms
  have π : Computable fun x : ((algebraic_closure_Q_galois_stabilizer_arithmetic × ℕ) × ℕ × ℕ) × ℕ × ℕ × ℕ => x.1.2.1 := computable_fst_computable_function_closure_5 (snd .fst)
  have T := pow (mul (mul (const 16) (computable_fst_computable_function_closure_5 .snd)) (computable_pair_function_computable_fin_encoding π (computable_fst_computable_function_closure_5 .snd))) π
  have H := computable_list_range_computable_function_closure_5 (add (snd (Computable.snd (α := algebraic_closure_Q_galois_stabilizer_arithmetic × ℕ) (β := ℕ × ℕ))) (const 1))
  have L := computable_flat_map_of_computable_list (computable_cartesian_product_of_lists H (computable_cartesian_product_of_lists H H)) (computable_generate_candidate_configs π
    (computable_fst_computable_function_closure_5 .snd) (computable_fst_computable_function_closure_5 (snd .snd)) (snd (snd .snd)) (mul T T) (computable_scaled_function π (computable_fst_computable_function_closure_5 .snd)) (hS.comp (snd (snd .fst))))
  have x : Computable fun x : ((algebraic_closure_Q_galois_stabilizer_arithmetic × ℕ) × ℕ × ℕ) × witness_data_type_abelian_variety_classification => x.2.2 := snd .snd
  have v : ComputablePred fun x : ((algebraic_closure_Q_galois_stabilizer_arithmetic × ℕ) × ℕ × ℕ) × witness_data_type_abelian_variety_classification => (build_table_from_config x.1.2.1 x.2).good_hypotheses ℚ⟮x.1.1.1⟯ x.1.1.2 :=
    computable_pred_eval_computable_fin_encoding_2 (h c) (computable_fst_computable_function_closure_5 (snd .fst)) (computable_fst_computable_function_closure_5 (computable_fst_computable_function_closure_5 .snd)) (snd (computable_fst_computable_function_closure_5 .snd)) (snd (computable_fst_computable_function_closure_5 .fst)) (computable_fst_computable_function_closure_5 (computable_fst_computable_function_closure_5 x))
      (computable_fst_computable_function_closure_5 (snd (computable_fst_computable_function_closure_5 x))) (computable_fst_computable_function_closure_5 (snd x)) (snd (snd (snd x))) (snd (snd (computable_fst_computable_function_closure_5 x))) (computable_fst_computable_function_closure_5 (snd (snd x))) (computable_fst_computable_function_closure_5 (computable_fst_computable_function_closure_5 .fst))
  refine ⟨_, computable_map_of_computable_list (computable_filter_of_computable_list L (computable_pred_and_computable_function_closure_5 v (computable_pred_eq_computable_function_closure_5 (computable_list_length_computable_function_closure_5 (computable_fst_computable_function_closure_5 (snd (snd x)))) (snd (computable_fst_computable_function_closure_5 .snd)))))
    (computable_pair_computable_function_closure_5_2 (computable_fst_computable_function_closure_5 (snd (snd x))) (computable_map_range_to_pairs (computable_scaled_function (computable_fst_computable_function_closure_5 (snd .fst))
      (computable_fst_computable_function_closure_5 (computable_fst_computable_function_closure_5 .snd))) (snd (computable_fst_computable_function_closure_5 .snd)) (snd (snd (snd x))))), fun α n g H => ?_⟩
  simp only [List.mem_map, List.mem_filter, decide_eq_true_eq, exists_exists_and_eq_and]
  refine ⟨?_, fun k m c v o => ?_⟩
  · rintro _ ⟨y, ⟨-, v, l⟩, rfl⟩
    exact ⟨_, _, _, v, trivial_cone_ring_equiv_extension l v⟩
  · obtain ⟨y, p, rfl⟩ := config_surjectivity_onto_table v fun z q => (s H z).2 (o.2 z q)
    have l := (number_field_discriminant_height_bounds.recursively_enumerable_predicates_2.list_prefixes_n_mem_iff.1 (List.mem_product.1 (List.mem_product.1 (List.mem_product.1
      (List.mem_product.1 p).2).2).2).1).1
    have := o.1
    exact ⟨_, ⟨List.mem_flatMap.2 ⟨(k, m, _), by simp only [List.mem_product, List.mem_range]; omega, p⟩, v, l⟩,
      trivial_cone_ring_equiv_extension l v⟩

end matrix_quadratic_forms_2
