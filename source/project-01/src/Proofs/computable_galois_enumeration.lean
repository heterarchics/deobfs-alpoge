import Proofs.poly_from_coeff_list

namespace number_field_discriminant_height_bounds.galois_stable_sets_ring_automorphisms

open prime_ideal_containment_set Polynomial
open recursively_enumerable_predicates_2

variable [Primcodable algebraic_closure_Q_galois_stabilizer_arithmetic]

theorem computable_enumeration_of_set_galois_stable_sets_ring_automorphisms [computable_ring] :
    ∃ R : ℕ → List algebraic_closure_Q_galois_stabilizer_arithmetic, Computable R ∧ ∀ b z, z ∈ R b ↔ z ∈ noncontracting_embedding b := by
  classical
  obtain ⟨R, h1, h2⟩ := exists_computable_root_finder
  have hq : Computable fun f : List ℤ => decide (∃ a ∈ f, a ≠ 0) :=
    (computable_pred_exists_mem_list_computable_function_closure_5 (r := fun _ (a : ℤ) => a ≠ 0) (computable_pred_eq_computable_function_closure_5 (by fun_prop) (by fun_prop)).not (by fun_prop)).decide
  refine ⟨fun b => ((list_prefixes_n (homogeneous_prime_annihilator.int_interval_list b) (b + 1)).filter fun f => decide (∃ a ∈ f, a ≠ 0)).flatMap
    fun f => R (f.map fun a : ℤ => (a : algebraic_closure_Q_galois_stabilizer_arithmetic)),
    computable_list_flatMap (computable_list_filter (by fun_prop) (hq.comp Computable.snd)) (by fun_prop), fun b z => ?_⟩
  rw [mem_algebraic_iff_exists_factorization]
  simp only [List.mem_flatMap, List.mem_filter, decide_eq_true_eq, and_assoc]
  refine exists_congr fun f => and_congr_right fun _ => and_congr_right fun ⟨a, ha, h0⟩ => ?_
  exact h2 _ ⟨a, List.mem_map.2 ⟨a, ha, rfl⟩, by simpa using h0⟩ z

theorem computable_sublist_and_membership [computable_ring] : ∃ S : List algebraic_closure_Q_galois_stabilizer_arithmetic → List algebraic_closure_Q_galois_stabilizer_arithmetic × ℕ, Computable S ∧ ∀ xs,
    (∀ z ∈ xs, z ∈ (S xs).1) ∧ ∀ z, z ∈ (S xs).1 ↔ z ∈ noncontracting_embedding (S xs).2 := by
  obtain ⟨R, h1, h2⟩ := computable_enumeration_of_set_galois_stable_sets_ring_automorphisms
  obtain ⟨b, nat_index_eq, pair_two_eq_add⟩ := computable_choice (r := fun (xs : List algebraic_closure_Q_galois_stabilizer_arithmetic) (b : ℕ) => ∀ z ∈ xs, z ∈ R b)
    (by h_aux_7) fun xs => by simpa [h2] using finite_set_of_algebraic_elements xs
  exact ⟨fun xs => (R (b xs), b xs), by fun_prop, fun xs => ⟨pair_two_eq_add xs, h2 _⟩⟩

theorem computable_ring_aut_equiv_of_lists (hc : list_aut_equiv_computable_pred) {A : Type} [Primcodable A] {l l' : A → List algebraic_closure_Q_galois_stabilizer_arithmetic} (hl : Computable l)
    (hl' : Computable l') : ComputablePred fun a => ∃ g : RingAut algebraic_closure_Q_galois_stabilizer_arithmetic, (l a).map g = l' a :=
  computable_pred_comp_computable_function_closure_5 hc (hl.pair hl')

theorem computable_fixed_point_aut_image [computable_ring] (hc : list_aut_equiv_computable_pred) :
    ∃ I : List algebraic_closure_Q_galois_stabilizer_arithmetic × List algebraic_closure_Q_galois_stabilizer_arithmetic → List (List algebraic_closure_Q_galois_stabilizer_arithmetic), Computable I ∧ ∀ fixed xs Y_sum_component,
      Y_sum_component ∈ I (fixed, xs) ↔ ∃ g : RingAut algebraic_closure_Q_galois_stabilizer_arithmetic, (∀ z ∈ fixed, g z = z) ∧ xs.map g = Y_sum_component := by
  classical
  obtain ⟨R, h1, h2⟩ := computable_enumeration_of_set_galois_stable_sets_ring_automorphisms
  obtain ⟨b, nat_index_eq, pair_two_eq_add⟩ := computable_choice (r := fun (xs : List algebraic_closure_Q_galois_stabilizer_arithmetic) (b : ℕ) => ∀ z ∈ xs, z ∈ R b)
    (computable_pred_forall_mem_list_computable_function_closure_5 (r := fun (y : List algebraic_closure_Q_galois_stabilizer_arithmetic × ℕ) z => z ∈ R y.2) (computable_pred_mem_list (by fun_prop) (by fun_prop))
      (by fun_prop)) fun xs => by simpa [h2] using finite_set_of_algebraic_elements xs
  refine ⟨fun x => (list_prefixes_n (R (b x.2)) x.2.length).filter fun Y_sum_component =>
      decide (∃ g : RingAut algebraic_closure_Q_galois_stabilizer_arithmetic, (x.1 ++ x.2).map g = x.1 ++ Y_sum_component),
    computable_list_filter (by fun_prop) (computable_pred_comp_computable_function_closure_5 hc
      (g := fun y : (List algebraic_closure_Q_galois_stabilizer_arithmetic × List algebraic_closure_Q_galois_stabilizer_arithmetic) × List algebraic_closure_Q_galois_stabilizer_arithmetic => (y.1.1 ++ y.1.2, y.1.1 ++ y.2))
      (by fun_prop)).decide, fun fixed xs Y_sum_component => ?_⟩
  simp only [List.mem_filter, decide_eq_true_eq, map_append_fixed_iff, list_prefixes_n_mem_iff]
  refine and_iff_right_of_imp ?_
  rintro ⟨g, -, rfl⟩
  refine ⟨by simp, fun a ha => ?_⟩
  obtain ⟨z, hz, rfl⟩ := List.mem_map.1 ha
  exact (h2 _ _).2 (bound_set_stable_under_aut g ((h2 _ _).1 (pair_two_eq_add xs z hz)))

theorem computable_gen_membership [computable_ring] (hc : list_aut_equiv_computable_pred) :
    ComputablePred fun x : algebraic_closure_Q_galois_stabilizer_arithmetic × algebraic_closure_Q_galois_stabilizer_arithmetic => x.2 ∈ gen x.1 := by
  obtain ⟨I, h1, h2⟩ := computable_fixed_point_aut_image hc
  refine (computable_pred_forall_mem_list_computable_function_closure_5 (r := fun (x : algebraic_closure_Q_galois_stabilizer_arithmetic × algebraic_closure_Q_galois_stabilizer_arithmetic) Y_sum_component => Y_sum_component = [x.2]) (computable_pred_eq_computable_function_closure_5 (by fun_prop) (by fun_prop))
    (l := fun x => I ([x.1], [x.2])) (by fun_prop)).of_eq fun x => ?_
  simp only [mem_gen_iff_ring_aut_fixed, h2]
  constructor
  · intro h g hg
    simpa using h _ ⟨g, by simpa using hg, rfl⟩
  · rintro h _ ⟨g, hg, rfl⟩
    simpa using h g (by simpa using hg)

theorem computable_aut_image_of_generated [computable_ring] (hc : list_aut_equiv_computable_pred) :
    ∃ I : algebraic_closure_Q_galois_stabilizer_arithmetic × List algebraic_closure_Q_galois_stabilizer_arithmetic → List (List algebraic_closure_Q_galois_stabilizer_arithmetic), Computable I ∧ ∀ α xs Y_sum_component,
      Y_sum_component ∈ I (α, xs) ↔ ∃ g : stabilizer_of_intermediate_field (gen α), xs.map g.1 = Y_sum_component := by
  obtain ⟨I, h1, h2⟩ := computable_fixed_point_aut_image hc
  refine ⟨fun x => I ([x.1], x.2), by fun_prop, fun α xs Y_sum_component => (h2 _ _ _).trans ?_⟩
  exact ⟨fun ⟨g, a, b⟩ => ⟨⟨g, mem_stab_iff_fixes.2 (a α (by simp))⟩, b⟩,
    fun ⟨g, b⟩ => ⟨g.1, by simpa using mem_stab_iff_fixes.1 g.2, b⟩⟩

end number_field_discriminant_height_bounds.galois_stable_sets_ring_automorphisms
