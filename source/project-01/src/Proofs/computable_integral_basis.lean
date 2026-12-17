import Proofs.padic_computability
import Proofs.padic_embedding_uniqueness
import Proofs.bounded_basis_element
import Proofs.discriminant_bound_number_field
import Proofs.uniform_height_bounds
import Proofs.galois_stable_product_condition

namespace matrix_quadratic_forms_2

open galois_stabilizer_spec IntermediateField NumberField number_field_discriminant_height_bounds.prime_ideal_containment_set

theorem ring_aut_characterization {α δ z : algebraic_closure_Q_galois_stabilizer_arithmetic} {l : List algebraic_closure_Q_galois_stabilizer_arithmetic} (int : ∀ x ∈ l, valuation_bound_def 0 x {v | v ∈ [1]}) {κ : Type}
    [NumberField ℚ⟮α, z⟯] (b : Module.Basis κ ℤ (𝓞 ℚ⟮α, z⟯)) (mem : ∀ i, ((b i : ℚ⟮α, z⟯) : algebraic_closure_Q_galois_stabilizer_arithmetic) ∈ l) :
    fixed_element_under_stabilizer ℚ⟮α⟯ δ z ↔ ∀ γ : RingAut algebraic_closure_Q_galois_stabilizer_arithmetic, γ α = α → γ z = z ∨ padic_norm_dominance_matrix_quadratic_forms_2 δ 1 {w | w ∈ l.map fun x => γ x - x} := by
  have fix (γ : RingAut algebraic_closure_Q_galois_stabilizer_arithmetic) {s : Set algebraic_closure_Q_galois_stabilizer_arithmetic} (h : ∀ x ∈ s, γ x = x) : ∀ x ∈ adjoin ℚ s, γ x = x := fun x hx => by
    induction hx using adjoin_induction <;> simp_all
  refine ⟨fun h γ hγ => or_iff_not_imp_left.2 fun ne p _ ι u => ?_, fun h p _ ι γ u f => ?_⟩
  · obtain ⟨i, hi⟩ := basis_separation_bound (ι := ι) (adjoin.mono ℚ {α} {α, z} (by simp)) (fun s f => fix s.1 (by
      rintro _ (rfl | rfl)
      exacts [s.2 _ (mem_adjoin_simple_self ℚ _), h p ι s u f])) b (γ := ⟨γ, fix γ (by simpa using hγ)⟩)
      (subset_adjoin ℚ _ (by simp)) ne
    exact ⟨_, List.mem_map_of_mem (mem i), fun o => by norm_num [show γ _ - _ = 0 from o] at hi, by simpa using hi⟩
  refine (h γ.1 (γ.2 _ (mem_adjoin_simple_self ℚ α))).resolve_right fun d => ?_
  obtain ⟨_, m, -, le⟩ := d p ι u
  obtain ⟨x, hx, rfl⟩ := List.mem_map.1 m
  obtain ⟨_, m, -, le'⟩ := int x hx p ι (Fact.out : p.Prime).pos
  rw [List.mem_singleton.1 m] at le'
  rw [map_one, norm_one] at le le'
  exact le.not_gt (by simpa using f x le')

theorem computable_height_bound_matrix_quadratic_forms_2 : ∃ H : ℕ → ℕ, Computable H ∧ ∀ (L : field_structure_def) [NumberField L] β n, L ≤ ℚ⟮β⟯ → β ∈ number_field_discriminant_height_bounds.noncontracting_embedding n →
    ∃ (κ : Type) (b : Module.Basis κ ℤ (𝓞 L)), ∀ i,
      ((b i : L) : algebraic_closure_Q_galois_stabilizer_arithmetic) ∈ number_field_discriminant_height_bounds.noncontracting_embedding (H n) ∧ valuation_bound_def 0 (b i : L) {v | v ∈ [1]} := by
  obtain ⟨Φ, ⟨hΦ, -⟩, field_sum_sq_bound⟩ := number_field_discriminant_height_bounds.discriminant_bound_from_generator_number_field_discriminant_height_bounds
  obtain ⟨Ψ, ⟨hΨ, -⟩, basis⟩ := number_field_discriminant_height_bounds.exists_bounded_basis_element
  refine ⟨fun n => Ψ (n + Φ n), by fun_prop, fun L _ β n le ⟨P, p₁, p₂, p₃, p₄⟩ => ?_⟩
  obtain ⟨d₁, d₂⟩ := field_sum_sq_bound ℚ⟮β⟯ n (AdjoinSimple.gen ℚ β) (lift_injective _ ((lift_adjoin_simple ℚ _ _).trans
    (lift_top ℚ _).symm)) ⟨P, p₁, p₂, p₃, Subtype.ext ((Polynomial.aeval_algHom_apply
      (algebraMap ℚ⟮β⟯ algebraic_closure_Q_galois_stabilizer_arithmetic).toIntAlgHom _ P).symm.trans p₄)⟩
  let _ := (inclusion le).toRingHom.toAlgebra
  obtain ⟨b, hb⟩ := basis L (n + Φ n) (le_add_right ((finrank_le_of_le_right le).trans d₁)) (le_add_left
    ((Int.natAbs_le_of_dvd_ne_zero (discr_dvd_discr L ℚ⟮β⟯) (discr_ne_zero _)).trans d₂))
  exact ⟨_, b, fun i => ⟨(hb i).imp fun P k => ⟨k.1, k.2.1, k.2.2.1,
    (Polynomial.aeval_algHom_apply (algebraMap L algebraic_closure_Q_galois_stabilizer_arithmetic).toIntAlgHom _ P).trans (by rw [k.2.2.2, map_zero])⟩,
    fun p _ ι _ => ⟨1, List.mem_cons_self, one_ne_zero, by simpa using number_field_discriminant_height_bounds.integral_element_norm_bound_number_field_discriminant_height_bounds (m := 1) (z := ι (b i : L)) (by
      rw [Nat.cast_one, one_mul]
      exact map_isIntegral_int (ι.comp (algebraMap L algebraic_closure_Q_galois_stabilizer_arithmetic)) (b i).2)⟩⟩⟩

attribute [local irreducible] Computable valuation_bound_def padic_norm_dominance_matrix_quadratic_forms_2

attribute [local irreducible] adjoin in
theorem exists_computable_generating_pair [Primcodable algebraic_closure_Q_galois_stabilizer_arithmetic] [computable_ring] :
    ∃ G : algebraic_closure_Q_galois_stabilizer_arithmetic × algebraic_closure_Q_galois_stabilizer_arithmetic → algebraic_closure_Q_galois_stabilizer_arithmetic, Computable G ∧ ∀ x, x.1 ∈ ℚ⟮G x⟯ ∧ x.2 ∈ ℚ⟮G x⟯ := by
  have good_pair_to_element := number_field_discriminant_height_bounds.galois_stable_sets_ring_automorphisms.computable_gen_membership number_field_discriminant_height_bounds.list_aut_equiv_computable_pred_main
  have h₁ := computable_pred_comp_computable_function_closure_5 good_pair_to_element (g := fun x : (algebraic_closure_Q_galois_stabilizer_arithmetic × algebraic_closure_Q_galois_stabilizer_arithmetic) × algebraic_closure_Q_galois_stabilizer_arithmetic => (x.2, x.1.1)) (by fun_prop)
  have h₂ := computable_pred_comp_computable_function_closure_5 good_pair_to_element (g := fun x : (algebraic_closure_Q_galois_stabilizer_arithmetic × algebraic_closure_Q_galois_stabilizer_arithmetic) × algebraic_closure_Q_galois_stabilizer_arithmetic => (x.2, x.1.2)) (by fun_prop)
  refine computable_choice (r := fun (x : algebraic_closure_Q_galois_stabilizer_arithmetic × algebraic_closure_Q_galois_stabilizer_arithmetic) (β : algebraic_closure_Q_galois_stabilizer_arithmetic) => x.1 ∈ ℚ⟮β⟯ ∧ x.2 ∈ ℚ⟮β⟯) (computable_pred_and_computable_function_closure_5 h₁ h₂) fun x => ?_
  have : FiniteDimensional ℚ ℚ⟮x.1, x.2⟯ := finiteDimensional_adjoin fun x _ =>
    ((AlgebraicClosure.isAlgebraic ℚ).isAlgebraic x).isIntegral
  obtain ⟨β, e⟩ := Field.exists_primitive_element ℚ ℚ⟮x.1, x.2⟯
  have := (lift_top ℚ _).symm.trans ((congrArg lift e.symm).trans (lift_adjoin_simple ℚ _ β))
  exact ⟨β, this.le (subset_adjoin ℚ _ (by simp)), this.le (subset_adjoin ℚ _ (by simp))⟩

theorem exists_computable_integral_basis [Primcodable algebraic_closure_Q_galois_stabilizer_arithmetic] [computable_ring] : ∃ l : algebraic_closure_Q_galois_stabilizer_arithmetic × algebraic_closure_Q_galois_stabilizer_arithmetic → List algebraic_closure_Q_galois_stabilizer_arithmetic, Computable l ∧ ∀ α z,
    (∀ x ∈ l (α, z), valuation_bound_def 0 x {v | v ∈ [1]}) ∧ ∃ (κ : Type) (_ : NumberField ℚ⟮α, z⟯)
      (b : Module.Basis κ ℤ (𝓞 ℚ⟮α, z⟯)), ∀ i, ((b i : ℚ⟮α, z⟯) : algebraic_closure_Q_galois_stabilizer_arithmetic) ∈ l (α, z) := by
  classical
  have field (α z : algebraic_closure_Q_galois_stabilizer_arithmetic) : NumberField ℚ⟮α, z⟯ := { to_finiteDimensional := finiteDimensional_adjoin fun x _ =>
    ((AlgebraicClosure.isAlgebraic ℚ).isAlgebraic x).isIntegral }
  obtain ⟨G, hG, gen⟩ := exists_computable_generating_pair
  obtain ⟨S, hS, short⟩ := number_field_discriminant_height_bounds.galois_stable_sets_ring_automorphisms.computable_sublist_and_membership
  obtain ⟨R, hR, list⟩ := number_field_discriminant_height_bounds.galois_stable_sets_ring_automorphisms.computable_enumeration_of_set_galois_stable_sets_ring_automorphisms
  obtain ⟨H, hH, basis⟩ := computable_height_bound_matrix_quadratic_forms_2
  have int := computable_pred_comp_computable_function_closure_5 padic_predicate_computable (g := fun x : (algebraic_closure_Q_galois_stabilizer_arithmetic × algebraic_closure_Q_galois_stabilizer_arithmetic) × algebraic_closure_Q_galois_stabilizer_arithmetic => (0, x.2, [1])) (by fun_prop)
  have all : Computable fun x => R (H (S [G x]).2) := by fun_prop
  refine ⟨_, computable_list_filter all (h := fun _ w => decide (valuation_bound_def 0 w {v | v ∈ [1]})) int.decide,
    fun α z => ⟨fun x hx => of_decide_eq_true (List.mem_filter.1 hx).2, ?_⟩⟩
  obtain ⟨κ, b, hb⟩ := basis ℚ⟮α, z⟯ _ _ (adjoin_le_iff.2 (Set.pair_subset (gen (α, z)).1 (gen (α, z)).2))
    (((short [G (α, z)]).2 _).1 ((short _).1 _ List.mem_cons_self))
  exact ⟨κ, field α z, b, fun i => List.mem_filter.2 ⟨(list _ _).2 (hb i).1, decide_eq_true (hb i).2⟩⟩

theorem computable_predicate_divisibility [Primcodable algebraic_closure_Q_galois_stabilizer_arithmetic] (field : computable_add_mul_on_algebraic_closure) :
    ComputablePred fun x : algebraic_closure_Q_galois_stabilizer_arithmetic × algebraic_closure_Q_galois_stabilizer_arithmetic × algebraic_closure_Q_galois_stabilizer_arithmetic => fixed_element_under_stabilizer ℚ⟮x.1⟯ x.2.1 x.2.2 := by
  have : computable_ring := ⟨field.1, field.2⟩
  obtain ⟨I, hI, image⟩ := number_field_discriminant_height_bounds.galois_stable_sets_ring_automorphisms.computable_fixed_point_aut_image number_field_discriminant_height_bounds.list_aut_equiv_computable_pred_main
  obtain ⟨l, hl, h⟩ := exists_computable_integral_basis
  have test : ComputablePred fun x : algebraic_closure_Q_galois_stabilizer_arithmetic × algebraic_closure_Q_galois_stabilizer_arithmetic × algebraic_closure_Q_galois_stabilizer_arithmetic => ∀ t ∈ I ([x.1], x.2.2 :: l (x.1, x.2.2)),
      lookup_at_index (x.2.2 :: l (x.1, x.2.2)) t x.2.2 = x.2.2 ∨ padic_norm_dominance_matrix_quadratic_forms_2 x.2.1 1
        {w | w ∈ (l (x.1, x.2.2)).map fun y => lookup_at_index (x.2.2 :: l (x.1, x.2.2)) t y - y} := by
    refine computable_pred_forall_mem_list_computable_function_closure_5 ?_ (by fun_prop)
    exact computable_pred_or_computable_function_closure_5 (computable_pred_eq_computable_function_closure_5 (by fun_prop) (by fun_prop)) (computable_pred_comp_computable_function_closure_5 padic_set_membership_computable
      (g := fun x : (algebraic_closure_Q_galois_stabilizer_arithmetic × algebraic_closure_Q_galois_stabilizer_arithmetic × algebraic_closure_Q_galois_stabilizer_arithmetic) × List algebraic_closure_Q_galois_stabilizer_arithmetic => (x.1.2.1, 1, (l (x.1.1, x.1.2.2)).map fun y =>
        lookup_at_index (x.1.2.2 :: l (x.1.1, x.1.2.2)) x.2 y - y)) (by fun_prop))
  refine test.of_eq fun ⟨α, δ, z⟩ => ?_
  obtain ⟨int, κ, _, b, mem⟩ := h α z
  rw [ring_aut_characterization int b mem]
  dsimp only
  generalize l (α, z) = l
  have key (γ : RingAut algebraic_closure_Q_galois_stabilizer_arithmetic) : lookup_at_index (z :: l) ((z :: l).map γ) z = γ z ∧
      (l.map fun x => lookup_at_index (z :: l) ((z :: l).map γ) x - x) = l.map fun x => γ x - x :=
    ⟨lookup_map_eq_apply γ List.mem_cons_self, List.map_congr_left fun x hx => by rw [lookup_map_eq_apply γ (List.mem_cons_of_mem _ hx)]⟩
  refine ⟨fun h γ hγ => ?_, fun h t ht => ?_⟩
  · rw [← (key γ).1, ← (key γ).2]
    exact h _ ((image _ _ _).2 ⟨γ, by simpa using hγ, rfl⟩)
  obtain ⟨γ, hγ, rfl⟩ := (image _ _ _).1 ht
  rw [(key γ).1, (key γ).2]
  exact h γ (hγ α List.mem_cons_self)

end matrix_quadratic_forms_2
