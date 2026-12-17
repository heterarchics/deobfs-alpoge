import Proofs.empty_module_29
import Proofs.primitive_root_unity
import Proofs.quadratic_fourier_lattice
import Proofs.twisted_pair_action
import Proofs.padic_unit_norm
import Proofs.padic_norm_integral_element
import Proofs.finite_aut_orbit_range
import Proofs.valuation_subring_surjective
import Proofs.hilbert_degree_inequality
import Proofs.lift_exponential_property
import Proofs.theta_kernel_existence
import Proofs.resultant_ring_hom_transfer
import Proofs.digit_decomposition_forms
import Proofs.fin_sum_range_decomposition
import Proofs.digitwise_divisibility
import Proofs.padic_definable_families

set_option linter.unusedSectionVars false
open Module Matrix ring_automorphism_lifting.K vanishing_ideal_cone_geometry galois_stabilizer_arithmetic lattice_reindexing_linear_maps lattice_reindexing_linear_maps.K
noncomputable section
namespace computable_predicate_equivalences

theorem bounded_matrix_structure_quantifier_rewrite {g r : ℕ} (P : ℕ → Prop) : bounded_matrix_structure (fun b => P (index_reindexing_map g r b)) ↔
    ∀ a < r ^ g * r ^ g, ∃ b < r ^ g * r ^ g, digitwise_divisibility_condition g r a b ∧ P b := by
  refine ⟨fun h a u => ?_, fun h a => ?_⟩
  · obtain ⟨b, v, w⟩ := h ((index_reindexing_map g r).symm ⟨a, u⟩)
    exact ⟨_, (index_reindexing_map g r b).2, (lattice_membership_iff_digitwise ⟨a, u⟩ _).1 (by rwa [Equiv.symm_apply_apply]), w⟩
  · obtain ⟨b, u, v, w⟩ := h _ (index_reindexing_map g r a).2
    refine ⟨(index_reindexing_map g r).symm ⟨b, u⟩, ?_, by simpa using w⟩
    have := (lattice_membership_iff_digitwise (index_reindexing_map g r a) ⟨b, u⟩).2 v
    rwa [Equiv.symm_apply_apply] at this

theorem polynomial_vanishing_linear_relation_equivalence {Ω : Type} [Field Ω] (e : algebraic_closure_Q_galois_stabilizer_arithmetic →+* Ω)
    {A : (algebraic_closure_Q_galois_stabilizer_arithmetic × ℕ × ℕ) × ℕ × ℕ → List (List (List ℕ × algebraic_closure_Q_galois_stabilizer_arithmetic))} (ζ : algebraic_closure_Q_galois_stabilizer_arithmetic) (g r D N : ℕ)
    (hA : ∀ (l : ℕ) (x : List ℕ → Ω),
      (∀ w ∈ A ((ζ, g, r), l, N), (w.map fun t => x t.1 * e t.2).sum = 0) ↔
        ∀ M : Fin g → Fin g → ℤ, (∑ i, M i i).toNat ≤ N →
          ∑ m : Fin l → extended_index_type_sieve_bilinear_intersection_axioms (Fin g) r, x (List.ofFn fun j => index_reindexing_map g r (m j)) * row m (e ζ) M = 0)
    (Y : ℕ → Ω) (n : ℕ) (hn : n = r ^ g * r ^ g) :
    (∀ l < D + 1, ∀ x : ℕ → Ω,
      (∀ w ∈ A ((ζ, g, r), l, N), (w.map fun t => x (Encodable.encode t.1) * e t.2).sum = 0) →
      ((List.range (n ^ l)).map fun j =>
        x (Encodable.encode ((List.range l).map fun i => j / n ^ i % n)) *
        (((List.range l).map fun i => j / n ^ i % n).map Y).prod).sum = 0) ↔
      bezout_coprime_data (e ζ) D N fun b => Y (index_reindexing_map g r b) := by
  subst hn
  refine forall_congr' fun l => imp_congr Nat.lt_succ_iff ?_
  have j : Function.Injective fun m : Fin l → extended_index_type_sieve_bilinear_intersection_axioms (Fin g) r =>
      Encodable.encode (List.ofFn fun j => (index_reindexing_map g r (m j) : ℕ)) := fun m m' h =>
    _root_.funext fun j => (index_reindexing_map g r).injective
      (Fin.ext (congrFun (List.ofFn_injective (Encodable.encode_injective h)) j))
  rw [j.surjective_comp_right.forall]
  refine forall_congr' fun x => imp_congr ?_ ?_
  · simpa only [Nat.cast_le, Function.comp_apply] using hA l fun s => x (Encodable.encode s)
  · rw [← fin_sum_range_product_decomposition g r l fun s => x (Encodable.encode s) * (s.map Y).prod]
    simp only [List.map_ofFn, List.prod_ofFn, Function.comp_apply]

attribute [local irreducible] Computable

open padic_definable_families.U in
theorem computable_universal_property_applies [Primcodable algebraic_closure_Q_galois_stabilizer_arithmetic] {e : valuation_transfer_main} (he : computable_ring_with_prime_decomposition e) :
    padic_definable_families.U.is_eigenform_under_fixing_subgroup e fun (a : (algebraic_closure_Q_galois_stabilizer_arithmetic × ℕ × ℕ) × ℕ × ℕ) l _ V =>
      bounded_matrix_structure (fun b => V 0 (index_reindexing_map a.1.2.1 a.1.2.2 b) ≠ 0) ∧
        bezout_coprime_data (e l a.1.1) a.2.1 a.2.2 fun b => V 0 (index_reindexing_map a.1.2.1 a.1.2.2 b) := by
  have := he.computable_ring_of_prime_decomp
  obtain ⟨A, hA, h⟩ := computable_equivalence_main
  obtain ⟨n, en⟩ : ∃ n : (algebraic_closure_Q_galois_stabilizer_arithmetic × ℕ × ℕ) × ℕ × ℕ → ℕ,
    n = fun a => a.1.2.2 ^ a.1.2.1 * a.1.2.2 ^ a.1.2.1 := ⟨_, rfl⟩
  have hn : Computable n := by rw [en]; fun_prop
  have r : ComputablePred fun z : (((algebraic_closure_Q_galois_stabilizer_arithmetic × ℕ × ℕ) × ℕ × ℕ) × ℕ) × ℕ =>
      digitwise_divisibility_condition z.1.1.1.2.1 z.1.1.1.2.2 z.1.2 z.2 :=
    prime_ideal_containment_set.computable_pred_comp_computable_function_closure_5 digitwise_condition_computable (g := fun z : (((algebraic_closure_Q_galois_stabilizer_arithmetic × ℕ × ℕ) × ℕ × ℕ) × ℕ) × ℕ => (z.1.1.1.2, z.1.2, z.2))
      (by fun_prop)
  have a₁ : is_eigenform_under_fixing_subgroup e fun (a : (algebraic_closure_Q_galois_stabilizer_arithmetic × ℕ × ℕ) × ℕ × ℕ) l _ V => ∀ i < n a, ∃ j < n a,
      digitwise_divisibility_condition a.1.2.1 a.1.2.2 i j ∧ ¬ V 0 j = 0 :=
    .forall_nat_bounded hn (.exists_nat_bounded (hn.comp .fst) (.holds_for_and (.const r) ((bounded_degree_condition_witness_weighted_valuation.G_base_variable 0 Computable.snd).eq .zero_2).holds_for_neg))
  have h₁ : Computable fun x : ((algebraic_closure_Q_galois_stabilizer_arithmetic × ℕ × ℕ) × ℕ × ℕ) × ℕ => A (x.1.1, x.2, x.1.2.2) :=
    hA.comp (by fun_prop)
  have a₃ : is_eigenform_under_fixing_subgroup e fun (x : ((algebraic_closure_Q_galois_stabilizer_arithmetic × ℕ × ℕ) × ℕ × ℕ) × ℕ) l _ V => ∀ w ∈ A (x.1.1, x.2, x.1.2.2),
      (w.map fun t => V 0 (Encodable.encode t.1) * e l t.2).sum = 0 :=
    .computable_forall_list h₁ ((bounded_degree_condition_witness_weighted_valuation.padic_alg_cl_list_sum ((bounded_degree_condition_witness_weighted_valuation.G_base_variable 0 (prime_ideal_containment_set.computable_encode_computable_function_closure_5 (Computable.fst.comp .snd))).mul
      (.const (Computable.snd.comp .snd))) .snd).eq .zero_2)
  have h₂ : Computable fun z : (((algebraic_closure_Q_galois_stabilizer_arithmetic × ℕ × ℕ) × ℕ × ℕ) × ℕ) × ℕ =>
      (List.range z.1.2).map fun i => z.2 / n z.1.1 ^ i % n z.1.1 := by fun_prop
  have h₃ : Computable fun x : ((algebraic_closure_Q_galois_stabilizer_arithmetic × ℕ × ℕ) × ℕ × ℕ) × ℕ => List.range (n x.1 ^ x.2) := by
    fun_prop
  have a₄ : is_eigenform_under_fixing_subgroup e fun (x : ((algebraic_closure_Q_galois_stabilizer_arithmetic × ℕ × ℕ) × ℕ × ℕ) × ℕ) l _ V =>
      ((List.range (n x.1 ^ x.2)).map fun j =>
        V 0 (Encodable.encode ((List.range x.2).map fun i => j / n x.1 ^ i % n x.1)) *
        (((List.range x.2).map fun i => j / n x.1 ^ i % n x.1).map (V 1)).prod).sum = 0 :=
    (bounded_degree_condition_witness_weighted_valuation.padic_alg_cl_list_sum ((bounded_degree_condition_witness_weighted_valuation.G_base_variable 0 (prime_ideal_containment_set.computable_encode_computable_function_closure_5 h₂)).mul (bounded_degree_condition_witness_weighted_valuation.list_prod_x (bounded_degree_condition_witness_weighted_valuation.G_base_variable 1 Computable.snd) h₂)) h₃).eq
      .zero_2
  have a₅ : is_eigenform_under_fixing_subgroup e fun (a : (algebraic_closure_Q_galois_stabilizer_arithmetic × ℕ × ℕ) × ℕ × ℕ) l _ V => ∀ k < a.2.1 + 1, ∀ x : ℕ → PadicAlgCl l,
      (∀ w ∈ A (a.1, k, a.2.2), (w.map fun t => x (Encodable.encode t.1) * e l t.2).sum = 0) →
      ((List.range (n a ^ k)).map fun j =>
        x (Encodable.encode ((List.range k).map fun i => j / n a ^ i % n a)) *
        (((List.range k).map fun i => j / n a ^ i % n a).map (V 0)).prod).sum = 0 :=
    .forall_nat_bounded (by fun_prop) (.all (a₃.holds_for_imp a₄))
  refine (a₁.holds_for_and a₅).primcodable_congr_number_field_discriminant_height_bounds ?_
  rintro ⟨⟨ζ, g, r⟩, D, N⟩ l _ V
  subst en
  exact and_congr (bounded_matrix_structure_quantifier_rewrite fun j => V 0 j ≠ 0).symm
    (polynomial_vanishing_linear_relation_equivalence _ ζ g r D N (fun k x => h ζ g r k N _ _ x) (V 0) _ rfl)

open padic_definable_families.U in
theorem computable_pred_conjunction [Primcodable algebraic_closure_Q_galois_stabilizer_arithmetic] {e : valuation_transfer_main} (he : computable_ring_with_prime_decomposition e) :
    ComputablePred fun a : ((algebraic_closure_Q_galois_stabilizer_arithmetic × ℕ × ℕ) × ℕ × ℕ) × List algebraic_closure_Q_galois_stabilizer_arithmetic =>
      bounded_matrix_structure (fun b => a.2.getD (index_reindexing_map a.1.1.2.1 a.1.1.2.2 b) 0 ≠ 0) ∧
        bezout_coprime_data a.1.1.1 a.1.2.1 a.1.2.2 fun b => a.2.getD (index_reindexing_map a.1.1.2.1 a.1.1.2.2 b) 0 := by
  have := he.computable_ring_of_prime_decomp
  have hn : Computable fun a : ((algebraic_closure_Q_galois_stabilizer_arithmetic × ℕ × ℕ) × ℕ × ℕ) × List algebraic_closure_Q_galois_stabilizer_arithmetic =>
      a.1.1.2.2 ^ a.1.1.2.1 * a.1.1.2.2 ^ a.1.1.2.1 := by fun_prop
  have hc : Computable fun x : (((algebraic_closure_Q_galois_stabilizer_arithmetic × ℕ × ℕ) × ℕ × ℕ) × List algebraic_closure_Q_galois_stabilizer_arithmetic) × ℕ => x.1.2.getD x.2 0 := by
    fun_prop
  have d : is_eigenform_under_fixing_subgroup e fun (a : ((algebraic_closure_Q_galois_stabilizer_arithmetic × ℕ × ℕ) × ℕ × ℕ) × List algebraic_closure_Q_galois_stabilizer_arithmetic) l _ _ => ∀ w : ℕ → PadicAlgCl l,
      (∀ i < a.1.1.2.2 ^ a.1.1.2.1 * a.1.1.2.2 ^ a.1.1.2.1, w i = e l (a.2.getD i 0)) →
      bounded_matrix_structure (fun b => w (index_reindexing_map a.1.1.2.1 a.1.1.2.2 b) ≠ 0) ∧
        bezout_coprime_data (e l a.1.1.1) a.1.2.1 a.1.2.2 fun b => w (index_reindexing_map a.1.1.2.1 a.1.1.2.2 b) :=
    .all ((is_eigenform_under_fixing_subgroup.forall_nat_bounded hn ((bounded_degree_condition_witness_weighted_valuation.G_base_variable 0 Computable.snd).eq (.const hc))).holds_for_imp ((computable_universal_property_applies he).comp .fst))
  refine (prime_ideal_containment_set.computable_pred_comp_computable_function_closure_5 (d.computable_pred_prime_specialization he) (g := fun a => (a, 2)) (by fun_prop)).of_eq ?_
  rintro ⟨⟨⟨ζ, g, r⟩, D, N⟩, L⟩
  have k : (bounded_matrix_structure (fun b => e 2 (L.getD (index_reindexing_map g r b) 0) ≠ 0) ∧
      bezout_coprime_data (e 2 ζ) D N fun b => e 2 (L.getD (index_reindexing_map g r b) 0)) ↔
      bounded_matrix_structure (fun b => L.getD (index_reindexing_map g r b) 0 ≠ 0) ∧ bezout_coprime_data ζ D N fun b => L.getD (index_reindexing_map g r b) 0 := by
    rw [resultant_characterization]
    simp only [_root_.map_ne_zero, ← map_prod, ← map_mul, ← map_sum, _root_.map_eq_zero, K.bezout_coprime_data]
  refine ⟨fun ⟨_, h⟩ => k.1 (h _ fun _ _ => rfl), fun h => ⟨inferInstance, fun w hw => ?_⟩⟩
  simp only [fun b : extended_index_type_sieve_bilinear_intersection_axioms (Fin g) r => hw _ (index_reindexing_map g r b).2]
  exact k.2 h

end computable_predicate_equivalences

end
