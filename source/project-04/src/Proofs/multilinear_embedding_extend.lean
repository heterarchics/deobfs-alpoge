module

public import Proofs.box_factorization_property
public import Proofs.poly_circuit_encoding

@[expose] public section

namespace entropy_decomposition_determinant.circuit_complexity_encoding.multilinear_valuation_construction
open Finset sorting_network_permutation_bounds Classical
open cone_color_count (bool_vec)
open W (F)
open Comp (depends_on_single_coord)
open Fintype (card)
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
attribute [local instance] Val.valuation_trivial

variable {ι κ A G Q J J' coproduct_type h_index_type Kv : Type} {T s : ℕ}

lemma extend_preserves_equivalence {e : J → J'} (he : e.Injective) {y : J × ((Bool ⊕ coproduct_type) ⊕ Kv) → F} {y' : J' × ((Bool ⊕ h_index_type) ⊕ Kv) → F}
    (h0 : ∀ j, y' (j, .inl (.inl true)) = 1 → ∃ i, e i = j)
    (h1 : ∀ j b, y' (e j, .inl (.inl b)) = y (j, .inl (.inl b))) (h2 : ∀ j k, y' (e j, .inr k) = y (j, .inr k))
    (h3 : ∀ i j, (∀ k, y' (e i, .inl (.inr k)) = y' (e j, .inl (.inr k))) ↔
      ∀ k, y (i, .inl (.inr k)) = y (j, .inl (.inr k))) : valuation_adic_condition y' = valuation_adic_condition y := by
  refine (product_decomposition_via_embedding (K := Unit) (I := fun _ => J) (fun _ => y) y' (fun _ => e) (fun j a => ?_) fun _ i _ =>
    ⟨h1 i, h2 i, fun _ _ _ => rfl, fun j _ => ⟨fun h => he h, h3 i j⟩⟩).trans (by simp)
  obtain ⟨i, rfl⟩ := h0 j a
  exact ⟨(), i, (h1 i _).symm.trans a, rfl⟩

def extend_function_along_embedding (e : J → J') (e' : coproduct_type → h_index_type) (y : J × ((Bool ⊕ coproduct_type) ⊕ Kv) → F) : J' × ((Bool ⊕ h_index_type) ⊕ Kv) → F :=
  Function.extend (Prod.map e (Sum.map (Sum.map id e') id)) y 0

section
variable {e : J → J'} {e' : coproduct_type → h_index_type} {y y' : J × ((Bool ⊕ coproduct_type) ⊕ Kv) → F}
lemma extend_agrees_on_image_multilinear_valuation_construction (he : e.Injective) (coroot_commutes_with_other_e : e'.Injective) (j t) :
    extend_function_along_embedding e e' y (e j, Sum.map (Sum.map id e') id t) = y (j, t) :=
  (he.prodMap ((Function.injective_id.sumMap coroot_commutes_with_other_e).sumMap Function.injective_id)).extend_apply y 0 (j, t)
lemma extend_unit_preimage {j} (h : extend_function_along_embedding e e' y (j, .inl (.inl true)) = 1) : ∃ i, e i = j := by
  by_contra n
  rw [extend_function_along_embedding, Function.extend_apply' _ _ _ fun ⟨p, hp⟩ => n ⟨p.1, congrArg Prod.fst hp⟩] at h
  exact zero_ne_one h
lemma injective_pairing_eq_iff (he : e.Injective) (coroot_commutes_with_other_e : e'.Injective) (i j) :
    (∀ k, extend_function_along_embedding e e' y (e i, .inl (.inr k)) = extend_function_along_embedding e e' y' (e j, .inl (.inr k))) ↔
      ∀ k, y (i, .inl (.inr k)) = y' (j, .inl (.inr k)) := by
  refine ⟨fun h k => (extend_agrees_on_image_multilinear_valuation_construction he coroot_commutes_with_other_e i (.inl (.inr k))).symm.trans ((h _).trans (extend_agrees_on_image_multilinear_valuation_construction he coroot_commutes_with_other_e j (.inl (.inr k)))),
    fun h k => ?_⟩
  by_cases q : ∃ t, e' t = k
  · obtain ⟨t, rfl⟩ := q
    exact (extend_agrees_on_image_multilinear_valuation_construction he coroot_commutes_with_other_e i (.inl (.inr t))).trans ((h _).trans (extend_agrees_on_image_multilinear_valuation_construction he coroot_commutes_with_other_e j (.inl (.inr t))).symm)
  · have z : ∀ (y : J × ((Bool ⊕ coproduct_type) ⊕ Kv) → F) i, extend_function_along_embedding e e' y (i, .inl (.inr k)) = 0 := fun y i =>
      Function.extend_apply' _ _ _ (by
        rintro ⟨⟨j, (b | t) | t⟩, h⟩ <;> simp at h
        exact q ⟨t, h.2⟩)
    rw [z, z]
end

lemma multilinear_reduction_via_sum_elim {f : (bool_vec T → ι → F) → main_structure_valuation_derivation_bounds_2} {g : (bool_vec T → κ → F) → main_structure_valuation_derivation_bounds_2} (r : (ι ⊕ Unit → F) → κ → F)
    (hr : ∀ k, depends_on_single_coord (r · k)) (h : ∀ x, f x = g fun h => r (Sum.elim (x h) 0)) : factorization_property_circuit_complexity_encoding 1 0 1 f g := by
  have z : depends_on_single_coord fun x : ι ⊕ Unit → F => x (.inr ()) := .block_to_move _
  refine ⟨Unit, inferInstance, _, r, by simp, uniformly_expressible_family.implies_loc (measurable_ternary_op z z z fun a _ _ => a = 0),
    fun x => is_sign_type_value.finset_prod_x fun _ => is_sign_type_value.ite_one_zero _, hr, fun x => ?_⟩
  refine (h x).trans ((sum_ite_eq_right (0 : bool_vec T → Unit → F) fun u => g fun h => r (Sum.elim (x h) (u h))).symm.trans ?_)
  refine sum_congr rfl fun u _ => ?_
  rw [prod_ite_eq_ite_all]
  exact congrArg (· * _) (prop_to_field_indicator_iff (by simp [funext_iff, Unique.forall_iff]))

variable [Fintype Q] [Fintype J] [Fintype J'] [Fintype coproduct_type] [Fintype h_index_type]

lemma multilinear_monotone_in_card (left_kernel_of_one_minus_eps : card J ≤ card J') (hK : card coproduct_type ≤ card h_index_type) :
    factorization_property_circuit_complexity_encoding 1 0 1 (product_with_bool_split (T := T) (Q := Q) (J := J) (coproduct_type := coproduct_type) (Kv := Kv))
      (product_with_bool_split (Q := Q) (J := J') (coproduct_type := h_index_type) (Kv := Kv)) := by
  obtain ⟨e⟩ := Function.Embedding.nonempty_of_card_le left_kernel_of_one_minus_eps
  obtain ⟨e'⟩ := Function.Embedding.nonempty_of_card_le hK
  refine multilinear_reduction_via_sum_elim (fun x p => extend_function_along_embedding e e' (fun o => x (.inl (p.1, o))) p.2) (fun p => extend_preserves_finite_rank _ _ _) fun x => ?_
  refine prod_congr rfl fun g _ => prod_congr rfl fun q _ =>
    (extend_preserves_equivalence (y' := extend_function_along_embedding e e' fun o => x g (q, o)) e.injective (fun j => extend_unit_preimage) ?_ ?_ ?_).symm
  · exact fun j b => extend_agrees_on_image_multilinear_valuation_construction e.injective e'.injective j (.inl (.inl b))
  · exact fun j k => extend_agrees_on_image_multilinear_valuation_construction e.injective e'.injective j (.inr k)
  · exact injective_pairing_eq_iff e.injective e'.injective

lemma multilinear_monotone_in_card_same_K (left_kernel_of_one_minus_eps : card J ≤ card J') :
    factorization_property_circuit_complexity_encoding 1 0 1 (product_no_Q_index (T := T) (J := J) (coproduct_type := coproduct_type) (Kv := Kv)) (product_no_Q_index (J := J') (coproduct_type := coproduct_type) (Kv := Kv)) := by
  obtain ⟨e⟩ := Function.Embedding.nonempty_of_card_le left_kernel_of_one_minus_eps
  have he := e.injective
  have hi : Function.Injective (id : coproduct_type → coproduct_type) := Function.injective_id
  refine multilinear_reduction_via_sum_elim (fun x => extend_function_along_embedding e id fun o => x (.inl o)) (fun p => extend_preserves_finite_rank _ _ _) fun x => ?_
  refine (extend_preserves_equivalence (e := Prod.map id e) (Function.injective_id.prodMap he) (fun j a => ?_) ?_ ?_ ?_).symm
  · obtain ⟨i, h⟩ := extend_unit_preimage a
    exact ⟨(j.1, i), Prod.ext rfl h⟩
  · exact fun j b => extend_agrees_on_image_multilinear_valuation_construction he hi j.2 (.inl (.inl b))
  · exact fun j k => extend_agrees_on_image_multilinear_valuation_construction he hi j.2 (.inr k)
  · exact fun i j => injective_pairing_eq_iff (y := x i.1) (y' := x j.1) he hi i.2 j.2

lemma multilinear_product_expansion [Fintype A] [Fintype G] {f : (ι → F) → main_structure_valuation_derivation_bounds_2} {g : (κ → F) → main_structure_valuation_derivation_bounds_2} {L : (ι ⊕ A → F) → main_structure_valuation_derivation_bounds_2}
    (r : (ι ⊕ A → F) → G → κ → F) (hL : expressible_by_small_circuit s L) (sg : ∀ x, is_sign_type_value (L x)) (hr : ∀ n k, depends_on_single_coord (r · n k))
    (h : ∀ x, f x = ∑ a, L (Sum.elim x a) * ∏ n, g (r (Sum.elim x a) n)) :
    factorization_property_circuit_complexity_encoding (card Q * s) 0 (card Q * card A) (fun x : bool_vec T → Q × ι → F => ∏ h, ∏ q, f fun p => x h (q, p))
      fun y : bool_vec T → (Q × G) × κ → F => ∏ h, ∏ q, g fun p => y h (q, p) := by
  let res : Q → ι ⊕ A → Q × ι ⊕ Q × A := fun q => Sum.map (q, ·) (q, ·)
  have e : ∀ (x : Q × ι → F) (u : Q × A → F) q, (fun i => Sum.elim x u (res q i)) =
      Sum.elim (fun p => x (q, p)) fun p => u (q, p) := fun x u q => funext (by rintro (i | i) <;> rfl)
  refine ⟨Q × A, inferInstance, _, fun x p => r (fun i => x (res p.1.1 i)) p.1.2 p.2, by simp,
    uniformly_expressible_family.implies_loc (measurable_finprod fun q => measurable_precompose hL (res q)), fun x => is_sign_type_value.finset_prod_x fun _ => is_sign_type_value.finset_prod_x fun _ => sg _,
    fun p => (hr _ _).multi_poly_index_map _, fun x => ?_⟩
  simp only [e, h, Fintype.prod_prod_type, ← prod_mul_distrib]
  let Ψ : bool_vec T → Q → (A → F) → main_structure_valuation_derivation_bounds_2 := fun h q a =>
    L (Sum.elim (fun p => x h (q, p)) a) * ∏ n, g (r (Sum.elim (fun p => x h (q, p)) a) n)
  refine (prod_congr rfl fun h _ => ?_).trans (sum_prod_distrib_finite fun h (u : Q × A → F) => ∏ q, Ψ h q fun p => u (q, p)).symm
  exact (sum_prod_distrib_finite (Ψ h)).symm.trans (sum_curry_pair_type fun u => ∏ q, Ψ h q (u q)).symm

end
end entropy_decomposition_determinant.circuit_complexity_encoding.multilinear_valuation_construction
