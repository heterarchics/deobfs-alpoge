module
public import Proofs.box_parameter_encoding
public import Proofs.circuit_complexity_encoding_10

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
attribute [local instance] Val.sub_base_case

variable {ι κ A G Q J J' coproduct_type h_index_type Kv : Type} {T s : ℕ}

lemma embedding_preserves_invariant {e : J → J'} (he : e.Injective) {y : J × ((Bool ⊕ coproduct_type) ⊕ Kv) → F} {y' : J' × ((Bool ⊕ h_index_type) ⊕ Kv) → F}
    (h0 : ∀ j, y' (j, .inl (.inl true)) = 1 → ∃ i, e i = j)
    (h1 : ∀ j b, y' (e j, .inl (.inl b)) = y (j, .inl (.inl b))) (h2 : ∀ j k, y' (e j, .inr k) = y (j, .inr k))
    (h3 : ∀ i j, (∀ k, y' (e i, .inl (.inr k)) = y' (e j, .inl (.inr k))) ↔
      ∀ k, y (i, .inl (.inr k)) = y (j, .inl (.inr k))) : well_typed_assignment y' = well_typed_assignment y := by
  have := product_factorization_circuit_complexity_encoding (K := Unit) (fun _ => y) y' (fun _ => e)
    (fun j hj => by obtain ⟨i, rfl⟩ := h0 j hj; exact ⟨(), i, (h1 i true).symm.trans hj, rfl⟩)
    (fun _ i _ => ⟨h1 i, h2 i, fun _ _ _ => Subsingleton.elim _ _, fun j _ => ⟨fun h => he h, h3 i j⟩⟩)
  simpa using this

def extend_function_along_embedding (e : J → J') (e' : coproduct_type → h_index_type) (y : J × ((Bool ⊕ coproduct_type) ⊕ Kv) → F) : J' × ((Bool ⊕ h_index_type) ⊕ Kv) → F :=
  Function.extend (Prod.map e (Sum.map (Sum.map id e') id)) y 0

section
variable {e : J → J'} {e' : coproduct_type → h_index_type} {y y' : J × ((Bool ⊕ coproduct_type) ⊕ Kv) → F}
lemma extend_agrees_on_image_multilinear_valuation_construction (he : e.Injective) (coroot_commutes_with_other_e : e'.Injective) (j t) :
    extend_function_along_embedding e e' y (e j, Sum.map (Sum.map id e') id t) = y (j, t) :=
  (he.prodMap ((Function.injective_id.sumMap coroot_commutes_with_other_e).sumMap Function.injective_id)).extend_apply y 0 (j, t)
lemma nonzero_implies_in_range {j} (h : extend_function_along_embedding e e' y (j, .inl (.inl true)) = 1) : ∃ i, e i = j := by
  by_contra hn
  rw [extend_function_along_embedding, Function.extend_apply' _ _ _ fun ⟨a, ha⟩ => hn ⟨a.1, congrArg Prod.fst ha⟩] at h
  exact zero_ne_one h
private lemma uncovered_index_gives_zero {j} {k : h_index_type} (hk : ¬ ∃ a, e' a = k) : extend_function_along_embedding e e' y (j, .inl (.inr k)) = 0 := by
  refine Function.extend_apply' _ _ _ ?_
  rintro ⟨⟨i, (b | a) | v⟩, h⟩ <;> simp [Prod.map] at h
  exact hk ⟨a, h.2⟩
lemma embedding_preserves_equality_iff (he : e.Injective) (coroot_commutes_with_other_e : e'.Injective) (i j) :
    (∀ k, extend_function_along_embedding e e' y (e i, .inl (.inr k)) = extend_function_along_embedding e e' y' (e j, .inl (.inr k))) ↔
      ∀ k, y (i, .inl (.inr k)) = y' (j, .inl (.inr k)) := by
  refine ⟨fun h k => (extend_agrees_on_image_multilinear_valuation_construction he coroot_commutes_with_other_e i (.inl (.inr k))).symm.trans ((h (e' k)).trans
    (extend_agrees_on_image_multilinear_valuation_construction he coroot_commutes_with_other_e j (.inl (.inr k)))), fun h k => ?_⟩
  by_cases hk : ∃ a, e' a = k
  · obtain ⟨a, rfl⟩ := hk
    exact (extend_agrees_on_image_multilinear_valuation_construction he coroot_commutes_with_other_e i (.inl (.inr a))).trans ((h a).trans (extend_agrees_on_image_multilinear_valuation_construction he coroot_commutes_with_other_e j (.inl (.inr a))).symm)
  · rw [uncovered_index_gives_zero hk, uncovered_index_gives_zero hk]
private lemma embedding_invariant_equality (he : e.Injective) (coroot_commutes_with_other_e : e'.Injective) : well_typed_assignment (extend_function_along_embedding e e' y) = well_typed_assignment y :=
  embedding_preserves_invariant he (fun _ h => nonzero_implies_in_range h) (fun j b => extend_agrees_on_image_multilinear_valuation_construction he coroot_commutes_with_other_e j (.inl (.inl b)))
    (fun j k => extend_agrees_on_image_multilinear_valuation_construction he coroot_commutes_with_other_e j (.inr k)) (embedding_preserves_equality_iff he coroot_commutes_with_other_e)
end

lemma multilinear_rank_bound_via_restriction {f : (bool_vec T → ι → F) → valuation_and_derivative_properties} {g : (bool_vec T → κ → F) → valuation_and_derivative_properties} (r : (ι ⊕ Unit → F) → κ → F)
    (hr : ∀ k, depends_on_single_coord (r · k)) (h : ∀ x, f x = g fun h => r (Sum.elim (x h) 0)) : decomposition_property_circuit_complexity_encoding_4 1 0 1 f g := by
  have hl : depends_on_single_coord fun z : ι ⊕ Unit → F => z (.inr ()) := ⟨_, id, fun _ => rfl⟩
  refine ⟨Unit, inferInstance, fun x => ∏ c, of_submodule (x c (.inr ()) = 0), r, by simp,
    uniformly_expressible_family.depends_on (measurable_ternary_op hl hl hl fun a _ _ => a = 0), fun x => is_sign_type_value.prod_finite fun _ => is_sign_type_value.of_submodule _, hr, fun x => ?_⟩
  have e : ∀ u : bool_vec T → Unit → F, (∏ c, of_submodule (u c () = 0) : valuation_and_derivative_properties) = of_submodule (u = 0) := fun u => by
    rw [indicator_prod_eq_forall]
    exact prop_to_field_indicator_iff ⟨fun h => funext fun c => funext fun _ => h c, fun h c => by simp [h]⟩
  simp only [Sum.elim_inr, e, indicator_delta_right, h]
  rfl

variable [Fintype Q] [Fintype J] [Fintype J'] [Fintype coproduct_type] [Fintype h_index_type]

lemma rank_monotone_in_index_size (left_kernel_of_one_minus_eps : card J ≤ card J') (hK : card coproduct_type ≤ card h_index_type) :
    decomposition_property_circuit_complexity_encoding_4 1 0 1 (product_with_bool_split (T := T) (Q := Q) (J := J) (coproduct_type := coproduct_type) (Kv := Kv))
      (product_with_bool_split (Q := Q) (J := J') (coproduct_type := h_index_type) (Kv := Kv)) := by
  obtain ⟨e⟩ := Function.Embedding.nonempty_of_card_le left_kernel_of_one_minus_eps
  obtain ⟨e'⟩ := Function.Embedding.nonempty_of_card_le hK
  refine multilinear_rank_bound_via_restriction (fun z (qp : Q × J' × ((Bool ⊕ h_index_type) ⊕ Kv)) => extend_function_along_embedding e e' (fun p => z (.inl (qp.1, p))) qp.2)
    (fun _ => extend_compose_factorization _ _ _) fun x => ?_
  simp only [product_with_bool_split, Sum.elim_inl]
  exact prod_congr rfl fun c _ => prod_congr rfl fun q _ => (embedding_invariant_equality e.injective e'.injective).symm

lemma rank_monotone_in_index_size_variant (left_kernel_of_one_minus_eps : card J ≤ card J') :
    decomposition_property_circuit_complexity_encoding_4 1 0 1 (product_no_Q_index (T := T) (J := J) (coproduct_type := coproduct_type) (Kv := Kv)) (product_no_Q_index (J := J') (coproduct_type := coproduct_type) (Kv := Kv)) := by
  obtain ⟨e⟩ := Function.Embedding.nonempty_of_card_le left_kernel_of_one_minus_eps
  refine multilinear_rank_bound_via_restriction (fun z (p : J' × ((Bool ⊕ coproduct_type) ⊕ Kv)) => extend_function_along_embedding e id (fun p => z (.inl p)) p)
    (fun _ => extend_compose_factorization _ _ _) fun x => ?_
  simp only [product_no_Q_index, Sum.elim_inl]
  symm
  refine embedding_preserves_invariant (e := Prod.map id e) (Function.injective_id.prodMap e.injective) (fun j h => ?_)
    (fun j b => extend_agrees_on_image_multilinear_valuation_construction (y := x j.1) e.injective Function.injective_id j.2 (.inl (.inl b)))
    (fun j k => extend_agrees_on_image_multilinear_valuation_construction (y := x j.1) e.injective Function.injective_id j.2 (.inr k))
    (fun i j => embedding_preserves_equality_iff (y := x i.1) (y' := x j.1) e.injective Function.injective_id i.2 j.2)
  obtain ⟨i, hi⟩ := nonzero_implies_in_range (e' := id) (y := x j.1) h
  exact ⟨(j.1, i), Prod.ext rfl hi⟩

private def slice_by_fixed_q (q : Q) (w : (Q × ι) ⊕ (Q × A) → F) : ι ⊕ A → F :=
  Sum.elim (fun p => w (.inl (q, p))) fun b => w (.inr (q, b))

lemma multilinear_rank_product_bound [Fintype A] [Fintype G] {f : (ι → F) → valuation_and_derivative_properties} {g : (κ → F) → valuation_and_derivative_properties} {L : (ι ⊕ A → F) → valuation_and_derivative_properties}
    (r : (ι ⊕ A → F) → G → κ → F) (hL : expressible_by_small_circuit s L) (sg : ∀ x, is_sign_type_value (L x)) (hr : ∀ n k, depends_on_single_coord (r · n k))
    (h : ∀ x, f x = ∑ a, L (Sum.elim x a) * ∏ n, g (r (Sum.elim x a) n)) :
    decomposition_property_circuit_complexity_encoding_4 (card Q * s) 0 (card Q * card A) (fun x : bool_vec T → Q × ι → F => ∏ h, ∏ q, f fun p => x h (q, p))
      fun y : bool_vec T → (Q × G) × κ → F => ∏ h, ∏ q, g fun p => y h (q, p) := by
  refine ⟨Q × A, inferInstance, fun z => ∏ c, ∏ q, L (slice_by_fixed_q q (z c)), fun w mod_p_ring_hom => r (slice_by_fixed_q mod_p_ring_hom.1.1 w) mod_p_ring_hom.1.2 mod_p_ring_hom.2,
    by simp, uniformly_expressible_family.depends_on (product_measure_bound (Φ := fun q w => L (slice_by_fixed_q q w)) fun q => measurable_congr_circuit_complexity_encoding (reindex_preserves_measure hL (Sum.map (q, ·) (q, ·))) fun w => ?_),
    fun z => is_sign_type_value.prod_finite fun _ => is_sign_type_value.prod_finite fun _ => sg _, fun ⟨⟨q, n⟩, k⟩ => ?_, fun x => ?_⟩
  · congr 1; funext t; cases t <;> rfl
  · obtain ⟨i, φ, hφ⟩ := hr n k
    exact ⟨Sum.map (q, ·) (q, ·) i, φ, fun w => by rw [hφ]; cases i <;> rfl⟩
  · simp only [h]
    rw [prod_congr rfl fun c _ => (sum_prod_distrib_finite (X := fun _ : Q => A → F) fun q a =>
      L (Sum.elim (fun p => x c (q, p)) a) * ∏ n, g (r (Sum.elim (fun p => x c (q, p)) a) n)).symm]
    rw [prod_congr rfl fun c _ => (sum_curry_pair_type fun a : Q → A → F => ∏ q,
      L (Sum.elim (fun p => x c (q, p)) (a q)) * ∏ n, g (r (Sum.elim (fun p => x c (q, p)) (a q)) n)).symm]
    rw [← sum_prod_distrib_finite]
    refine sum_congr rfl fun u _ => ?_
    simp only [slice_by_fixed_q, Sum.elim_inl, Sum.elim_inr, Fintype.prod_prod_type, prod_mul_distrib]

end
end entropy_decomposition_determinant.circuit_complexity_encoding.multilinear_valuation_construction
