module
public import Proofs.low_rank_approximation
public import Proofs.circuit_complexity_encoding_10
import Proofs.pushforward_sum_bound

@[expose] public section

namespace entropy_decomposition_determinant.circuit_complexity_encoding
open Finset sorting_network_permutation_bounds Classical
open cone_color_count (bool_vec)
open W (F)
open Comp (depends_on_single_coord)
open Fintype (card)
noncomputable section

lemma composition_preserves_property_circuit_complexity_encoding {ι κ : Type} {f : (ι → F) → F} {g : (κ → F) → ι → F} (hf : depends_on_single_coord f) (hg : ∀ i, depends_on_single_coord (g · i)) :
    depends_on_single_coord fun x => f (g x) := by
  obtain ⟨i, φ, hφ⟩ := hf
  obtain ⟨j, ψ, hψ⟩ := hg i
  exact ⟨j, φ ∘ ψ, fun x => (hφ _).trans (congrArg φ (hψ x))⟩

lemma uniformly_expressible_family.property_unfolding [V : Val] {T s α : ℕ} {ι I : Type} {Φ : I → (bool_vec T → ι → F) → valuation_and_derivative_properties} (H : @uniformly_expressible_family Val.sub_base_case _ _ _ s α Φ) :
    uniformly_expressible_family s α Φ :=
  uniformly_expressible_family.lift' (V := Val.sub_base_case) (fun t => Empty.elim t) H

lemma sum_bound_exponential {D T m : ℕ} {A : Type} [Fintype A] {f : (bool_vec T → A → F) → valuation_and_derivative_properties}
    (hf : ∀ u, norm_from_origin D (f u) ≤ 2 ^ (m * 2 ^ T)) : ∑ u, norm_from_origin D (f u) ≤ 2 ^ ((m + card A) * 2 ^ T) := by
  have hc : card (bool_vec T → A → F) ≤ 2 ^ (card A * 2 ^ T) := by
    simp [ZMod.card, ← pow_mul]
  have := cardinality_weighted_sum_bound hc hf
  rwa [← add_mul, add_comm] at this

def equiv_sum_collapse (X S S' : Type) : (X → S ⊕ S' → F) ≃ (X → S → F) × (X → S' → F) where
  toFun a := (fun g s => a g (.inl s), fun g s => a g (.inr s))
  invFun p g := Sum.elim (p.1 g) (p.2 g)
  left_inv a := by ext g (s | s) <;> rfl
  right_inv _ := rfl

lemma indicator_equality_split {X S S' : Type} (a b : X → S ⊕ S' → F) :
    (of_submodule (a = b) : valuation_and_derivative_properties) = of_submodule ((equiv_sum_collapse X S S' a).1 = (equiv_sum_collapse X S S' b).1) *
      of_submodule ((equiv_sum_collapse X S S' a).2 = (equiv_sum_collapse X S S' b).2) := by
  rw [prop_to_field_indicator_mul, ← Prod.ext_iff, Equiv.apply_eq_iff_eq]

lemma function_equality_indicator_bound [Val] {T : ℕ} {κ S : Type} [Fintype S] (l r : S → κ) :
    expressible_by_small_shifted_circuit_single (card S) 0 fun x : bool_vec T → κ → F => of_submodule ((fun g s => x g (l s)) = fun g s => x g (r s)) := by
  have hp : expressible_by_small_circuit (card S * 1) fun y : κ → F => of_submodule (∀ s, y (l s) = y (r s)) :=
    universal_quantifier_measure_bound fun s => measurable_ternary_op ⟨l s, id, fun _ => rfl⟩ ⟨r s, id, fun _ => rfl⟩ ⟨r s, id, fun _ => rfl⟩
      fun a b _ => a = b
  exact (uniformly_expressible_family.depends_on (T := T) (I := Unit) hp).mono (by simp) le_rfl fun _ x => by
    simp [indicator_prod_eq_forall, funext_iff]

namespace approximation_property_circuit_complexity_encoding
variable {dual_pair_condition_orthogonal_partial_sums_bilinear_forms : Frame} {h i k c : ℕ} {Z Z' T : Type} [Fintype Z] [Fintype Z'] [Fintype T] {Φ Φ' : Z → T → T → valuation_and_derivative_properties}

lemma box_expand (H : approximation_property_circuit_complexity_encoding dual_pair_condition_orthogonal_partial_sums_bilinear_forms h i k c Φ Φ') (T' : Type) [Fintype T'] :
    approximation_property_circuit_complexity_encoding dual_pair_condition_orthogonal_partial_sums_bilinear_forms h i k c (fun z (a b : T × T') => Φ z a.1 b.1 * of_submodule (a.2 = b.2))
      fun z a b => Φ' z a.1 b.1 * of_submodule (a.2 = b.2) := by
  have H' := (approximation_property_circuit_complexity_encoding.derivative_region (A := Unit) (m := 0) (T' := T') H (fun _ a b _ => of_submodule (a = b)) (fun z _ _ _ => z)
    (fun _ _ _ _ => (is_sign_type_value.of_submodule _).bounded_complexity_in_range) fun _ _ _ => by simpa using unit_norm_leq_one _).transport_by_equiv (Equiv.prodComm T T')
  exact H'.congr (fun _ _ _ => by simp [mul_comm]) fun _ _ _ => by simp [mul_comm]

lemma property_weighted_restriction (H : approximation_property_circuit_complexity_encoding dual_pair_condition_orthogonal_partial_sums_bilinear_forms h i k c Φ Φ') (r : Z' → Z) {M : Z' → valuation_and_derivative_properties} (hM : ∀ z, is_sign_type_value (M z)) :
    approximation_property_circuit_complexity_encoding dual_pair_condition_orthogonal_partial_sums_bilinear_forms h i k c (fun z a b => Φ (r z) a b * M z) fun z a b => Φ' (r z) a b * M z := by
  have H' := (approximation_property_circuit_complexity_encoding.derivative_region (A := Unit) (m := 0) (T' := Unit) H (fun z _ _ _ => M z) (fun z _ _ _ => r z)
    (fun z _ _ _ => (hM z).bounded_complexity_in_range) fun z _ _ => by simpa using (hM z).ball_bounds).transport_by_equiv (Equiv.punitProd T).symm
  exact H'.congr (fun _ _ _ => by simp [mul_comm]) fun _ _ _ => by simp [mul_comm]
end approximation_property_circuit_complexity_encoding

end
end entropy_decomposition_determinant.circuit_complexity_encoding
